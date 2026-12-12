# IntervalLocks — 区间锁表的 Coq 形式化与可执行检查器

多个客户端对字节区间 `[lo, hi)` 申请共享（Shared）或排他（Exclusive）锁；
支持持有共享锁的客户端**原地升级**为排他锁，支持**只释放中间一段**从而把
原区间拆成左右两段。全部操作、不变式与边界用例都在 Coq 中形式化并证明，
最后抽取出 OCaml 可执行检查器跑通边界场景。

## 构建与运行

```sh
./build.sh          # 验证全部证明 → 抽取 checker.ml → 编译 → 运行边界场景
./build.sh clean
```

（等价地，有 `make` 的环境中 `make check` 做同样的事。）

工具链（Coq 8.16 + OCaml 4.13，Debian bookworm 的 .deb 解包到用户目录）
默认在 `~/toolchain/root`，可用 `TOOLCHAIN_ROOT` 覆盖。

## 文件

| 文件 | 内容 |
|---|---|
| `IntervalLocks.v` | 模型、操作、全部定理证明、边界场景、抽取指令 |
| `main.ml`         | OCaml 驱动：打印场景轨迹、逐项报告 21 个检查 |
| `checker.ml`      | 由 Coq `Extraction` 自动生成（勿手改） |
| `build.sh` / `Makefile` | 构建脚本 |

## 模型（`IntervalLocks.v`）

- 锁表 `table := list entry`，`entry = {en_client, en_lo, en_hi, en_mode}`，
  半开区间 `[en_lo, en_hi)`。
- `lock t c lo hi m`：申请锁。同一客户端的表项互不阻塞；不同客户端区间
  重叠时，仅当双方都是 Shared 才不冲突。返回 `None` 表示拒绝。
- `upgrade t c lo hi`：原地升级。仅当 `c` 恰好持有 `[lo,hi)` 的共享锁且
  无其他客户端在该区间持有任何锁时成功；否则返回 `None`。
  `req_upgrade` 是全函数版本：拒绝时返回原表。
- `release t c lo hi`：局部释放。只切 `c` 自己的表项，`subtract` 把每个
  表项减去 `[lo,hi)`，最多裂成左右两段；其他客户端的表项原样保留。

## 证明的性质

**安全性（任意时刻无冲突）** — 不变式 `wf`（表项非空 + 不同客户端重叠
必然都是 Shared）在三种操作下都保持（`lock_preserves_wf`、
`upgrade_preserves_wf`、`release_preserves_wf`），于是对任意可达表成立
（`reachable_wf`）。头条定理：

```coq
Theorem safety : forall t c1 c2 x m1 m2,
  reachable t ->
  holds_mode t c1 x m1 -> holds_mode t c2 x m2 ->
  c1 <> c2 -> m1 = Shared /\ m2 = Shared.
```

**局部释放只移除指定子区间** —
`release_holds_mode` 给出完整刻画：释放后 `c'` 在字节 `x` 持有模式 `m`
当且仅当释放前持有，且（对 `c` 自己）`x ∉ [lo,hi)`。推论
`release_self`（自己的区间恰好减去 `[lo,hi)`）、`release_other`（其他
客户端完全不受影响）、`release_keeps_other_entries` /
`release_only_removes_client`（他人表项逐字保留、不会凭空出现）、
`release_entries_sub`（自己的新表项都是原表项的子区间——只缩只拆不新增）。

**升级被拒后原共享锁完整保留** —
`upgrade_denied_unchanged`：`upgrade = None → req_upgrade = t`（表逐项
不变）；`upgrade_denied_holds_shared`：被拒后 `[lo,hi)` 的每个字节上
`c` 仍以 Shared 持有。`upgrade_none_iff` 刻画拒绝原因（没有匹配的共享
锁，或有其他客户端重叠）。成功侧：`upgrade_coverage`（升级不改变任何
客户端的字节覆盖，只改模式）、`upgrade_exclusive`（升级后确实排他持有）。

**可执行语义与逻辑语义一致** — `holdsb_spec`、`holds_modeb_spec` 把
布尔检查函数与逻辑谓词 `holds`/`holds_mode` 联系起来。

## 边界场景（Coq 内 `vm_compute` 验证 + 抽取后 OCaml 重算）

主场景（题目用例）：客户端 1 锁 `[0,100)`（Shared）→ 释放 `[30,60)`
（裂成 `[0,30)` 与 `[60,100)` 两段）→ 客户端 2 申请排他 `[40,70)` 因
与 `[60,100)` 重叠于 `[60,70)` 被**拒绝**，且 `[0,30)`、`[60,100)` 仍
有效（字节 0/29/60/99 持有，30/59 不再持有）。

附加子场景：客户端 3 加 Shared `[60,80)`（共享+共享兼容）→ 客户端 1
升级 `[60,100)` 为排他被**拒绝**（客户端 3 也在其中），表与原共享锁
完整保留；客户端 1 升级 `[0,30)` 为排他**成功**（唯一持有者），此后
客户端 2 连 Shared 申请 `[0,30)` 也被拒。

21 个布尔检查（`checks`）在 Coq 内由 `scenario_checks_pass` 经
`vm_compute` 证明为真；抽取后的 OCaml 程序重新计算同一批检查，
`main.ml` 逐项打印，任一失败则以退出码 1 结束。
