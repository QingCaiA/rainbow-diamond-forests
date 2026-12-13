# 定理、量词与证明文件

[论文](PAPER.md) · [逐项声明与公理](verification/check.txt) · [完整性检查](verify.py) · [内核重放](Replay.lean)

下表省略默认命名空间 `Rainbow.Ports`。其余模块用全称或在表中标明。数字脚本独立于证明。每条标明的公开声明均可按全名在日志中定位。

| 数学断言 | Lean 声明 | 证明位置与核对要点 |
|---|---|---|
| 原阈值与副本 | `Rainbow.Graph.Copy`, `Rainbow.Graph.Universal`, `Matches`, `Top`, `Below` | [Graph](Rainbow/Graph.lean) 与 [Orders](Rainbow/Orders.lean)。副本比较无向边。全序列从起点起全称量化。对角线不计入质量，非对角每条无向边计两次 |
| 定理 B 的宿主标记 | `Rainbow.Gem.marked_paint`, `marked_map`, `marked_grow`, `universal_marked` | [Marked](Rainbow/Marked.lean#L92)、[ExtendThin](Rainbow/ExtendThin.lean)、[Assembly](Rainbow/Assembly.lean)、[Joint](Rainbow/Joint.lean)。先选宿主标记，再取任意子集。两个调色板允许重合 |
| 图内标记限制与旧密度 | `Inside`, `Limits`, `Valid`, `Pass`, `sparse`, `pull` | [BudgetTest](Rainbow/BudgetTest.lean)、[Pull](Rainbow/Pull.lean)。每个非空点集和任选的一组不重复无向边。点数为一、标记数为零均包含在内 |
| 定理 B 的真实阈值结论 | `simultaneous`, `bound`, `below`, `exclusive`, `necessary` | [Orders](Rainbow/Orders.lean#L26)。对所有 $k\ge4096$ 给出最小元，另证对每个固定非负乘数最终严格小于三角形尺度 |
| 定理 B 的普遍阈值 | `All`, `gem_fails`, `sharp` | [Sharp](Rainbow/Sharp.lean#L26)、[GemLower](Rainbow/GemLower.lean)。用先前五点见证，最小起点对所有小类型中的目标同时有效 |
| 引理 1 | `Full.tight`, `bridge` | [BudgetTest](Rainbow/BudgetTest.lean#L82)。每块 $2s$ 点、$3s-1$ 条选边、$s\ge2$，只要求两个点集不交 |
| 森林与匹配 | `Ranked.count`, `Ranked.acyclic`, `Split.numbers`, `Split.accept` | [Accounts](Rainbow/Accounts.lean)。森林覆盖允许额外边。匹配跨越标记两侧，剩余的非内边还需单出边分配 |
| 短路径及其加强 | `Routes`, `Capacity`, `Split.paths`, `Packets`, `Slots`, `Split.slots`, `stronger` | [Paths](Rainbow/Paths.lean)、[Allocation](Rainbow/Allocation.lean#L110)。只要求边不交，允许重复内点。后者对每个路径包给出单射槽位 |
| 菱形森林表示 | `Frame`, `net`, `track_rank`, `table`, `cut` | [Blocks](Rainbow/Blocks.lean)。每个块最多一条通向更小编号的边。五种选择由内核直接约简，块数不受限 |
| 定理 C 的局部条件 | `accept_local`, `cell_full`, `forced`, `demanded`, `exact_test`, `criterion` | [Blocks](Rainbow/Blocks.lean)、[Tight](Rainbow/Tight.lean#L90)。前一等价式不限接桥位置，后一等价式假设每块的脊点 1 未接桥 |
| 定理 C 的旧检验 | `Test`, `Three`, `Plan`, `plan_of_test`, `test_of_plan`, `tests` | [Checks](Rainbow/Checks.lean)、[Selection](Rainbow/Selection.lean#L115)。两端同选的预算全图共享 |
| 两种检验分离的精确范围 | `BadOrder`, `Failure`, `classify` | [Stars](Rainbow/Stars.lean#L18)。对非空菱形森林，原三项通过且新检验失败的充要条件，并附失败时的上界 |
| 定理 A 的连通族 | `fan`, `fan_spare`, `fan_conflict`, `fan_connected`, `infinite_family`, `twelve` | [Stars](Rainbow/Stars.lean#L70)。$n+3$ 块，第一颗卫星接页 2，其余接页 3。任意使用两页的星形摆放由一般分类、独立选择和 `grow` 推得 |
| 附树和退化度 | `Fringe`, `extend`, `pull_test`, `grow`, `decorated`, `Split.two`, `exact_two`, `attached_two` | [Grow](Rainbow/Grow.lean#L137)、[Degree](Rainbow/Degree.lean#L42)。独立消环集的见证保证推广。退化度含上界和取到下界的非空子集 |

所有 $O(k^{4/3})$ 的拒绝结论只提供相应单图的上界。对实际单图阈值的相反方向没有写入这两个检验的等价式。
