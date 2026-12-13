# 查新、近邻结果与贡献边界

核对截至北京时间 2026 年 12 月 13 日。下文“新增”限于相对列出版本的可核查差异。没有对首创性、发表状态、独立评审或期刊水平作认证。

## 原问题的时间与量词

[Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019 年 3 月 11 日提交 Gallai 染色的分布论文。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019 年 10 月 30 日提交后续改进。[Yan 的单作者版本](https://arxiv.org/abs/2303.10748)于 2023 年 3 月 19 日提交，9 月 12 日撤回，未作为有效证明使用。

[Jun Yan 的 Warwick 报告](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)封面署期 2023 年 5 月 19 日，末页询问退化度二情形。署期不一定等于首次上传时间。[Zhuo Wu 和 Jun Yan 的预印本](https://arxiv.org/abs/2309.05606)首版公开记录为 2023 年 9 月 11 日 16:41 UTC。[原文第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2)定义 1.3、问题 1.5 允许一般图。固定目标和颜色数，先找起点，再对其后含起点的每个完全图阶数和每个总数正确的非负整数向量全称量化，最后存在一个实现且回避全局彩虹副本的染色。定理 1.2 给三角形阶，定理 1.7–1.9 划分森林、较高退化度及退化度二的一般范围。三检验合用是从这个母题及下列后续材料提炼的研究问题，未见原作者把它列作独立猜想。

[Cao、Lu、Zhang](https://arxiv.org/abs/2608.04845) 于 2026 年 8 月 5 日提交、8 月 20 日修订的熵转移工作以随机图上无彩虹目标的染色计数为背景。反 Ramsey 数、Gallai–Ramsey 数、随机图中典型染色和正常边染的彩虹嵌入都不直接具有这里的逐向量存在量词。

## 必须计入的结构先例

* [Henning、Slater，1999 年 2 月 28 日](https://combinatorialpress.com/jcmcc-articles/volume-029/open-packing-in-graphs/)已定义开打包。反馈点集独立时仍需检查共同邻点约束。
* [Protti、Souza，预印本首版 2017 年 7 月 8 日](https://arxiv.org/abs/1707.02473)，[期刊页面 2018 年 11 月 20 日](https://dmtcs.episciences.org/4979)。其[命题 1](https://arxiv.org/pdf/1707.02473#page=3)包含删匹配消环所需的全子图稀疏条件，其[定理 8 及证明](https://arxiv.org/pdf/1707.02473#page=11)研究弦图中的菱形块、三角形块与桥。故“每块删两条独立边，剩余为森林”、数值稀疏性及这类块结构均有先例。这里另要在同一标记下控制标记内、标记外和总边数，证明接桥端点受共同限制，并将它转化为逐色配额阈值的严格上界。两个菱形的公共割点和两个不交菱形间的一条桥须分开。
* 按根定向森林、最小秩留空、逐点计数和两层次序都是基本工具。路径分配的槽位本身是已有定义。本次给出森林与匹配分解到这些槽位的充分条件。它的作用是排除一个已有加强检验可能直接否定本例的疑虑。

## 主张逐项核对

以下同账号公开版本按固定提交核对，除书图初始工作在北京时间 2026 年 12 月 12 日外，表中版本均在 12 月 13 日核对。它们是本研究系列的前置公开材料，不是独立验证。本次重编、重放的复用文件列于[版本清单](verification/upstream.tsv)。其余对比项目仅检查相关陈述和已有核验记录。

| 本文位置 | 最接近的公开结果 | 比较判断 |
|---|---|---|
| §2.1，分部标记 | [宝石图及局部调色板 154a10f](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e)，特别是 [Sparsity](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/Rainbow/Sparsity.lean) | 精确配额、两边分组、可用标签和逐子集总边数早已有之。标记不等式从旧构造提取，单独看是短推导。新增重点是取等时强制半数标记与桥端点传播，以及不同旧检验仍无法发现的一族反例 |
| §2.2，普遍保证的阶 | [同一项目的五点见证](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/Rainbow/GemLower.lean) | 普遍阈值的下界直接由宝石图推出，常数与幂次未改善。没有将它作为十二点例的下界 |
| §3，紧集间限制 | [共同次序 a052d9d](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16)，[末段及反馈边 da04857](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9)，[四片三角形链 a0b6204](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) | 这些结果已有跨子图共用标记、约束取等时的端点或限制共同中边的想法。本文使用偶数点、边数 $3s-1$ 的取等类及另一组预算。旧有高密度结论及四片链结论不直接给出本例的排除 |
| §§4.1、5，强化短路径 | [短路径 5c91f63](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102)，[完全二部图 29be077](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)，[共端路径 db0d63b](https://github.com/QingCaiA/rainbow-theta-order/tree/db0d63bd24b1065ad6c1060d54777413e96e02c4) | $K_{2,4}$ 有四条二步路，反馈集可取一个极点，旧容量已排除它。本文反例甚至有逐包单射证书，且没有把内部点误限为互异 |
| §§4.2–4.3，两个充要条件 | [森林挂环 67d3158](https://github.com/QingCaiA/rainbow-forest-bouquets/tree/67d3158b77b7236a5d989c8b11f91f9ab91c8431)，[三片链 c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) | 前者已有一般反馈必要性和在私有环上的充分性。菱形的两个三角形共边，不能直接套用私有环结论。本文把任意菱形森林上的反馈检验化为选脊点，并另证单块需求全落在一条边上恰好等价于共同标记 |
| §§1、5，反例和附树 | [单菱形 63770db](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)，[共脊端点 25b90c5](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)，[不交并 ee0198f](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7) | 共脊端点粘合的双菱形已有中间阶，违反旧边数界。固定多份不交菱形可保持三角形阶。新例所有块仍不交，桥改动了可行性。反例可附树，不能用旧不交并迫使其桥色同时新鲜 |
| §5，剩余下界与同步工作 | [多根延伸 7243d61](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158)，[消环匹配与一重细分 86b5c30](https://github.com/QingCaiA/rainbow-matching-cuts/tree/86b5c303d2b05559e2d15530eeb55a2fd7d2bd82) | 前者处理至少三步连接而此处有直接桥。后者在底多重图上删独立集再用消环匹配，讨论一重细分在 $k^{4/3}$ 量级附近的增长。本文直接在目标图上分解，图含三角形。没有将底图结论移用到本例 |

## 形式化先例、引用链与局限

* 原问题的独立软件先例包括 [Google DeepMind 的版本 07aeb63](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)。通过官方接口直接核对了 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 和 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean)。其阈值可取扩展自然数，本文证明实际最小元及实数比较。两套软件之间未做形式等价证明，没有复制该库代码。
* 以英文全题、编号和作者为入口，查普通网页、arXiv 记录、Warwick 讲义及作者页面，结合 distribution / multiplicities / histogram / quotas、Gallai、rainbow H-free、prescribed edge counts、diamond / K4 minus an edge、gem、forest、bridge、tight subsets、open packing、matching-decyclable、feedback vertex set、decycling matching、short path packing、degeneracy two、彩虹图与颜色分布等检索。对照了删匹配文献的弦图分块结果。其他检索项还涉及反 Ramsey、彩虹禁图偏序和随机图计数，分别检查量词。
* [OpenAlex 记录 W4386655748](https://openalex.org/W4386655748)的被引字段及反查列表本次均为零。Semantic Scholar 接口返回 429。Crossref 按完整题名查到的前六项没有对应原文。这些信息不足以判定论文引用量或排除期刊版本。
* GitHub 官方代码检索分别用 Lean 的论文编号、rainbowColorThreshold、rainbow + diamond + quota、matching-decyclable、rainbow + open packing 和 TeX 的 rainbow H-free + distribution。均未命中，甚至漏掉已知阳性对照，故不能用零结果证明优先权。固定提交核查优先于此类搜索。
* [十五项独立数值检查](verification/examples.json)包括旧反例、两种不同的双菱形、三块的不同接法、附树和分量组合。它们只用于诊断。正式主张的依据是[声明对照](CLAIMS.md)所列的 Lean 证明。

**结论。** 在已核查的公开材料内，未发现同时给出本标记检验的紧集桥约束、通过原三项及强化路径分配的连通反例族、任意菱形森林上的两个检验等价式的早先解答。配额实现、五点强迫、开打包和匹配消环均有明确先例。相对这些工作的新增数学内容、重组旧证明的做法和本次 Lean 实现应分别评价。查新不能排除同义表述、同期成果、未被索引或受访问限制的材料。
