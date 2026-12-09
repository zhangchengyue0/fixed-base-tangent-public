# 固定底数下 `2/π` 的受限逼近指数

本项目对应上一级目录中的 [中文手稿](../paper/fixed-base-zh.pdf) 的主证明。最终声明在 [Final.lean](FixedBase/Final.lean)，启动核查的入口为 [verify.py](scripts/verify.py)。

**主路径验证成功，退出码 0。** 全部 846 个几何依赖按 arXiv v1 附件的源码编译。在官方 mathlib 底环境上，内核从 886 个模块重放 12,368 条不同声明及 48 份重复定理证明。16 个端点的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`。额外的逐文件检查也全部通过。[Lean 原始验证记录](../verification/baseline-axioms.txt)

## 复现

需要 Python 3.9 或更高版本、Git，以及 `lean-toolchain` 指定的 Lean 4.34.1 和 Lake。在本目录运行以下命令。首次运行需要联网，几何分支会构建 846 个源模块的依赖闭包。工具从 mathlib 官方缓存读取基础库，并从固定的 arXiv 源包读取几何证明。后续运行可复用已编译模块。

```text
lake exe cache get
python scripts/verify.py --jobs 3 --replay
```

这台 Windows 机器上，亦可先用 PowerShell 将本次使用的编译器加入当前终端的 PATH。

```powershell
$env:Path = (Join-Path $env:TEMP 'fbLean\lean-4.34.1-windows\bin') + ';' + $env:Path
```

`lake build FixedBase` 检查本地的算术、格点、参数选择、解析不等式、矛盾推导及归约。完整命令还会编译几何定理、无条件终点和 [Audit.lean](FixedBase/Audit.lean)，检验每个公理清单，并将 Lean 原始输出写入 `verification.log`。`--replay` 还使用同一工具链的 `leanchecker` 分别重放整除证书、式 (11)、式 (13) 以及最终模块中定义的声明。

## 对应论文的具体检查

重放还会从仅导入官方 mathlib 的环境起步，把 [审计入口](FixedBase/Audit.lean) 所依赖的额外模块当作数据读取，将其中的安全全定义和证明项共同交给 Lean 的内核。这个检查在同一个环境中验证几何与本地证明的接口，拒绝附加公理，再从重建的环境审计各终点。[重放脚本](scripts/ReplayProof.lean)

另有一条使用已发布编译对象的复现路径。它校对 822 个 OAI 对象的构建键与 SHA-256，在该环境中从源码编译 24 个几何模块；指定 `--geometry-objects` 后，脚本会重新编译本地接口、最终定理及审计，且总会运行内核重放。该路径使用的 OAI 源码与 arXiv 附件有 690 个文件逐字节相同，其余 132 个文件的差异限于导入行与空白。依赖的逐模块明细和命令见[缓存路径说明](scripts/cached_geometry/README.md)。例如，在那里完成分阶段构建后运行：

```powershell
python scripts/verify.py --geometry-objects (Join-Path $stage 'olean')
```

| 位置 | Lean 声明 | 检查内容 |
|---|---|---|
| (6)–(8) | [selectedMinor_power_certificate](FixedBase/ConcreteArithmetic.lean) | 给定原插值矩阵的非零子式，得到同一层内互异的行标签、逐坐标下界、权重预算和恢复缩放后的对数下界。 |
| (9) | [finite_layer_eq9](FixedBase/BoxPacking.lean) | 精确的有限分层界，包括修正项 `−(Σ wᵢ)/2`。 |
| (10) | [eventual_packing_eq10](FixedBase/Packing.lean) | 通过增广单纯形的计数直接证明极限系数 `m/(m+2) · θ · K^(1/m)`，对可行标签一致。 |
| (11) | [Witness.lower](FixedBase/Lower.lean) | 对每个正误差，所有充分大的实高度及其每个非零选列子式满足下界。截断取整和清分母都按真实矩阵处理。[最小公倍数成本](FixedBase/Lcm.lean) 使用论文常数 `4 log 2`。 |
| (12) | [Witness.upper](FixedBase/Upper.lean) | 对同一子式的两种解析上界。其 [有限数据与行列式展开](FixedBase/Analytic.lean) 允许重新选择参数。 |
| (13) | [Parameters.parameterSelection](FixedBase/Parameters.lean) | 量化每个实数 `ν > 1`。先选择有理形状参数，再选择 `F`、有限维数 `m` 与权重下限。保留 `K = ⌊C^m⌋`；两个体积约束与严格间隙同时成立。 |
| 权重与几何 | [Selection.lean](FixedBase/Selection.lean)、[GeometryStatement.lean](FixedBase/GeometryStatement.lean)、[Geometry.lean](FixedBase/Geometry.lean) | 逐次挑选真实的坏分数，阈值可依赖先前权重。几何定理给出同一矩阵在任意大高度上的非零子式。 |
| 矛盾与结论 | [Conclusion.lean](FixedBase/Conclusion.lean)、[Final.lean](FixedBase/Final.lean) | 对同一高度和同一非零子式应用上下界，导出幂分子逼近的有限性、逐 ε 的严格距离界、受限指数和正切极限。 |

## 指数与几何输入

已完成的[编译对象路径核查记录](../verification/baseline-axioms.txt)列出了 16 个端点。在只含官方 mathlib 的底环境上，内核重放了 886 个额外模块中的 12,369 条不同声明和 42 份重复定理证明。Lean 的标准重放会跳过可执行的部分定义与不安全定义。[辅助检查](scripts/CheckImplementations.lean)还扫描安全声明的类型、值及归约规则，核实其中对这 25 个编译器生成的 `._unsafe_rec` 实现的引用为零。

[Reduction.lean](FixedBase/Reduction.lean) 使用 `|x − round x|`。当 `b ≥ 2` 时，最终距离定理表示对每个实数 `ε > 0`，充分大的 `n` 满足 `b^(−n ε) < ‖b^n(2/π)‖`。进一步的结论是所有能无穷次出现的非负指数恰好构成单点集 `{0}`。[ExponentCriterion.lean](FixedBase/ExponentCriterion.lean) 同时给出实数上确界和可取正无穷的扩展指数定义；后一定义的零值对任意实数都等价于逐 ε 距离界。

旧工程中 `OAI.PiExponent.Parameters ν` 的约束在 `ν ≤ 2` 相互矛盾。[old_parameters_empty](FixedBase/UpstreamObstruction.lean) 给出 Lean 证明。这里直接使用有理权重的几何插值定理，采用新的间隙 `1 − D_m + E < min(cL, ν(A(1−η)−θ))`，并重新接入逐项解析估计。几何定理的证明来自固定版本源码，具体桥接在 [Geometry.lean](FixedBase/Geometry.lean)。

逐模块核查还发现两个上游版本的导入差异影响了 `real_scale_log_bound` 的独立重放。[ConcreteArithmetic.lean](FixedBase/ConcreteArithmetic.lean) 现显式导入 `Mathlib.Analysis.CStarAlgebra.Classes`，为范数估计提供用到的实例。此改动后，四个单独的 `leanchecker` 检查均已通过。

## 版本

- Lean 4.34.1。mathlib 提交为 `d13f23b723b8a846827a245b89c10fc7d3f11612`。[项目清单](lake-manifest.json)
- 本地 `OAI/` 的 31 个 Lean 文件逐文件对应提交 `3344da59991ed94f9ba711217b29c1d760badfa6`。目录附有原许可证。[上游源码](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent)
- 分离权重几何定理使用 Chudnovsky 的 arXiv:2610.28079v1 附件。脚本校验源清单的 SHA-256 `0ae40e19bcada8f1dbd3dfb35294e1bd25e5fe430dc56e9e160866c9a47d4aa2` 以及闭包内每份源码的哈希。[固定版本论文及附件入口](https://arxiv.org/abs/2610.28079v1)
