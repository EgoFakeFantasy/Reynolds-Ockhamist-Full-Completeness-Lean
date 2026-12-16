# Reynolds 奥卡姆式分支时间逻辑的强完备性证明

[中文](README.zh-CN.md) | [English](README.md)

**2026 年 12 月 16 日 · R291（12 月 10 日）的精确射线补篇 · Lean 4**

## 摘要

2003 年，Mark Reynolds 为 Prior 的奥卡姆式分支时间逻辑提出一套公理系统，其中原子命题的真值只依赖时刻，历史模态遍历全部极大历史。论文给出了证明提纲。仓库作者在所查文献中未找到发表的完整证明。

本项目从饱和的指定历史模型出发，在紧致的完全模态类型空间上运用贝尔纲定理，证明颜色结构中循环分量的零段定理，进而构造保留完全类型及其精确模态可达像的全历史模型。由此得到单公式完备性、任意前提集的局部强完备性和语义紧致性。

新证明把每个时刻和它的过去一起记录，直接在一个固定的集合上补全遗漏史，用极大性代替旧路线的良序地址组装。新旧证明都保留三种精确类型像。这里不主张重新得到 R291 的精确基数界。

## 形式化状态

第 20 个检查点的单公式定理、直接使用原始语义的定理以及基础演算的完备性分别为

```lean
Ockhamist.Native.full_iff.{u}
  (a : Ockhamist.Native.Fm) :
  Native.R a ↔ FullValid.{u} a.tr
```

```lean
Ockhamist.Native.original_full_completeness
```

```lean
Ockhamist.Native.bundled_complete
```

后续扩展给出 [actual_compactness](Ockhamist/StrongCompactness.lean)、[original_strong_completeness](Ockhamist/StrongCompleteness.lean) 和 [consistent_iff_actually_satisfiable](Ockhamist/StrongConsequences.lean)。量词范围见[一页中文证明](docs/strong-completeness.zh.md)。运行 `sh verify-strong.sh` 可从头构建并回放内核证明，流程见 [VERIFY.md](VERIFY.md)。

以上三项在基线 `b6067361` 已经存在。补篇没有覆盖它们，而是用新表示另证同一结论。见[英文完整证明](SIMPLIFIED_PROOF.md)、[实际依赖与验收日志说明](VERIFICATION_REPORT.md)和[新端点](Ockhamist/RayCompleteness.lean)。

## 1. 问题的由来

Prior 于 1967 年引入这一逻辑。在时刻与历史组成的对上，时间算子沿给定历史看过去与未来，历史模态则遍历经过当前时刻的历史。

指定历史语义（bundled semantics）选取一族覆盖所有时刻的极大链。它可能遗漏其他极大链，直接把遗漏的历史补进去又可能改变公式真值。这就是涌现历史问题。全历史语义（full semantics）要求计入每一条实际极大链。

Burgess 和 Nishimura 在 20 世纪 70 年代末讨论了这一区别。Zanardo 于 1985 年给出指定历史语义的有限公理化。1999 年 Zanardo、Barcellan 和 Reynolds 证明在指定历史树中无法定义指定族恰好包含全部历史的子类。Reynolds 于 2003 年加入极限闭包公理模式。Rumberg 和 Zanardo 在 2019 年以及 [2024 年修订的《斯坦福哲学百科全书》时序逻辑条目](https://plato.stanford.edu/entries/logic-temporal/#OckBraTimTemLog)中仍将有关问题列为尚待解决。下文说明本项目对 Reynolds 原系统采用的证明。

## 2. 语言、演算和结论

```math
\varphi ::= p
\mid \neg\varphi
\mid (\varphi\land\varphi)
\mid G\varphi
\mid H\varphi
\mid \Box\varphi,
```

G、H 分别量化当前历史中的严格未来与严格过去，□ 表示历史必然性。常用对偶算子定义为

```math
F\varphi:=\neg G\neg\varphi,
```

```math
P\varphi:=\neg H\neg\varphi,
```

```math
\Diamond\varphi:=\neg\Box\neg\varphi.
```

时间树为满足过去线性和共同过去条件的严格偏序。其极大链全体记为

```math
\mathrm{Hist}(T)
```

指定历史族覆盖所有时刻，满足

```math
\mathcal B\subseteq\mathrm{Hist}(T),\qquad\bigcup\mathcal B=T.
```

全历史语义进一步要求

```math
\mathcal B=\mathrm{Hist}(T).
```

原子赋值只取决于时刻。各算子的满足条件如下。

```math
M,t,h\models p\quad\Longleftrightarrow\quad t\in V(p),
```

```math
M,t,h\models F\varphi\quad\Longleftrightarrow\quad\exists s\in h\;(t<s\land M,s,h\models\varphi),
```

```math
M,t,h\models P\varphi\quad\Longleftrightarrow\quad\exists s\in h\;(s<t\land M,s,h\models\varphi),
```

```math
M,t,h\models\Box\varphi\quad\Longleftrightarrow\quad\forall k\in\mathcal B\;(t\in k\Rightarrow M,t,k\models\varphi).
```

在基础演算 B 上加入每个正有限长度的极限闭包实例。

```math
R=B+\{\mathrm{LC}_n:n\geq 1\}
```

```math
G^{\leq}\varphi:=\varphi\land G\varphi,
```

```math
\begin{aligned}
&\Box G^{\leq}
\bigwedge_{j<n}
(\Diamond\alpha_j\to
\Diamond F\Diamond\alpha_{j+1})\\
&\qquad\to
\Diamond G^{\leq}
\bigwedge_{j<n}
(\Diamond\alpha_j\to
F\Diamond\alpha_{j+1}),
\end{aligned}
```

参数允许重复。由布尔幂等律，单位置实例等价于参数重复的双位置实例。非自反性规则 IRR 在定理层使用。

```math
\frac{(p\land H\neg p)\to\varphi}{\varphi}\qquad p\notin\mathrm{At}(\varphi).
```

任意前提集的局部强完备性及局部可推导性的有限见证为

```math
\Gamma\models_{\mathrm{full}}\varphi\quad\Longleftrightarrow\quad\Gamma\vdash_R\varphi,
```

```math
\Gamma\vdash_R\varphi\quad\Longleftrightarrow\quad\exists\Gamma_0\subseteq_{\mathrm{fin}}\Gamma\quad R\vdash\left(\bigwedge\Gamma_0\right)\to\varphi.
```

空前提情形给出有效性完备性。

```math
R\vdash\varphi
\quad\Longleftrightarrow\quad
\models_{\mathrm{full}}\varphi.
```

因此，一族公式在全历史语义下可同时满足，当且仅当每个有限子集可同时满足。公理模式允许任意大的有限长度，推导仍然只需有限步骤。

## 3. 证明路线

### 3.1 从原提纲到完全类型

Reynolds 的提纲使用非自反极大一致集、Kamp 式结构、有限色调和颜色。色调记录一个时刻与历史对在有限公式闭包上的真值，颜色记录某时刻可用的色调集合。原提纲通过禁止某些颜色配置来控制未来，再用末端匹配引理寻找与涌现历史尾部颜色行为相符的指定历史，最后超限嫁接。本证明改用整个语言的完全类型。

### 3.2 饱和模型与紧致空间

由指定历史演算的完备性、一阶紧致性和饱和性，构造实现给定有限一致前提集的模型，使 R 的每个定理在所有指定求值对上成立。公式在已实现完全类型空间 S 上给出闭开集。

```math
\widehat{\alpha}
=
\{s\in S:\alpha\in s\}.
```

饱和性保证一个类型精确确定严格未来、严格过去和历史可达的类型集。

```math
F(s),\qquad P(s),\qquad C(s)
```

```math
s\rho t
\quad\Longleftrightarrow\quad
t\in F(s)
\quad\Longleftrightarrow\quad
\forall\alpha\in t\;(F\alpha\in s).
```

未来关系具有传递性，过去关系是它的逆关系，历史关系是等价关系。以历史等价类作为颜色得到紧致商空间

```math
X=S/C.
```

单个颜色未必能用有限公式定义，但闭开集有有限描述。将颜色可达关系的强连通分量缩成点，得到紧致树序空间 Y。

### 3.3 零段定理

固定一个循环节点 D。对经过 D 的时间分量，以 $L_i^D$ 表示其中落在 D 内的段，以 $K_i^D$ 表示这段的初始强连通分量。后者对 D 的每种颜色恰含一个完全类型，其中每个类型在严格时间的类型关系下自反。零段定理断言存在 i 使

```math
L_i^D=K_i^D.
```

相应历史仍可进入更晚的节点。对每个公式定义闭缺陷集

```math
B_\alpha(D)=
\left\{
i\in I(D):
\begin{array}{l}
L_i^D\cap\widehat{\alpha}\neq\varnothing,\\
L_i^D\cap\widehat{\neg F\alpha}\neq\varnothing
\end{array}
\right\}.
```

所有非零段恰好组成

```math
\{i\in I(D):L_i^D\neq K_i^D\}
=
\bigcup_{\alpha}B_\alpha(D).
```

若无零段，则

```math
I(D)=\bigcup_\alpha B_\alpha(D).
```

参数空间非空紧致，语言可数。由贝尔纲定理，某个缺陷集有非空相对内部。选择闭开区域 V，以沿历史真值恒定的公式描述它，构造

```math
a_{V,\alpha}
:=
\Diamond F(\chi_V\land\alpha),
```

其中

```math
\varnothing\neq V\cap I(D)
\subseteq B_\alpha(D),
```

这一公式在 D 中处处成立，在所有严格更晚的节点上均为假。于是

```math
\mathrm{Int}_{I(D)} B_\alpha(D)
\neq\varnothing
\quad\Longrightarrow\quad
D\text{ is relatively open in its future cone}.
```

现在可以对 D 的闭开区域应用有限极限闭包公理，再由饱和性取得一条在整个 D 上满足所需复现条件的历史，得到零段，与假设矛盾。论证链如下。

```math
\begin{aligned}
\text{Absence of zero segments}
&\Longrightarrow
\text{a countable closed defect cover}\\
&\Longrightarrow
\text{a defect set with nonempty interior}\\
&\Longrightarrow
\text{relative finite definability}\\
&\Longrightarrow
\text{existence of a zero segment}.
\end{aligned}
```

### 3.4 全历史表示

对于有求值对的域饱和指定历史模型，只要在所有循环节点满足零段条件，就有同一宇宙内的全历史表示。旧树作为向下封闭子树嵌入，每条旧指定历史的整个像仍是极大链，每个旧求值对都按原样读回。所有新旧求值对的严格未来、严格过去和当前历史三个类型像都精确匹配，因而对整个语言保持真值。

每个时刻由一个标签及其先前标签的集合表示。标签记录自然数层号和源时刻，先比较缩点序，同一节点再比较层号和源时间。前驱的过去须恰为后继所记过去的相应截段。同一节点内，层号每次增加都要在中间经过该节点的每一种颜色。

对遗漏史取其接收节点。若颜色并不共尾复现，那么该节点已用的层号必有界，可以在新层添加普通副本。否则取零段参数。没有更高部分时直接指定这条历史；仍有更高部分时，复制严格切口以上的部分。每一条可用的后续历史在切口处都有自己的零段参数。必须保留整个可用族，才能补齐新点的当前历史像。

一次同时修补全部遗漏史。不同副本由其旧过去区分。后来出现的实际极大链回溯到旧阶段仍是整条极大链，不能等到更晚才绕开已经接入的部分。链并仍是合法阶段，但并不一定已经补全。固定初始阶段，在扩张它的精确射线集合中取极大元。任何尚未指定的实际极大链都会迫使射线集合严格增加，即使无需添加时刻也如此。由此得到全历史模型。

### 3.5 推出强完备性

取任意有限 R 一致的 Γ，先在饱和源模型中实现它。

```math
M,t,h\models\Gamma,
```

全历史表示对每个原语言公式保持真值。

```math
M,t,h\models\alpha
\quad\Longleftrightarrow\quad
M^{\ast},t^{\ast},h^{\ast}\models\alpha
```

于是

```math
M^{\ast},t^{\ast},h^{\ast}\models\Gamma.
```

若同时有

```math
\Gamma\models_{\mathrm{full}}\varphi
```

```math
\Gamma\nvdash_R\varphi.
```

则 Γ 加上结论的否定仍然有限 R 一致，故有全历史模型，与语义后承矛盾。反向由可靠性得到。这里用到了任意前提集的源模型构造以及全历史表示，从而也得到语义紧致性。

## 4. 与原证明提纲的比较

```math
\begin{aligned}
\text{Reynolds:}\quad&
\text{Banning}
\leadsto
\text{Matching ends}
\leadsto
\text{Full model},\\[4pt]
\text{Present proof:}\quad&
\text{Baire category and LC}
\leadsto
\text{Zero segments}
\leadsto
\text{Full model}.
\end{aligned}
```

末端匹配讨论历史初段之间的共尾颜色行为，零段定理讨论循环节点中时间分量的内部结构。本文未断言两者之间有直接的蕴含关系。本证明用饱和性、紧致性和贝尔纲定理处理全部公式，IRR 通过基础演算和源模型构造发挥作用。

旧的 R291 路线用局部补全块和良序地址组装，代码原样保留。新路线用层号复现条件、同步修补和极大阶段；旧基数估计不在新定理内。新强完备性证明还直接把有限前提和有限全局定理合并到同一次超积中，不依赖旧的全历史单公式端点。

## 5. 适用范围

结论针对一般分支时间结构、只依赖时刻的原子赋值与 Reynolds 原演算。历史依赖赋值、Since 和 Until、消除 IRR、有限公理化都在范围之外。这里的 full 指遍历全部极大历史。CTL* 和带过去算子的 PCTL* 使用不同的计算树条件。

## 6. 相关历史

除上述工作外，Burgess（1980）、Gurevich 和 Shelah（1985）研究了分支时间的判定问题。Reynolds 分别在 2001 年和 2005 年研究 CTL* 与 PCTL* 的完备性，2002 年发表分支时间公理系统的研究。R291 于 2026 年 12 月 10 日给出本文的证明路线。

## 7. Lean 实现

`Ockhamist/Native.lean` 编码原语法、公理与规则，`Semantics.lean` 定义时间树、赋值与实际极大历史，`Complete.lean` 汇总可靠性和完备性。基础演算完备性、饱和源、零段和全历史表示均在项目内部证明。项目使用 Lean 4 与 Std，版本为

```text
v4.33.0-rc1
```

无需 mathlib 或外部证明器。`Audit.lean` 报告 Lean 基础依赖，允许经典选择、命题外延和商类型可靠性。Reynolds 演算的公理在对象语言中单独编码。

```lean
Ockhamist.Native.original_strong_completeness (Γ : Fm → Prop) (a : Fm) :
  FromPremises Γ a ↔ LocalEntails.{u} Γ a
```

左边从 Γ 选有限列表 L，在无开放假设下证明其合取蕴含 a。右边的前提和结论共享同一时刻及同一实际极大历史。Γ 无需对必然化或 IRR 封闭。有限前提子集所用的模型可以是无限树，其时刻类型和重构模型处于同一任意 Lean 宇宙。

同一命题的第二份证明以及独立的紧致性声明为

```lean
Ockhamist.Native.strong_completeness_simplified (Γ : Fm → Prop) (a : Fm) :
  FromPremises Γ a ↔ LocalEntails.{u} Γ a

Ockhamist.Native.actual_compactness_simplified (Γ : Fm → Prop) :
  ActualSatisfiable.{u} Γ ↔
    ∀ L : List Fm, (∀ a, a ∈ L → Γ a) → ActualSatisfiable.{u} (fun a => a ∈ L)
```

`Rays.full_representation` 保留旧求值对及三像。`RayChecks.lean` 另验终点判据、旧历史保持、一步二择、后续必入和链并延伸。

## 8. 复现

安装固定工具链并加入 PATH 后可离线运行

```bash
lake build
lake env lean --trust=0 Audit.lean
```

运行 `sh verify-rays.sh` 可执行双路线干净构建、内核回放、依赖统计及物理移除旧全历史组装后的独立重建。验收细节见 [VERIFY.md](VERIFY.md)。

## 9. 开发记录

原有二十个检查点止于直接原生语义下的单公式完备性。强完备性和紧致性由后续扩展独立给出。各阶段的历史假设与详细对照见[英文原文](README.md#9-development-history)。 本次补篇单列于[验收报告](VERIFICATION_REPORT.md)。

## 参考文献

- Burgess, J. P. (1978). The unreal future. *Theoria*, 44, 157–179.

- Burgess, J. P. (1980). Decidability for branching time. *Studia Logica*, 39, 203–218.

- Goranko, V., and Rumberg, A. (2024). [Temporal Logic](https://plato.stanford.edu/entries/logic-temporal/). *The Stanford Encyclopedia of Philosophy*, Section 5.3.

- Gurevich, Y., and Shelah, S. (1985). The decision problem for branching time logic. *Journal of Symbolic Logic*, 50, 668–681.

- Nishimura, H. (1979). Is the semantics of branching structures adequate for non-metric Ockhamist tense logics? *Journal of Philosophical Logic*, 8, 477–478.

- Prior, A. N. (1967). *Past, Present and Future*. Oxford University Press.

- Reynolds, M. (2001). An axiomatization of full computation tree logic. *Journal of Symbolic Logic*, 66, 1011–1057.

- Reynolds, M. (2002). [Axioms for branching time](https://doi.org/10.1093/logcom/12.4.679). *Journal of Logic and Computation*, 12, 679–697.

- Reynolds, M. (2003). [An axiomatization of Prior’s Ockhamist logic of historical necessity](https://ceur-ws.org/Vol-86/17-Reynolds.ps). *Advances in Modal Logic*, 4, 355–370.

- Reynolds, M. (2005). An axiomatization of PCTL*. *Information and Computation*, 201, 72–119.

- Rumberg, A., and Zanardo, A. (2019). [First-order definability of transition structures](https://doi.org/10.1007/s10849-018-9276-4). *Journal of Logic, Language and Information*, 28, 459–488. Published online in 2018.

- Zanardo, A. (1985). A finite axiomatization of the set of strongly valid Ockhamist formulas. *Journal of Philosophical Logic*, 14, 447–468.

- Zanardo, A., Barcellan, B., and Reynolds, M. (1999). [Non-definability of the class of complete bundled trees](https://doi.org/10.1093/jigpal/7.1.125). *Logic Journal of the IGPL*, 7, 125–136.

- [Reynolds’ Axiomatic System for OBTL](https://plato.stanford.edu/entries/logic-temporal/obtl.html). Supplement to *Temporal Logic*, Stanford Encyclopedia of Philosophy.
