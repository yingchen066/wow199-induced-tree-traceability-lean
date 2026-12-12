# WOWII 199 的割集计数与平衡独立集

令 $G$ 为至少有两个顶点的有限连通简单图，$k=\kappa(G)$，$n=|V(G)|$，最大诱导树的阶不超过 $k+2$。记 $s=|S|$，$c(S)$ 为删去 $S$ 后的连通分量数。

本节证明三件事。

* $k\ge2$ 时，对任意 $S$ 有
  $$c(S)\le \left(1-\frac1k\right)s+4-\frac6{k+2}.$$
* 若 $c(S)=s\ge2$，且每个 $x\in S$ 至多接触 $k$ 个分量，则 $G$ 可迹。
* 若 $I$ 是独立集，$2|I|=n$ 且 $|I|\le2k$，则 $G$ 可迹。允许 $I$ 的补集内有任意边。

这三个结果分别对应 [CutIncidence](../WOW199/CutIncidence.lean)、[MinimumCut](../WOW199/MinimumCut.lean) 和 [BalancedClosure](../WOW199/BalancedClosure.lean)。$k\le3$ 的可迹性沿用已有证明。后两个结论的证明以下设 $k\ge4$。它们没有解决一般情形。

## 1. 在最大的一行以外再数一次

把 $S$ 的点作为行，$G-S$ 的分量作为列，$M_x$ 为与 $x$ 相邻的列集，$d_x=|M_x|$。若有至少两列，则每列至少有 $k$ 个邻点，否则删掉这些邻点可以分离该列。每行至多接触 $k+1$ 列，否则每列取一个邻点就得到过大的诱导星。

一般取 $b=2$。若已知每行至多接触 $k$ 列，可取 $b=1$。两种情形下都有 $d_x\le k-1+b$。选取 $d_x$ 最大的行 $x$，记 $u_y=|M_y\setminus M_x|$。对于任意 $y\ne x$，由 [componentNeighborhood_bounds](../WOW199/UniversalToughness.lean) 得

* 若两行不交，$d_x+d_y\le k-1+d_x$，故 $d_y\le k-1$。
* 若两行相交，$|M_y\triangle M_x|\le k$，又 $d_y\le d_x$，故 $2u_y\le k$。

特别地，当 $d_y\ge k$ 时总有 $2u_y\le k$。由此

$$(k-2)d_y+2b u_y+kb\,\mathbf1_{y=x}\le(k-2+2b)(k-1).$$

对 $y=x$ 用 $u_x=0$。对 $y\ne x$，当 $d_y\le k-1$ 时直接用 $u_y\le d_y$，其余情形用 $d_y\le k-1+b$ 和 $2u_y\le k$。

对所有行求和。由全部列的度数下界得 $\sum_y d_y\ge kc(S)$，只数 $M_x$ 以外的列又得 $\sum_y u_y\ge k(c(S)-d_x)$。所以

$$(k-2+2b)kc(S)+kb\le (k-2+2b)(k-1)s+2bk(k-1+b).$$

代入 $b=2$ 得第一条结论。代入 $b=1$ 得

$$k c(S)+1\le(k-1)s+2k.\tag{1}$$

当 $c(S)\le1$ 时两个结论都直接成立。这里的斜率随 $k$ 变化。已有的环状构造排除了对所有 $k$ 使用统一的小于 1 的斜率。

取 $S=V\setminus I$，$I$ 为任意独立集。此时 $c(S)=|I|$，从而

$$(k+2)(2k-1)|I|\le (k+2)(k-1)n+(4k+2)k.\tag{2}$$

这是 [wow199_independent_ratio](../WOW199.lean)。

## 2. 如何预留两个端点

现在设 $c(S)=s\ge2$ 且 $d_x\le k$ 对所有行成立。由 (1) 得 $s\le 2k-1$。行列总数相等，行度至多 $k$，列度至少 $k$，故所有度数均为 $k$。任意两列有公共邻点。

一个与行 $x$ 相邻的非团分量至少能为以 $x$ 为根的诱导树贡献两个顶点。不同分量的贡献可以相加，行的总贡献至多为 $k+1$，见 [通用分支权界](../WOW199/ChordalGeneralClosure.lean)。因此两个非团分量不能有公共邻点，非团分量至多一个。选它为 $D$，全是团时任选一个分量为 $D$。

令 $X$ 为 $D$ 在 $S$ 中的邻点集，$|X|=k$。对每个 $x\in X$，另有 $k-1$ 个分量分别至少贡献一个顶点，故 $D$ 的贡献至多为二。用 [ak3_b_le_two_path_cover](../WOW199/AlphaK3Subcases.lean) 可将 $D$ 覆盖成一条接在 $a\in X$ 上的端路径，或两条分别接在不同的 $a,b\in X$ 上的端路径。第一种情形任取 $b\in X\setminus\{a\}$。

要让其余顶点组成从 $a$ 到 $b$ 的路径，先在行列二部图中只保留 $D$ 一列的两条边 $aD,bD$，其余列不变。以下证明所得图有哈密顿圈，见 [PrescribedCycle.force](../WOW199/PrescribedCycle.lean)。

如果二部图的 Chvátal 度数条件不成立，存在 $r,q<s$ 且 $r+q\le s$，至少 $s-q$ 行度数至多 $r$，至少 $s-r$ 列度数至多 $q$。列的最小度为 2，所以 $q\ge2$。若 $q<k$，只有 $D$ 这一列可选，但 $s-r\ge q\ge2$。故 $q\ge k$，进而 $r\le s-q\le k-1$。行最小度为 $k-1$，所以 $r=k-1$。度数降为 $k-1$ 的行恰有 $k-2$ 个，少于 $s-q\ge r$。矛盾。

在 $D$ 处打开这个圈，每个其他分量 $C$ 现在位于其两个不同的邻点 $x,y$ 之间。若 $|C|\ge2$，则一定能为 $x,y$ 在 $C$ 内选到两个不同的接入点。否则它们在 $C$ 内只接触同一个点 $u$。删去 $C$ 的另外 $k-2$ 个外邻点和 $u$，即可以 $k-1$ 个点分离 $C\setminus\{u\}$。每个团从选定的两端走完即可，单点团直接穿过。由 [PrescribedCycle.lift](../WOW199/PrescribedCycle.lean) 得到一条覆盖 $V\setminus D$ 的 $a,b$ 路径，最后接上 $D$ 的端路径。

## 3. 平衡独立集的补边

设 $I$ 是独立集，$S=V\setminus I$，$|I|=s\le2k$。假设 $G$ 不可迹。由[割集与 2-因子](tight-cuts.md)知 $G$ 是 1-韧图，且非空独立集与邻点集等大时必须合起来覆盖全图。特别地，对任何非空真子集 $L\subset S$ 有

$$|N_I^G(L)|>|L|.\tag{3}$$

否则取 $T=N_I^G(L)$，$I\setminus T$ 非空且其邻点均在 $S\setminus L$，扩张性迫使两者等大并覆盖全图，却遗漏了 $L$。

在所有保持 $I$ 独立的不可迹扩图中选择一个边极大者 $D$。以下仍把 $S$ 的点称为行，$I$ 的点称为列。令 $M_x=N_I^G(x)$，$d_x=|M_x|$，$d'_x=|N_I^D(x)|$。对 $v\in I$ 以 $e_v,e'_v$ 分别表示原图和扩图中的列度。由[路径换位引理](independent-closure.md)，若 $xv$ 在扩图中仍缺失，则

$$d'_x+e'_v\le s.\tag{4}$$

令 $L$ 为扩图中未与全部列相连的行集，$\ell=|L|$。其余行组成 $H$。事实上 $H$ 与 $L$ 在扩图中也完全相连。若 $x\in H,y\in L$ 之间缺边，路径换位给出 $s+d_S^D(y)\le s-1$。因此若 $\ell\le1$，则 $H$ 与 $I\cup L$ 完全相连，两边大小都至少是 $s-1$，删去少于 $s-1$ 个顶点后仍连通。扩图独立数至多为 $s$，否则原图已有过半独立集，必可迹。由 Chvátal–Erdős 可迹性定理得矛盾。故 $\ell\ge2$。

### 3.1 大行必补齐

先证明原图中的一个限制。若 $d_z=k+1$ 且 $d_x\ge2$，则

$$|M_x\cap M_z|\ne1.\tag{5}$$

设交集只有 $v$。若 $x,z$ 不相邻，把 $x$ 通过 $v$ 接在以 $z$ 为中心的诱导星上，得到 $k+3$ 个点。若 $x,z$ 相邻，取两者和两组私有叶，得到至少 $2+k+1=k+3$ 个点的诱导双星。

对 $x\in L$ 取它漏掉的列 $v$。由 $e'_v\ge k$ 及 (4) 得 $d_x\le k$。若 $d_x=k$，必须 $s=2k$，$d'_x=k$。此时第 2 节保证原图存在 $d_z=k+1$ 的行，否则已经可迹。由 (4)，$z\in H$。每一列 $w\notin M_x$ 在扩图中仍不邻接 $x$，从而 $e'_w=e_w=k$。它与 $z$ 的边在原图中就已存在。因此 $I\setminus M_x\subseteq M_z$，即 $|M_x\cap M_z|=1$，违反 (5)。所以

$$d_x\le k-1\quad(x\in L).\tag{6}$$

### 3.2 低度行只能落在一个等号情形

原图每列至少有 $k$ 个邻点，每行至多 $k+1$ 个。由 (6) 计数，$sk\le\ell(k-1)+(s-\ell)(k+1)$，故 $2\ell\le s\le2k$。

对 $x\in L$，(4) 给出 $d'_x\le\ell$，因为每列已接触 $H$ 的全部 $s-\ell$ 行。若等号成立，则 $x$ 漏掉的每列仅接触 $H$，所有低度行在原图中的邻点都属于 $N_I^D(x)$，与 (3) 矛盾。故 $d'_x\le\ell-1$。若 $\ell=2$，两行合起来至多接触两列，同样违反 (3)。

现在 $3\le\ell\le k$，且

$$sk\le \ell(\ell-1)+(s-\ell)(k+1),\qquad
2k+(\ell-2)(k-\ell)=\ell(k+2-\ell)\le s\le2k.$$

故 $\ell=k$，$s=2k$，全部度数估计都取等号。每列的原度为 $k$，$H$ 中每行的原度为 $k+1$，$L$ 中每行在原图、扩图的度数均为 $k-1$。

### 3.3 公共邻点排除等号

令 $T$ 为原图中接触 $L$ 全部行的列集。每一列 $v\notin T$ 在扩图中仍漏掉某个低度行，由 (4) 得 $e'_v\le k+1$。其中 $k$ 个邻点在 $H$，所以它在 $L$ 中至多有一个邻点。由

$$k(k-1)\le k|T|+(2k-|T|)$$

以及 $k\ge4$ 得 $|T|\ge k-2$。每列 $v\in T$ 的原度为 $k$，故它没有 $H$ 中的原邻点。若某个低度行 $x$ 接触 $T$ 以外的一列 $w$，该列还有一个原邻点 $z\in H$。但 $M_x$ 已含有 $T$ 的至少 $k-2$ 个点，只剩 $w$ 能与 $M_z$ 重合。这再次违反 (5)。因此 $N_I^G(L)\subseteq T$，而 $|T|\le k-1$，与 (3) 矛盾。

这证明了 [wow199_traceable_of_balanced_independent](../WOW199/BalancedIndepUpgrades.lean)。旧的 $(k,|I|)=(4,8),(5,9)$ 都是直接推论，无需分别讨论这两组参数的邻接型。

## 4. 去掉规模上界

上面的补边证明使用 $|I|\le2k$。后续的[等号割证明](equality-cut.md)已证明，若 $k\ge4$ 且 $c(S)=|S|$，则 $|S|\le2k$。取 $S=V(G)\setminus I$ 即可得到这个上界。结合小连通度和过半独立集的已有结论，`wow199_traceable_of_half_independent` 对所有 $2|I|\ge n$ 成立。一般问题中仍需处理 $2\alpha(G)<n$。
