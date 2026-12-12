# 任意分离集的分支权与互异入口

令 $G$ 为至少有两个顶点的有限连通简单图，$k=\kappa(G)\ge2$，$t(G)\le k+2$。固定任意 $S\subseteq V(G)$，记 $s=|S|$，要求 $G-S$ 有 $c\ge2$ 个连通分量。若 $x\in S$ 与分量 $C$ 中某点相邻，称 $x$ 接触 $C$。定义
$$b_x(C)=\max\{|T|:T\subseteq V(C),\ G[T\cup\{x\}]\text{ 是树}\}.$$

**加权定理。** 对每个分量取自然数 $w(C)$，要求每个接触它的 $x$ 都有 $w(C)\le b_x(C)$。特别可以取所有接触点上 $b_x(C)$ 的最小值。令 $W=\sum_C w(C)$，则
$$W\le\min\left\{\left(1+\frac1k\right)s,\ \left(1-\frac1k\right)s+4-\frac6{k+2}\right\},\qquad W\le s+1.$$
两个实数上界的平均值严格小于 $s+2$，因此最后一个整数界成立。相应的 Lean 定理为 [wow199_weighted_incidence 和 wow199_weighted_cut](../WOW199/WeightedCut.lean)。取 $w\equiv1$ 即恢复分量数的上界。

## 1. 两端同时接入分支

写 $M_x$ 为 $x$ 接触的分量集，$V(A)=\sum_{C\in A}w(C)$，$d_x=V(M_x)$。同一点上的不同分量之间无边，每个分量可以同时贡献一个最大的分支。故 $1+d_x\le t(G)$，从而 $d_x\le k+1$。

在 $S$ 上把原图相邻或接触公共分量的两点连边。这一辅助图连通。考虑其中一条无弦路径，设有 $r\ge2$ 个点。将原图中不相邻的相继两点经公共分量用最短路径相连。每个用来连接的分量至少接触路径上两个点。无弦条件保证它不接触第三个点，也不会在第二次连接中重复使用。展开的路径在原图中仍然无弦。

若某分量只接触路径的一个端点且不接触任何其他路径点，则其内部与展开路径的内部无边。把它的最大分支接到该端点，仍得到诱导树。对两端所有这样的分量逐一操作，所得诱导树至少有 $r$ 加上这些分量的总权那么多个顶点。见 [WeightedChains](../WOW199/WeightedChains.lean)。

固定 $d_x$ 最大的点 $x$，以及任意 $d_y\ge k$ 的点 $y$。证明
$$2V(M_y\setminus M_x)\le k.\tag{1}$$
若 $x=y$ 则显然。若两点在辅助图相邻，用上述两端构造得到 $V(M_x\setminus M_y)+V(M_y\setminus M_x)\le k$，由 $d_x\ge d_y$ 得 (1)。

否则取辅助图中的最短路径，从 $x$ 到 $y$ 有 $r\ge3$ 个点。令 $a,b$ 分别为首两点、末两点的公共分量权。由两端构造，
$$r+d_x+d_y-a-b\le k+2.$$
当 $r=3$ 时，这两族公共分量互不相交且都接触中间点，故 $a+b\le d_x$，与 $d_y\ge k$ 矛盾。当 $r\ge4$ 时，删去首末点，在余下的路径上把这两族分量分别接到两端。由于原路径无弦，每个分量仅接触余下路径的一点。故 $r-2+a+b\le k+2$。相加得 $d_x+d_y\le2k+6-2r<2k$，也矛盾。Lean 证明见 [componentNeighborhood_measure](../WOW199/UniversalToughness.lean)。

## 2. 两次求和

每个分量至少接触 $k$ 个点，否则删去全部接触点，它和另一个分量就会分离。于是
$$kW\le\sum_y d_y\le(k+1)s.$$
仍取上节的 $x$，令 $u_y=V(M_y\setminus M_x)$。在 $M_x$ 之外计数，得到 $k(W-d_x)\le\sum_y u_y$。对任意 $y$，有
$$(k-2)d_y+4u_y+2k\mathbf1_{y=x}\le(k+2)(k-1).$$
当 $y=x$ 时用 $u_x=0$ 和 $d_x\le k+1$。当 $y\ne x$ 且 $d_y\le k-1$ 时用 $u_y\le d_y$。剩余情形用 (1) 和 $d_y\le k+1$。求和后代入两次计数，得
$$(k+2)kW\le(k+2)(k-1)s+4kd_x-2k\le(k+2)(k-1)s+(4k+2)k.$$
详见 [WeightedIncidence](../WOW199/WeightedIncidence.lean)。

## 3. 同时选择不同的入口

记 $B$ 为所有非团分量，$D\subseteq B$ 为其中每个接触点都具有 $b_x(C)\ge3$ 的分量。若 $b_x(C)=1$，则 $x$ 邻接整个分量，否则在分量中沿路取第一条从邻点到非邻点的边可得三点诱导路径。此时分量内也不能有两个不相邻点，否则它们与 $x$ 又给出三点诱导路径。故对 $C\in B$ 总有 $b_x(C)\ge2$。取 $w=1+\mathbf1_B+\mathbf1_D$ 得
$$c+|B|+|D|\le s+1.\tag{2}$$

现在假定 $G$ 不可迹。从任意分离集 $R$ 出发，如[分量内的路径证明](separator-paths.md)一样取 $S\supseteq R$，使每个分量内部没有割点，且
$$0\le s-c\le |R|-c(G-R).$$
左侧来自已证的 1-韧性。分量有一个接触点 $x$ 满足 $b_x(C)\le2$ 时，就有从 $x$ 的某个邻点开始的分量内哈密顿路径。团分量可以从任意接触点进入。因此完全无法进入的分量都在 $D$ 中，个数至多 $\lfloor(s-c+1)/2\rfloor$。

进一步，根据[互异入口证明](small-equality.md)中的严格 Hall 不等式，可给全部分量匹配不同的接触点，并预先指定其中任意一对。若 $|B|\le s-c$，任意这种匹配都能让至多 $s-c$ 个分量无法从指定的接触点进入。若 $|B|>s-c$，(2) 强制 $|B|=s-c+1$ 且 $D=\varnothing$。挑一个非团分量，预先指定它的一个满足 $b_x(C)\le2$ 的接触点。这个分量与所有团分量均可以进入，余下的非团分量只有 $s-c$ 个。

见 [MatchedCut](../WOW199/MatchedCut.lean) 与 [wow199_separator_matching](../WOW199.lean)。上述入口还没有给出相容的出口与连接顺序。当 $s>c$ 时还可能有无法按指定方式进入的分量，以及没有用作入口的分离点。一般情形仍待证明或证伪。
