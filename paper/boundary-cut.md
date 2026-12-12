# 等号割大小为两倍连通度时的哈密顿路径

令 $G$ 为至少有两个顶点的有限连通简单图，$k=\kappa(G)$，且 $t(G)\le k+2$。设 $S\subseteq V(G)$，用 $c(S)$ 表示 $G-S$ 的分量数。

**定理**　若 $c(S)\ge |S|\ge 2k$，则 $G$ 有哈密顿路径。

Lean 入口为 [`wow199_traceable_of_large_cut`](../WOW199.lean)。连通度至多 3 时有项目中的一般结论。设 $k\ge4$。[等号割计数](equality-cut.md)给出 $|S|>2k$ 时 $c(S)<|S|$，且 $c(S)>|S|$ 时 $|S|<2k$。所以只需处理

$$c(S)=|S|=2k.$$

以下论证对割内部的边和各分量与割之间的连接方式都不作假设。

## 1. 满行数严格超过 $k$

沿用[等号割计数第 1、2 节](equality-cut.md)的记号，令 $r=0$。行 $x\in S$ 接触的分量集合为 $M_x$，$d_x=|M_x|$。每列度 $e_c\ge k$，每行度 $d_x\le k+1$。满行组成 $P=\{x:d_x=k+1\}$，记 $p=|P|$。已知 $p>0$。设

$$\delta_v=k+1-d_v,\quad b_v=\max(0,k-d_v),\quad D=\sum_v\delta_v,\quad E=\sum_c(e_c-k).$$

于是 $D+E=2k$，$p=E+\sum_v b_v$。对每个 $x\in P$ 记

$$B_x=\{v:M_x\cap M_v=\varnothing\},\quad
R_x=\sum_{z\in P}(2|M_x\cap M_z|-k-2),\quad
w_x=1/R_x,\quad L_v=\sum_{x\in P:v\in B_x}w_x.$$

前文式 (2)、(3) 在 $r=0$ 时给出

$$k\le R_x\le E+\sum_{v\in B_x}(d_v+1),\qquad
[2+(k+2)d_v]L_v\le 2k-d_v.\tag{1}$$

反设 $p\le k$。则 $W=\sum_{x\in P}w_x\le1$。当 $L_v>0$ 时 $d=d_v\le k-1$，并且
$$(d+1)L_v\le k-d.$$
的确，$d=0$ 时由 $L_v\le W$ 得到严格不等式。$d>0$ 时用 (1) 和恒等式
$$(k-d)[2+(k+2)d]-(d+1)(2k-d)=d(k+1)(k-1-d).$$
等号要求 $d=k-1$。将 (1) 的第一个上界乘以 $w_x$ 并对满行求和，得到
$$p\le EW+\sum_v(d_v+1)L_v\le E+\sum_v b_v=p.$$
故每个度小于 $k$ 的行都满足 $L_v>0$ 且 $d_v=k-1$。

**桥接步骤**　只要每个低度行都满足上述两条，就有一个满行 $z$ 与所有行相交。若不存在低度行，任意满行都可以。否则选一个低度行 $y$，它与某满行不交。[前文的最短路引理](equality-cut.md)给出与 $M_y$ 相交的满行 $z$。若 $v\in B_z$，则 $d_v=k-1$ 且 $M_v$ 是 $M_z$ 的补集。令 $x$ 为避开 $M_y$ 的满行。由 $2|M_z\cap M_y|\ge k$ 和 $2|M_z\cap M_x|\ge k+2$，结合 $M_y$ 与 $M_x$ 互补，可知 $|M_z\cap M_y|=k/2<k-1$。故 $M_y$ 同时与 $M_z,M_v$ 相交。三行约束要求 $d_y\ge d_v+2$，矛盾。

从 $B_z=\varnothing$ 和 (1) 得 $k\le E\le p\le k$。因此 $p=E=k$ 且每个非满行度为 $k$。对所有行 $v$ 有
$$d_v+1+k\mathbf 1_{v=z}\le 2|M_z\cap M_v|.$$
左边之和为 $2k^2+E+3k$，右边之和至多为 $2((k+1)k+E)$。因 $E=k$，每项取等号。取 $v\ne z$ 为满行时 $k+2$ 应为偶数，取 $v$ 为非满行时 $k+1$ 应为偶数，矛盾。故 $p>k$。

每列至少接触 $k$ 行，因而必接触某个满行。满行在每个分量中的诱导树分支权都为 1。由[完全邻接引理](equality-cut.md)知**所有分量均为团**。这一节尚未假定图没有哈密顿路径。Lean 证明见 [BoundaryRows.lean](../WOW199/BoundaryRows.lean) 和 [BoundaryCut.lean](../WOW199/BoundaryCut.lean)。

## 2. 把总缺额压到 $k$ 以内

现在假设图没有哈密顿路径。由[已证的 1-韧性](tight-cuts.md)，每行 $v$ 至少接触两列。否则把 $v$ 放回去，删除 $2k-1$ 个顶点后仍有至少 $2k$ 个分量。

反设 $D>k$，则 $0\le E<k$。由 (1) 每个 $B_x$ 都非空。把右端的 $E$ 计入每个 $v\in B_x$，再乘以 $w_x$ 求和，得到
$$p\le\sum_v(d_v+1+E)L_v.\tag{2}$$

我们对每个 $v$ 证明
$$D(d_v+1+E)L_v\le D b_v+E\delta_v.\tag{3}$$
$L_v=0$ 时显然成立，且 $d_v<k$ 时严格成立。否则 $2\le d=d_v\le k-1$。用 (1) 的第二个上界，令 $A=2+(k+2)d$。代入 $D=2k-E$ 可得

$$\begin{aligned}
A[D(k-d)+E(k+1-d)]&-D(d+1+E)(2k-d)\\
&=(k+1)E^2+(k-1-d)\bigl[2dk(k+1)+E(d-2)+E^2-4Ek\bigr].
\end{aligned}$$

方括号严格为正，因为 $d\ge2$ 且 $E\le k$。故 (3) 成立，且 $L_v>0$ 时取等号必须有 $d_v=k-1$。

对 (3) 求和，右边恰为 $D(p-E)+ED=Dp$。由 (2) 左边至少为 $Dp$，所以每行均取等号。第 1 节的桥接步骤再次给出 $B_z=\varnothing$，与每个 $B_x$ 都非空矛盾。于是 $D\le k$。Lean 证明见 [BoundaryDeficit.lean](../WOW199/BoundaryDeficit.lean)。

## 3. 保留两行的全部邻接

若行 $v$ 与团 $c$ 的部分顶点相邻，称该接触为部分接触。它给以 $v$ 为根的诱导树贡献两个顶点，可在团中取一个邻点和一个非邻点。其余接触各贡献至少一个。因此每行的部分接触数至多为 $\delta_v$。

选择缺额最大的两行 $a,b$，保留这两行的全部接触。其余行只保留与全团相邻的接触。记删去的接触总数为 $L$，则 $L\le D-\delta_a-\delta_b$。有

$$L<k-1,\qquad D+L<2(k-1).$$

当 $D\le k-2$ 时直接成立。当 $D=k-1$ 时至少省去一个单位的缺额。当 $D=k$ 时，由 $p>k$，正缺额的行少于 $k$ 个，故最大的缺额至少是 2。又因每行至少接触两列，单个缺额至多为 $k-1$，次大的缺额至少为 1。

保留后的二分图各行度至少为 2。对 $v\notin\{a,b\}$，有 $3\delta_v\le D\le k$，所以其度至少为 $k+1-2\delta_v\ge2$。所有满行仍为满行。行度相对 $k+1$ 的缺额总和是 $D+L$，列度相对 $k$ 的正缺额总和至多为 $L$。

应用[二分图的 Chvátal 度序列定理](../WOW199/SplitTraceable.lean)。若无哈密顿环，则存在 $0\le r,q<2k$，$r+q\le2k$，至少 $2k-q$ 行的度至多为 $r$，至少 $2k-r$ 列的度至多为 $q$。

* 若 $q=0$，仅一列的缺额就达到 $k$。若 $1\le q<k$，列缺额至少为 $q(k-q)\ge k-1$。故 $q\ge k$。
* 令 $t=2k-q$。有 $2\le r\le t\le k$，至少 $t$ 行不是满行，故 $t\le k-1$。行缺额至少为 $t(k+1-t)\ge2(k-1)$，仍矛盾。

所以存在交替哈密顿环。Lean 证明见 [BoundaryCycle.lean](../WOW199/BoundaryCycle.lean)。

## 4. 打开环并展开各个团

若 $a,b$ 在环上隔着一列相邻，就从这两行中后出现的那行开始，沿环走一周，止于这列。这两个行顶点不可能在环上共用两列，因为环中至少有三个行顶点。若它们没有共用的列，任取一行开始即可。

得到的交替路径中，每个团至多有一侧需要指定接入点。把这个接入点放在对应端，团内其余顶点任意排序即可。每行、每个团都恰好出现一次，展开后即为原图的哈密顿路径。见 [BoundaryLift.lean](../WOW199/BoundaryLift.lean) 和 [TightCutLift.lean](../WOW199/TightCutLift.lean)。

在假想反例中，若 $c(S)=|S|\ge2$，现在必须有 $k<|S|<2k$。这个结论仍容许图中完全没有这样的割。一般猜想尚未解决。
