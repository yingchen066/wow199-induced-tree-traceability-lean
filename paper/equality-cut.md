# WOWII 199 的等号割与半数独立集

对至少有两个顶点的有限连通简单图 $G$，设 $k=\kappa(G)$，最大诱导树阶数至多为 $k+2$。令 $c(S)$ 表示 $G-S$ 的连通分量数。以下证明

1. 若 $k\ge4$ 且 $|S|>2k$，则 $c(S)<|S|$。
2. 对任意 $k$，若 $G$ 中有独立集 $I$ 满足 $2|I|\ge |V(G)|$，则 $G$ 有哈密顿路径。
3. 因此在任一假想反例中，每个非空独立集 $I$ 都满足 $|N(I)|>|I|$。

相应的 Lean 定理为 [`wow199_large_cut_strict`](../WOW199/EqualityCut.lean)、[`wow199_traceable_of_half_independent` 和 `wow199_strict_independent_expansion`](../WOW199.lean)。证明不枚举图或连通度。最后一步引用项目中已证明的低连通度和小割集结果。一般情形仍然开放。

## 1. 关联矩阵与重合量

已知 $c(S)\le |S|+1$，且等于 $|S|+1$ 的非空割必有 $|S|<2k$，见[割集与 2-因子](tight-cuts.md)。反设有 $k\ge4$ 和一个等号割

$$s=|S|=c(S)=2k+r,\qquad r\ge1.$$

行是 $S$ 中的顶点，列是 $G-S$ 的分量，$M_x$ 是行 $x$ 接触的列集，$d_x=|M_x|$。每列的度 $e_c\ge k$，每行的度 $d_x\le k+1$。称 $d_x=k+1$ 的行为满行，记其集合为 $P$，$p=|P|$。若没有满行，[前文式 (1)](balanced-closure.md) 已给出 $s\le 2k-1$。记

$$\delta_v=k+1-d_v,\quad D=\sum_v\delta_v,\quad E=\sum_c(e_c-k),\quad b_v=\max\{k-d_v,0\}.$$

按行和列计数给出

$$D+E=s,\qquad p=E+\sum_v b_v.\tag{1}$$

设 $B_x=\{v:M_v\cap M_x=\varnothing\}$。对 $x\in P$，[诱导树约束](../WOW199/UniversalToughness.lean)给出

* $v\in B_x$ 时 $d_v<k$。
* $v\notin B_x$ 时 $2|M_v\cap M_x|\ge d_v+1$。当 $v=x$ 时直接成立，其他情形来自对称差至多为 $k$。
* 若 $y\in B_x$，且 $M_u$ 同时与 $M_x,M_y$ 相交，则 $d_u\ge d_y+2$，见 [`tightCut_bridge`](../WOW199/TightCutBound.lean)。
* 若 $y\in B_x$ 且 $d_y=k-1$，则存在一个满行与 $M_y$ 相交。这个等号结论见 `componentNeighborhood_bounds_with_bridge`。在以相邻或有公共列为一步的最短行链上，一步违反对称差界。至少三步时，在整链和去掉两端的子链分别计算私有叶，得到 $d_x+d_y\le2k-2$。两步时，中间行与两端的重合数之和至少为 $d_x+d_y-k+1=k+1$。两端不交，故中间行为满行。它若与 $M_y$ 不交，就必须与 $y$ 相邻，违反对称差界。

对 $x,z\in P$ 定义
$$T_{xz}=2|M_x\cap M_z|-(k+2),\qquad R_x=\sum_{z\in P} T_{xz}.$$
矩阵 $T$ 非负对称且对角元为 $k$，所以 $R_x\ge k$。令 $U$ 为 $M_x$ 的补集。对每个 $v$，
$$\mathbf1_{v\in P}T_{xv}+\delta_v+2|M_v\cap U|
   \le k+\mathbf1_{v\in B_x}(d_v+1).$$
对满行、与 $M_x$ 不交的行均取等号，其余情形用第二条约束。由于 $|U|=k+r-1$，每列度至少为 $k$，对 $v$ 求和得到

$$R_x+D+kr\le 2k+\sum_{v\in B_x}(d_v+1).\tag{2}$$

这里保留了每对满行超过重合下界的部分。下面用它控制若干满行同时缺失同一批列时的代价。

## 2. 按重合量的倒数加权

令 $w_x=1/R_x$。若一族满行 $F\subseteq P$ 全部落在 $m$ 列中，令 $W=\sum_{x\in F}w_x$。对这 $m$ 列的加权度应用柯西不等式，得

$$
(k+1)^2 W^2\le m\sum_{x,z\in F}|M_x\cap M_z|w_xw_z .
$$

又由 $2w_xw_z\le w_x^2+w_z^2$、非负性和对称性，

$$\sum_{x,z\in F}T_{xz}w_xw_z
\le\sum_{x\in F}R_xw_x^2=W.$$

因此 $[2(k+1)^2-(k+2)m]W\le m$，包括 $F$ 为空的情形。这是 [`Overlap.bound`](../WOW199/Overlap.lean)。

对每行 $v$，令 $L_v=\sum_{x\in P:\ v\in B_x}w_x$。取 $F$ 为这些避开 $M_v$ 的满行，$m=s-d_v$，得到

$$[2(k+1)^2-(k+2)(s-d_v)]L_v\le s-d_v.\tag{3}$$

任取非负数 $q_v$，记 $C=2k-kr-D+\sum_v q_v$。式 (2) 中用 $\sum_{v\in B_x}q_v\le\sum_v q_v$，乘 $w_x$ 后对 $x\in P$ 求和，得到 [`Rows.distribute`](../WOW199/EqualityScore.lean)

$$p\le C\sum_{x\in P}w_x+\sum_v(d_v+1-q_v)L_v.\tag{4}$$

## 3. 必有互不相交的 $k+1$ 行和 $k-1$ 行

反设 $L_v>0$ 都蕴含 $d_v\le k-2$。

### 3.1 当 $r\ge2$

先证 $r<k$。固定 $x\in P$，令 $b=|B_x|$。这些行各有 $\delta_v\ge3$，故 $3b+E\le s$。由 (2) 与 $R_x\ge k$ 得

$$kr+k+r\le (k-1)b+E,\qquad k(r-1)\le(k-4)b.$$

若 $r\ge k$，则 $3b\le2k+r\le3r$，故 $k(r-1)\le(k-4)r$，矛盾。

取 $q_v=(k+1)r\delta_v/s$。由于 $(k+1)r\ge s$ 且 $D\le s$，有 $C\le0$。对 $L_v>0$ 的行，简记 $d=d_v$。若 $d=0$，则 $d+1-q_v\le0$。若 $d>0$，下式右边由 $d\le k-2$ 和 $r<k$ 严格为正，

$$
\begin{aligned}
&s(k-d)[2(k+1)^2-(k+2)(s-d)]\\
&\quad-[s(d+1)-(k+1)r(k+1-d)](s-d)\\
&=2d(k+1)[k(k-d-1)-r].
\end{aligned}
$$

所以 $(d+1-q_v)L_v<k-d$。这一步只需将上式与 (3) 相乘比较，除数 $s-d$ 为正。对 $L_v=0$ 的行，贡献为零。于是 (4) 右端严格小于 $p$，因为 $\sum b_v\le p$。若所有 $L_v$ 都为零，则 (4) 直接给出 $p\le0$。

### 3.2 当 $r=1$

本节对应 [`EqualityEdge`](../WOW199/EqualityEdge.lean)。称 $2d_v\le k$ 的行为小行，取小行的 $q_v=d_v+1$，其余行的 $q_v=0$。记

$$H=\sum_v(\delta_v-q_v),\qquad a=\sum_{2d_v>k} b_v.$$

每项 $\delta_v-q_v\ge0$。小行各有 $\delta_v\ge (k+2)/2$，所以由 $D\le2k+1$，小行至多三行。

先证 $H>0$。若 $H=0$，每个非满行都有 $2d_v=k$。(2) 和 $R_x\ge k$ 要求每个满行都避开每个非满行，否则 $\sum_{v\in B_x}(d_v+1)<D$。非满行若存在，它接触的列就只有至多三个邻点，矛盾。若全是满行，(2) 对所有 $x$ 都取等号，故每个被某行漏掉的列度数恰为 $k$。其余列度均为 $s=2k+1$，使得 $E$ 为 $k+1$ 的倍数，但 (1) 给出 $E=2k+1$，矛盾。

每个非满且非小的行有 $\delta_v-q_v=b_v+1$。分别计算行数与各行对 $H$ 的贡献，得

$$a<H,\qquad 2k+1+a\le p+H+3.$$

对非小行且 $L_v>0$，有 $3\le d=d_v\le k-2$，由

$$
\begin{aligned}
&(k-d)[2(k+1)^2-(k+2)(s-d)]-(d+1)(s-d)\\
&=(k+1)[(d-1)(k-d-2)+(d-3)]\ge0
\end{aligned}
$$

及 (3) 得 $(d+1)L_v\le k-d$。小行在 (4) 中贡献为零，故

$$p\le (k-H)\sum_{x\in P}w_x+a.$$

若 $H>k$，与 $a\le p$ 矛盾。若 $H\le k$，由 $w_x\le1/k$ 得 $pH\le ka$。又 $H\ge a+1$，$p\ge k+a-2$，推出 $k-2+a(a-1)\le0$，仍矛盾。

两种情形合起来证明了 `Rows.extreme`。以下称每个 $d_y=k-1$ 且 $L_y>0$ 的行为极端行。

## 4. 极端行确定相同的满行分组

本节对应 [`EqualityPatterns`](../WOW199/EqualityPatterns.lean)。固定极端行 $y$，记 $Y=M_y$。取满行 $x$ 避开 $Y$，满行 $z$ 接触 $Y$。由第 1 节，这两种满行都存在。$M_z$ 与 $M_x,Y$ 的交集大小至少分别为 $(k+2)/2$ 和 $k/2$，两下界恰好加到 $k+1$，从而 $k=2t$ 为偶数，且

$$|M_z\cap Y|=t,\quad |M_z\setminus Y|=t+1,\quad M_z\setminus Y\subseteq M_x.\tag{5}$$

事实上，度数至少为 $k$ 且避开 $Y$ 的每一行都包含 $M_z\setminus Y$，因为它与 $M_z$ 至少重合 $t+1$ 列。度数至少为 $k$ 且接触 $Y$ 的每一行都为满行，因为它还接触 $M_x$，可应用三行约束。

记 $A_y$ 为接触 $Y$ 的满行集。反设还有一个极端行 $v$ 使 $A_y\ne A_v$，交换两行后可取 $z\in A_y\setminus A_v$，记 $V=M_v$。$Y$ 与 $V$ 不交，否则用 $y$ 连接 $z,v$ 得到 $d_y\ge d_v+2$。

* 若 $A_y\cap A_v=\varnothing$，取 $b\in A_v$。由 (5)，$M_z\setminus Y\subseteq M_b\setminus V$，两集合均有 $t+1$ 列，故相等。每个度至少为 $k$ 的行都避开 $Y,V$ 中至少一个，故都包含这个公共集合。令 $N$ 为度小于 $k$ 的行数，由 (1) 有 $p\ge E+N$，故 $2(s-N)\ge s+E$。但这 $t+1$ 列的总度数不超过 $k(t+1)+E$，故 $(s-N)(t+1)\le k(t+1)+E$。这和 $s>2k,\ t\ge2$ 矛盾。
* 若有 $w\in A_y\cap A_v$，则每个避开 $Y$ 的满行都包含 $M_w\cap V$，因此属于 $A_v$。每个避开 $V$ 的满行同理都属于 $A_y$。凡接触 $Y$ 的满行，在 $Y$ 中取到的必为同一组 $t$ 列。确实，若一行接触 $V$，另一行避开 $V$，由 (5) 后者包含前者落在 $Y$ 的部分。把两行都限制在 $A_y$ 中就得到两个 $t$ 元集之间的包含，故相等。用 $w,z$ 作为两边的代表即得结论。对 $V$ 同理。

  因 $2t-1>t$，可从 $Y,V$ 各选一列 $c,d$ 不被任何满行接触。两列的所有邻行度均小于 $k$。若某行 $u$ 同时接触两列且 $d_u=k-1$，则 $u$ 必避开 $M_z$，否则用 $u$ 连接 $z,v$ 违反三行约束。此时又可用 $y$ 连接 $z,u$，同样矛盾。因此每行对这两列的贡献至多为 $b_u$，得 $2k\le\sum b_u=p-E$。然而固定任一满行 $x$，其 $k+1$ 列与每个满行至少重合 $t+1$ 列，故 $p(t+1)\le k(k+1)+E$，矛盾。

因此所有极端行确定同一组 $A_y$。

## 5. 最后一次列计数

固定 $z\in A_y$，令 $b=|B_z|$。每个 $u\in B_z$ 都有 $d_u\le k-2$，否则 $u$ 也是极端行，但 $A_u$ 不含 $z$。沿用 $N=|\{v:d_v<k\}|$，由 (1) 和 (2) 得
$$2N+b+E\le s,\qquad kr+k+r\le(k-1)b+E.$$
由此
$$3N+E<3k.\tag{6}$$
否则 $3b+E\le3r$，从而 $(k-1)b+E\le(k-1)r$，矛盾。这里使用了 $k\ge4$。

令 $U=\bigcup_{u\in A_y}(M_u\setminus Y)$，$\ell=|U|$。由 (5)，$3\le\ell\le k+1$。每个度至少为 $k$ 且避开 $Y$ 的行都包含 $U$，特别地 $U\subseteq M_x$。

若 $\ell=k+1$，则所有度至少为 $k$ 的行都只接触 $U\cup Y$ 中的列。它们总共只有 $2k$ 列，故余下一列至少需要 $k$ 个低度行，违反 (6)。

若 $\ell\le k$，取 $c\in M_x\setminus U$。每行 $v$ 都满足

$$
\ell[(k-1)\mathbf1_{c\in M_v}+|M_v\cap Y|]
\le(k-1)|M_v\cap U|+\ell(k-1)\mathbf1_{d_v<k}.
$$

确实，接触 $c$ 的行不能同时接触 $Y$，否则它连接 $x,y$，必为满行，进而 $c\in U$。这就证明了低度行的估计。度至少为 $k$ 的行若避开 $Y$ 则包含 $U$，若接触 $Y$ 则为满行，分别在 $Y,U$ 中有 $t$ 和 $t+1$ 个接触点，使用 $\ell t\le(k-1)(t+1)$ 即可。

求和时，$c$ 至少有 $k$ 个邻点，$Y$ 的总度至少为 $k(k-1)$，$U$ 的总度至多为 $k\ell+E$，故 $\ell k\le\ell N+E$。因 $\ell\ge3$，这又与 (6) 矛盾。至此证明了 [`Rows.impossible` 和 `wow199_equality_cut_size`](../WOW199/EqualityCut.lean)。

## 6. 对可迹性的推论和剩余问题

独立集 $I$ 若满足 $2|I|=|V(G)|$，取 $S=V(G)\setminus I$，便有 $c(S)=|S|=|I|$。当 $k\ge4$ 时由上面结论知 $|I|\le2k$，可直接应用[平衡独立集闭包证明](balanced-closure.md)。$k\le3$ 和独立集超过一半的情形已有证明。故 $2|I|\ge|V(G)|$ 都足以保证可迹性。

假想反例中，非空独立集与其邻集等大时必须合起来覆盖全图，见[严格扩张的前置结论](tight-cuts.md)。这会使独立集占全图的一半，故等号不可能。

现在假想反例必须满足 $k+4\le\alpha(G)<|V(G)|/2$。若存在 $c(S)=|S|\ge2$ 的割，由[两倍连通度的边界证明](boundary-cut.md)还必须有 $k<|S|<2k$，且某行接触 $k+1$ 个分量。证明没有保证这种割一定存在，也没有在独立数低于一半时将任意 2-因子的所有圈拼成路径。

## 7. 剩余等号割的分量

这里的结论仍适用于所有满足原题假设的图。设 $k\ge4$，$s=c(S)=|S|\ge2$。沿用第 1 节的行列记号。由第 5 节已有 $s\le2k$。

任取两列 $c,d$，允许它们相同。我们证明下列情况至少发生一种。

* 某个满行接触 $c,d$ 中至少一列。
* 某个度数为 $k$ 的行同时接触 $c,d$。

反设两种情况都不发生，则对每一行都有

$$d_x+\mathbf1_{c\in M_x}+\mathbf1_{d\in M_x}\le k+1.\tag{7}$$

即使 $c=d$，这里仍计两次。对行求和得 $sk+2k\le s(k+1)$。故 $s=2k$，每列度为 $k$，每行在 (7) 中取等号。由[前文式 (1)](balanced-closure.md)，存在满行。

每个满行 $x$ 都有一行 $y$ 与之不交。否则对全部行 $v$ 有 $2|M_x\cap M_v|\ge d_v+1$，在 $v=x$ 处还能多计 $k$。求和即得 $2(k+1)k\ge sk+s+k$，与 $s=2k$ 矛盾。任取这样一对 $x,y$。因为 $d_y\le k-1$，(7) 的等号要求 $d_y=k-1$，且 $y$ 同时接触 $c,d$。

现在由第 1 节的最短路引理，存在满行 $z$ 与 $M_y$ 相交。又有一行 $v$ 避开 $M_z$。同理 $d_v=k-1$，且 $c\in M_v$。于是 $M_y$ 同时与 $M_z$ 和 $M_v$ 相交，三行约束要求 $d_y\ge d_v+2$，矛盾。这证明了两列的结论。

对 $x$ 接触的列 $c$，令 $b_x(c)$ 为只在 $c$ 中取点、加上 $x$ 后构成诱导树时能取到的最大点数，不计 $x$ 本身。已知各 $b_x(c)\ge1$，且和至多为 $k+1$。令上面的两列相同，可知每个分量 $c$ 都有邻点 $x\in S$ 使 $d_x\ge k$ 且 $b_x(c)\le2$。

再取两列互异。若满行接触其中一列，则它在该列的分支权为 1。若度为 $k$ 的行同时接触两列，则至少有一列的分支权为 1。只要 $b_x(c)=1$，$x$ 就与 $c$ 中每个顶点相邻，否则从邻点走到非邻点时的第一条过渡边会给出两点分支。此时 $c$ 内任意两个不相邻的点也会给出两点分支，故 $c$ 必为团。

因此，**除至多一个分量外，所有分量都是团，并且各自有一个接触至少 $k$ 个分量的割内顶点与全团相邻**。三个定理都在 [EqualityPair.lean](../WOW199/EqualityPair.lean) 中。它们没有为每个团同时指定两个互不冲突的接入点，也没有给出所有分量的遍历次序。
