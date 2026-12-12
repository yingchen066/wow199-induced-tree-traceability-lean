# 用独立集和路径换位证明 WOWII 199 的线性阶数界

后续的[割集计数与平衡独立集](balanced-closure.md)和[等号割证明](equality-cut.md)合起来证明了 $2|I|\ge |V(G)|$ 时的可迹性。假想反例中每个非空独立集都严格扩张。下面保留此前结果及其证明。

设 $G$ 为至少有两个顶点的有限连通简单图，$n=|V(G)|$，$k=\kappa(G)$，$i=\alpha(G)$。原猜想假设最大诱导树的阶至多为 $k+2$，要证 $G$ 含哈密顿路径。以下给出新的充分条件。本文的推导已经用 Lean 验证，**尚未覆盖所有阶数**。

## 结论

在原猜想的假设下，以下任意一个不等式都能推出存在哈密顿路径。

| 充分条件 | Lean 定理 |
|---|---|
| $3n+3\le 2k+5i$ | [`wow199_traceable_of_independent_order`](../WOW199/JoinBound.lean) |
| $i\ge k+4$ 且 $2n\le 3k+2i+1$ | 同上 |
| $3n\le 7k+17$ | [`wow199_traceable_of_three_card_le_seven_kappa_add_seventeen`](../WOW199.lean) |
| $2n\le 5k+9$ | [`wow199_traceable_of_two_card_le_five_kappa_add_nine`](../WOW199.lean) |

前两行允许用任意一个已知独立集的大小代替 $i$。最后两行用已有的 $i\le k+3$ 定理处理小独立数，再将 $i\ge k+4$ 代入前两行。旧界 $n\le 2k+8$ 继续有效，例如 $k=20$ 时，新旧两界分别覆盖到 54 和 48 个顶点。

若 $2i>n$，由[割集定理](tight-cuts.md)已经得到结论。其余情形取最大独立集 $I$，写 $S=V(G)\setminus I$，并记

$$s=|S|=k+r=i+c,\qquad c,r\ge 0.$$

从这里到第 5 节只使用最小度至少为 $k$，以及每个 $x\in S$ 至多有 $k+1$ 个邻点落在 $I$。后一条由诱导星直接得到。相应的独立定理是 [`traceable_of_independent_degree_bounds`](../WOW199/JoinBound.lean)。证明使用的两组数值条件分别为

$$ k\ge r+2c+3,\qquad\text{或}\qquad k+1\ge 2r\ \text{且}\ i\ge k+4. $$

## 1. 保持 $I$ 独立的补边

对应 [IndependentClosure](../WOW199/IndependentClosure.lean)。反设 $G$ 不可迹，取包含 $G$、保持 $I$ 独立、仍不可迹的边极大图 $D$。对 $x\in S$ 和 $y\ne x$，若 $xy$ 是缺边，则

$$ d_I^D(x)+d_S^D(y)\le |S\setminus\{y\}|. \tag{1}$$

补上 $xy$ 后必有哈密顿路径，它必须使用新增边，定向使 $x$ 在 $y$ 前。对 $a\in N_D(x)\cap I$ 考察其后继 $b$。若 $a$ 为末顶点，直接从 $x$ 跳到 $a$，再反向走回 $y$ 就能避免新增边。因此 $b$ 存在。由 $I$ 独立，$b\in S$，且 $b\ne y$，因为 $y$ 的前驱是 $x$。

若 $by$ 为边，有两种次序。对于 $\ldots a,b,\ldots,x,y,\ldots$，反转从 $b$ 到 $x$ 的段，改用 $ax,by$。对于 $\ldots x,y,\ldots,a,b,\ldots$，反转从 $y$ 到 $a$ 的段，也改用 $xa,yb$。这都会在 $D$ 中得到哈密顿路径。故后继均不邻接 $y$。它们互异，从而得到 (1)。

令 $L=\{x\in S:d_I^D(x)\le r\}$，$H=S\setminus L$，$h=|H|$。每个 $y\in I$ 在 $S$ 中有至少 $k$ 个邻点，所以 (1) 强迫 $H$ 与 $I$ 完全相连。对于 $y\in L$，有 $d_S^D(y)\ge k-r\ge c$。如果 $x\in H$ 与 $y$ 不邻接，则 (1) 给出 $i+c\le s-1$，矛盾。故 $H$ 与 $I\cup L$ 也完全相连。两组数值条件都保证 $k\ge r+c$。

如果 $h\ge i-1$，删去少于 $i-1$ 个点后两侧都非空，剩余图连通。又 $\alpha(D)\le i$，由 Chvátal–Erdős 可迹定理得到矛盾。下面只需考虑 $h<i-1$，记 $q=i-h-1$，于是 $|L|=c+q+1$。

## 2. 为什么只需 $q$ 条三点路径

对应 [AnchoredPaths](../WOW199/AnchoredPaths.lean) 和 [PairPacking](../WOW199/PairPacking.lean)。

设已在原图中找到 $q$ 条顶点互不相交的 $I$–$L$–$I$ 路径，中心集为 $R$。在 $L\setminus R$ 中逐次取一条最长路径，取出后继续。各路径的首顶点组成独立集 $A$，因为靠前取出的路径的首顶点若与后来取出的顶点相邻，该路径便可延长。

任取 $U\subseteq A$。用 $U$ 代替 $I$ 中与之相邻的点仍得到独立集，由最大性有 $|N_I(U)|\ge |U|$。Hall 定理把各条路径的首顶点匹配到互不相同的 $I$ 中顶点。在每条路径前加上匹配点，未使用的 $I$ 中顶点各作单点路径。这样每个 $a\in I$ 都恰好是某条路径的首端。

对每条选中的 $a,x,b$，反转以 $a$ 为首的路径，再通过 $x$ 接上以 $b$ 为首的路径。匹配点可以同时用作三点路径端点，因为新边只占它的另一侧。各次拼接互不冲突。所得 $i-q=h+1$ 条路径覆盖 $I\cup L$，相邻路径之间各放一个不同的 $H$ 中顶点。由第 1 节，得到 $D$ 中的哈密顿路径。

## 3. 第一次计数

以下邻点数全部在**原图 $G$** 中计算。每列 $v\in I$ 至少有 $k$ 个接触行，每行 $x\in S$ 的列度数至多为 $k+1$，其中 $L$ 中的行至多为 $r$。

从空集开始。假设已有 $b<q$ 条不交的三点路径，中心集为 $R$，端点集为 $T$，$w=|L\setminus R|\ge c+2$。若不能直接增加一条，未使用的中心各至多接触一个 $I\setminus T$ 中的点。于是，写 $d=\min(r,2b+1)$，有

$$ik\le h(k+1)+br+wd,\qquad h+b+w=k+r.$$

用 $d\le r<k$ 和 $w\ge c+2$ 消去 $w$，再用 $d\le 2b+1$，得到

$$ (k-r-2c-3)b+k-r\le 0.$$

这排除了 $k\ge r+2c+3$ 下的一切停滞。见 [`IndependentClosure.pack`](../WOW199/JoinBound.lean)。

## 4. 每腾出一个端点只用一个新点

见 [PackingExchange](../WOW199/PackingExchange.lean)。记 $F=I\setminus T$，$f=|F|=i-2b$，把 $R$ 中在 $F$ 内至多有一个邻点的中心组成集合 $U$，记 $u=|U|$，$p=b-u$。暂时保留 $U$ 对应的 $2u$ 个端点，记作 $B$。

对任意 $A\subseteq I\setminus B$，$|A|\le2$，可以重新安排这 $b$ 条路径，使其端点完全避开 $A$，占用的原空闲点至多为 $|A\cap T|$ 个。只替换落在 $A$ 中的已用端点。每个受影响的中心至少有两个空闲邻点。

- 若只需替换一个端点，另一个指定点最多占掉一个空闲邻点。
- 若需替换同一条路径的两个端点，任取两个空闲邻点即可。
- 若需替换两条路径各自的一个端点，先给第一条路径选一点，第二条仍有至少一个可用的点。

若无法选出 $b+1$ 条路径，$L\setminus R$ 中每个点在 $I\setminus B$ 中至多有一个邻点，否则同时腾出两个就可以多接一条。因此每个未使用的中心在 $I$ 中的度数至多为 $d=\min(r,2u+1)$，在 $F$ 中的度数至多为 1。

## 5. 用空闲列限制 $u$

见 [ExchangeBound](../WOW199/ExchangeBound.lean)。设 $k+1\ge 2r$，$a=i-k\ge4$，于是 $r=a+c$。对全部列、空闲列、再对全部列分别计数，得到

$$
\begin{aligned}
ik&\le h(k+1)+br+wr,\\
fk&\le (h+p)f+u+w,\\
ik&\le h(k+1)+pr+u(2b+1)+wd.
\end{aligned}
$$

第一式推出 $b\le c$。否则 $b+w\ge 2c+3$，需要 $(2c+3)(k+1-r)\le kc+k+r$，即 $(c+2)(k+1-2r)+1\le0$，矛盾。故 $f\ge3a-1\ge11$。

第三式用 $d\le r$、$w\ge c+2$ 将 $w$ 换成 $c+2$，同时补到 $h$ 中，再用 $d\le 2u+1$ 和 $k+1\ge2r$，得到

$$rp+r+2au\le (2b+5)u+1. \tag{2}$$

若 $u+2\le a$，则 $r=a+c\ge 2u+2$。代入 $b=p+u$，(2) 给出 $r\le u+1$，矛盾。其余情况写 $u+1=a+t$，$t\ge0$。由第二式和 $w\ge c+2$ 有

$$ f(t+1)\le r+1+t. $$

利用 $f=k+a-2b\ge 2r+1-a-2p-2t$ 和 $f\ge11$，得到 $2p\ge c+8t$。结合 $c\ge p+u$ 得 $p\ge u+8t$。所以 $r-2u\ge p+1-t\ge 2t+3$，进而

$$p(r-2u)\ge u(2t+3).$$

这与 (2) 中的 $p(r-2u)+r\le u(2t+3)+1$ 矛盾。于是每一步均可多选一条路径。选到 $q$ 条后应用第 2 节，证明第二个界。

## 6. 剩余问题

两种计数均未证明任意参数下都能达到所需的 $q$。当 $k<r+c$ 时，第 1 节也不再保证 $H$ 与 $L$ 完全相连。对这些情况仍可用[割集与 2-因子](tight-cuts.md)的结论限制假想反例。目前还没有从这些必要条件推出矛盾。所有已集成的限制见 [`wow199_counterexample_constraints`](../WOW199.lean)。
