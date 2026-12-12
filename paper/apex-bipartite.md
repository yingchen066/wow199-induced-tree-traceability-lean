# 删去一个顶点后为二部图的情形

设 $G$ 是至少有两个顶点的有限连通简单图，记 $k=\kappa(G)$，$n=|V(G)|$。假设最大诱导树的阶至多为 $k+2$。若有顶点 $z$ 使得 $G-z$ 为二部图，则 $G$ 有哈密顿路径。

这个结论允许 $z$ 同时邻接两侧，因而也允许 $G$ 含三角形。Lean 入口为 [wow199_traceable_of_vertex_deletion_bipartite](../WOW199.lean)。下面的证明不枚举图，但用到了仓库原有的低连通度、小阶数和等半独立集定理。

设 $G-z$ 的两侧为 $A,B$，$a=|A|\le b=|B|$。已有结果处理了 $k\le3$、$n\le2k+8$ 和 $2b>n$。以下只考虑

$$k\ge4,\qquad a+b+1\ge2k+9,\qquad a\le b\le a+1.$$

## 1. 不相交的两个邻域

见 [ApexBridge](../WOW199/ApexBridge.lean)。对 $x\in A$ 记 $X=N_B(x)$，即它在 $B$ 中的邻域。对 $y,v$ 类似记作 $Y,V$，另记 $Z=N_B(z)$。最小度和诱导星界给出

$$k-1\le |X|\le k+1,\qquad |Z|\le k+1.$$

若 $|X|=k-1$，则 $xz$ 是边。若 $X,Y$ 相交，在 $x,y$ 间用一个公共邻点连接，再把仅邻接其中一点的列全部作为叶子，得到诱导树。因此 $|X\triangle Y|\le k-1$。同理若 $xz$ 是边，直接用该边得到 $|X\triangle Z|\le k$，故

$$|X|=k-1\ \Longrightarrow\ |Z|\le 2|X\cap Z|+1. \tag{1}$$

现在设 $X,Y$ 不交，且 $V$ 同时遇到 $X,Y$。取 $p\in X\cap V$ 和 $q\in Y\cap V$。以 $x,p,v,q,y$ 为诱导路，把 $X\setminus V$ 和 $Y\setminus V$ 接作叶子。树的阶至少为

$$5+|X|+|Y|-|V|\ge5+2(k-1)-(k+1)=k+2.$$

故全取等号，尤其 $|X|=|Y|=k-1$ 且 $V\subseteq X\cup Y$。

事实上只要 $X,Y$ 不交就有 $|X|=|Y|=k-1$。若 $|X|\ge k$，沿连通图 $G-z$ 从 $x$ 到 $y$ 走，取第一个邻域与 $X$ 不交的同行顶点。前一个同行顶点的邻域同时遇到两者，违反上面的等号条件。交换两侧，这些结论对列也成立。

## 2. 较大一侧有至少 $2k-1$ 个点时，各行两两相交

见 [ApexDisjoint](../WOW199/ApexDisjoint.lean)。反设 $X,Y$ 不交。对任一 $p\in B\setminus(X\cup Y)$，它的每个邻点 $w\in A$ 都满足 $wz\in E(G)$，因为 $W$ 不可能同时遇到 $X,Y$。所以

$$N_A(p)\subseteq N_A(z)\setminus\{x,y\}.$$

左边至少有 $k-1$ 个点，右边至多有 $k-1$ 个点。因此两侧相等，且 $p$ 邻接 $z$。对 $X,Y$ 分别应用 (1)，得 $|Z\setminus(X\cup Y)|\le1$，故 $X\cup Y$ 外至多有一个点。

由 $b\ge2k-1$，恰有一个这样的 $p$。选 $w\in N_A(p)$，交换 $x,y$ 后可设 $W$ 与 $X$ 不交。取 $q\in B\setminus(X\cup W)$。因 $p\in W$，有 $q\ne p$，从而 $q\in Y$。又

$$N_A(p)=N_A(z)\setminus\{x,y\},\qquad N_A(q)=N_A(z)\setminus\{x,w\}.$$

因此 $p$ 在 $A$ 中除 $w$ 外的邻点都接触 $q$。它们的邻域已遇到 $Y$ 且含 $p$，由第 1 节不能再遇到 $X$。$W$ 也与 $X$ 不交。故每个 $d\in X$ 都满足 $N_A(d)\cap N_A(p)=\varnothing$。用第 1 节的列版本得 $dz\in E(G)$。于是 $X\cup\{p\}\subseteq Z\setminus Y$。这已有 $k$ 个点，而 $|Z\triangle Y|\le k$，迫使 $Y\subseteq Z$，与 $|Z|\le k+1$ 矛盾。

## 3. 双重计数

见 [ApexSize](../WOW199/ApexSize.lean)。仍设 $b\ge2k-1$。对 $p\in B$ 写 $D_p=|N_A(p)|$。把有序行对的邻域对称差按列求和，得到

$$2\sum_{p\in B}D_p(a-D_p)\le a(a-1)(k-1).\tag{2}$$

当 $a\ge2k$ 时，$k-1\le D_p\le k+1$ 给出 $D_p(a-D_p)\ge(k-1)(a-k+1)$。代入 (2) 并用 $b\ge a$，得 $2(a-k+1)\le a-1$，矛盾。

余下 $a=2k-1$ 或 $a=2k-2$。利用 $D_p(2k-D_p)\ge(k-1)(k+1)$ 和 $\sum D_p\le a(k+1)$，可得

$$2(2k-1)(k-1)(k+1)\le a(a-1)(k-1)+2(2k-a)a(k+1).$$

若 $a=2k-1$，左减右为 $2(2k-1)(k-3)>0$。若 $a=2k-2$，由总阶数得 $k\ge5$，左减右为 $4(k-1)(k-4)>0$。均矛盾。因此 $b\le2k-2$。

## 4. 恢复路径

见 [ApexBipartite](../WOW199/ApexBipartite.lean)。现有 $k\ge6$。若 $b=a+1$，则 $2b=n$，已有的等半独立集定理直接适用。

若 $a=b=m$，先证明 $G-z$ 存在哈密顿圈。把所有未与 $z$ 相邻的列补成全列。每条新增边的端点在补边前度数之和至少为 $(k-1)+k\ge m+1$，所以二部图闭包定理允许把补边后的哈密顿圈结论传回原二部图。

补边后列度数至少为 $k-1$。断言每行的新度数至少为 $m+2-k$。否则由原度数至少为 $k-1$ 和 $m\le2k-2$ 可知 $m=2k-2$，且该行新旧度数均为 $k-1$。未与 $z$ 相邻的列本就都接触该行，故 $X\cup Z=B$。于是 $|Z|-|X\cap Z|=k-1$。结合 (1) 得 $|Z|\ge2k-3>k+1$，矛盾。

现在两侧任意一对的度数和都至少为 $m+1$。二部图的度数条件保证哈密顿圈。撤销补边后，在 $z$ 的任意邻点处打开所得的圈，把 $z$ 接在这一端，就得到 $G$ 的哈密顿路径。

这里对两侧独立性的使用集中在第 1 节的诱导树和最后的闭包步骤。一般图删去任意一点后仍可能含奇圈，以上证明未覆盖这种情况。
