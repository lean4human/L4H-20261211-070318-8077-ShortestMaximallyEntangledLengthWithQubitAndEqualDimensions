# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shortest length of a maximally entangled class with a qubit and two equal local dimensions

## Original statement

    Buniy, Feger and Kephart conjectured that for every integer $d\ge 2$, the shortest coordinate length in the maximally entangled class of a tripartite system of dimensions $D=(2,d,d)$ is
    $$L_{(2,d,d)}=2d-2.$$
    Here $C_D$ is the maximally entangled class defined by simultaneous minimization of the four algebraic entanglement invariants, and $L(v)$ counts nonzero coordinates in the tensor-product basis. Thus the claim is precisely
    $$\begin{gathered}
    \exists v\in C_{(2,d,d)}:\ L(v)=2d-2,\\
    \forall w\in C_{(2,d,d)}:\ L(w)\ge 2d-2.
    \end{gathered}$$

## Source or original work

    Roman V. Buniy, Robert P. Feger and Thomas W. Kephart, Decoherence and the Classes of Maximally Entangled States, arXiv preprint 2210.07618, version one (2022). Page 18, Section Three, subsection C, Conjecture Three dot Four, first clause.

## Definitions and assumptions

    Fix an arbitrary product basis for $\mathbb C^2\otimes\mathbb C^d\otimes\mathbb C^d$, and write $v=(v_{ijk})$ for an arbitrary complex coordinate array. Throughout, $i,a,a'$ range over $1,2$, while $j,k,b,b',c,c'$ range over $1,\ldots,d$.
    
    The three flattening maps $F_1(v),F_2(v),F_3(v)$ act on vectors of dimensions $2,d,d$, respectively, with coordinates
    $$\begin{aligned}
    (F_1(v)x)_{jk}&=\sum_{i=1}^{2}v_{ijk}x_i,\\
    (F_2(v)y)_{ik}&=\sum_{j=1}^{d}v_{ijk}y_j,\\
    (F_3(v)t)_{ij}&=\sum_{k=1}^{d}v_{ijk}t_k.
    \end{aligned}$$
    Set $n_r(v)=\dim_{\mathbb C}\ker F_r(v)$ for $r=1,2,3$. The fourth invariant $n_{123}(v)$ is the complex dimension of the subspace of arrays $z=(z_{ijk})$ satisfying all the following equations for every indicated pair of free indices:
    $$\begin{aligned}
    \sum_{j=1}^{d}\sum_{k=1}^{d}v_{ajk}z_{a'jk}&=0 &&(a,a'),\\
    \sum_{i=1}^{2}\sum_{k=1}^{d}v_{ibk}z_{ib'k}&=0 &&(b,b'),\\
    \sum_{i=1}^{2}\sum_{j=1}^{d}v_{ijc}z_{ijc'}&=0 &&(c,c').
    \end{aligned}$$
    
    The source's maximality convention requires each invariant to attain its own minimum over the entire space of complex coordinate arrays of these dimensions. In symbols,
    $$v\in C_D\iff
    \forall w\in\mathbb C^{2\times d\times d},\bigwedge_{r\in\{1,2,3,123\}}n_r(v)\le n_r(w).$$
    The length is
    $$L(v)=\#\{(i,j,k):v_{ijk}\ne0\},\qquad L_D=\min_{v\in C_D}L(v).$$
    The conjecture includes attainment of the minimum for each $d\ge2$.
