# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adamaszek’s Conjecture 7.4 on the lengths of hard-square necklace cycles

## Original statement

    Let $n$ be a positive even integer and $k$ a positive integer. In the directed graph $\operatorname{Neck}(k,n)$ defined below, does the length of every directed cycle divide $n-3k$? Equivalently, does $T^{n-3k}$ return every legal $(k,n)$-necklace to its isometry class?

## Source or original work

    Michal Adamaszek, Hard squares on cylinders revisited, arXiv:1202.1655v2 (16 April 2012). Section 7, Conjecture 7.4, p. 14, with the necklace definition on pp. 12–13 and Definition 7.1 and Lemma 7.2 on pp. 13–14.

## Definitions and assumptions

    A $(k,n)$-necklace is a collection of $2k$ distinct stones on a circle of circumference $n$. Each stone has a signed tangent vector from $\{-2,-1,1,2\}$, with positive sign clockwise and absolute value its length. For each clockwise consecutive pair, including the pair across the origin, let $d$ be the length of the clockwise arc from the first stone to the second. The signs are opposite. If the signs are negative then positive, the stones face away and $d$ is an odd integer. If the signs are positive then negative, the stones face each other, $d$ plus the two vector lengths is an odd integer, and $d\geq3$. At $d=3$ both vectors then have length one.
    
    $T$ first moves all stones simultaneously by their signed vectors. It then turns every vector by the rule $-2\mapsto1,\ -1\mapsto2,\ 1\mapsto-2,\ 2\mapsto-1$. Finally, for every pair facing each other across a length-three arc after the turn, shorten any length-two vector of that pair to length one. All shortening decisions use the same post-turn configuration.
    
    The vertices of $\operatorname{Neck}(k,n)$ are the necklace classes under circle rotations and reflections. A reflection reverses the sign of every carried vector. Each vertex has the directed edge $[N]\to[TN]$. Lemma 7.2 gives that the graph is a disjoint union of directed cycles, and that it is nonempty exactly when $1\leq k\leq n/4$. The return statement is quantified over legal necklaces for all positive $k$. Its exponent is positive on that domain whenever a necklace exists.
