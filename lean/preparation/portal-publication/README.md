# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anholcer et al.’s Conjecture 29 on a universal bound for the playable 1-2-3 game

## Original statement

    Let $G=(V,E)$ be a finite simple graph. An edge is isolated if it shares no endpoint with another edge. For a field $F$, take a position with a palette $A\subseteq F$, a partial edge weighting $w:E_0\to F$ for $E_0\subseteq E$, and an allowance $f:E\setminus E_0\to\mathbb{N}\cup\{0\}$.
    
    A position is $(f,A)$-unbalanceable if $A\ne\varnothing$, every $e\in E\setminus E_0$ has $f(e)>0$, and the following rule holds.
    
    - If $E_0=E$, then for every adjacent pair $v,v'$ we have $\sum_{e\ni v}w(e)\ne\sum_{e\ni v'}w(e)$.
    - If $E_0\subsetneq E$, then for every nonempty $X\subseteq E\setminus E_0$ and every $a\in A$, there is a subset $X'\subseteq X$ such that the new position is $(f',A\setminus\{a\})$-unbalanceable. The weighting $w':E_0\cup X'\to F$ keeps $w$ on $E_0$ and gives every edge in $X'$ weight $a$. On $E\setminus(E_0\cup X')$ the allowance is $f'(e)=f(e)-1$ for $e\in X$ and $f'(e)=f(e)$ otherwise.
    
    The graph is $f$-unbalanceable over $F$ if for every infinite $A\subseteq F$, the position with empty weighting is $(f,A)$-unbalanceable.
    
    Conjecture 29 asserts that there exists one constant $c\in\mathbb{N}\cup\{0\}$ such that for every finite simple graph $G$ without isolated edges and every field $F$, the graph is $f$-unbalanceable for $f(e)=c$ on every edge $e\in E$.
    
    Conjecture 25 asks for $c=3$ in the same game. The paper cites Keusch's solution of the ordinary 1-2-3 Conjecture and Zhu's five-weight bound for its list version. The fixed TrureTuring refutation concerns Conjectures 4 and 28 on hypergraph polynomials. The supplied evidence leaves the universal allowance in Conjecture 29 open.

## Source or original work

    Marcin Anholcer, Bartłomiej Bosek, Grzegorz Gutowski, Michał Lasoń, Jakub Przybyło, Oriol Serra, Michał Tuczyński, Lluís Vena, and Mariusz Zając, “Alon–Tarsi for hypergraphs,” arXiv:2501.00157v2 (18 August 2026), Electronic Journal of Combinatorics 33(3), P3.74. Section 5, Conjecture 29, printed and PDF p. 19.

## Definitions and assumptions

    Graphs are finite and simple and may have isolated vertices. The allowance is a nonnegative integer. The field is arbitrary, and the starting palette ranges over its infinite subsets.
