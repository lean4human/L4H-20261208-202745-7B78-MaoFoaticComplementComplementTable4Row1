# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic telescoping conjecture for complement–complement (Table 4, row 1)

## Original statement

    Let $N\ge 1$ and $\pi\in S_N$, acting on $\{1,\ldots,N\}$. Write $\operatorname{fix}_i(\pi)=[\pi(i)=i]$, where $[P]$ is the integer indicator of $P$.
    
    Let $F$ be the Foata bijection. Start each cycle at its maximum, order the cycles by increasing maxima, and erase the parentheses to obtain the one-line word. The inverse $F^{-1}$ starts a new cycle at every left-to-right maximum. In one-line notation let $C$ replace each value $a$ by $N+1-a$. Put $\tau=C\circ F^{-1}\circ C\circ F$.
    
    For the proposed telescoping function $f(\pi)=\operatorname{fix}_1(\pi)$ and constant $c=0$, does the following identity hold for every $N\ge 1$ and every $\pi\in S_N$?
    
    $$\operatorname{fix}_1(\pi)-\operatorname{fix}_N(\pi)=f(\pi)-f(\tau(\pi)).$$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (29 October 2026). §7, Table 4, row 1 and caption, p. 36.

## Definitions and assumptions

    The size $N$ is a positive integer. Canonical cycles include all singleton cycles. Apply $F$, then $C$, then $F^{-1}$, then $C$.
