# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chaudhary–Khandelwal’s Apéry spectrum question at modulus kb for {0, a, b, kb}

## Original statement

    For every pair of positive coprime integers $a<b$ and every integer $k\ge 3$, compute the Apéry spectrum of $A_0=\{0,a,b,kb\}$ at modulus $d=kb$. Give the entire weakly decreasing sequence, including repeated values and the zero tail.

## Source or original work

    Prashant Chaudhary and Kapil Khandelwal. Undershoot of h-fold sumsets: Apéry spectra, similar ordering and the three-distance theorem. arXiv:2611.33046v1 (24 November 2026). §8(2), “Other families,” p. 21 (printed and PDF), the family explicitly named in the question.

## Definitions and assumptions

    The two numerical semigroups are $S_1=\langle a,b,d\rangle$ and $S_2=\langle d-a,d-b,d\rangle$. For $1\le s<d$ set $B_i=\{s: id-s\notin S_1\}$ for $i\ge 1$ and $R_j=\{s: jd+s\notin S_2\}$ for $j\ge 0$. For any such hole set $X$, let $f(X)$ count the nonempty integer intervals contained in $X$. The spectrum sorts the values $f(B_i)$ and $f(R_j)$ together, keeping repetitions and padding with zeros.
    
    The Lean target tests membership for each position $n$ using pairs $0\le x<b$, $0\le y<k$. For the generator pair $(p,q)=(a,b)$ or $(d-a,d-b)$, the test succeeds if some $px+qy$ is congruent to $n$ modulo $d$ and at most $n$. With $L=b+k-2$, it checks that the resulting positive counts for $1\le i<L$ and $0\le j<L$ give exactly the source spectrum and that both source counts vanish at indices at least $L$.
