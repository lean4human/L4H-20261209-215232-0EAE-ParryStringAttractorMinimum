# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gheeraert–Romana–Stipulanti Conjecture 42 on the string attractor profile of generic k-bonacci words

## Original statement

    Let $k\ge 2$ be an integer and let $c=(c_0,\ldots,c_{k-1})$ have nonnegative integer entries with $c_0,c_{k-1}\ge 1$. Assume that the word $d=c_0\cdots c_{k-2}(c_{k-1}-1)$ is lexicographically at least as large as every cyclic rotation of $d$.
    
    On the alphabet $\{0,\ldots,k-1\}$, let $\mu_c$ be the morphism defined by $\mu_c(i)=0^{c_i}(i+1)$ for $0\le i\le k-2$ and $\mu_c(k-1)=0^{c_{k-1}}$, where $0^t$ denotes $t$ copies of the letter $0$. Let $\mathbf u=\lim_{n\to\infty}\mu_c^n(0)$ be the fixed point starting with $0$, and put $U_n=|\mu_c^n(0)|$ for every $n\ge 0$.
    
    A string attractor of a finite word is a set of its positions such that every nonempty contiguous factor has an occurrence within the word that contains a selected position. Let $s_{\mathbf u}(m)$ be the minimum cardinality among all string attractors of the length-$m$ prefix of $\mathbf u$.
    
    Prove that for every integer $m\ge 1$,
    $$
    s_{\mathbf u}(m)=
    \begin{cases}
    i+1 & \text{if } U_i\le m<U_{i+1}\text{ for some integer }0\le i\le k-2,\\
    k & \text{if } m\ge U_{k-1}.
    \end{cases}
    $$

## Source or original work

    France Gheeraert, Giuseppe Romana and Manon Stipulanti, String attractors of some simple-Parry automatic sequences, arXiv:2302.13647v2, 22 March 2024. §6, Conjecture 42, p. 21 and the note on known cases on p. 22 (printed and PDF pages). Definition 2 (p. 4) and (WH) after Eq. (1) (p. 5) give the substitution and its working hypotheses. Proposition 34(3) (p. 17) gives the cyclic condition. See the opening of §4 (p. 10) for string attractors and the opening of §6 (p. 18) for the profile.

## Definitions and assumptions

    Use (WH) and the equivalent condition in Proposition 34(3). The first and last coefficients are positive, the intermediate coefficients may be zero, and the adjusted coefficient word may equal a cyclic rotation.
