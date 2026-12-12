# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kraus–Simanek Problem 2.6 on Bergman polynomial content of triangles with a fixed side length

## Original statement

    For every positive integer $N$ and every real $a>0$, determine all triangles of area one with a side of length $a$ that maximize $\rho_N$ among triangles with those two constraints.
    
    For the normalization in the paper, put the chosen side between $0$ and $ia$ in the complex plane and write the third vertex as $-2/a+i\lambda$ with $\lambda\in\mathbb{R}$. Give an exact rule in terms of $N$ and $a$ for the maximizing offsets $\lambda$. Prove that the rule gives every offset whose triangle attains the global maximum and that each offset it gives attains that maximum.

## Source or original work

    Adam Kraus and Brian Simanek, New Perspectives on Torsional Rigidity and Polynomial Approximations of Z-Bar, arXiv preprint, first version, 2023. Section Two, Problem Two dot Six, on page six.

## Definitions and assumptions

    Let $\Omega$ be the open interior of a triangle, let $dA$ be planar area measure, and let $\mathcal{P}_N$ be the space of complex polynomials of degree at most $N$, including the zero polynomial. The objective is
    $$
    \rho_N(\Omega)=\inf_{p\in\mathcal{P}_N}\int_\Omega\lvert\overline{z}-p(z)\rvert^2\,dA(z).
    $$
    Thus $\rho_N$ is the square of the Bergman polynomial content of degree $N$.
