# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Degree-independent rank bounds for bivariate polynomials

## Original statement

    Let $p\in\mathbb{R}[x,y]$ have arbitrary degree, with one variable at each vertex of the single edge and the trivial group action. Write $r(p)$ for its ordinary rank, $s(p)$ for its separable rank with respect to the local sum-of-squares cones, and $t(p)$ for its sum-of-squares rank. The conjecture is that there is **no** triple of functions $f,g,h\colon\mathbb{N}\to\mathbb{N}$ for which all three of the following bounds hold on their stated domains:
    
    1. $s(p)\le f(r(p))$ for every separable $p$.
    2. $s(p)\le g(t(p))$ for every separable $p$.
    3. $t(p)\le h(r(p))$ for every sum-of-squares $p$.
    
    The same functions must work across all degrees.

## Source or original work

    Gemma De las Cuevas, Andreas Klingler, Tim Netzer. Polynomial decompositions with invariance and positivity inspired by tensors. Linear Algebra and its Applications, volume 698, pages 537 to 588, 2024. Conjecture Forty-Six in Section Four, subsection Three, on PDF page thirty-four.

## Definitions and assumptions

    The ordinary rank $r(p)$ is the least $r$ with a decomposition
    $$p(x,y)=\sum_{j=1}^{r}a_j(x)b_j(y),\qquad a_j,b_j\in\mathbb{R}[z].$$
    A polynomial is separable if such a decomposition exists with every $a_j$ and $b_j$ a finite sum of squares of real univariate polynomials. The separable rank $s(p)$ is the least length of such a decomposition.
    
    A sum-of-squares polynomial is a finite sum of squares of real bivariate polynomials. The sum-of-squares rank $t(p)$ is the least $r$ for which there are finite sets $U,V$ and univariate real polynomials $a_{u,j},b_{v,j}$ satisfying
    $$p(x,y)=\sum_{u\in U}\sum_{v\in V}\left(\sum_{j=1}^{r}a_{u,j}(x)b_{v,j}(y)\right)^2.$$
    Every pair of outer indices uses the same inner length $r$. The factor $a_{u,j}$ uses only the first outer index and the factor $b_{v,j}$ uses only the second. The rank minimizes the inner length. Every separable polynomial is a sum of squares, by expanding the products of the local sums of squares.
