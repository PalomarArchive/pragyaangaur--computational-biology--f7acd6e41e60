# A proof of the critical-threshold conjecture

Source: Anthony G. Pakes, [Mutant Number Laws and Infinite Divisibility](https://doi.org/10.3390/axioms11110584), Axioms 11 (2022), 584, following Theorem 1. The [Left to Solve statement](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold) asks for the unique positive roots of each adjacent equality, strict decrease of the roots to zero, and the location of the mode. The following argument addresses these claims and the decreasing-sequence conjecture above the first root. The proof has been checked in Lean 4.36.0. Its formal statement and the endpoint results are linked from the repository README.

## 1. Unique crossing in the exponent

Write $\psi_g(x)=x(x^{-g}-(x+1)^{-g})$ for $x>0$ and $g>0$. For an integer $n\ge1$, multiply the adjacent difference by $(n+1)^g$ to obtain

$$F_n(g)=(n+1)^g[\psi_g(n+1)-\psi_g(n)]=2n+1-ne^{a_ng}-(n+1)e^{-b_ng},$$

where $a_n=\log(1+1/n)>0$ and $b_n=\log(1+1/(n+1))>0$. Its second derivative is strictly negative, $F_n(0)=0$, and $F_n'(0)=(n+1)b_n-na_n>0$. The last inequality follows because $q(x)=x\log(1+1/x)$ is strictly increasing on $x>0$. Indeed, $q'(x)=\log(1+1/x)-1/(x+1)>0$, by $\log t<t-1$ at $t=x/(x+1)$. Finally $\psi_1(x)=1/(x+1)$, so $F_n(1)<0$.

Continuity gives a root $r_n\in(0,1)$. Strict concavity and the two zeros at $0$ and $r_n$ give $F_n(g)>0$ for $0<g<r_n$ and $F_n(g)<0$ for $g>r_n$. This proves uniqueness and the direction of the crossing for every $n\ge1$.

## 2. Once the spatial derivative is nonpositive, it stays negative

Set $t=x/(x+1)\in(0,1)$. Differentiating gives

$$\psi_g'(x)=x^{-g}H_g(t),\qquad H_g(t)=1-g-t^g+gt^{g+1}.$$

The derivative is $H_g'(t)=gt^{g-1}((g+1)t-1)$, and $H_g(1)=0$. Thus $H_g$ is strictly decreasing up to $1/(g+1)$ and strictly increasing thereafter on $(0,1]$. On the increasing branch below 1 it is strictly negative. Consequently, whenever $0<t<u<1$ and $H_g(t)\le0$, we have $H_g(u)<0$.

The map $x\mapsto x/(x+1)$ is strictly increasing. For every $x>0$ with $\psi_g'(x)\le0$, therefore, $\psi_g'(y)<0$ for all $y>x$. In particular the derivative is strictly negative for $x>1/g$.

## 3. Ordering the roots

At $g=r_n$, the equality $\psi_g(n)=\psi_g(n+1)$ supplies a point $c\in(n,n+1)$ with $\psi_g'(c)=0$ by Rolle's theorem. The previous result implies that $\psi_g$ is strictly decreasing on $[n+1,\infty)$. Hence $F_{n+1}(r_n)<0$, which by the crossing rule gives $r_{n+1}<r_n$.

For any $g>0$, choose an integer $n>1/g$. The spatial derivative is strictly negative on $[n,n+1]$, so $F_n(g)<0$ and $r_n<g$. Since the $r_n$ are positive and strictly decreasing, this proves $r_n\to0$.

## 4. The mode

Put $\gamma_i=r_{i+1}$. If $\gamma_{i+1}<g<\gamma_i$, then $g<r_n$ for $1\le n\le i+1$ and $g>r_n$ for $n\ge i+2$. The adjacent-difference rule shows strict increase to $n=i+2$ and strict decrease thereafter. If $g>\gamma_0$, all differences are negative. At $g=\gamma_i$ exactly the adjacent terms at $i+1$ and $i+2$ tie for the maximum.

The paper's finite canonical sequence has the additional term $r_{K-1}=\theta K(K^{-g}-(K+\delta)^{-g})$ with $0\le\delta<1$. It is at most $\theta\psi_g(K)$. When $g\ge\gamma_0$, the terminal coefficient is at most $\theta\psi_g(K-1)$ for $K\ge2$ and $\theta\ge0$. The remaining terms are zero. At $g=\gamma_0$, the first two terms of the untruncated sequence agree and all later adjacent differences are negative, so the same nonincreasing property holds at the boundary.

For $K\ge3$ and $\theta>0$, the first two canonical coefficients are both untruncated. If $0<g<\gamma_0$, the adjacent-difference rule shows $r_1>r_0$, so the sequence is not nonincreasing. The threshold is therefore necessary and sufficient in that range of $K$. For $K=2$, the terminal coefficient may allow a smaller threshold.

Pakes defines discrete self-decomposability for this compound distribution by the nonincreasing property of the canonical sequence (Definition 2). Fact 2 then gives unimodality and the condition on the mode of the mass function. For $K\ge2$ and $g\ge\gamma_0$, the mass function is nonincreasing precisely when $r_0=\theta(1-2^{-g})\le1$. This gives Theorem 1(b) with its sufficient bound replaced by the exact positive crossing $\gamma_0$. The formal proof establishes the canonical sequence inequalities, including the sharp threshold for $K\ge3$. The probabilistic conclusion follows from the published criterion.
