# Joint exponential moments of repeat counts

[Lean theorem](JointMoment.lean) · [Verification log](joint-verification.log) · [Application to the leading constant](LEADING.md)

Theorem [`Delay.Joint.Model.joint_mgf`](JointMoment.lean) proves a finite bound for equation (3) of the leading-constant argument. It accounts for the same draw causing repeats in both residue tests. The [waiting-time limits](LIMITS.md) use this bound at a specific observation time.

## Statement

Let $1\le q\le d\le H$ be integers with $\gcd(q,d)=1$. Take $t\ge0$ independent uniform draws with replacement from $\{0,\ldots,H-1\}$. Both moduli see the same draws. Define

```math
K_m(t)=\#\{X_i\bmod m:1\le i\le t\},\qquad
R_m(t)=t-K_m(t),\qquad
c_m=\Pr(X\equiv Y\pmod m)
```

where $X,Y$ are independent uniform draws. For any real $\lambda,\nu$ put $w=|\lambda|+|\nu|$ and $S_t=\lambda R_q(t)+\nu R_d(t)$. Write

```math
\begin{aligned}
P={}&c_q(e^\lambda-1-\lambda)+c_d(e^\nu-1-\nu)\\
&+c_{qd}(e^\lambda-1)(e^\nu-1).
\end{aligned}
```

Then

```math
\boxed{\left|\log\mathbb E e^{S_t-\mathbb E S_t}-\binom{t}{2}P\right|
\le 128\,e^{3w}w^2\frac{t^3}{q^2}.}
```

Coprimality identifies simultaneous agreement of **one pair** with agreement modulo $qd$. For example, if $H<qd$, only identical integers can agree modulo $qd$, so $c_{qd}=1/H$. Repeats via two different earlier draws are part of the error estimate.

In Lean the model parameters `a` and `b` are $\lambda$ and $\nu$. The definitions `score`, `meanScore`, `collision` and `logMGF` correspond to $S_t$, $\mathbb E S_t$, $c_m$ and the centered log moment. The sampler [`E`](Sampling.lean) retains the set of integers already seen. Keeping the draw number separately recovers repeat counts even when an integer appears many times.

## Why the error is small enough

In [Section 6](LEADING.md#6-matching-lower-bounds-at-two-lengths), let $\lambda=-\delta a$, $\nu=-\delta b$ for fixed $a,b$ and put $A=|a|+|b|$. Dividing the absolute error by $G=\delta^2 N^2/q$ gives at most

```math
128 e^{3\delta A} A^2 \left(\frac{t}{N}\right)^3 \frac Nq.
```

This tends to zero when $\delta\to0$, $t/N\to1$ and $N/q\to0$. This application explains the need for $w^2$ in the finite theorem. The limit calculation here is outside the Lean statement.

## Proof map

Put $B=e^w$, $L=Bw$, $U=Bw^2$ and $m=4/q$. For a state $s$ and a fresh letter $i$, write $x(s,i)$ for the weighted sum of the two repeat indicators. Let $D(s)$ be the fresh-draw average of $e^x-1$, and $R(s)$ the average of $e^x-1-x$. These are the Lean names `D` and `R`. Here $R(s)$ denotes a remainder, distinct from the count $R_m(t)$.

1. [JointCov.lean](JointCov.lean) bounds the covariance of a weight $F$ and a statistic $D$ on $j$ draws. Suppose adding one letter changes $D$ by at most $l$. Suppose also that for every state of fewer than $j$ letters the average absolute difference of the new weight from a common reference is at most $b$ times the average new weight. Then $|\operatorname{Cov}(F,D)|\le 2jlb\,\mathbb E F$. The proof averages out one letter, proves both hypotheses survive averaging, and iterates.
2. [JointHit.lean](JointHit.lean) shows that a letter matches a given earlier letter in either modulus with probability at most $m$. The resulting change in $D$ is bounded by $2Lm$. For $R$, the difference between adding one earlier letter and using that letter alone vanishes unless the fresh draw hits both the inserted letter and the old state. Averaging the overlap yields $|\mathbb E R-jP|\le 3Uj^2m^2$.
3. [JointTilt.lean](JointTilt.lean) applies the covariance theorem with $F=e^{S_j}$ and $b=LjmB$. Write $Z_j=\mathbb E e^{S_j}$ and $y=Z_{j+1}/Z_j$. The covariance estimate bounds $|y-1-\mathbb E D|$ by $4BL^2j^2m^2$. The logarithm contributes at most $BL^2j^2m^2$ because $y\ge1/B$ and $|y-1|\le Ljm$.
4. [JointMoment.lean](JointMoment.lean) subtracts the exact expected increment of $S_j$. This leaves $\mathbb E R$ as the main term before the pair approximation. The three errors total at most $(5BL^2+3U)j^2m^2$. Summing over $0\le j<t$ and using $B\ge1$ gives the displayed bound. Only the identification of $P$ uses coprimality.

## Reproduce

After the [project setup](README.md#reproduce), run `lake env bash verify.sh`. For the focused check, build `JointMoment` and inspect its ten printed axiom lists.

```sh
lake build JointMoment
lake env lean -DwarningAsError=true JointMoment.lean
```

The [recorded run](joint-verification.log) compiled all eight modules in this dependency chain into an empty output directory using the installed pinned Mathlib. The combined audit reused the previous 101 axiom reports. All ten new reports list only `propext`, `Classical.choice` and `Quot.sound`.
