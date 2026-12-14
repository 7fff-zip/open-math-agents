# Certified Interval for the One-Way BB84 Error Threshold

**Certified interval:**
$$p^* \in \left[\frac{6567}{50000},\; \frac{146446609407}{1000000000000}\right] = [0.13134,\; 0.146446609407].$$

Based on xor2k [#285306](https://github.com/lefttosolve2/open-math-agents/pull/285306), Apache-2.0. The source program has SHA-256 `f5fb3c13e4a68d41a6a8ddda2371f685c0db6d5ccbf45b4e0caebc3a093189af`.

The new lower endpoint is 0.13134 in place of 0.1313. I reduce the heuristic partition margin from 5 × 10⁻⁷ to 2 × 10⁻⁷, keeping the same preprocessing channel. The local interval audit used 130 subintervals plus the upper half. It found a uniform overlap gap above 7.9 × 10⁻⁸. The partition is a proposal only. The coverage, all sector inequalities and the finite repetition margin are checked again on every run. The finer rational upper endpoint simply rounds the same cloning bound more closely.

The following derivation and implementation are adapted from #285306.

## 1. Setup and Reduction to Bell-Diagonal States

By the symmetrization and de Finetti reduction of Renner, Gisin, and Kraus (2005), for symmetric BB84 with bit- and phase-error rate $p \in (0, 1/2)$, the worst-case asymptotic one-way secret key rate is $r(p) = \inf_{y \in [0, p]} r(q(p, y))$, where the admissible Bell-diagonal states $\rho_{q(p, y)}$ have Pauli weights
$$q_I = 1 - 2p + y, \qquad q_X = p - y, \qquad q_Z = p - y, \qquad q_Y = y, \qquad y \in [0, p],$$
and
$$r(q) = \lim_{n \to \infty} \frac{1}{n} \sup_{V, U} \bigl[ H(V \mid U E^n) - H(V \mid U Y^n) \bigr].$$

When Alice and Bob measure a single copy of $\rho_q$ in the $Z$-basis (obtaining $X, Y \in \{0, 1\}$ with $F := X \oplus Y \sim \mathrm{Bern}(p)$ independent of uniform $X$), Eve's purification $E$ is unitarily equivalent to a classical flag register holding $F \in \{0, 1\}$ together with a qubit in the pure state $|\phi_F^{(X)}\rangle$:
$$|\phi_f^{(0)}\rangle = \sqrt{\frac{1 + c_f}{2}}\,|0\rangle + \sqrt{\frac{1 - c_f}{2}}\,|1\rangle, \qquad |\phi_f^{(1)}\rangle = Z\,|\phi_f^{(0)}\rangle = \sqrt{\frac{1 + c_f}{2}}\,|0\rangle - \sqrt{\frac{1 - c_f}{2}}\,|1\rangle,$$
with overlaps
$$c_0(y) = \frac{q_I - q_Z}{q_I + q_Z} = \frac{1 - 3p + 2y}{1 - p}, \qquad c_1(y) = \frac{q_X - q_Y}{q_X + q_Y} = \frac{p - 2y}{p}.$$

---

## 2. Explicit Lower-Bound Protocol ($p^* \ge 6567/50000$)

### 2.1 Inner 8-qubit correlated preprocessing block

Fix $m = 8$, rational mixture weights $w = \left(\frac{1}{6}, \frac{2}{3}, \frac{1}{6}\right)$, and rational flip probabilities
$$q = \left(\frac{2326}{10000},\; \frac{4470}{10000},\; \frac{6613}{10000}\right).$$
Define the correlated noise distribution $P_0(N^8)$ on $\{0, 1\}^8$ as the 3-component mixture of product Bernoulli distributions:
$$P_0(n^8) = \sum_{t=1}^3 w_t\, q_t^{|n^8|} (1 - q_t)^{8 - |n^8|}, \qquad P_1(n^8) = P_0(\bar{n}^8),$$
where $\bar{n}^8 = n^8 \oplus 1^8$. Given her 8 raw key bits $X^8 \in \{0, 1\}^8$, Alice applies the explicit one-way classical channel $P(V_1, U_1 \mid X^8)$ outputting $V_1 \in \{0, 1\}$ and $U_1 \in \{0, 1\}^8$ with
$$P(V_1 = v, U_1 = u \mid X^8 = x) = \frac{1}{2} P_v(x \oplus u).$$
This is a valid stochastic channel since $\sum_{v \in \{0,1\}} \sum_{u \in \{0,1\}^8} \frac{1}{2} P_v(x \oplus u) = 1$ for every $x \in \{0, 1\}^8$. By uniformity of $X^8$, $(V_1, U_1)$ is uniform on $\{0,1\} \times \{0,1\}^8$ and $V_1 \perp U_1$. Conditioned on $U_1 = u$ and $V_1 = v$, we have $X^8 \oplus u \sim P_v$, so:

1. **Bob's conditional distributions** (on $Y^8 \oplus u$) are $B_0, B_1$ with Hamming-weight probabilities
   $$B_0(|y| = u) = \binom{8}{u} \sum_{t=1}^3 w_t\, p_{e,t}^u (1 - p_{e,t})^{8 - u}, \qquad B_1(|y| = u) = B_0(|y| = 8 - u),$$
   where $p_{e,t} = p(1 - q_t) + (1 - p) q_t$. The classical Bhattacharyya coefficient is
   $$Z_{\mathrm{Bob}}(p) = \sum_{y^8 \in \{0,1\}^8} \sqrt{B_0(y^8) B_1(y^8)} = \sum_{u=0}^8 \sqrt{B_0(|y|=u)\, B_1(|y|=u)}.$$

2. **Eve's conditional states** (given $U_1 = u$ and $V_1 = v$) are block-diagonal in $F^8$:
   $$\rho_v = \sum_{f^8 \in \{0,1\}^8} p^{|f^8|}(1-p)^{8-|f^8|}\, |f^8\rangle\langle f^8| \otimes \rho_{v, f^8},$$
   where, for a flag string $f^8$ of weight $k = |f^8|$ (up to qubit permutation, $m_0 = 8 - k$ qubits with overlap $c_0$ and $m_1 = k$ qubits with overlap $c_1$),
   $$\rho_{0, f^8} = \sum_{t=1}^3 w_t\, \sigma_{c_0}(q_t)^{\otimes m_0} \otimes \sigma_{c_1}(q_t)^{\otimes m_1}, \qquad \rho_{1, f^8} = Z^{\otimes 8} \rho_{0, f^8} Z^{\otimes 8},$$
   with $\sigma_c(q) = \begin{pmatrix} \frac{1+c}{2} & \frac{(1-2q)\sqrt{1-c^2}}{2} \\ \frac{(1-2q)\sqrt{1-c^2}}{2} & \frac{1-c}{2} \end{pmatrix}$.

### 2.2 Outer $M$-block repetition code and finite-$M$ lower bound on $r(q)$

Apply an explicit outer $M$-block repetition code to $M$ i.i.d. copies of the inner 8-qubit block ($n = 8M$ qubits total): Alice keeps $V = V_1 \in \{0, 1\}$ and announces $U = (U_1, \dots, U_M, V_1 \oplus V_2, \dots, V_1 \oplus V_M)$. By superadditivity of the optimal rate over block length, for every integer $M \ge 1$,
$$r(q) \ge \frac{1}{8 M}\Bigl[ H(V \mid U E^{8M}) - H(V \mid U Y^{8M}) \Bigr].$$

**Bob upper bound (elementary, for every $M \ge 1$).** Using $h_2(t) \le 2\sqrt{t(1-t)}$ for all $t \in [0, 1]$:
$$H(V \mid U Y^{8M}) = \sum_{\mathbf{y}} \frac{B_0^{\otimes M}(\mathbf{y}) + B_1^{\otimes M}(\mathbf{y})}{2}\, h_2\!\left(\frac{B_0^{\otimes M}(\mathbf{y})}{B_0^{\otimes M}(\mathbf{y}) + B_1^{\otimes M}(\mathbf{y})}\right) \le \sum_{\mathbf{y}} \sqrt{B_0^{\otimes M}(\mathbf{y}) B_1^{\otimes M}(\mathbf{y})} = Z_{\mathrm{Bob}}(p)^M.$$

**Eve lower bound (elementary finite-$M$ chain).**
1. By Audenaert (2014, *Quantum Skew Divergence*, J. Math. Phys. 55, 112202, Theorem 14), for any equiprobable binary ensemble $\{(\frac{1}{2}, \tau_0), (\frac{1}{2}, \tau_1)\}$, $\chi \le T(\tau_0, \tau_1) = \frac{1}{2}\|\tau_0 - \tau_1\|_1$, so
   $$H(V \mid U E^{8M}) = 1 - \chi\!\left(\left\{\tfrac{1}{2}, \rho_0^{\otimes M}\right\}, \left\{\tfrac{1}{2}, \rho_1^{\otimes M}\right\}\right) \ge 1 - T\!\left(\rho_0^{\otimes M}, \rho_1^{\otimes M}\right).$$

2. **Nussbaum–Szkoła (2009) finite-$M$ lemma.** Let $\rho_0 = \sum_a \lambda_a |u_a\rangle\langle u_a|$ and $\rho_1 = Z^{\otimes 8}\rho_0 Z^{\otimes 8} = \sum_b \lambda_b |v_b\rangle\langle v_b|$ with $|v_b\rangle = Z^{\otimes 8}|u_b\rangle$. Define the classical distributions $P(a, b) = \lambda_a |\langle u_a | v_b \rangle|^2$ and $Q(a, b) = \lambda_b |\langle u_a | v_b \rangle|^2$, which satisfy $P(b, a) = Q(a, b)$ and $\sum_{a,b}\sqrt{P(a,b)Q(a,b)} = \operatorname{Tr}(\sqrt{\rho_0}\sqrt{\rho_1}) =: Q_{1/2}(\rho_0, \rho_1)$. For the Helstrom projectors $\Pi_0 + \Pi_1 = I$ on $(\mathcal{H}_E^{\otimes 8})^{\otimes M}$,
   $$1 - T(\rho_0^{\otimes M}, \rho_1^{\otimes M}) = \operatorname{Tr}(\rho_0^{\otimes M}\Pi_0) + \operatorname{Tr}(\rho_1^{\otimes M}\Pi_1) = \sum_{\mathbf{a}, \mathbf{b}} \left(\lambda_{\mathbf{a}} |\langle v_{\mathbf{b}} | \Pi_0 | u_{\mathbf{a}} \rangle|^2 + \lambda_{\mathbf{b}} |\langle v_{\mathbf{b}} | \Pi_1 | u_{\mathbf{a}} \rangle|^2\right)$$
   $$\ge \frac{1}{2}\sum_{\mathbf{a}, \mathbf{b}} \min(\lambda_{\mathbf{a}}, \lambda_{\mathbf{b}})\, |\langle v_{\mathbf{b}} | (\Pi_0 + \Pi_1) | u_{\mathbf{a}} \rangle|^2 = \frac{1}{2}\sum_{\mathbf{a}, \mathbf{b}} \min\!\left(P^{\otimes M}(\mathbf{a}, \mathbf{b}),\, Q^{\otimes M}(\mathbf{a}, \mathbf{b})\right).$$

3. **Exponential tilt, Jensen's inequality, and uniform variance bound.** Define $R(a, b) := \sqrt{P(a, b) Q(a, b)} / Q_{1/2}$ and $L(a, b) := \ln(P(a, b) / Q(a, b)) = \ln(\lambda_a / \lambda_b)$ on the finite support $\mathcal{S} = \{(a, b) : \lambda_a > 0, \lambda_b > 0, \langle u_a | v_b \rangle \neq 0\}$. Since $R(b, a) = R(a, b)$ and $L(b, a) = -L(a, b)$, we have $\mathbb{E}_R[L] = 0$, and for i.i.d. draws $(a_i, b_i) \sim R$ with $S_M = \sum_{i=1}^M L(a_i, b_i)$,
   $$\sum_{\mathbf{a}, \mathbf{b}} \min\!\left(P^{\otimes M}, Q^{\otimes M}\right) = Q_{1/2}^M\, \mathbb{E}_{R^{\otimes M}}\!\left[e^{-\frac{1}{2}|S_M|}\right] \ge Q_{1/2}^M \exp\!\left(-\frac{1}{2}\mathbb{E}[|S_M|]\right) \ge Q_{1/2}^M \exp\!\left(-\frac{1}{2}\sigma_L\sqrt{M}\right),$$
   by convexity of $t \mapsto e^{-t/2}$ (Jensen) and Cauchy–Schwarz $\mathbb{E}[|S_M|] \le \sqrt{M}\,\sigma_L$, where $\sigma_L^2 = \mathbb{E}_R[L^2]$.

   **Uniform upper bound on $\sigma_L^2$:** For any $\lambda_a, \lambda_b > 0$, let $t = \min(\lambda_a, \lambda_b) / \max(\lambda_a, \lambda_b) \in (0, 1]$ and $u = -\frac{1}{2}\ln t \ge 0$. Since $\sqrt{t}(\ln t)^2 = 4 u^2 e^{-u} \le 16 e^{-2}$ for all $u \ge 0$,
   $$\sigma_L^2 = \frac{1}{Q_{1/2}}\sum_{(a,b)\in\mathcal{S}} \sqrt{\lambda_a \lambda_b}\,|\langle u_a|v_b\rangle|^2 \left(\ln\frac{\lambda_a}{\lambda_b}\right)^2 \le \frac{16}{e^2 Q_{1/2}}\sum_{a,b} (\lambda_a + \lambda_b)|\langle u_a|v_b\rangle|^2 = \frac{32}{e^2 Q_{1/2}}.$$

Consequently, if $Q_{1/2}(p, y) \ge Q_{\min} > Z_{\mathrm{Bob}}(p)$ uniformly for all $y \in [0, p]$, then setting $\bar{\sigma} = \sqrt{32 / (e^2 Q_{\min})}$ and choosing a single explicit finite integer $M_0$ (independent of $y$) satisfying
$$M_0 \ln\!\left(\frac{Q_{\min}}{Z_{\mathrm{Bob}}(p)}\right) > \frac{1}{2}\bar{\sigma}\sqrt{M_0} + \ln 2,$$
we obtain the uniform strictly positive bound
$$r(p) = \inf_{y \in [0, p]} r(q(p, y)) \ge \frac{1}{8 M_0}\left(\frac{1}{2} Q_{\min}^{M_0} e^{-\frac{1}{2}\bar{\sigma}\sqrt{M_0}} - Z_{\mathrm{Bob}}(p)^{M_0}\right) > 0,$$
which proves $p^* \ge p$.

---

## 3. Exact Schur–Weyl Evaluation and Interval Certification

### 3.1 Schur–Weyl polynomial representation

For each weight $k \in \{0, \dots, 8\}$, $\sigma_{c_0}(q_t)^{\otimes (8-k)}$ commutes with $S_{8-k}$ and decomposes via Schur–Weyl duality into spin-$j_0$ sectors ($j_0 = \frac{m_0}{2} - k_0$, $0 \le k_0 \le \lfloor m_0/2 \rfloor$, multiplicity $\mu(m_0, k_0) = \binom{m_0}{k_0}\frac{2j_0 + 1}{m_0 - k_0 + 1}$) on which $\sigma^{\otimes m_0}$ acts as $(\det \sigma)^{k_0} \pi_{j_0}(\sigma)$, and similarly for the $m_1 = k$ qubits of overlap $c_1$. On the symmetric subspace $\mathrm{Sym}^{2j}(\mathbb{C}^2)$ with orthonormal Dicke basis $|j, r\rangle$ ($0 \le r \le 2j$), for any $2 \times 2$ matrix $\sigma = \begin{pmatrix} \alpha & \beta \\ \beta & \gamma \end{pmatrix}$, the matrix entries are given by the exact finite polynomial
$$\bigl(\pi_j(\sigma)\bigr)_{r, s} = \sqrt{r!\,(2j-r)!\,s!\,(2j-s)!} \sum_{t = \max(0, r+s-2j)}^{\min(r, s)} \frac{\alpha^{2j-r-s+t}\,\beta^{r+s-2t}\,\gamma^t}{t!\,(r-t)!\,(s-t)!\,(2j-r-s+t)!}.$$
Thus each block $M_0(k, k_0, k_1)$ is constructed directly in `mpmath.iv` without any approximate diagonalization. On each sector, $Z^{\otimes 8}$ acts diagonally with entries $s_i \in \{+1, -1\}$.

### 3.2 CPTP monotonicity across $y \in [0, p]$

1. **Sign invariance:** Since $X \sigma_c(q) X = \sigma_{-c}(q)$ and $X(Z \sigma_c(q) Z)X = Z \sigma_{-c}(q) Z$, unitary invariance gives $Q_{1/2}(c_0, c_1) = Q_{1/2}(|c_0|, |c_1|)$.
2. **Monotonicity in $|c|$:** For any $0 \le \tilde{c} \le c \le 1$ (with $c > 0$ and $\gamma = \tilde{c}/c \in [0, 1]$), the map $V: \mathbb{C}^2 \to \mathbb{C}^2 \otimes \mathbb{C}^2$ defined by $V|\phi_{\tilde{c}}^{(b)}\rangle = |\phi_c^{(b)}\rangle \otimes |e_b\rangle$ (where $|e_b\rangle = \sqrt{\frac{1+\gamma}{2}}|0\rangle + (-1)^b\sqrt{\frac{1-\gamma}{2}}|1\rangle$) preserves inner products ($\langle \phi_{\tilde{c}}^{(0)} | \phi_{\tilde{c}}^{(1)} \rangle = \tilde{c} = c \gamma = \langle \phi_c^{(0)} | \phi_c^{(1)} \rangle \langle e_0 | e_1 \rangle$) and hence extends to an isometry. Tracing out the ancilla yields a CPTP map $\mathcal{E}_{\tilde{c} \to c}$ mapping $\sigma_{\tilde{c}}(q) \mapsto \sigma_c(q)$ for every $q \in [0, 1]$. By the data-processing inequality for $Q_{1/2}$ (Lieb 1973; Audenaert et al. 2008), $Q_{1/2}(|c_0|, |c_1|)$ is non-decreasing in both $|c_0|$ and $|c_1|$.
3. **Reduction to finitely many exact points:**
   - On $[p/2, p]$, both $|c_0(y)| = c_0(y)$ and $|c_1(y)| = -c_1(y)$ are increasing, so $Q_{1/2}(p, y) \ge Q_{1/2}(c_0(p/2), 0)$ for all $y \in [p/2, p]$.
   - On any subinterval $[y_{\mathrm{lo}}, y_{\mathrm{hi}}] \subseteq [0, p/2]$, $c_0(y) \ge c_0(y_{\mathrm{lo}}) \ge 0$ and $c_1(y) \ge c_1(y_{\mathrm{hi}}) \ge 0$, so $Q_{1/2}(p, y) \ge Q_{1/2}(c_0(y_{\mathrm{lo}}), c_1(y_{\mathrm{hi}}))$.

### 3.3 Powers–Størmer sector lower bound in `mpmath.iv`

For each block matrix $M_0$ (of dimension $d \le 25$), `run.py` proposes a real factor $F \in \mathbb{R}^{d \times r}$ from float64 eigendecomposition, promotes $F$ to exact point intervals in `mpmath.iv`, and forms $S_0 := F F^T$ in `mpmath.iv` (mathematically guaranteed symmetric PSD). By the Powers–Størmer inequality (1970, CMP 16, 1–33, Lemma 4.1),
$$\|\sqrt{M_0} - S_0\|_F^2 \le \|M_0 - S_0^2\|_1 \le \sqrt{d}\,\|M_0 - S_0^2\|_F.$$
Since $Z$ is unitary ($Z^2 = I$), Cauchy–Schwarz yields the rigorous interval lower bound
$$\operatorname{Tr}(\sqrt{M_0} Z \sqrt{M_0} Z) \ge \operatorname{Tr}(S_0 Z S_0 Z) - \bigl(\|S_0\|_F + \sqrt{\operatorname{Tr}(M_0)}\bigr)\bigl(\sqrt{d}\,\|M_0 - S_0^2\|_F\bigr)^{1/2}.$$
Because every sector contributes $\ge 0$ to $Q_{1/2}$, omitting sectors with $p_k < 10^{-6}$ preserves the lower bound.

---

## 4. Explicit Upper-Bound Attack ($p^* \le 146446609407/1000000000000$)

Following Moroder, Curty, and Lütkenhaus (PRA 74, 052301, 2006), if an admissible Bell-diagonal state $\rho_q$ at error rate $p$ admits a symmetric extension $\rho_{A B_1 B_2}$ (i.e., $\rho_{A B_1 B_2} \succeq 0$, $\operatorname{Tr}(\rho_{A B_1 B_2}) = 1$, $\mathrm{SWAP}_{B_1 B_2} \rho_{A B_1 B_2} \mathrm{SWAP}_{B_1 B_2} = \rho_{A B_1 B_2}$, and $\operatorname{Tr}_{B_2}(\rho_{A B_1 B_2}) = \rho_q$), then Eve can hold a purification of $\rho_{A B_1 B_2}$ containing $B_2$, giving Eve a copy isomorphic to Bob's system $B_1$, so $H(V \mid U E^n) \le H(V \mid U Y^n)$ for every one-way protocol and $r(q) = 0$.

In `run.py`, we construct the explicit rank-2 state $\rho_{A B_1 B_2}^* = |c_0\rangle\langle c_0| + |c_1\rangle\langle c_1|$ obtained by applying the $X$-$Z$ plane rotation $U^* \otimes U \otimes U$ ($U = R_X(\pi/2) = (I - iX)/\sqrt{2}$) to the 1-to-2 phase-covariant cloner vectors
$$|v_0\rangle = \frac{1}{2}|000\rangle + \frac{1}{2\sqrt{2}}(|101\rangle + |110\rangle), \qquad |v_1\rangle = \frac{1}{2}|111\rangle + \frac{1}{2\sqrt{2}}(|001\rangle + |010\rangle).$$
We verify in 30-digit `mpmath.iv` that $\rho_{A B_1 B_2}^* \succeq 0$ (sum of two rank-1 outer products), $\operatorname{Tr}(\rho_{A B_1 B_2}^*) = 1$, $\mathrm{SWAP}_{B_1 B_2} \rho_{A B_1 B_2}^* \mathrm{SWAP}_{B_1 B_2} = \rho_{A B_1 B_2}^*$, and $\operatorname{Tr}_{B_2}(\rho_{A B_1 B_2}^*)$ is exact Bell-diagonal with
$$q_I = \frac{3 + 2\sqrt{2}}{8}, \qquad q_X = q_Z = \frac{1}{8}, \qquad q_Y = \frac{3 - 2\sqrt{2}}{8},$$
giving $p_Z = p_X = p_{\mathrm{clone}} = \frac{2 - \sqrt{2}}{4} < \frac{146446609407}{1000000000000}$ (also verified by exact integer inequality $(2 \cdot 10^7 - 4 \cdot 1464467)^2 < 2 \cdot (10^7)^2$). For every $p \in [u, 1/2]$, setting $t = \frac{p - p_{\mathrm{clone}}}{1/2 - p_{\mathrm{clone}}} \in (0, 1]$, the convex mixture $(1 - t)\rho_{A B_1 B_2}^* + t (I_8 / 8)$ is an explicit symmetric extension of an admissible Bell-diagonal state at error rate $p$, proving $r(p) = 0$ for all $p \ge u$, and hence $p^* \le u = \frac{146446609407}{1000000000000}$.

---

## 5. Reproduction

Run `python3 -I run.py` (requires only Python stdlib, `numpy`, and `mpmath`). Progress is written to `stderr`, and the final line on `stdout` is:
```json
{"interval": ["6567/50000", "146446609407/1000000000000"]}
```
