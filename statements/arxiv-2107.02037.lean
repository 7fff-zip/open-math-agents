import Mathlib

/-!
# The `2k`-th moment of Dirichlet `L`-functions at `1/2` over `𝔽_q[T]` (Yiasemides, Conjecture 1.1)

Source: Michael Yiasemides, *The Hybrid Euler-Hadamard Product Formula for Dirichlet `L`-functions
in `𝔽_q[T]`*, https://arxiv.org/abs/2107.02037 (v1 of 5 July 2021, the only arXiv version),
published in J. Théor. Nombres Bordeaux 36 (2024), 557–619. The published text has the same
Conjecture 1.1, Conjecture 1.4 (Splitting Conjecture) and Conjecture 1.6, with the same numbers.
`main` is Conjecture 1.1. The paper says its aim is to support this conjecture (arXiv v1 refers
to Conrey–Farmer, p. 887). It is the *conjecture for the `2k`-th moment of Dirichlet
`L`-functions* that the abstract says the splitting conjecture leads to.

**Setting** (arXiv v1, Section 2).
* `q` is a prime power, `𝒜 = 𝔽_q[T]`, `𝓜` is the set of monic polynomials and `𝒫` the set of
  monic primes. `|A| = q^{deg A}`. `q` is fixed and `deg R → ∞`. Proofs in the paper write
  `X, deg R →^{q,k} ∞`, and Andrade–Yiasemides (arXiv:1901.06295) state *the cardinality of the
  finite field is fixed*.
* Definition 2.1. A Dirichlet character of modulus `R ∈ 𝓜` is a `χ : 𝒜 → ℂ` with
  `χ(AB) = χ(A) χ(B)`, `χ(A) = χ(B)` when `A ≡ B (mod R)`, and `χ(A) = 0 ⇔ (A, R) ≠ 1`.
* `S ∣ R` is an *induced modulus* of `χ` if some character `χ₁` of modulus `S` has
  `χ(A) = χ₁(A)` for `(A, R) = 1` (and `χ(A) = 0` otherwise). `χ` is *primitive* if no induced
  modulus has degree `< deg R`. `ϕ*(R)` is the number of primitive characters of modulus `R`,
  and `∑*` is the sum over them. Corollary 2.3 gives `ϕ*(R) = ∑_{EF = R} μ(E) ϕ(F)`. The family is
  *all* primitive characters, even and odd together.
* Definition 2.4. `L(s, χ) = ∑_{A ∈ 𝓜} χ(A) |A|^{-s}` for `Re s > 1`. For non-trivial `χ` the
  paper shows `∑_{deg A < deg R} χ(A) = 0`, which gives `L(s, χ) = ∑_{A ∈ 𝓜, deg A < deg R} χ(A)
  |A|^{-s}`. This is a polynomial in `q^{-s}` and is the continuation used at `s = 1/2`.
* `d_k(A)` is the `k`-fold divisor function on `𝓜`. `G` is the Barnes `G`-function.

**Conjecture 1.1 (Yiasemides, following Conrey–Farmer).** For all non-negative integers `k`,
`(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k} ∼ f(k) a(k) ∏_{P ∣ R} (∑_{m ≥ 0} d_k(P^m)² / |P|^m)⁻¹
(deg R)^{k²}` as `deg R → ∞`. Here
`a(k) = ∏_{P ∈ 𝒫} (1 - 1/|P|)^{k²} ∑_{m ≥ 0} d_k(P^m)² / |P|^m` and
`f(k) = G²(k+1) / G(2k+1) = ∏_{i=0}^{k-1} i! / (i+k)!`.

**Status.** `k = 0` is trivial. The paper records `k = 1, 2` as theorems of Andrade and Yiasemides
(arXiv:1901.06295): the second moment `∼ (ϕ(R)/|R|) deg R` and the fourth moment
`∼ ((1 - q⁻¹)/12) ∏_{P ∣ R} (1 - |P|⁻¹)³ / (1 + |P|⁻¹) (deg R)⁴`, the latter for any `R`. These
agree with Conjecture 1.1: `a(1) = 1`, `a(2) = 1 - q⁻¹`, `f(1) = 1`, `f(2) = 1/12`, and the local
factors are `(1 - x)⁻¹` and `(1 + x)/(1 - x)³`. Every `k ≥ 3` is open. A brief literature search
found no later proof of any `k ≥ 3` for fixed `q`.

## Choice of target

The abstract names three conjectures. `main` formalizes Conjecture 1.1, the only one of the three
that is explicit, parameter-free and free of printed defects:
* Conjecture 1.6 (the moment of the Hadamard product `Z_X`) is false as printed. Theorem 1.7
  (proved, `k = 1`) gives `(1/ϕ*(R)) ∑* |Z_X(1/2, χ)|² ∼ (deg R / (e^γ X))
  ∏_{deg P > X, P ∣ R} (1 - 1/|P|)` for `X ≤ log_q deg R` (v1; the published JTNB version allows
  an even wider range, and the counterexample below works in both). Conjecture 1.6 omits the product.
  Take `R = ∏_{X < deg P ≤ 2X} P`. Then `log_q deg R ≈ 2X ≥ X`, and the product is
  `exp(-∑_{X<n≤2X} 1/n + o(1)) → 1/2` (computed: `0.502` for `q = 2, 3` at `X = 64`), so the two
  statements disagree. Conjecture 1.6 also gives no range for `X`. The published version says
  itself that the agreement *does not hold generally*.
* Conjecture 1.4 (Splitting) asserts `M_L ∼ M_P · M_Z` as `X, deg R → ∞` with
  `X ≤ log_q deg R`. Here `Z_X` is built from the zeros and a smooth weight `u`, and it equals
  `L / P_X` by Theorem 1.2. Together with Theorem 1.5 and the Hadamard moment, the Splitting
  Conjecture is a route to Conjecture 1.1. It is a statement about a factorization, not the final
  moment asymptotic, and it is not formalized here.

## Formalization notes

* `K` is a finite field with `q = Fintype.card K`. Any prime power is allowed, as in the paper.
  `K : Type` loses nothing, since every finite field is isomorphic to one in `Type`. `N` depends
  only on `K`, `k` and `ε`, so `q` is fixed and the limit is uniform over all monic `R`. That is
  the meaning of `∼` as `deg R → ∞`.
* `DirichletChar R = MulChar (AdjoinRoot R) ℂ`, the multiplicative characters of
  `K[X]/(R)`. `χ(A)` is `χ (AdjoinRoot.mk R A)`. Composing with `A ↦ A mod R` is a bijection from
  these to the characters of Definition 2.1. A `MulChar` is multiplicative with `χ 1 = 1` and
  vanishes exactly on non-units (so `χ(A) = 0 ↔ ¬ IsCoprime A R`, periodic mod `R`).
* `IsInducedModulus` and `IsPrimitive` copy the paper's definitions, with `S` monic. For `S = 1`,
  `K[X]/(1)` is the zero ring and its only character is `1`. So `1` is an induced modulus exactly
  when `χ` is principal, and the principal character is not primitive once `deg R ≥ 1`.
* `phiStar R = Nat.card {χ // IsPrimitive χ}`. `moment k R` is
  `(∑ᶠ over primitive χ of ‖Lhalf χ‖^{2k}) / phiStar R`. For monic `R` the set of characters is
  finite, so the `finsum` is a genuine finite sum.
* `Lhalf χ = ∑_{n < deg R} ∑_{A ∈ 𝓜, deg A = n} χ(A) / (√q)^n`, the paper's polynomial at
  `s = 1/2`, since `|A|^{1/2} = (√q)^{deg A}`. Since `∑_{A ∈ 𝓜, deg A = n} χ(A) = 0` for every
  `n ≥ deg R` and `χ ≠ 1`, the degree-grouped partial sums of the Dirichlet series at `s = 1/2`
  stabilize at `Lhalf χ` for primitive `χ`. A `tsum` over all monic `A` is avoided because it does
  not converge absolutely at `s = 1/2`. Even primitive characters keep their trivial zero at
  `q^{-s} = 1`, exactly as in the paper.
* `d_k(P^m) = Nat.multichoose k m`. The monic divisors of `P^m` are the `P^e`, so `d_k(P^m)` is the
  number of `(e_1, …, e_k) ∈ ℕ^k` with `∑ e_i = m`, which is `multichoose k m`. This equals
  `C(m + k - 1, k - 1)` for `k ≥ 1`, and `d_0(P^m) = [m = 0]`. `Nat.multichoose` avoids the
  truncated-subtraction junk of `Nat.choose (m + k - 1) (k - 1)` at `k = 0`.
* `localSum k x = ∑' m, d_k(P^m)² x^m`, used at `x = |P|⁻¹ ∈ (0, 1/2]`. It is summable for
  `0 ≤ x < 1` and `≥ 1`, so the inverses in `mainTerm` are genuine.
* `aConst K k = ∏' P` over the subtype of monic irreducible `P`. The factor `g_k(x) =
  (1 - x)^{k²} localSum k x` satisfies `|g_k(x) - 1| ≤ C_k x²` on `[0, 1/2]`, and
  `∑_P |P|⁻² < ∞`. Hence the product is `Multipliable` and `aConst K k > 0`, so the
  `tprod` is not Mathlib's junk value `1`.
* `fConst k = ∏_{i<k} i!/(i+k)!`. Mathlib has no Barnes `G`-function, so the paper's own product
  form of `f(k)` is used; by the recurrence `G(n+1) = (n-1)! G(n)`, `G²(k+1)/G(2k+1) =
  ∏_{i<k} i!/(i+k)!` is an exact identity for all `k : ℕ`.
* `primeDivisors R` is the set of distinct monic irreducible divisors of `R`, so the
  finite product is `∏_{P ∣ R}`.
* `∼` is written as `|moment k R - mainTerm k R| ≤ ε · mainTerm k R`. `mainTerm k R > 0` for
  `deg R ≥ 1`, so this is `|moment / mainTerm - 1| ≤ ε`.
* The hypothesis `0 < phiStar R` matters only when the average is `0/0`. By Corollary 2.3, `ϕ*`
  is multiplicative with `ϕ*(P) = |P| - 2` and `ϕ*(P^e) = |P|^{e-2}(|P| - 1)²` for `e ≥ 2`. So
  `ϕ*(R) = 0` iff `q = 2` and `T` or `T + 1` divides `R` exactly once (e.g. `ϕ*(T) = 0` over
  `𝔽_2`). For these `R` the paper's average is undefined, and `main` says nothing about them. For
  `q ≥ 3` the hypothesis holds for every `R` of degree `≥ 1`. For every `n ≥ 2` there is a monic
  `R` of degree `n` with `ϕ*(R) > 0`, so `main` is not vacuous.
* `k : ℕ` matches *for all non-negative integers `k`*; the case `k = 0` holds trivially (both sides
  equal `1`).
-/

namespace OMA.S_arxiv_2107_02037

open Polynomial

open scoped Classical

/-- The monic polynomials of degree `m` over the finite field `K`. -/
noncomputable def monicOfDegree (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin m → K => X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

/-- A Dirichlet character of modulus `R`: a multiplicative character of `𝔽_q[T]/(R)`, so
`χ(A) = χ (A mod R)` is multiplicative, `R`-periodic, and `0` exactly when `(A, R) ≠ 1`. -/
abbrev DirichletChar {K : Type} [Field K] (R : K[X]) : Type :=
  MulChar (AdjoinRoot R) ℂ

/-- `S` is an induced modulus of `χ` (modulus `R`): `S ∣ R` and some character `χ₁` of modulus
`S` agrees with `χ` on every `A` coprime to `R`. -/
def IsInducedModulus {K : Type} [Field K] {R : K[X]} (χ : DirichletChar R) (S : K[X]) : Prop :=
  S ∣ R ∧ ∃ χ₁ : DirichletChar S, ∀ A : K[X], IsCoprime A R →
    χ (AdjoinRoot.mk R A) = χ₁ (AdjoinRoot.mk S A)

/-- `χ` is primitive: it has no induced modulus `S ∈ 𝓜` with `deg S < deg R`. -/
def IsPrimitive {K : Type} [Field K] {R : K[X]} (χ : DirichletChar R) : Prop :=
  ¬ ∃ S : K[X], S.Monic ∧ S.natDegree < R.natDegree ∧ IsInducedModulus χ S

/-- `ϕ*(R)`, the number of primitive characters of modulus `R`. -/
noncomputable def phiStar {K : Type} [Field K] (R : K[X]) : ℕ :=
  Nat.card {χ : DirichletChar R // IsPrimitive χ}

/-- `L(1/2, χ) = ∑_{A ∈ 𝓜, deg A < deg R} χ(A) |A|^{-1/2}` with `|A|^{1/2} = (√q)^{deg A}`. -/
noncomputable def Lhalf {K : Type} [Field K] [Fintype K] {R : K[X]} (χ : DirichletChar R) : ℂ :=
  ∑ n ∈ Finset.range R.natDegree, ∑ A ∈ monicOfDegree K n,
    χ (AdjoinRoot.mk R A) / (Real.sqrt (Fintype.card K) : ℂ) ^ n

/-- `(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k}`. -/
noncomputable def moment {K : Type} [Field K] [Fintype K] (k : ℕ) (R : K[X]) : ℝ :=
  (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), ‖Lhalf χ‖ ^ (2 * k)) / (phiStar R : ℝ)

/-- `|P| = q^{deg P}`. -/
noncomputable def absVal {K : Type} [Field K] [Fintype K] (P : K[X]) : ℝ :=
  (Fintype.card K : ℝ) ^ P.natDegree

/-- `∑_{m ≥ 0} d_k(P^m)² x^m`, where `d_k(P^m) = Nat.multichoose k m` is the number of
`(e_1, …, e_k) ∈ ℕ^k` with `e_1 + ⋯ + e_k = m`; it is used with `x = |P|⁻¹`. -/
noncomputable def localSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (Nat.multichoose k m : ℝ) ^ 2 * x ^ m

/-- `a(k) = ∏_{P ∈ 𝒫} (1 - |P|⁻¹)^{k²} ∑_{m ≥ 0} d_k(P^m)² |P|^{-m}`, over the monic
irreducible `P`. -/
noncomputable def aConst (K : Type) [Field K] [Fintype K] (k : ℕ) : ℝ :=
  ∏' P : {P : K[X] // P.Monic ∧ Irreducible P},
    (1 - (absVal P.1)⁻¹) ^ (k ^ 2) * localSum k (absVal P.1)⁻¹

/-- `f(k) = G(k+1)² / G(2k+1) = ∏_{i=0}^{k-1} i! / (i+k)!`. -/
noncomputable def fConst (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (i.factorial : ℝ) / ((i + k).factorial : ℝ)

/-- The monic irreducible divisors of `R`. -/
noncomputable def primeDivisors {K : Type} [Field K] (R : K[X]) : Finset K[X] :=
  (UniqueFactorizationMonoid.normalizedFactors R).toFinset

/-- `f(k) a(k) ∏_{P ∣ R} (∑_{m ≥ 0} d_k(P^m)² |P|^{-m})⁻¹ (deg R)^{k²}`. -/
noncomputable def mainTerm {K : Type} [Field K] [Fintype K] (k : ℕ) (R : K[X]) : ℝ :=
  fConst k * aConst K k * (∏ P ∈ primeDivisors R, (localSum k (absVal P)⁻¹)⁻¹) *
    (R.natDegree : ℝ) ^ (k ^ 2)

/-- Conjecture 1.1 of Yiasemides (arXiv:2107.02037). Fix `𝔽_q` and an integer `k ≥ 0`. As
`deg R → ∞` over monic `R ∈ 𝔽_q[T]` that have primitive characters,
`(1/ϕ*(R)) ∑*_{χ mod R} |L(1/2, χ)|^{2k} ∼ f(k) a(k) ∏_{P ∣ R} (∑_m d_k(P^m)² |P|^{-m})⁻¹
(deg R)^{k²}`. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
        |moment k R - mainTerm k R| ≤ ε * mainTerm k R := by
  sorry

end OMA.S_arxiv_2107_02037
