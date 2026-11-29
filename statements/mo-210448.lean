import Mathlib

/-!
# Need explicit formula for certain `q`-numbers involving gcd's

Source: https://mathoverflow.net/questions/210448
Credit: @Aryan-Poonacha

The question. A vector space has basis `e_n` (`n ≥ 0`) and scalar product
`⟨e_m, e_n⟩ = q ^ gcd(m, n)`, with the convention `gcd(0, n) = n` for all `n ≥ 0` (so
`⟨e_0, e_0⟩ = q ^ 0 = 1`, as the asker confirms in the comments). The asker wants a maximally
explicit expression for an orthogonal basis `o_n` (`n ≥ 0`), norms not mattering, computed under
the assumption that the transformation is triangular: `o_n` only involves the `e_k` with `k ≤ n`.

Reading. The asker computes symbolically in `q` (with MAPLE), so `q` is an indeterminate and the
scalars form the field `ℚ(q)`, here `RatFunc ℚ`; the answer on the source page (answer 516186)
works over the same field. The space is `ℕ →₀ ℚ(q)`, the finite combinations of the `e_n`, and the
scalar product is the bilinear extension of `⟨e_m, e_n⟩ = q ^ gcd(m, n)`. Lean's `Nat.gcd 0 n = n`
is the convention of the question.

The question asks what the orthogonal basis is, so the statement gives the explicit answer from
the source page and asserts that it is one: answer 516186 defines, with `μ` the Möbius function,
`M(x) = ∑_{1 ≤ i ≤ x} μ(i)` the Mertens function, `D_n = ∑_{d ∣ n} μ(n/d) q ^ d`,
`Φ(m) = ∑_{i=1}^{m} D_i` and `c_n = D_n / (Φ(n-1) - 1)`,
`o_0 = e_0` and, for `n ≥ 1`,
`o_n = ∑_{d ∣ n} μ(n/d) e_d - c_n (∑_{k=1}^{n-1} M(⌊(n-1)/k⌋) e_k - e_0)`.
The theorem says that these vectors are pairwise orthogonal, that they are triangular with
coefficient `1` at `e_n` (so they are the Gram-Schmidt vectors of `e_0, e_1, ...`, the
triangular basis the asker computed up to scaling), and that they form a basis of the space.
-/

namespace OMA.S_mo_210448

/-- The field of scalars `ℚ(q)`, with `q` an indeterminate. -/
abbrev K : Type := RatFunc ℚ

/-- The indeterminate `q`. -/
noncomputable abbrev q : K := RatFunc.X

/-- The basis vector `e_n` of the space `ℕ →₀ K`. -/
noncomputable def e (n : ℕ) : ℕ →₀ K := Finsupp.single n 1

/-- The scalar product: the bilinear extension of `⟨e_m, e_n⟩ = q ^ gcd(m, n)`. -/
noncomputable def ip (v w : ℕ →₀ K) : K :=
  v.sum fun m a => w.sum fun n b => a * b * q ^ Nat.gcd m n

/-- The Mertens function `M(x) = ∑_{1 ≤ i ≤ x} μ(i)`. -/
def mertens (x : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 x, ArithmeticFunction.moebius i

/-- `D_n = ∑_{d ∣ n} μ(n/d) q ^ d`. -/
noncomputable def D (n : ℕ) : K :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) * q ^ d

/-- `Φ(m) = ∑_{i=1}^{m} D_i`. -/
noncomputable def Phi (m : ℕ) : K :=
  ∑ i ∈ Finset.Icc 1 m, D i

/-- `c_n = D_n / (Φ(n-1) - 1)`. -/
noncomputable def c (n : ℕ) : K :=
  D n / (Phi (n - 1) - 1)

/-- The vectors of answer 516186: `o_0 = e_0` and, for `n ≥ 1`,
`o_n = ∑_{d ∣ n} μ(n/d) e_d - c_n (∑_{k=1}^{n-1} M(⌊(n-1)/k⌋) e_k - e_0)`. -/
noncomputable def o (n : ℕ) : ℕ →₀ K :=
  if n = 0 then e 0 else
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : K) • e d) -
      c n • ((∑ k ∈ Finset.Icc 1 (n - 1), (mertens ((n - 1) / k) : K) • e k) - e 0)

/-- The vectors `o_n` are pairwise orthogonal, `o_n` has coefficient `1` at `e_n` and `0` at
every `e_k` with `k > n`, and the `o_n` form a basis of the space. -/
theorem main :
    (∀ m n : ℕ, m ≠ n → ip (o m) (o n) = 0) ∧
      (∀ n : ℕ, o n n = 1 ∧ ∀ k : ℕ, n < k → o n k = 0) ∧
      LinearIndependent K o ∧ Submodule.span K (Set.range o) = ⊤ := by
  sorry

end OMA.S_mo_210448
