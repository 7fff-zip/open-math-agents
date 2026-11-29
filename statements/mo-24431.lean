import Mathlib

/-!
# Generalized quadratic Gauss sums

Source: https://mathoverflow.net/questions/24431
Credit: @Aryan-Poonacha

For integers `r, s` with `gcd(r, s) = 1` and integers `a, b, N` the source defines
`F(r,s,N,a,b) = ∑_{w=0}^{rsa} (-1)^{bw} sin(πw/s) exp(πi w² N/(2rs))` and
`G(r,s,N,a,b) = ∑_{w=0}^{rsa} (-1)^{bw} sin(πw/r) sin(πw/s) exp(πi w² N/(2rs))`,
reports from experiments that `F = 0` whenever `a` is even and that `G = 0` always, and asks
for a reason or a proof. This file states both vanishing claims.

Conventions.
* `r` and `s` are nonzero, since they are denominators in the summands.
* The sum runs over the integers `w` with `0 ≤ w ≤ rsa`; it is empty when `rsa < 0`.
* The further questions in the source (evaluating `F` for `a = 1`, natural generalizations)
  ask for no specific claim and are not stated.
-/

namespace OMA.S_mo_24431

/-- `F(r,s,N,a,b) = ∑_{w=0}^{rsa} (-1)^{bw} sin(πw/s) exp(πi w² N/(2rs))`. -/
noncomputable def F (r s N a b : ℤ) : ℂ :=
  ∑ w ∈ Finset.Icc (0 : ℤ) (r * s * a),
    (-1 : ℂ) ^ (b * w) * (Real.sin (Real.pi * w / s) : ℂ) *
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s))

/-- `G(r,s,N,a,b) = ∑_{w=0}^{rsa} (-1)^{bw} sin(πw/r) sin(πw/s) exp(πi w² N/(2rs))`. -/
noncomputable def G (r s N a b : ℤ) : ℂ :=
  ∑ w ∈ Finset.Icc (0 : ℤ) (r * s * a),
    (-1 : ℂ) ^ (b * w) * (Real.sin (Real.pi * w / r) : ℂ) * (Real.sin (Real.pi * w / s) : ℂ) *
      Complex.exp (Real.pi * Complex.I * (w : ℂ) ^ 2 * N / (2 * r * s))

theorem main :
    (∀ r s N a b : ℤ, r ≠ 0 → s ≠ 0 → Int.gcd r s = 1 → Even a → F r s N a b = 0) ∧
    (∀ r s N a b : ℤ, r ≠ 0 → s ≠ 0 → Int.gcd r s = 1 → G r s N a b = 0) := by
  sorry

end OMA.S_mo_24431
