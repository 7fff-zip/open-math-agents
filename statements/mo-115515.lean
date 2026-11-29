import Mathlib

/-!
# Condition numbers of Vandermonde matrices

Source: https://mathoverflow.net/questions/115515
Credit: @joaonevess

The question. For `z = (z_1, ..., z_N)` on the torus `T^N = {z ∈ ℂ^N : |z_1| = ... = |z_N| = 1}`
let `V(z)` be the `N × N` Vandermonde matrix `V_{ij}(z) = z_j^{i-1}`, let
`A(z) = V(z)^* V(z)` (Hermitian, positive semi-definite) and let `λ_1(z)` be the smallest
eigenvalue of `A(z)`. By Łojasiewicz there are `r > 0` and `C > 0` with
`λ_1(z) ≥ C (det A(z))^r` for all `z ∈ T^N`; `ρ` is the infimum of such `r`, and the asker
notes `ρ ≥ 1/N`. The question asked is:

> Is it true that `ρ = 1/N`, i.e., for any `ε > 0` there exists `C = C_ε > 0` such that
> `λ_1(z) ≥ C (det A(z))^{1/N + ε}` ?

(The post ends with a second, open-ended request (can one indicate another explicit and
nontrivial lower bound for `λ_1(z)`?), which is not a yes/no claim and is not stated here.)

`main` states the claim after `i.e.` exactly, for every dimension `N ≥ 1` (the torus `T^N`,
the points `z_1, ..., z_N` and the eigenvalue `λ_1` require `N ≥ 1`), with the inequality
required for all `z ∈ T^N`.

Answer: no. The top answer (score 2) says that the answer to the first question is no: when two
points approach each other only one eigenvalue tends to `0`, so `λ_1 ≤ C det A`. Already for
`N = 2` the eigenvalues of `A(z)` sum to `tr A(z) = 4` and multiply to `det A(z)`, so
`λ_1(z) ≤ det A(z) / 2`, which is not `≥ C (det A(z))^{3/4}` once `det A(z) > 0` is small
(`ε = 1/4`). The claim is therefore settled by `OMA.disproof`.

How the notions are read:
* `z : Fin N → ℂ` with `‖z j‖ = 1` for all `j` is a point of `T^N`; indices run over
  `0, ..., N-1`, so `V i j = z j ^ i` is `V_{ij} = z_j^{i-1}` shifted by one.
* `A N z = (V N z)^* * V N z` with `Matrix.conjTranspose` as `^*`.
* `λ_1(z)` is `sInf (spectrum ℝ (A N z))`: `A(z)` is Hermitian, so its spectrum is a finite,
  nonempty (for `N ≥ 1`) set of real numbers, its eigenvalues, and this is the smallest one.
* `det A(z)` is the complex determinant of `A N z`, which is real (`= |det V(z)|^2 ≥ 0`); its
  real part is raised to the real power `1/N + ε` with `Real.rpow`.

Data check (numpy, not part of the file): for `N = 2`, `z = (1, e^{it})`, `t = 0.1, 0.01, 0.001`
gives `tr A = 4` and `λ_1 / det A = 0.2502, 0.2500, 0.2500`, so `λ_1 ≈ det A / 4`, while
`(det A)^{3/4}` is `0.0316, 0.0010, 0.0000316` against `λ_1 = 0.0025, 0.000025, 2.5e-7`; for
`N = 3` the ratio `λ_1 / det A` also stays near `0.057`.
-/

namespace OMA.S_mo_115515

/-- The `N × N` Vandermonde matrix `V_{ij}(z) = z_j^{i-1}` (indices from `0`). -/
def V (N : ℕ) (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => z j ^ (i : ℕ)

/-- `A(z) = V(z)^* V(z)`. -/
def A (N : ℕ) (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (V N z).conjTranspose * V N z

/-- `λ_1(z)`, the smallest eigenvalue of the Hermitian matrix `A(z)`. -/
noncomputable def lam1 (N : ℕ) (z : Fin N → ℂ) : ℝ :=
  sInf (spectrum ℝ (A N z))

/-- For any `ε > 0` there exists `C > 0` such that `λ_1(z) ≥ C (det A(z))^{1/N + ε}` on
`T^N`, for every `N ≥ 1`. -/
theorem main : ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ z : Fin N → ℂ, (∀ j, ‖z j‖ = 1) →
      C * (A N z).det.re ^ ((1 : ℝ) / N + ε) ≤ lam1 N z := by
  sorry

end OMA.S_mo_115515
