import Mathlib

/-!
# Second moments and the possible spectral spike in Bernoulli-masked rows

Source: https://mathoverflow.net/questions/415432
Credit: @marcusbuffett

The score is the projection of one masked row onto v, so its empirical mean square is the quadratic form of B. Under uniform masks the population quadratic form splits into a rank-one term and a sum of column terms. The finite-sample identity splits off the empirical mean. Even unit rows and a unit input can give the zero matrix for every mask.
-/

namespace OMA.S_mo_415432

def score {m d : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ) (v : Fin d → ℝ)
    (mask : Fin m → Bool) : ℝ :=
  ∑ i, ∑ j, if mask j then v i * W i j * u j else 0

theorem main :
    (∀ (m d N : ℕ) (W : Matrix (Fin d) (Fin m) ℝ) (u : Fin m → ℝ)
        (v : Fin d → ℝ) (b : Fin N → Fin m → Bool), 0 < N →
        let c := fun j => ∑ i, v i * W i j * u j
        let y := fun k => score W u v (b k)
        let av := (∑ k, y k) / N
        ((∑ mask : Fin m → Bool, score W u v mask ^ 2) / (2:ℝ)^m =
          ((∑ j, c j)^2 + ∑ j, (c j)^2) / 4) ∧
        ((∑ k, y k ^ 2) / N = av^2 + (∑ k, (y k - av)^2) / N)) ∧
      (∀ (m d : ℕ), ∃ (W : Matrix (Fin d) (Fin (m+2)) ℝ) (u : Fin (m+2) → ℝ),
        (∀ i, ∑ j, W i j ^ 2 = 1) ∧ (∑ j, u j ^ 2 = 1) ∧
        ∀ (v : Fin d → ℝ) (mask : Fin (m+2) → Bool), score W u v mask = 0) := by sorry

end OMA.S_mo_415432
