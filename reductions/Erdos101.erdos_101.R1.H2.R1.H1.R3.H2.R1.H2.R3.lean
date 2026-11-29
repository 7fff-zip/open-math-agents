import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1
import Mathlib

/-!
# Iterative Minimum-Degree Core Pruning for Elekes-Szabó Rigidity (`R3`)

Any finite planar set `S` with a family `A` of four-point lines satisfying
`t * S.card + m < A.card` admits a nonempty core `(U, L)` (`U ⊆ S`, `L ⊆ A`) of four-point
lines in `U` with `m < L.card` and minimum degree `t < (L.filter (p ∈ ·)).card` at every `p ∈ U`.

Applying this pruning with `t = ⌊(ε / 3) n⌋` and `m = ⌊(ε / 3) n^2⌋` reduces
`Erdos101.R1.H2.R1.H1.R3.H2.R1.H2` to non-vertical four-point line families that simultaneously
have quadratic size `> (ε / 3) n^2` and linear minimum degree `> (ε / 3) n` on their support `U`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Iterative minimum-degree pruning for four-point line families. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (t m : ℕ),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    t * S.card + m < A.card →
    ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ S ∧ L ⊆ A ∧ m < L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, t < (L.filter (fun l => p ∈ l)).card)

/-- Elekes-Szabó rigidity for non-vertical four-point line cores with linear minimum degree. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
          U ⊆ S →
          (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
            ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → p 0 ≠ q 0) →
          δ * (n : ℝ) ^ 2 < (L.card : ℝ) →
          (∀ p ∈ U, δ * (n : ℝ) < ((L.filter (fun l => p ∈ l)).card : ℝ)) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro hprune hcore d ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := hcore d δ hδ
  refine ⟨N, fun n hn S hSn hcap F hF hF4 hFd hvan A hA hdense => ?_⟩
  let t : ℕ := Nat.floor (δ * (n : ℝ))
  let m : ℕ := Nat.floor (δ * (n : ℝ) ^ 2)
  have ht_le : (t : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hm_le : (m : ℝ) ≤ δ * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hSn_R : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  have hlt_R : ((t * S.card + m : ℕ) : ℝ) < (A.card : ℝ) := by
    push_cast
    have hmul : (t : ℝ) * (S.card : ℝ) ≤ δ * (n : ℝ) * (n : ℝ) :=
      mul_le_mul ht_le hSn_R (by positivity) (by positivity)
    have hε3 : 2 * δ * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := by
      dsimp [δ]
      nlinarith
    nlinarith
  have hlt_nat : t * S.card + m < A.card := by exact_mod_cast hlt_R
  obtain ⟨U, L, hUS, hLA, hmL, hL4, hdeg⟩ := hprune S A t m (fun l hl => (hA l hl).1) hlt_nat
  have hL_R : δ * (n : ℝ) ^ 2 < (L.card : ℝ) := by
    have h1 : δ * (n : ℝ) ^ 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (m + 1 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast (show m + 1 ≤ L.card by omega)
    linarith
  have hdeg_R : ∀ p ∈ U, δ * (n : ℝ) < ((L.filter (fun l => p ∈ l)).card : ℝ) := by
    intro p hp
    have h1 : δ * (n : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t + 1 : ℝ) ≤ ((L.filter (fun l => p ∈ l)).card : ℝ) := by
      exact_mod_cast (show t + 1 ≤ (L.filter (fun l => p ∈ l)).card by exact hdeg p hp)
    linarith
  refine hN n hn S hSn hcap F hF hF4 hFd hvan U L hUS ?_ hL_R hdeg_R
  intro l hl
  exact ⟨hL4 l hl, fun p hp q hq hpl hql hpq => (hA l (hLA hl)).2 p (hUS hp) q (hUS hq) hpl hql hpq⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R3
