import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4
import Mathlib

/-!
H1 computes the cardinality of an integer box as the product of its natural
side lengths. H2 retains the uniform relative lifting rule with the input
absolute-rule premise expressed using an unnormalized sum. Main uses H1
and positivity of prime side lengths to show this premise follows from
the original average-density rule. The relative lifting estimate remains
an independent hypothesis; its patch and score conclusions are unchanged.
-/
-- Credit: @weed1231

open Finset Real MvPolynomial
open scoped BigOperators NNReal

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R2

def H1 : Prop :=
  ∀ (n : ℕ) (N : Fin n → ℕ),
    (Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))).card = ∏ i, N i

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ n > 0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E : ℕ, 2 ≤ E ∧
  let B := fun (m : ℕ) (N : Fin m → ℕ) => Fintype.piFinset fun i => Ico (0 : ℤ) (N i)
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let F := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) => (∀ x ∈ B m N, f x ∈ Set.Icc 0 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a * ((∏ i, N i : ℕ) : ℝ) ≤ ∑ x ∈ B n N, f x → S n N f Λ D p) →
  ∀ m : ℕ, 0 < m → (m : ℝ) ≤ p → ∀ N : Fin m → ℕ, (∀ i, exp ((p + 2) ^ E) ≤ N i) → ∀ f, F m N f →
  ∀ d w P φ L, G m d w P φ L → d + log (1 + L) ≤ p →
  exp (-p) ≤ 𝔼 x ∈ B m N, (f x - a) * V m d P φ (fun i => (x i : ℝ)) →
  S m N f ((1 - τ) ^ (k - 1) * Λ) (D + (k - 2) * d) ((p + 2) ^ E)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4.H2 := by
  intro count core k hk
  obtain ⟨n, hn, hcore⟩ := core k hk
  refine ⟨n, hn, ?_⟩
  intro τ hτ hhalf
  obtain ⟨E, hE, hstep⟩ := hcore τ hτ hhalf
  refine ⟨E, hE, ?_⟩
  dsimp only
  intro p a Λ D hp ha haΛ hΛ habs
  refine hstep p a Λ D hp ha haΛ hΛ ?_
  intro N hprime hinj hcomparable hlarge f hf hsum
  apply habs N hprime hinj hcomparable hlarge f hf
  have hprod : 0 < ∏ i, N i := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hprodR : (0 : ℝ) < ((∏ i, N i : ℕ) : ℝ) := Nat.cast_pos.mpr hprod
  rw [Finset.expect_eq_sum_div_card, count n N]
  exact (le_div_iff₀ hprodR).mpr hsum

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R2
