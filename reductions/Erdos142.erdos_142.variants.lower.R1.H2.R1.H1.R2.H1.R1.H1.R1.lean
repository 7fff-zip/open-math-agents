import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
H1 identifies an average over Fin M with the sum over range M divided by M,
including M=0. H2 retains the weighted polynomial-patch source estimate
with that finite average in place of its normalized range sum. Main uses
H1 to recover the original weighted score. All patch, gain and resource
requirements remain in the open source hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1
open Finset Real
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (M : ℕ) (f : ℕ → ℝ),
    (𝔼 n : Fin M, f (n : ℕ)) = (∑ n ∈ range M, f n) / (M : ℝ)

def H2 : Prop :=
  ∃ (s : ℕ) (B T : ℝ), 0 ≤ B ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Icc 1 N → 0 < S.card →
    (¬ ∃ a e : ℕ, 0 < e ∧ ∀ i < 5, a+i*e ∈ S) →
    let p := max 2 (log (2*(N:ℝ)/S.card))
    T < p →
    ∃ (d M a q : ℕ) (U : ℝ) (w : Fin d → ℕ)
      (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (Φ : (Fin d → ℝ) → ℝ) (L' : NNReal),
      (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
      (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
        {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
          (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
      (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L' Φ ∧ 0 < q ∧ (∀ n < M, a+q*n ∈ Icc 1 N) ∧
      1 ≤ U ∧ log (N:ℝ)-U ≤ log M ∧ (L':ℝ)+1 ≤ exp U ∧
      let R := log ((d:ℝ)+1)
      let δ := (1+R)*sqrt p
      ((2*s*s+1 : ℕ):ℝ)*R + log U ≤ B*p^(1/3:ℝ) ∧ 2 ≤ p-δ ∧
      exp (-U) ≤ (𝔼 n : Fin M,
        ((if a+q*(n : ℕ) ∈ S then (1:ℝ) else 0)-exp δ*((S.card:ℝ)/N)) *
          ∑' z : Fin d → ℤ, Φ (fun i ↦ (z i:ℝ) - MvPolynomial.aeval
            (Sum.elim (fun _ : Unit ↦ ((n : ℕ):ℝ))
              (fun j : Fin i.val ↦ (z ⟨j.val, lt_trans j.isLt i.isLt⟩:ℝ))) (P i)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro average core
  unfold H1 at average
  obtain ⟨s, B, T, hB, hsource⟩ := core
  refine ⟨s, B, T, hB, ?_⟩
  intro N S hN hsub hpos hfree
  dsimp only
  intro hT
  obtain ⟨d, M, a, q, U, w, P, Φ, L', hrest⟩ :=
    hsource N S hN hsub hpos hfree hT
  dsimp only at hrest ⊢
  obtain ⟨hw, hmono, hP, hΦ, hsp, hlip, hq, hin, hU, hside, hlip',
    hresources, hroom, hscore⟩ := hrest
  refine ⟨d, M, a, q, U, w, P, Φ, L', hw, hmono, hP, hΦ, hsp, hlip,
    hq, hin, hU, hside, hlip', hresources, hroom, ?_⟩
  let p : ℝ := max 2 (log (2 * (N : ℝ) / S.card))
  let R : ℝ := log ((d : ℝ) + 1)
  let δ : ℝ := (1 + R) * sqrt p
  let F : ℕ → ℝ := fun n =>
        ((if a+q*n ∈ S then (1:ℝ) else 0)-exp δ*((S.card:ℝ)/N)) *
          ∑' z : Fin d → ℤ, Φ (fun i ↦ (z i:ℝ) - MvPolynomial.aeval
            (Sum.elim (fun _ : Unit ↦ (n:ℝ))
              (fun j : Fin i.val ↦ (z ⟨j.val, lt_trans j.isLt i.isLt⟩:ℝ))) (P i))
  change exp (-U) ≤ (𝔼 n : Fin M, F (n : ℕ)) at hscore
  rw [average M F] at hscore
  change exp (-U) ≤ (∑ n ∈ range M, F n) / (M : ℝ)
  exact hscore

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R1
