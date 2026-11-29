import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3

open Finset Real
open scoped Classical
open Filter

def H1 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p

def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H3 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

def H4 : Prop :=
  (∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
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
  exp (-U) ≤ (∑ n ∈ range M,
  ((if a+q*n ∈ S then (1:ℝ) else 0)-exp δ*((S.card:ℝ)/N)) *
  ∑' z : Fin d → ℤ, Φ (fun i ↦ (z i:ℝ) - MvPolynomial.aeval
  (Sum.elim (fun _ : Unit ↦ (n:ℝ))
  (fun j : Fin i.val ↦ (z ⟨j.val, lt_trans j.isLt i.isLt⟩:ℝ))) (P i))) / (M:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3
