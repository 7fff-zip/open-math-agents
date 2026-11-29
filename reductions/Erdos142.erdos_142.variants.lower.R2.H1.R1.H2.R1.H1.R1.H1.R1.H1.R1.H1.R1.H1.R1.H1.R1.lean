import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.

/-! The prime-interval Fourier discrepancy in OpenAI’s published CRT counting proof, revision 3344da59991e. Registry specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (hp : N.Prime),
    letI : NeZero N := ⟨hp.ne_zero⟩
    ∀ μ : ℕ → ℝ, 64*k ≤ N → (∀ i < N, 0 ≤ μ i) →
      (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ μ (u+j*v) ≠ 0) →
      ∃ χ : AddChar (ZMod N × ZMod N) ℂ,
        ε < ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)‖

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ ε : ℝ, 0 < ε → ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2:ℝ),
    let x := (2+p)^C
    ∀ (N : ℕ) (f : ℕ → ℝ) (hp : N.Prime),
      letI : NeZero N := ⟨hp.ne_zero⟩
      let a := 𝔼 i : Fin N, f i.val
      exp (-p) ≤ a → exp x ≤ N → (∀ i < N, f i ∈ Icc 0 1) →
      (64*k ≤ N → ∃ χ : AddChar (ZMod N × ZMod N) ℂ,
        ε < ‖𝔼 z, χ z * ((∏ j : Fin k, (((fun i => f i / a) (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)‖) →
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧
        (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*g i.val

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro detect convert k hk patch
  obtain ⟨ε,hε,findGap⟩ := detect k hk
  obtain ⟨H,C,hH,hC,makePatch⟩ := convert k hk ε hε
  refine ⟨H,C,hH,hC,?_⟩
  intro p hp a ha x N f hprime hs hf hfree hmean
  let α := 𝔼 i : Fin N, f i.val
  have hα : 0 < α := (exp_pos (-p)).trans_le (ha.trans hmean)
  obtain ⟨d,g,hd,hg,hr,hscore⟩ := makePatch p hp N f hprime (ha.trans hmean) hs hf (by
    intro hN
    apply findGap N hprime (fun i => f i / α) hN (fun i hi => div_nonneg (hf i hi).1 hα.le)
    rintro ⟨u,v,hv,hh⟩
    apply hfree
    exact ⟨u,v,hv,fun j hj => ⟨(hh j hj).1,fun h => (hh j hj).2 (by rw [h,zero_div])⟩⟩)
  refine ⟨d,g,hd,hg,hr,hscore.trans ?_⟩
  apply Finset.expect_le_expect
  intro i _
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hmean (by linarith)) _) (hr i.val i.isLt).1

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
