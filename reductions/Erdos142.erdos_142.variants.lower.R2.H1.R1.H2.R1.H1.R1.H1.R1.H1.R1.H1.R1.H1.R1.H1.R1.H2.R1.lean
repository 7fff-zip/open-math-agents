import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.

/-! The nonempty-subset expansion in OpenAI’s published weighted counting proof. Registry specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Real MvPolynomial Set
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ (k N : ℕ) [NeZero N] (μ : ℕ → ℝ) (χ : AddChar (ZMod N × ZMod N) ℂ) (ε : ℝ),
    0 < ε → ε < ‖𝔼 z, χ z * ((∏ j : Fin k, ((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ))-1)‖ →
    ∃ U : Finset (Fin k), U.Nonempty ∧ ε/(2:ℝ)^k < ‖𝔼 z, χ z * (∏ j ∈ U, (((μ (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)-1))‖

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
      (64*k ≤ N → ∃ (χ : AddChar (ZMod N × ZMod N) ℂ) (U : Finset (Fin k)), U.Nonempty ∧
        ε < ‖𝔼 z, χ z * (∏ j ∈ U, ((((fun i => f i / a) (z.1+(j.val : ZMod N)*z.2).val : ℝ):ℂ)-1))‖) →
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧
        (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*g i.val

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro expand inverse k hk patch ε hε
  obtain ⟨H,C,hH,hC,makePatch⟩ := inverse k hk (ε/(2:ℝ)^k) (by positivity)
  refine ⟨H,C,hH,hC,?_⟩
  intro p hp x N f hprime a ha hs hf gap
  letI : NeZero N := ⟨hprime.ne_zero⟩
  apply makePatch p hp N f hprime ha hs hf
  intro hN
  obtain ⟨χ,hχ⟩ := gap hN
  obtain ⟨U,hU,hu⟩ := expand k N (fun i => f i/a) χ ε hε hχ
  exact ⟨χ,U,hU,hu⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
