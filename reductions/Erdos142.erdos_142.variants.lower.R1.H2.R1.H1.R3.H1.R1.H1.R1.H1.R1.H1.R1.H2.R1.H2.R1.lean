import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.

/-! OpenAI progression proof, revision 3344da59991e. Thomas Fredrickson with Codex specialized the pivot grid and chart estimates to the registry. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Real MvPolynomial Set
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧
  ∀ p ≥ (2:ℝ), ∀ (N : ℕ) (hp : N.Prime), letI : NeZero N := ⟨hp.ne_zero⟩
  ∀ μ : ZMod N → ℝ, 64*k ≤ N → (∀ u, 0 ≤ μ u ∧ μ u ≤ exp p) → (𝔼 u, μ u) = 1 →
  (∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
      let F := fun u : ZMod N => 1 + ((1 + (if t.2 then 1 else -1) *
        (if t.1 then (c u).re else (c u).im))/2) * (μ u - 1)
      ∀ l ≤ k-2, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ B*p →
        ∀ (v : Fin l → ZMod N) (a : ZMod N), (∀ j, IsUnit (a-v j)) →
        let zsum := fun (z : Fin l → Fin q → ZMod N) (b : Fin l → Fin q) =>
          ∑ j, (a-v j)*z j (b j)
        (𝔼 z, 𝔼 u, ∏ b, F (u + zsum z b)) ≤ (1+δ)^(q^l) ∧
        ∀ e : (Fin l → Fin q) → Bool,
          (𝔼 z, 𝔼 u, 𝔼 w, ∏ b, if e b then F (u+zsum z b)*F (w+zsum z b) else 1)
            ≤ (1+δ)^(2*q^l)) →
  ∀ (χ : AddChar (ZMod N × ZMod N) ℂ) (U : Finset (Fin k)), U.Nonempty →
  ‖𝔼 z, χ z * ∏ j ∈ U, ((μ (z.1+(j.val:ZMod N)*z.2):ℂ)-1)‖ ≤ ε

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
  ∀ δ B : ℝ, 0 < δ → 1 ≤ B → ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2:ℝ),
    let x := (2+p)^C
    ∀ (N : ℕ) (f : ℕ → ℝ) (hp : N.Prime),
      letI : NeZero N := ⟨hp.ne_zero⟩
      let a := 𝔼 i : Fin N, f i.val
      exp (-p) ≤ a → exp x ≤ N → (∀ i < N, f i ∈ Icc 0 1) →
      (64*k ≤ N → ¬ (∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
      let F := fun u : ZMod N => 1 + ((1 + (if t.2 then 1 else -1) *
        (if t.1 then (c u).re else (c u).im))/2) * (f u.val / a - 1)
      ∀ l ≤ k-2, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ B*p →
        ∀ (v : Fin l → ZMod N) (a : ZMod N), (∀ j, IsUnit (a-v j)) →
        let zsum := fun (z : Fin l → Fin q → ZMod N) (b : Fin l → Fin q) =>
          ∑ j, (a-v j)*z j (b j)
        (𝔼 z, 𝔼 u, ∏ b, F (u + zsum z b)) ≤ (1+δ)^(q^l) ∧
        ∀ e : (Fin l → Fin q) → Bool,
          (𝔼 z, 𝔼 u, 𝔼 w, ∏ b, if e b then F (u+zsum z b)*F (w+zsum z b) else 1)
            ≤ (1+δ)^(2*q^l))) →
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧
        (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*g i.val

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro count inverse k hk patch ε hε
  obtain ⟨δ,B,hδ,hB,small⟩ := count k hk ε hε
  obtain ⟨H,C,hH,hC,makePatch⟩ := inverse k hk δ B hδ hB
  refine ⟨H,C,hH,hC,?_⟩
  intro p hp x N f hprime a ha hs hf gap
  letI : NeZero N := ⟨hprime.ne_zero⟩
  apply makePatch p hp N f hprime ha hs hf
  intro hN good
  obtain ⟨χ,U,hU,hgap⟩ := gap hN
  have ha0 := (exp_pos (-p)).trans_le ha
  have bound (z : ZMod N) : 0 ≤ f z.val/a ∧ f z.val/a ≤ exp p := by
    have h := hf z.val (ZMod.val_lt _)
    refine ⟨div_nonneg h.1 ha0.le,(div_le_iff₀ ha0).mpr (h.2.trans ?_)⟩
    calc
      (1:ℝ) = exp p * exp (-p) := by rw [← exp_add]; simp
      _ ≤ exp p * a := mul_le_mul_of_nonneg_left ha (exp_pos _).le
  have hmean : (𝔼 z : ZMod N, f z.val/a) = 1 := by
    rw [← Finset.expect_div]
    suffices he : (𝔼 z : ZMod N, f z.val) = a by rw [he,div_self ha0.ne']
    change (𝔼 z : ZMod N, f z.val) = 𝔼 i : Fin N, f i.val
    cases N with
    | zero => exact (hprime.ne_zero rfl).elim
    | succ n => rfl
  exact (not_le_of_gt hgap) (small p hp N hprime (fun z => f z.val/a) hN bound hmean good χ U hU)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
