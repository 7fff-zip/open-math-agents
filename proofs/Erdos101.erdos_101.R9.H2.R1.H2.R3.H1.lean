import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R3
import Mathlib

-- Proof of Erdos101.erdos_101.R9.H2.R1.H2.R3.H1
-- Credit: @joffewilliam

/-!
# Proof of Projective Hyperplane Avoidance and SL(3, R) Affine Chart Dehomogenization

Original proof of `OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H1`:

1. **Moment-curve hyperplane avoidance**: For every nonzero vector `v ∈ V ⊆ ℝ³ \ {0}`, the
   quadratic function `t ↦ v 0 + t * v 1 + t ^ 2 * v 2` vanishes on at most two real values of `t`.
   Taking the finite union of these root sets across `v ∈ V`, we choose `t ∈ ℝ` outside that union
   so that `d(v) := v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0` for every `v ∈ V`.
2. **Explicit `SL(3, ℝ)` upper-triangular chart**: Define
   - `φ(v) := ![(v 1 + 2 * t * v 2) / d(v), v 2 / d(v)]`, and
   - `ψ(w) := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]`.
   Using the exact inverse matrix `M⁻¹ = ![![1, -t, t^2], ![0, 1, -2*t], ![0, 0, 1]]`, we prove:
   - exact recovery `v / d(v) = ![1 - t * φ(v) 0 + t^2 * φ(v) 1, φ(v) 0 - 2 * t * φ(v) 1, φ(v) 1]`,
     which immediately implies injectivity of `φ` on pairwise linearly independent `V`;
   - linear invertibility and hence injectivity of `ψ` on all of `Fin 3 → ℝ`;
   - exact algebraic incidence identity `ψ(w) 0 * φ(v) 0 + ψ(w) 1 * φ(v) 1 + ψ(w) 2 = (w · v) / d(v)`;
   - nontriviality `(ψ w) 0 ≠ 0 ∨ (ψ w) 1 ≠ 0` for every `w ∈ W'` (since `w` vanishes on a point of `V`
     whereas `d` never vanishes on `V`);
   - five-freeness of `V.image φ` for every nontrivial affine line `L` via pullback `w = ψ⁻¹(L) ≠ 0`.
-/

namespace OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

open Finset
open scoped Classical

noncomputable def quadRoots (v : Fin 3 → ℝ) : Finset ℝ :=
  if v 2 = 0 then
    if v 1 = 0 then ∅ else {-v 0 / v 1}
  else
    let s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    {(-v 1 + s) / (2 * v 2), (-v 1 - s) / (2 * v 2)}

lemma mem_quadRoots_of_eval_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) {t : ℝ}
    (heval : v 0 + t * v 1 + t ^ 2 * v 2 = 0) :
    t ∈ quadRoots v := by
  unfold quadRoots
  by_cases h2 : v 2 = 0
  · rw [if_pos h2]
    by_cases h1 : v 1 = 0
    · exfalso
      have h0 : v 0 = 0 := by rw [h1, h2] at heval; linarith
      apply hv
      funext i
      fin_cases i <;> assumption
    · rw [if_neg h1, Finset.mem_singleton]
      rw [h2] at heval
      have : t * v 1 = -v 0 := by linarith
      field_simp [h1]
      linarith
  · rw [if_neg h2, Finset.mem_insert, Finset.mem_singleton]
    have hdisc : (2 * v 2 * t + v 1) ^ 2 = v 1 ^ 2 - 4 * v 2 * v 0 := by
      linear_combination 4 * v 2 * heval
    have hnn : 0 ≤ v 1 ^ 2 - 4 * v 2 * v 0 := by
      rw [← hdisc]
      exact sq_nonneg _
    set s := Real.sqrt (v 1 ^ 2 - 4 * v 2 * v 0)
    have hsq : (2 * v 2 * t + v 1) ^ 2 = s ^ 2 := by
      rw [hdisc, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      field_simp [h2]
      linarith
    · right
      field_simp [h2]
      linarith

lemma exists_avoiding_moment_param (V : Finset (Fin 3 → ℝ)) (hVne0 : ∀ v ∈ V, v ≠ 0) :
    ∃ t : ℝ, ∀ v ∈ V, v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion quadRoots)
  refine ⟨t, fun v hv h0 => ht (Finset.mem_biUnion.mpr ⟨v, hv, mem_quadRoots_of_eval_zero (hVne0 v hv) h0⟩)⟩

lemma chart_incidence_identity (t : ℝ) (w v : Fin 3 → ℝ)
    (hd : v 0 + t * v 1 + t ^ 2 * v 2 ≠ 0) :
    let d := v 0 + t * v 1 + t ^ 2 * v 2
    let φv : Fin 2 → ℝ := ![(v 1 + 2 * t * v 2) / d, v 2 / d]
    let ψw : Fin 3 → ℝ := ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
    ψw 0 * φv 0 + ψw 1 * φv 1 + ψw 2 = (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d := by
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hd]
  ring

end OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3.H1 := by
  intro V hVne0 hVindep h5 Vp hVpSub _ W' hW' _
  obtain ⟨t, ht⟩ := OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.exists_avoiding_moment_param V hVne0
  let d : (Fin 3 → ℝ) → ℝ := fun v => v 0 + t * v 1 + t ^ 2 * v 2
  let φ : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun v => ![(v 1 + 2 * t * v 2) / d v, v 2 / d v]
  let ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w => ![-t * w 0 + w 1, t ^ 2 * w 0 - 2 * t * w 1 + w 2, w 0]
  have hinc : ∀ w : Fin 3 → ℝ, ∀ v ∈ V,
      (ψ w) 0 * (φ v) 0 + (ψ w) 1 * (φ v) 1 + (ψ w) 2 = 0 ↔
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    intro w v hv
    have hdv : d v ≠ 0 := ht v hv
    have hid := OMA.Proof_Erdos101_R9_H2_R1_H2_R3_H1.chart_incidence_identity t w v hdv
    dsimp only at hid
    change (ψ w) 0 * (φ v) 0 + (ψ w) 1 * (φ v) 1 + (ψ w) 2 =
      (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) / d v at hid
    rw [hid, div_eq_zero_iff]
    simp [hdv]
  have hφinj : Set.InjOn φ (V : Set (Fin 3 → ℝ)) := by
    intro u hu v hv heq
    have hu' : u ∈ V := hu
    have hv' : v ∈ V := hv
    have hdu : d u ≠ 0 := ht u hu'
    have hdv : d v ≠ 0 := ht v hv'
    by_contra hne
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2eq : u 2 / d u = v 2 / d v := h1
    have h1eq : u 1 / d u = v 1 / d v := by
      have : u 1 / d u + 2 * t * (u 2 / d u) = v 1 / d v + 2 * t * (v 2 / d v) := by
        field_simp [hdu, hdv] at h0 ⊢
        linarith
      rw [h2eq] at this
      linarith
    have h0eq : u 0 / d u = v 0 / d v := by
      have hu_sum : u 0 / d u + t * (u 1 / d u) + t ^ 2 * (u 2 / d u) = 1 := by
        dsimp only [d] at hdu ⊢
        field_simp [hdu]
      have hv_sum : v 0 / d v + t * (v 1 / d v) + t ^ 2 * (v 2 / d v) = 1 := by
        dsimp only [d] at hdv ⊢
        field_simp [hdv]
      rw [h1eq, h2eq] at hu_sum
      linarith
    apply hVindep u hu' v hv' hne (d u / d v)
    funext i
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi3 with rfl | rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h0eq ⊢
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h1eq ⊢
      linarith
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hdu, hdv] at h2eq ⊢
      linarith
  have hψinj : Set.InjOn ψ (W' : Set (Fin 3 → ℝ)) := by
    intro w1 _ w2 _ heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have e0 : w1 0 = w2 0 := h2
    have e1 : w1 1 = w2 1 := by rw [e0] at h0; linarith
    have e2 : w1 2 = w2 2 := by rw [e0, e1] at h1; linarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  refine ⟨φ, ψ, hφinj, hψinj, ?_, ?_, fun w _ v hv => hinc w v hv⟩
  · intro L hL
    let w : Fin 3 → ℝ := ![L 2, L 0 + t * L 2, L 1 + 2 * t * L 0 + t ^ 2 * L 2]
    have hψw : ψ w = L := by
      funext i
      fin_cases i <;> simp [ψ, w] <;> ring
    have hwne : w ≠ 0 := by
      intro hw0
      have hL0 : L = 0 := by
        rw [← hψw, hw0]
        funext i
        fin_cases i <;> simp [ψ]
      rcases hL with h | h <;> exact h (by rw [hL0]; rfl)
    have hfilt : (V.image φ).filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0) =
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image φ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hp⟩
        rw [← hψw] at hp
        exact ⟨v, ⟨hv, (hinc w v hv).mp hp⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hwv⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, ?_⟩
        rw [← hψw]
        exact (hinc w v hv).mpr hwv
    rw [hfilt, Finset.card_image_of_injOn (hφinj.mono (Finset.filter_subset _ V))]
    exact h5 w hwne
  · intro w hw
    by_contra hboth
    push Not at hboth
    obtain ⟨h0, h1⟩ := hboth
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨v, hv0, hwv⟩ := (hW' w hw).2.2 0
    have hvV : v ∈ V := hVpSub 0 hv0
    have hdv : d v ≠ 0 := ht v hvV
    have hw0 : w 0 = 0 := by
      have hmul : w 0 * d v = 0 := by
        dsimp only [d]
        linear_combination hwv - v 1 * h0 - v 2 * h1 - 2 * t * v 2 * h0
      exact (mul_eq_zero.mp hmul).resolve_right hdv
    have hw1 : w 1 = 0 := by rw [hw0] at h0; linarith
    have hw2 : w 2 = 0 := by rw [hw0, hw1] at h1; linarith
    apply (hW' w hw).1
    funext i
    fin_cases i <;> assumption
