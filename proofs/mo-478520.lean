import OMAStatements.S_mo_478520
import Mathlib

namespace OMA.P478520
open Finset OMA.S_mo_478520

lemma colA {N : ℕ} (w : Equiv.Perm (Fin N)) :
    (A N).col w = fun p => if w p.1 = p.2 then 1 else 0 := rfl

def Mag {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) : Prop :=
  (∀ i, ∑ j, M (i, j) = ∑ j, M (Fin.last n, j)) ∧ (∀ j, ∑ i, M (i, j) = ∑ j, M (Fin.last n, j))

lemma mag_perm {n : ℕ} (w : Equiv.Perm (Fin (n+1))) : Mag ((A (n+1)).col w) := by
  have h1 : ∀ i, ∑ j, (A (n+1)).col w (i, j) = 1 := by
    intro i; simp [A]
  have h2 : ∀ j, ∑ i, (A (n+1)).col w (i, j) = 1 := by
    intro j
    have : ∀ i, (w i = j) ↔ (i = w.symm j) := fun i => by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    simp [A, this]
  exact ⟨fun i => by rw [h1, h1], fun j => by rw [h2, h1]⟩

lemma mag_of_mem {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ)
    (h : M ∈ Submodule.span ℚ (Set.range (A (n+1)).col)) : Mag M := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact mag_perm w
  | zero => simp [Mag]
  | add x y _ _ hx hy =>
    exact ⟨fun i => by simp [sum_add_distrib, hx.1 i, hy.1 i],
      fun j => by simp [sum_add_distrib, hx.2 j, hy.2 j]⟩
  | smul a x _ hx =>
    exact ⟨fun i => by simp [← mul_sum, hx.1 i], fun j => by simp [← mul_sum, hx.2 j]⟩

def psiA (n : ℕ) : (Fin (n+1) × Fin (n+1) → ℚ) →ₗ[ℚ] (Option (Fin n × Fin n) → ℚ) where
  toFun M o := match o with
    | none => ∑ j, M (Fin.last n, j)
    | some p => M (p.1.castSucc, p.2.castSucc)
  map_add' := by intro x y; ext o; cases o <;> simp [sum_add_distrib]
  map_smul' := by intro c x; ext o; cases o <;> simp [mul_sum]

lemma psiA_none {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) :
    psiA n M none = ∑ j, M (Fin.last n, j) := rfl

lemma psiA_some {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) (p : Fin n × Fin n) :
    psiA n M (some p) = M (p.1.castSucc, p.2.castSucc) := rfl

lemma psiA_inj {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) (hM : Mag M) (h0 : psiA n M = 0) :
    M = 0 := by
  have hs : ∑ j, M (Fin.last n, j) = 0 := by rw [← psiA_none, h0]; rfl
  have hb : ∀ a b : Fin n, M (a.castSucc, b.castSucc) = 0 := by
    intro a b; rw [← psiA_some M (a, b), h0]; rfl
  have hr : ∀ a : Fin n, M (a.castSucc, Fin.last n) = 0 := by
    intro a
    have := hM.1 a.castSucc
    rw [Fin.sum_univ_castSucc, hs] at this
    simpa [hb] using this
  have hc : ∀ b : Fin n, M (Fin.last n, b.castSucc) = 0 := by
    intro b
    have := hM.2 b.castSucc
    rw [Fin.sum_univ_castSucc, hs] at this
    simpa [hb] using this
  have hl : M (Fin.last n, Fin.last n) = 0 := by
    have := hs
    rw [Fin.sum_univ_castSucc] at this
    simpa [hc] using this
  funext ⟨i, j⟩
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [hb, hr, hc, hl]

lemma psiA_single {n : ℕ} (a b : Fin n) :
    psiA n ((A (n+1)).col (Equiv.swap a.castSucc b.castSucc) -
      (A (n+1)).col (Equiv.swap a.castSucc b.castSucc * Equiv.swap a.castSucc (Fin.last n))) =
      Pi.single (some (a, b)) 1 := by
  ext o
  cases o with
  | none =>
    rw [map_sub]
    simp [psiA_none, colA]
  | some p =>
    obtain ⟨c, d⟩ := p
    rw [map_sub]
    simp only [Pi.sub_apply, psiA_some, colA, Equiv.Perm.mul_apply]
    by_cases hca : c = a
    · subst hca
      simp [Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last c).ne' (Fin.castSucc_lt_last b).ne',
        Pi.single_apply]
      have : Fin.last n ≠ d.castSucc := (Fin.castSucc_lt_last d).ne'
      simp only [this, if_false, sub_zero, Option.some.injEq, Prod.mk.injEq, true_and]
      by_cases hbd : b = d
      · subst hbd; simp
      · simp [hbd, Ne.symm hbd]
    · have hc : (Equiv.swap a.castSucc (Fin.last n)) c.castSucc = c.castSucc :=
        Equiv.swap_apply_of_ne_of_ne (fun h => hca (Fin.castSucc_injective _ h))
          (Fin.castSucc_lt_last c).ne
      simp only [hc, sub_self, Pi.single_apply]
      simp [hca]

lemma psiA_one {n : ℕ} : Pi.single none (1:ℚ) =
    psiA n ((A (n+1)).col 1) - ∑ a : Fin n, Pi.single (some (a, a)) 1 := by
  ext o
  cases o with
  | none =>
    rw [Pi.sub_apply, psiA_none, Finset.sum_apply]
    simp only [colA, Pi.single_apply, Finset.sum_const_zero, reduceCtorEq, if_false, sub_zero,
      if_true]
    rw [Fintype.sum_eq_single (Fin.last n) (fun j hj => by simp [Ne.symm hj])]
    simp
  | some p =>
    obtain ⟨c, d⟩ := p
    rw [Pi.sub_apply, psiA_some, Finset.sum_apply]
    simp only [colA, Pi.single_apply, Equiv.Perm.one_apply, Fin.castSucc_inj]
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, if_false]
    by_cases h : c = d
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rankA (n : ℕ) : (A (n+1)).rank = n ^ 2 + 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  set W := Submodule.span ℚ (Set.range (A (n+1)).col)
  let f := (psiA n).domRestrict W
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact psiA_inj x.1 (mag_of_mem x.1 x.2) hx
  have hmem : ∀ x ∈ W, psiA n x ∈ LinearMap.range f := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hcol : ∀ w, (A (n+1)).col w ∈ W := fun w => Submodule.subset_span ⟨w, rfl⟩
  have hsome : ∀ a b : Fin n, Pi.single (some (a, b)) (1:ℚ) ∈ LinearMap.range f := by
    intro a b; rw [← psiA_single]; exact hmem _ (W.sub_mem (hcol _) (hcol _))
  have hnone : Pi.single none (1:ℚ) ∈ LinearMap.range f := by
    rw [psiA_one]; exact sub_mem (hmem _ (hcol _)) (sum_mem fun a _ => hsome a a)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro g _
    rw [← Finset.univ_sum_single g]
    refine sum_mem fun o _ => ?_
    have : Pi.single o (g o) = g o • Pi.single o (1:ℚ) := by
      ext; simp [Pi.single_apply]
    rw [this]
    refine Submodule.smul_mem _ _ ?_
    cases o with
    | none => exact hnone
    | some p => exact hsome p.1 p.2
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)]
  simp [Module.finrank_fintype_fun_eq_card]
  ring

end OMA.P478520

namespace OMA.P478520B
open Finset OMA.S_mo_478520

lemma B_eq {N : ℕ} (p : Fin N × Fin N) (w : Equiv.Perm (Fin N)) :
    B N p w = (if w p.1 = p.2 then 1 else 0) - (if w p.2 = p.1 then 1 else 0) := by
  unfold B
  split_ifs <;> simp_all

lemma colB {N : ℕ} (w : Equiv.Perm (Fin N)) :
    (B N).col w = fun p => (if w p.1 = p.2 then 1 else 0) - (if w p.2 = p.1 then 1 else 0) :=
  funext fun p => B_eq p w

def AZ {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) : Prop :=
  (∀ i j, M (i, j) = - M (j, i)) ∧ ∀ i, ∑ j, M (i, j) = 0

lemma az_perm {n : ℕ} (w : Equiv.Perm (Fin (n+1))) : AZ ((B (n+1)).col w) := by
  refine ⟨fun i j => by rw [colB]; ring, fun i => ?_⟩
  rw [colB]
  simp only
  rw [sum_sub_distrib]
  have h1 : ∑ j, (if w i = j then (1:ℚ) else 0) = 1 := by
    rw [Fintype.sum_eq_single (w i) (fun j hj => by simp [Ne.symm hj])]
    simp
  have h2 : ∑ j, (if w j = i then (1:ℚ) else 0) = 1 := by
    rw [Fintype.sum_eq_single (w.symm i) (fun j hj => by
      have : w j ≠ i := fun h => hj (by rw [← h]; simp)
      simp [this])]
    simp
  rw [h1, h2, sub_self]

lemma az_of_mem {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ)
    (h : M ∈ Submodule.span ℚ (Set.range (B (n+1)).col)) : AZ M := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact az_perm w
  | zero => simp [AZ]
  | add x y _ _ hx hy =>
    exact ⟨fun i j => by simp [hx.1 i j, hy.1 i j]; ring,
      fun i => by simp [sum_add_distrib, hx.2 i, hy.2 i]⟩
  | smul a x _ hx =>
    exact ⟨fun i j => by simp [hx.1 i j], fun i => by simp [← mul_sum, hx.2 i]⟩

def psiB (n : ℕ) :
    (Fin (n+1) × Fin (n+1) → ℚ) →ₗ[ℚ] ({p : Fin n × Fin n // p.1 < p.2} → ℚ) :=
  LinearMap.funLeft ℚ ℚ (fun p => (p.1.1.castSucc, p.1.2.castSucc))

lemma psiB_apply {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    psiB n M p = M (p.1.1.castSucc, p.1.2.castSucc) := rfl

lemma psiB_inj {n : ℕ} (M : Fin (n+1) × Fin (n+1) → ℚ) (hM : AZ M) (h0 : psiB n M = 0) :
    M = 0 := by
  have hb : ∀ a b : Fin n, M (a.castSucc, b.castSucc) = 0 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · exact (psiB_apply M ⟨(a, b), h⟩).symm.trans (congrFun h0 _)
    · subst h; have := hM.1 a.castSucc a.castSucc; linarith
    · rw [hM.1]
      have := congrFun h0 ⟨(b, a), h⟩
      rw [psiB_apply] at this
      simp [this]
  have hr : ∀ a : Fin n, M (a.castSucc, Fin.last n) = 0 := by
    intro a
    have := hM.2 a.castSucc
    rw [Fin.sum_univ_castSucc] at this
    simpa [hb] using this
  have hc : ∀ b : Fin n, M (Fin.last n, b.castSucc) = 0 := by
    intro b; rw [hM.1, hr]; simp
  have hl : M (Fin.last n, Fin.last n) = 0 := by
    have := hM.2 (Fin.last n)
    rw [Fin.sum_univ_castSucc] at this
    simpa [hc] using this
  funext ⟨i, j⟩
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [hb, hr, hc, hl]

lemma sig_apply {n : ℕ} (a b x : Fin n) (hab : a ≠ b) :
    (Equiv.swap a.castSucc b.castSucc * Equiv.swap b.castSucc (Fin.last n)) x.castSucc =
      if x = b then Fin.last n else if x = a then b.castSucc else x.castSucc := by
  rw [Equiv.Perm.mul_apply]
  by_cases hxb : x = b
  · subst hxb
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
      (Fin.castSucc_lt_last x).ne']
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxb (Fin.castSucc_injective _ h))
      (Fin.castSucc_lt_last x).ne, if_neg hxb]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxa (Fin.castSucc_injective _ h))
        (fun h => hxb (Fin.castSucc_injective _ h)), if_neg hxa]

lemma psiB_single {n : ℕ} (a b : Fin n) (h : a < b) :
    psiB n ((B (n+1)).col
      (Equiv.swap a.castSucc b.castSucc * Equiv.swap b.castSucc (Fin.last n))) =
      Pi.single ⟨(a, b), h⟩ 1 := by
  ext ⟨⟨c, d⟩, hcd⟩
  rw [psiB_apply, colB, Pi.single_apply]
  simp only
  rw [sig_apply a b c h.ne, sig_apply a b d h.ne]
  have hL : ∀ x : Fin n, Fin.last n ≠ x.castSucc := fun x => (Fin.castSucc_lt_last x).ne'
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> simp_all [Fin.castSucc_inj]
  all_goals exact lt_asymm ‹a < b› ‹b < a›

lemma card_lt (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have : ∀ a : Fin n, ∑ b : Fin n, (if a < b then 1 else 0) = n - 1 - (a : ℕ) := by
    intro a
    rw [← Finset.card_filter, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i)]
  have := Finset.sum_range_reflect (fun i => i) n
  rw [this, Finset.sum_range_id, Nat.choose_two_right]

lemma rankB (n : ℕ) : (B (n+1)).rank = n.choose 2 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  set W := Submodule.span ℚ (Set.range (B (n+1)).col)
  let f := (psiB n).domRestrict W
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact psiB_inj x.1 (az_of_mem x.1 x.2) hx
  have hmem : ∀ x ∈ W, psiB n x ∈ LinearMap.range f := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hcol : ∀ w, (B (n+1)).col w ∈ W := fun w => Submodule.subset_span ⟨w, rfl⟩
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro g _
    rw [← Finset.univ_sum_single g]
    refine sum_mem fun o _ => ?_
    have : Pi.single o (g o) = g o • Pi.single o (1:ℚ) := by
      ext; simp [Pi.single_apply]
    rw [this]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨⟨a, b⟩, h⟩ := o
    rw [← psiB_single a b h]
    exact hmem _ (hcol _)
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩),
    Module.finrank_fintype_fun_eq_card, card_lt]

end OMA.P478520B

theorem OMA.solution : type_of% @OMA.S_mo_478520.main := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [OMA.P478520.rankA]
    simp
  · rw [OMA.P478520B.rankB, Nat.choose_two_right]
    have : n + 1 - 2 = n - 1 := by omega
    rw [this, Nat.add_sub_cancel, mul_comm]
