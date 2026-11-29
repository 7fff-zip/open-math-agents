import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3
import Mathlib
namespace OMAProof76262H2
open EuclideanGeometry
open scoped Classical
lemma caro_wei {V : Type*} [DecidableEq V] (E : Finset (V × V)) (hloop : ∀ uv ∈ E, uv.1 ≠ uv.2) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n → ∃ T ⊆ U, (∀ u ∈ T, ∀ v ∈ T, (u, v) ∉ E) ∧
      ∑ u ∈ U, (1 : ℝ) / ((U.filter (fun v => (u, v) ∈ E ∨ (v, u) ∈ E)).card + 1) ≤ T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  rcases U.eq_empty_or_nonempty with he | hne
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp [he]⟩
  obtain ⟨v, hvU, hvmin⟩ := Finset.exists_min_image U
    (fun u => (U.filter (fun w => (u, w) ∈ E ∨ (w, u) ∈ E)).card) hne
  set Nv := U.filter (fun w => (v, w) ∈ E ∨ (w, v) ∈ E) with hNv
  have hvN : v ∉ Nv := by
    intro h
    obtain ⟨-, h1 | h1⟩ := Finset.mem_filter.mp h
    · exact hloop _ h1 rfl
    · exact hloop _ h1 rfl
  have hsubN : insert v Nv ⊆ U := Finset.insert_subset hvU (Finset.filter_subset _ _)
  set U' := U \ insert v Nv with hU'
  have hlt : U'.card < n := by
    have := Finset.card_sdiff_add_card_eq_card hsubN
    rw [Finset.card_insert_of_notMem hvN] at this
    have e : U'.card = (U \ insert v Nv).card := rfl
    rw [← hU]; omega
  obtain ⟨T', hT'U', hT'ind, hT'sum⟩ := ih U'.card hlt U' rfl
  have hvT' : v ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'U' h)).2 (Finset.mem_insert_self _ _)
  have hnot : ∀ y ∈ U', ¬ ((v, y) ∈ E ∨ (y, v) ∈ E) := by
    intro y hy hadj
    obtain ⟨hyU, hyN⟩ := Finset.mem_sdiff.mp hy
    exact hyN (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj⟩))
  refine ⟨insert v T', Finset.insert_subset hvU (hT'U'.trans Finset.sdiff_subset), ?_, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with hxv | hxT
    · rcases Finset.mem_insert.mp hy with hyv | hyT
      · rw [hxv, hyv]; exact fun h => hloop _ h rfl
      · rw [hxv]; exact fun h => hnot y (hT'U' hyT) (Or.inl h)
    · rcases Finset.mem_insert.mp hy with hyv | hyT
      · rw [hyv]; exact fun h => hnot x (hT'U' hxT) (Or.inr h)
      · exact hT'ind x hxT y hyT
  · rw [Finset.card_insert_of_notMem hvT', ← Finset.sum_sdiff hsubN]
    have h1 : ∑ x ∈ insert v Nv, (1 : ℝ) / ((U.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card + 1)
        ≤ 1 := by
      calc ∑ x ∈ insert v Nv, (1 : ℝ) / ((U.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card + 1)
          ≤ ∑ _x ∈ insert v Nv, (1 : ℝ) / (Nv.card + 1) := by
            apply Finset.sum_le_sum
            intro x hx
            apply one_div_le_one_div_of_le (by positivity)
            have := hvmin x (hsubN hx)
            exact_mod_cast Nat.add_le_add_right this 1
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_insert_of_notMem hvN, nsmul_eq_mul]
            push_cast
            field_simp
    have h2 : ∑ x ∈ U', (1 : ℝ) / ((U.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card + 1)
        ≤ ∑ x ∈ U', (1 : ℝ) / ((U'.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card + 1) := by
      apply Finset.sum_le_sum
      intro x hx
      apply one_div_le_one_div_of_le (by positivity)
      have : (U'.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card ≤
          (U.filter (fun w => (x, w) ∈ E ∨ (w, x) ∈ E)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      exact_mod_cast Nat.add_le_add_right this 1
    push_cast
    linarith

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H2 := by
  intro V U E C hE hloop
  classical
  obtain ⟨T, hTU, hind, hsum⟩ := caro_wei E hloop U.card U rfl
  refine ⟨T, hTU, ?_, hind⟩
  set d : V → ℕ := fun u => (U.filter (fun v => (u, v) ∈ E ∨ (v, u) ∈ E)).card with hd
  have hdeg : ∀ u, d u ≤ (E.filter (fun e => e.1 = u)).card + (E.filter (fun e => e.2 = u)).card := by
    intro u
    have hsub : U.filter (fun v => (u, v) ∈ E ∨ (v, u) ∈ E) ⊆
        (E.filter (fun e => e.1 = u)).image Prod.snd ∪ (E.filter (fun e => e.2 = u)).image Prod.fst := by
      intro v hv
      obtain ⟨-, h | h⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hfib : ∀ g : V × V → V, ∑ u ∈ U, (E.filter (fun e => g e = u)).card ≤ E.card := by
    intro g
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ e ∈ E, ∑ u ∈ U, (if g e = u then 1 else 0) ≤ ∑ _e ∈ E, 1 := by
          apply Finset.sum_le_sum
          intro e _
          rw [Finset.sum_ite_eq]
          split_ifs <;> omega
      _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsumd : ∑ u ∈ U, d u ≤ 2 * C * U.card := by
    have h1 := Finset.sum_le_sum (fun u (_ : u ∈ U) => hdeg u)
    rw [Finset.sum_add_distrib] at h1
    have h2 := hfib Prod.fst
    have h3 := hfib Prod.snd
    have : ∑ u ∈ U, d u ≤ 2 * E.card := by omega
    calc ∑ u ∈ U, d u ≤ 2 * E.card := this
      _ ≤ 2 * (C * U.card) := Nat.mul_le_mul_left _ hE
      _ = 2 * C * U.card := by ring
  set a : ℝ := 2 * C + 1 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have htan : ∀ x : ℝ, 0 < x → 2 / a - x / a ^ 2 ≤ 1 / x := by
    intro x hx
    have h : 1 / x - (2 / a - x / a ^ 2) = (a - x) ^ 2 / (x * a ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (a - x) ^ 2 / (x * a ^ 2) := by positivity
    linarith
  have hlow : ∑ u ∈ U, (2 / a - ((d u : ℝ) + 1) / a ^ 2) ≤ ∑ u ∈ U, (1 : ℝ) / ((d u : ℝ) + 1) :=
    Finset.sum_le_sum (fun u _ => htan _ (by positivity))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hlow
  have hsumdR : ∑ u ∈ U, (d u : ℝ) ≤ 2 * C * U.card := by exact_mod_cast hsumd
  have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have key : (U.card : ℝ) / a ≤ T.card := by
    have e : (U.card : ℝ) * (2 / a) - (∑ u ∈ U, (d u : ℝ) + U.card) / a ^ 2 ≥ U.card / a := by
      have h1 : (∑ u ∈ U, (d u : ℝ) + U.card) / a ^ 2 ≤ (a * U.card) / a ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [ha]; linarith
      have h2 : (a * U.card) / a ^ 2 = U.card / a := by field_simp
      have h3 : (U.card : ℝ) * (2 / a) = 2 * (U.card / a) := by ring
      linarith
    have hs : ∑ u ∈ U, (1 : ℝ) / ((d u : ℝ) + 1) ≤ T.card := hsum
    linarith
  have h2 : (U.card : ℝ) ≤ a * T.card := by
    rw [div_le_iff₀ ha0] at key; linarith
  have h3 : a * (T.card : ℝ) ≤ 4 * (C + 1) * T.card := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [ha]; linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
  have : (U.card : ℝ) ≤ ((4 * (C + 1) * T.card : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

end OMAProof76262H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H2 := OMAProof76262H2.main
