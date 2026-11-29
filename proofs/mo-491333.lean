import OMAStatements.S_mo_491333

namespace OMA.S_mo_491333

/-- Hall step: a matrix over ℕ with all line sums `k + 1` has a permutation in its support. -/
lemma hall_step {α : Type*} [Fintype α] [DecidableEq α] (B : α → α → ℕ) (k : ℕ)
    (hr : ∀ i, ∑ j, B i j = k + 1) (hc : ∀ j, ∑ i, B i j = k + 1) :
    ∃ f : α → α, Function.Injective f ∧ ∀ i, B i (f i) ≠ 0 := by
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i => Finset.univ.filter (fun j => B i j ≠ 0))).1 (by
      intro s
      set N := s.biUnion (fun i => Finset.univ.filter (fun j => B i j ≠ 0))
      have h1 : ∑ i ∈ s, ∑ j, B i j = ∑ i ∈ s, ∑ j ∈ N, B i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        by_contra h
        exact hj (Finset.mem_biUnion.2 ⟨i, hi, by simpa using h⟩)
      have h2 : ∑ i ∈ s, ∑ j ∈ N, B i j ≤ ∑ j ∈ N, ∑ i, B i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 : s.card * (k + 1) ≤ N.card * (k + 1) := by
        have e1 : ∑ i ∈ s, ∑ j, B i j = s.card * (k + 1) := by
          simp [hr]
        have e2 : ∑ j ∈ N, ∑ i, B i j = N.card * (k + 1) := by
          simp [hc]
        omega
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k))
  exact ⟨f, hf, fun i => by simpa using hmem i⟩

/-- A matrix over ℕ with all line sums `k` is a sum of `k` permutation matrices. -/
lemma decomp {α : Type*} [Fintype α] [DecidableEq α] : ∀ (k : ℕ) (B : α → α → ℕ),
    (∀ i, ∑ j, B i j = k) → (∀ j, ∑ i, B i j = k) →
    ∃ σ : Fin k → Equiv.Perm α, ∀ i j, B i j = ∑ t, if σ t i = j then 1 else 0
  | 0, B, hr, _ => ⟨Fin.elim0, fun i j => by
      have := hr i
      rw [Finset.sum_eq_zero_iff] at this
      simp [this j]⟩
  | k + 1, B, hr, hc => by
      obtain ⟨f, hf, hfB⟩ := hall_step B k hr hc
      let e : Equiv.Perm α := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
      have he : ∀ i, e i = f i := fun i => rfl
      let B' : α → α → ℕ := fun i j => B i j - if e i = j then 1 else 0
      have hle : ∀ i j, (if e i = j then 1 else 0) ≤ B i j := by
        intro i j
        split_ifs with h
        · rw [← h, he]; exact Nat.one_le_iff_ne_zero.2 (hfB i)
        · exact Nat.zero_le _
      have hr' : ∀ i, ∑ j, B' i j = k := by
        intro i
        simp only [B']
        rw [Finset.sum_tsub_distrib _ (fun j _ => hle i j), hr i]
        simp
      have hc' : ∀ j, ∑ i, B' i j = k := by
        intro j
        simp only [B']
        rw [Finset.sum_tsub_distrib _ (fun i _ => hle i j), hc j]
        have : ∀ i, (e i = j) ↔ (i = e.symm j) := fun i => (Equiv.eq_symm_apply e).symm
        simp only [this]
        simp
      obtain ⟨σ', hσ'⟩ := decomp k B' hr' hc'
      refine ⟨Fin.cons e σ', fun i j => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hσ' i j]
      have := hle i j
      simp only [B']
      omega

lemma row_count {n : ℕ} (E : Multiset (Fin n × Fin n)) (i : Fin n) :
    E.countP (fun e => e.1 = i) = ∑ j, E.count (i, j) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.count_cons, Finset.sum_add_distrib]
    congr 1
    obtain ⟨a1, a2⟩ := a
    by_cases h : a1 = i
    · subst h; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, h, Ne.symm h]

lemma col_count {n : ℕ} (E : Multiset (Fin n × Fin n)) (j : Fin n) :
    E.countP (fun e => e.2 = j) = ∑ i, E.count (i, j) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a E ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.count_cons, Finset.sum_add_distrib]
    congr 1
    obtain ⟨a1, a2⟩ := a
    by_cases h : a2 = j
    · subst h; simp [Prod.ext_iff]
    · simp [Prod.ext_iff, h, Ne.symm h]

end OMA.S_mo_491333

open OMA.S_mo_491333 in
theorem OMA.solution : type_of% @OMA.S_mo_491333.main := by
  intro n E hL hU
  cases n with
  | zero =>
    refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext p
    exact Fin.elim0 p.1
  | succ m =>
    simp only [Nat.add_sub_cancel] at hL hU ⊢
    let B : Option (Fin (m + 1)) → Option (Fin (m + 1)) → ℕ := fun x y =>
      match x, y with
      | some i, some j => E.count (i, j)
      | none, none => 0
      | some _, none => 1
      | none, some _ => 1
    have hr : ∀ x, ∑ y, B x y = m + 1 := by
      intro x
      cases x with
      | none => simp [B, Fintype.sum_option]
      | some i =>
        have := hL i
        rw [row_count] at this
        simp [B, Fintype.sum_option, this]
        omega
    have hc : ∀ y, ∑ x, B x y = m + 1 := by
      intro y
      cases y with
      | none => simp [B, Fintype.sum_option]
      | some j =>
        have := hU j
        rw [col_count] at this
        simp [B, Fintype.sum_option, this]
        omega
    obtain ⟨σ, hσ⟩ := decomp (m + 1) B hr hc
    have hnone : ∀ t, σ t none ≠ none := by
      intro t h
      have h0 := hσ none none
      have h1 : (∑ t, if σ t none = none then 1 else 0) = 0 := by simpa [B] using h0.symm
      rw [Finset.sum_eq_zero_iff] at h1
      simpa [h] using h1 t (Finset.mem_univ _)
    refine ⟨fun t => Finset.univ.filter
      (fun p : Fin (m + 1) × Fin (m + 1) => σ t (some p.1) = some p.2), fun t => ⟨?_, ?_⟩, ?_⟩
    · intro e he f hf h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hf
      rcases h with h | h
      · refine Prod.ext h ?_
        rw [h] at he
        rw [he] at hf
        exact Option.some_injective _ hf
      · have : σ t (some e.1) = σ t (some f.1) := by rw [he, hf, h]
        exact Prod.ext (Option.some_injective _ ((σ t).injective this)) h
    · rw [Finset.card_filter, Fintype.sum_prod_type]
      dsimp only
      have h1 : ∀ x : Option (Fin (m + 1)), (∑ y, if σ t x = y then 1 else 0) = 1 := by
        intro x
        simp
      have h2 : (∑ x, if σ t x = none then 1 else 0) = 1 := by
        have : ∀ x, (σ t x = none) ↔ (x = (σ t).symm none) :=
          fun x => (Equiv.eq_symm_apply _).symm
        simp only [this]
        simp
      have h3 : ∀ i, (∑ j, if σ t (some i) = some j then 1 else 0) +
          (if σ t (some i) = none then 1 else 0) = 1 := by
        intro i
        have := h1 (some i)
        rw [Fintype.sum_option] at this
        omega
      rw [Fintype.sum_option] at h2
      simp only [hnone t, if_false, zero_add] at h2
      have h4 := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => h3 i)
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h4
      omega
    · ext p
      rw [Multiset.count_sum']
      have h := hσ (some p.1) (some p.2)
      rw [show E.count p = B (some p.1) (some p.2) from rfl, h]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Multiset.count_eq_of_nodup (Finset.nodup _)]
      simp
