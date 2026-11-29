import OMAStatements.S_mo_275738

open Equiv

namespace OMA.P275738

variable {n r : ℕ} {d : Fin (r + 2) → ℕ}

lemma block_exists (h0 : d 0 = 0) (hN : d (Fin.last (r + 1)) = n + 1) (x : Fin (n + 1)) :
    ∃ j : Fin (r + 1), d j.castSucc ≤ x.val ∧ x.val < d j.succ := by
  classical
  let F := Finset.univ.filter (fun j : Fin (r + 1) => d j.castSucc ≤ x.val)
  have hF : F.Nonempty := ⟨0, by simp [F, h0]⟩
  refine ⟨F.max' hF, (Finset.mem_filter.1 (F.max'_mem hF)).2, ?_⟩
  by_contra hlt
  push_neg at hlt
  set j := F.max' hF with hjdef
  by_cases hj : j = Fin.last r
  · rw [hj, Fin.succ_last, hN] at hlt; omega
  · have hj' : j.val + 1 < r + 1 := by
      have := Fin.val_lt_last hj; omega
    let k : Fin (r + 1) := ⟨j.val + 1, hj'⟩
    have hk : k ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have : k.castSucc = j.succ := by ext; simp [k]
      rw [this]; exact hlt
    have h2 := F.le_max' k hk
    rw [← hjdef] at h2
    have h3 : k.val ≤ j.val := h2
    simp [k] at h3

lemma block_unique (hd : StrictMono d) {x : ℕ} {j k : Fin (r + 1)}
    (hj : d j.castSucc ≤ x ∧ x < d j.succ) (hk : d k.castSucc ≤ x ∧ x < d k.succ) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : j.succ ≤ k.castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact h
    have := hd.monotone h1; omega
  · have h1 : k.succ ≤ j.castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact h
    have := hd.monotone h1; omega

section
variable (f : Fin (n + 1) → Fin (r + 1))
  (hf : ∀ x, d (f x).castSucc ≤ x.val ∧ x.val < d (f x).succ)
include hf

lemma blk_iff (hd : StrictMono d) (x : Fin (n + 1)) (j : Fin (r + 1)) :
    f x = j ↔ d j.castSucc ≤ x.val ∧ x.val < d j.succ := by
  constructor
  · rintro rfl; exact hf x
  · intro h; exact block_unique hd (hf x) h

lemma blk_mono (hd : StrictMono d) {x y : Fin (n + 1)} (hxy : x ≤ y) : f x ≤ f y := by
  by_contra h
  push_neg at h
  have h1 : (f y).succ ≤ (f x).castSucc := by
    rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact h
  have := hd.monotone h1
  have := hf x; have := hf y
  have : x.val ≤ y.val := hxy
  omega

lemma gen_iff (hd : StrictMono d) (i : Fin n) :
    (i.val + 1) ∉ Set.range d ↔ f i.castSucc = f i.succ := by
  constructor
  · intro hi
    symm
    rw [blk_iff f hf hd]
    have h := hf i.castSucc
    simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
    refine ⟨by omega, ?_⟩
    rcases Nat.lt_or_ge (i.val + 1) (d (f i.castSucc).succ) with h' | h'
    · exact h'
    · exfalso; apply hi; exact ⟨(f i.castSucc).succ, by omega⟩
  · rintro he ⟨j, hj⟩
    have h1 := hf i.castSucc
    have h2 := hf i.succ
    rw [← he] at h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    have a1 : (f i.castSucc).castSucc < j := hd.lt_iff_lt.1 (by omega)
    have a2 : j < (f i.castSucc).succ := hd.lt_iff_lt.1 (by omega)
    rw [Fin.lt_def] at a1 a2
    simp only [Fin.val_succ, Fin.val_castSucc] at a1 a2
    omega

/-- The permutations preserving every block `[d j, d (j+1))`. -/
def H : Subgroup (Perm (Fin (n + 1))) where
  carrier := {w | ∀ x, f (w x) = f x}
  mul_mem' := by
    intro a b ha hb x
    simp only [Set.mem_ofPred_eq, Perm.mul_apply] at ha hb ⊢
    rw [ha, hb]
  one_mem' := by intro x; simp
  inv_mem' := by
    intro a ha x
    have := ha (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from by simp] at this
    exact this.symm

end

lemma swap_mem_H (f : Fin (n + 1) → Fin (r + 1)) {x y : Fin (n + 1)} (h : f x = f y) :
    ∀ z, f (swap x y z) = f z := by
  intro z
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

end OMA.P275738

open OMA.P275738

theorem OMA.solution : type_of% @OMA.S_mo_275738.main := by
  intro n r d hd h0 hN
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin (n + 1) → Fin (r + 1),
      ∀ x, d (f x).castSucc ≤ x.val ∧ x.val < d (f x).succ :=
    ⟨fun x => (block_exists h0 hN x).choose, fun x => (block_exists h0 hN x).choose_spec⟩
  set K := OMA.S_mo_275738.WP n r d
  -- swaps inside one block lie in K
  have hswap : ∀ k : ℕ, ∀ x y : Fin (n + 1), y.val = x.val + k → f x = f y → swap x y ∈ K := by
    intro k
    induction k with
    | zero =>
      intro x y hxy _
      have : x = y := Fin.ext (by omega)
      subst this; rw [swap_self]; exact K.one_mem
    | succ k ih =>
      intro x y hxy hfxy
      have hk : x.val + k < n := by have := y.isLt; omega
      let i : Fin n := ⟨x.val + k, hk⟩
      have hyi : i.succ = y := Fin.ext (by simp [i]; omega)
      have hxy' : x ≤ i.castSucc := by rw [Fin.le_def]; simp [i]
      have hy'y : i.castSucc ≤ y := by rw [Fin.le_def]; simp [i]; omega
      have m1 := blk_mono f hf hd hxy'
      have m2 := blk_mono f hf hd hy'y
      have hfy' : f i.castSucc = f y := le_antisymm m2 (hfxy ▸ m1)
      have hsig : swap i.castSucc y ∈ K := by
        apply Subgroup.subset_closure
        refine ⟨i, (gen_iff f hf hd i).2 (by rw [hyi]; exact hfy'), ?_⟩
        rw [OMA.S_mo_275738.sigma, hyi]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · have : x = i.castSucc := Fin.ext (by simp [i, hk0])
        rw [this]; exact hsig
      · have hx1 : swap x i.castSucc ∈ K :=
          ih x i.castSucc (by simp [i]) (hfxy.trans hfy'.symm)
        have hne1 : x ≠ i.castSucc := fun h => by
          have := congrArg Fin.val h; simp [i] at this; omega
        have hne2 : x ≠ y := fun h => by
          have := congrArg Fin.val h; omega
        have : swap x y = swap i.castSucc y * swap x i.castSucc * swap i.castSucc y := by
          rw [swap_mul_swap_mul_swap hne1 hne2, swap_comm]
        rw [this]
        exact K.mul_mem (K.mul_mem hsig hx1) hsig
  have hswap' : ∀ x y : Fin (n + 1), f x = f y → swap x y ∈ K := by
    intro x y h
    rcases le_total x.val y.val with hle | hle
    · exact hswap (y.val - x.val) x y (by omega) h
    · rw [swap_comm]; exact hswap (x.val - y.val) y x (by omega) h.symm
  have hKH : K = H f := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).2
      rintro w ⟨i, hi, rfl⟩
      exact swap_mem_H f ((gen_iff f hf hd i).1 hi)
    · intro σ hσ
      induction' h : σ.support.card using Nat.strong_induction_on with m ih generalizing σ
      by_cases h1 : σ = 1
      · rw [h1]; exact K.one_mem
      · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
          by_contra hc; push_neg at hc; exact h1 (Equiv.ext hc)
        have hlt := Equiv.Perm.card_support_swap_mul hx
        have hs : swap x (σ x) ∈ H f := swap_mem_H f (hσ x).symm
        have hτ : swap x (σ x) * σ ∈ H f := (H f).mul_mem hs hσ
        have hτK := ih _ (h ▸ hlt) hτ rfl
        have heq : σ = swap x (σ x) * (swap x (σ x) * σ) := by
          rw [← mul_assoc, swap_mul_self, one_mul]
        rw [heq]; exact K.mul_mem (hswap' x (σ x) (hσ x).symm) hτK
  -- cardinalities
  have hfib : ∀ j : Fin (r + 1), Fintype.card {a // f a = j} = d j.succ - d j.castSucc := by
    intro j
    have hle : d j.succ ≤ n + 1 := hN ▸ hd.monotone (Fin.le_last _)
    rw [Fintype.card_subtype]
    rw [← Finset.card_map Fin.valEmbedding]
    rw [show (Finset.univ.filter (fun a => f a = j)).map Fin.valEmbedding =
        Finset.Ico (d j.castSucc) (d j.succ) by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (blk_iff f hf hd a j).1 ha
      · intro hm
        exact ⟨⟨m, by omega⟩, (blk_iff f hf hd _ j).2 hm, rfl⟩]
    exact Nat.card_Ico _ _
  have hcardH : Nat.card (H f) = ∏ j : Fin (r + 1), (d j.succ - d j.castSucc).factorial := by
    have e : Nat.card (H f) = Fintype.card {g : Perm (Fin (n + 1)) // f ∘ g = f} := by
      rw [← Nat.card_eq_fintype_card]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun g => by
        constructor
        · intro hg; funext x; exact hg x
        · intro hg x; exact congrFun hg x)
    rw [e, DomMulAct.stabilizer_card]
    exact Finset.prod_congr rfl (fun j _ => by rw [hfib j])
  have hidx := (K).index_mul_card
  rw [hKH, hcardH, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hidx
  have hpos : (∏ j : Fin (r + 1), ((d j.succ - d j.castSucc).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun j _ => by positivity)
  rw [eq_div_iff hpos]
  have : ((H f).index : ℚ) * (∏ j : Fin (r + 1), ((d j.succ - d j.castSucc).factorial : ℚ)) =
      ((n + 1).factorial : ℚ) := by exact_mod_cast hidx
  rw [hKH]
  exact this
