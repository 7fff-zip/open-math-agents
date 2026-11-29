import OMAStatements.S_arxiv_2001_09123

open scoped BigOperators
open Finset

namespace OMA_2001_09123

/-!
## Part 1: Attainability (Lower Bound)
-/

private lemma decomposeFin_fst_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
  have h := Equiv.Perm.decomposeFin.symm_apply_apply σ
  have h0 := congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f 0) h
  rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
  exact h0

private lemma card_perm_fix_zero (n : ℕ) (hn : 1 ≤ n) :
    ({σ : Equiv.Perm (Fin n) | σ ⟨0, hn⟩ = ⟨0, hn⟩} : Set (Equiv.Perm (Fin n))).ncard =
      (n - 1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have h0eq : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
  let e : {σ : Equiv.Perm (Fin (m + 1)) // σ ⟨0, hn⟩ = ⟨0, hn⟩} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun ⟨σ, _⟩ => (Equiv.Perm.decomposeFin σ).2
      invFun := fun τ => ⟨Equiv.Perm.decomposeFin.symm (0, τ), by
        rw [h0eq]; exact Equiv.Perm.decomposeFin_symm_apply_zero (0 : Fin (m + 1)) τ⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        dsimp only
        have h1 : (Equiv.Perm.decomposeFin σ).1 = 0 := by
          rw [decomposeFin_fst_eq]; exact hσ
        have hpair : (0, (Equiv.Perm.decomposeFin σ).2) = Equiv.Perm.decomposeFin σ :=
          Prod.ext h1.symm rfl
        rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]
      right_inv := fun τ => by
        dsimp only
        exact congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, τ)) }
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_perm, Fintype.card_fin])

private lemma attain_odd (n : ℕ) (hn : 3 ≤ n) (_hodd : Odd n) :
    (n - 1).factorial ∈
      {k : ℕ | ∃ w v : Fin n → ℝ, w ≠ 0 ∧ Function.Injective v ∧ ∑ i, v i ≠ 0 ∧
        k = OMA.S_arxiv_2001_09123.cnt n w v} := by
  have hn1 : 1 ≤ n := by omega
  let w : Fin n → ℝ := fun i => if i = ⟨0, hn1⟩ then 1 else 0
  let v : Fin n → ℝ := fun i => (i.val : ℝ)
  refine ⟨w, v, ?_, ?_, ?_, ?_⟩
  · intro hw
    have h0 : w ⟨0, hn1⟩ = 0 := congrFun hw ⟨0, hn1⟩
    simp [w] at h0
  · intro i j hij
    have hval : i.val = j.val := by
      change (i.val : ℝ) = (j.val : ℝ) at hij
      exact_mod_cast hij
    exact Fin.ext hval
  · have hpos : (0 : ℝ) < ∑ i : Fin n, v i := by
      have h1mem : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := mem_univ _
      have hle := Finset.single_le_sum (f := v) (fun i _ => Nat.cast_nonneg i.val) h1mem
      have hv1 : (0 : ℝ) < v ⟨1, by omega⟩ := by simp [v]
      linarith
    exact ne_of_gt hpos
  · unfold OMA.S_arxiv_2001_09123.cnt
    have hset : {σ : Equiv.Perm (Fin n) | ∑ i : Fin n, w i * v (σ i) = 0} =
        {σ : Equiv.Perm (Fin n) | σ ⟨0, hn1⟩ = ⟨0, hn1⟩} := by
      ext σ
      simp only [Set.mem_ofPred_eq, w, v]
      have hsum : ∑ i : Fin n, (if i = ⟨0, hn1⟩ then (1 : ℝ) else 0) * ((σ i).val : ℝ) =
          ((σ ⟨0, hn1⟩).val : ℝ) := by
        rw [Finset.sum_eq_single ⟨0, hn1⟩]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum, Nat.cast_eq_zero, Fin.ext_iff]
    rw [hset, card_perm_fix_zero n hn1]

private lemma card_perm_fix_zero_one (m : ℕ) :
    Fintype.card {τ : Equiv.Perm (Fin (m + 2)) // τ 0 = 0 ∧ τ 1 = 1} = m.factorial := by
  let e : {τ : Equiv.Perm (Fin (m + 2)) // τ 0 = 0 ∧ τ 1 = 1} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun ⟨τ, _⟩ => (Equiv.Perm.decomposeFin (Equiv.Perm.decomposeFin τ).2).2
      invFun := fun ρ =>
        let τ1 : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, ρ)
        let τ : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin.symm (0, τ1)
        ⟨τ, by
          constructor
          · exact Equiv.Perm.decomposeFin_symm_apply_zero (0 : Fin (m + 2)) τ1
          · rw [show τ = Equiv.Perm.decomposeFin.symm (0, τ1) from rfl,
                Equiv.Perm.decomposeFin_symm_apply_one]
            have hτ1 : τ1 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero (0 : Fin (m + 1)) ρ
            rw [hτ1]; simp⟩
      left_inv := fun ⟨τ, h0, h1⟩ => by
        apply Subtype.ext
        dsimp only
        set τ1 := (Equiv.Perm.decomposeFin τ).2 with hτ1_def
        have hf0 : (Equiv.Perm.decomposeFin τ).1 = 0 := by rw [decomposeFin_fst_eq]; exact h0
        have hτeq : Equiv.Perm.decomposeFin.symm (0, τ1) = τ := by
          have : (0, τ1) = Equiv.Perm.decomposeFin τ := Prod.ext hf0.symm rfl
          rw [this, Equiv.Perm.decomposeFin.symm_apply_apply]
        have hτ1_0 : τ1 0 = 0 := by
          have h := Equiv.Perm.decomposeFin_symm_apply_one τ1 (0 : Fin (m + 2))
          rw [hτeq, h1] at h
          simp only [Equiv.swap_self, Equiv.refl_apply] at h
          exact Fin.succ_inj.mp h.symm
        have hf1 : (Equiv.Perm.decomposeFin τ1).1 = 0 := by rw [decomposeFin_fst_eq]; exact hτ1_0
        have hτ1eq : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin τ1).2) = τ1 := by
          have : (0, (Equiv.Perm.decomposeFin τ1).2) = Equiv.Perm.decomposeFin τ1 :=
            Prod.ext hf1.symm rfl
          rw [this, Equiv.Perm.decomposeFin.symm_apply_apply]
        rw [hτ1eq, hτeq]
      right_inv := fun ρ => by
        dsimp only
        set τ1 := Equiv.Perm.decomposeFin.symm (0, ρ)
        have h1 : (Equiv.Perm.decomposeFin (Equiv.Perm.decomposeFin.symm (0, τ1))).2 = τ1 :=
          congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, τ1))
        rw [h1]
        exact congrArg Prod.snd (Equiv.Perm.decomposeFin.apply_symm_apply (0, ρ)) }
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_perm, Fintype.card_fin])

private lemma card_perm_pair_rev (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    ({σ : Equiv.Perm (Fin n) | (σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val = n - 1} :
        Set (Equiv.Perm (Fin n))).ncard = n * (n - 2).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hrev_ne : ∀ x : Fin (m + 2), Fin.rev x ≠ x := by
    intro x hx
    have hval : m + 1 - x.val = x.val := by
      have := congrArg Fin.val hx
      simp [Fin.val_rev] at this
      omega
    obtain ⟨k, hk⟩ := heven
    omega
  let α : Fin (m + 2) → Equiv.Perm (Fin (m + 2)) := fun x =>
    Equiv.swap (Equiv.swap (0 : Fin (m + 2)) x 1) (Fin.rev x) * Equiv.swap 0 x
  have hα0 : ∀ x : Fin (m + 2), α x 0 = x := by
    intro x
    simp only [α, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    have hne1 : x ≠ Equiv.swap (0 : Fin (m + 2)) x 1 := by
      intro h
      have h01 : (0 : Fin (m + 2)) = 1 :=
        (Equiv.swap (0 : Fin (m + 2)) x).injective (by simp [← h])
      simp at h01
    exact Equiv.swap_apply_of_ne_of_ne hne1 (Ne.symm (hrev_ne x))
  have hα1 : ∀ x : Fin (m + 2), α x 1 = Fin.rev x := by
    intro x
    simp [α]
  let e1 : {σ : Equiv.Perm (Fin (m + 2)) //
      (σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val = m + 2 - 1} ≃
      Fin (m + 2) × {τ : Equiv.Perm (Fin (m + 2)) // τ 0 = 0 ∧ τ 1 = 1} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        let x := σ 0
        ⟨x, ⟨(α x)⁻¹ * σ, by
          constructor
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            exact (α x).symm_apply_eq.mpr (hα0 x).symm
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            have hσ1 : σ 1 = Fin.rev x := by
              apply Fin.ext
              rw [Fin.val_rev]
              have hval : (σ 0).val + (σ 1).val = m + 1 := hσ
              omega
            exact (α x).symm_apply_eq.mpr (by rw [hα1, hσ1])⟩⟩
      invFun := fun ⟨x, ⟨τ, h0, h1⟩⟩ =>
        ⟨α x * τ, by
          have hs0 : (α x * τ) 0 = x := by simp [h0, hα0]
          have hs1 : (α x * τ) 1 = Fin.rev x := by simp [h1, hα1]
          change ((α x * τ) 0).val + ((α x * τ) 1).val = m + 2 - 1
          rw [hs0, hs1, Fin.val_rev]
          omega⟩
      left_inv := fun ⟨σ, _⟩ => by
        apply Subtype.ext
        dsimp only
        simp [← mul_assoc]
      right_inv := fun ⟨x, ⟨τ, h0, h1⟩⟩ => by
        dsimp only
        have hs0 : (α x * τ) 0 = x := by simp [h0, hα0]
        apply Prod.ext
        · exact hs0
        · apply Subtype.ext; simp [hs0, ← mul_assoc] }
  exact (Fintype.card_congr e1).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, card_perm_fix_zero_one])

private lemma attain_even (n : ℕ) (hn : 3 ≤ n) (heven : Even n) :
    n * (n - 2).factorial ∈
      {k : ℕ | ∃ w v : Fin n → ℝ, w ≠ 0 ∧ Function.Injective v ∧ ∑ i, v i ≠ 0 ∧
        k = OMA.S_arxiv_2001_09123.cnt n w v} := by
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hn4 : 4 ≤ n := by omega
  let w : Fin n → ℝ := fun i => if i.val < 2 then ((m : ℝ) - 1) else -1
  let v : Fin n → ℝ := fun i => (i.val : ℝ) + 1
  refine ⟨w, v, ?_, ?_, ?_, ?_⟩
  · intro hw
    have h0 : w ⟨0, by omega⟩ = 0 := congrFun hw ⟨0, by omega⟩
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    simp [w] at h0
    linarith
  · intro i j hij
    simp only [v, add_left_inj, Nat.cast_inj] at hij
    exact Fin.ext hij
  · have hpos : (0 : ℝ) < ∑ i : Fin n, v i := by
      have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := mem_univ _
      have hle := Finset.single_le_sum (f := v) (fun i _ => by positivity) h0mem
      have hv0 : (0 : ℝ) < v ⟨0, by omega⟩ := by simp [v]
      linarith
    exact ne_of_gt hpos
  · unfold OMA.S_arxiv_2001_09123.cnt
    have hsum_v : ∑ i : Fin n, v i = (m : ℝ) * ((n : ℝ) + 1) := by
      have h1 : ∑ i : Fin n, (i.val : ℝ) = ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) n]
        simp
      have h2 : 2 * (∑ k ∈ Finset.range n, k) = n * (n - 1) := by
        rw [Finset.sum_range_id]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hsum_all : ∑ i : Fin n, v i = (∑ i : Fin n, (i.val : ℝ)) + (n : ℝ) := by
        simp [v, Finset.sum_add_distrib]
      rw [hsum_all, h1]
      have h2R : (2 : ℝ) * ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [← hsub]
        exact_mod_cast h2
      have hmR : (n : ℝ) = (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hset : {σ : Equiv.Perm (Fin n) | ∑ i : Fin n, w i * v (σ i) = 0} =
        {σ : Equiv.Perm (Fin n) | (σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val = n - 1} := by
      ext σ
      simp only [Set.mem_ofPred_eq]
      have hsplit : ∑ i : Fin n, w i * v (σ i) =
          (m : ℝ) * (v (σ ⟨0, by omega⟩) + v (σ ⟨1, by omega⟩)) - ∑ i : Fin n, v (σ i) := by
        have hrew : ∀ i : Fin n,
            w i * v (σ i) = (if i.val < 2 then (m : ℝ) * v (σ i) else 0) - v (σ i) := by
          intro i
          dsimp only [w]
          split_ifs <;> ring
        simp_rw [hrew, Finset.sum_sub_distrib]
        congr 1
        have hpair : (Finset.univ.filter (fun i : Fin n => i.val < 2)) =
            {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
          omega
        rw [← Finset.sum_filter, hpair, Finset.sum_pair]
        · ring
        · intro h; simp [Fin.ext_iff] at h
      have hperm : ∑ i : Fin n, v (σ i) = ∑ i : Fin n, v i :=
        Equiv.sum_comp σ v
      rw [hsplit, hperm, hsum_v]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hfact : (m : ℝ) * (v (σ ⟨0, by omega⟩) + v (σ ⟨1, by omega⟩)) -
          (m : ℝ) * ((n : ℝ) + 1) =
          (m : ℝ) * (v (σ ⟨0, by omega⟩) + v (σ ⟨1, by omega⟩) - ((n : ℝ) + 1)) := by ring
      rw [hfact, mul_eq_zero, or_iff_right hm_ne, sub_eq_zero]
      simp only [v]
      constructor
      · intro heq
        have hnat : (σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val + 1 = n := by
          have hR : ((σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val + 1 : ℝ) = (n : ℝ) := by
            linarith
          exact_mod_cast hR
        omega
      · intro hnat
        have hsum_nat : (σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val + 1 = n := by omega
        have hR : (((σ ⟨0, by omega⟩).val + (σ ⟨1, by omega⟩).val + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hsum_nat
        push_cast at hR
        linarith
    rw [hset, card_perm_pair_rev n hn4 ⟨m, hm⟩]

/-!
## Part 2: Poset L(a, n - a) and Elementary sl_2 + Hall Sperner Theorem
-/

private abbrev P (n a : ℕ) := {S : Finset (Fin n) // S.card = a}

private def sumVal {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ x ∈ S, x.val

private def maxSum (n a : ℕ) : ℕ := ∑ j : Fin a, (n - a + j.val)

private def rk {n a : ℕ} (S : P n a) : ℕ := maxSum n a - sumVal S.1

private lemma orderEmb_val_ge {n a : ℕ} (S : P n a) (j : Fin a) :
    j.val ≤ (S.1.orderEmbOfFin S.2 j).val := by
  induction hj : j.val generalizing j with
  | zero => omega
  | succ k ih =>
    let j' : Fin a := ⟨k, by omega⟩
    have hlt : j' < j := by simp [Fin.lt_def, j', hj]
    have h1 := ih j' rfl
    have h2 : (S.1.orderEmbOfFin S.2 j').val < (S.1.orderEmbOfFin S.2 j).val :=
      (S.1.orderEmbOfFin S.2).strictMono hlt
    omega

private lemma orderEmb_val_le {n a : ℕ} (ha : a ≤ n) (S : P n a) (j : Fin a) :
    (S.1.orderEmbOfFin S.2 j).val ≤ n - a + j.val := by
  have haux : ∀ d (j : Fin a), a - 1 - j.val = d →
      (S.1.orderEmbOfFin S.2 j).val ≤ n - a + j.val := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have htop := (S.1.orderEmbOfFin S.2 j).isLt
      have hja := j.isLt
      omega
    | succ d ih =>
      intro j hj
      have hja := j.isLt
      let j' : Fin a := ⟨j.val + 1, by omega⟩
      have hlt : j < j' := by simp [Fin.lt_def, j']
      have h1 : (S.1.orderEmbOfFin S.2 j').val ≤ n - a + j'.val := ih j' (by simp [j']; omega)
      have hj'val : j'.val = j.val + 1 := rfl
      have h2 : (S.1.orderEmbOfFin S.2 j).val < (S.1.orderEmbOfFin S.2 j').val :=
        (S.1.orderEmbOfFin S.2).strictMono hlt
      omega
  exact haux (a - 1 - j.val) j rfl

private lemma sumVal_eq_sum_orderEmb {n a : ℕ} (S : P n a) :
    sumVal S.1 = ∑ j : Fin a, (S.1.orderEmbOfFin S.2 j).val := by
  unfold sumVal
  symm
  refine Finset.sum_nbij (fun j => S.1.orderEmbOfFin S.2 j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.orderEmbOfFin_mem S.1 S.2 j
  · intro j1 _ j2 _ h; exact (S.1.orderEmbOfFin S.2).injective h
  · intro x hx
    have hrange := Finset.range_orderEmbOfFin S.1 S.2
    have hx' : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [hrange]; exact hx
    obtain ⟨j, rfl⟩ := hx'
    exact ⟨j, mem_univ j, rfl⟩
  · intro j _; rfl

private lemma sumVal_le_maxSum {n a : ℕ} (ha : a ≤ n) (S : P n a) :
    sumVal S.1 ≤ maxSum n a := by
  rw [sumVal_eq_sum_orderEmb S]
  exact Finset.sum_le_sum (fun j _ => orderEmb_val_le ha S j)

private lemma rk_le_mul {n a : ℕ} (_ha : a ≤ n) (S : P n a) :
    rk S ≤ a * (n - a) := by
  unfold rk maxSum
  have hge : ∑ j : Fin a, j.val ≤ sumVal S.1 := by
    rw [sumVal_eq_sum_orderEmb S]
    exact Finset.sum_le_sum (fun j _ => orderEmb_val_ge S j)
  have hsplit : ∑ j : Fin a, (n - a + j.val) = a * (n - a) + ∑ j : Fin a, j.val := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma two_mul_rk_sub_eq {n a : ℕ} (ha : a ≤ n) (S : P n a) :
    2 * (rk S : ℝ) - ((a * (n - a) : ℕ) : ℝ) =
      ∑ x ∈ S.1, ((n : ℝ) - 1 - 2 * (x.val : ℝ)) := by
  have hle := sumVal_le_maxSum ha S
  have hmax : 2 * maxSum n a = 2 * a * (n - a) + a * (a - 1) := by
    unfold maxSum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsumj : 2 * ∑ j : Fin a, j.val = a * (a - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k) a, Finset.sum_range_id]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
    linarith
  have hrkR : (rk S : ℝ) = (maxSum n a : ℝ) - (sumVal S.1 : ℝ) := by
    unfold rk
    exact Nat.cast_sub hle
  have hmaxR : 2 * (maxSum n a : ℝ) =
      2 * (a : ℝ) * ((n : ℝ) - (a : ℝ)) + (a : ℝ) * ((a : ℝ) - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; simp [maxSum]
    · have h1 : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub ha
      have h2 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
      have hcast : (2 * maxSum n a : ℝ) = ((2 * a * (n - a) + a * (a - 1) : ℕ) : ℝ) := by
        exact_mod_cast hmax
      push_cast at hcast
      rw [h1, h2] at hcast
      linarith
  have hsumR : ∑ x ∈ S.1, ((n : ℝ) - 1 - 2 * (x.val : ℝ)) =
      (a : ℝ) * ((n : ℝ) - 1) - 2 * (sumVal S.1 : ℝ) := by
    unfold sumVal
    rw [Finset.sum_sub_distrib, Finset.sum_const, S.2, nsmul_eq_mul, ← Finset.mul_sum]
    simp
  have hmulR : ((a * (n - a) : ℕ) : ℝ) = (a : ℝ) * ((n : ℝ) - (a : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub ha]
  rw [hrkR, hmulR, hsumR]
  linarith

private def moveDown {n : ℕ} (S : Finset (Fin n)) (p : Fin n) (hp : 0 < p.val) :
    Finset (Fin n) :=
  insert ⟨p.val - 1, by omega⟩ (S.erase p)

private def moveUp {n : ℕ} (S : Finset (Fin n)) (q : Fin n) (hq : q.val + 1 < n) :
    Finset (Fin n) :=
  insert ⟨q.val + 1, hq⟩ (S.erase q)

private lemma card_moveDown {n : ℕ} {S : Finset (Fin n)} {p : Fin n} (hp : 0 < p.val)
    (hpS : p ∈ S) (hprev : ⟨p.val - 1, by omega⟩ ∉ S) :
    (moveDown S p hp).card = S.card := by
  unfold moveDown
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hpS]
  · have := Finset.card_pos.mpr ⟨p, hpS⟩; omega
  · intro h; exact hprev (Finset.mem_of_mem_erase h)

private lemma card_moveUp {n : ℕ} {S : Finset (Fin n)} {q : Fin n} (hq : q.val + 1 < n)
    (hqS : q ∈ S) (hnext : ⟨q.val + 1, hq⟩ ∉ S) :
    (moveUp S q hq).card = S.card := by
  unfold moveUp
  rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hqS]
  · have := Finset.card_pos.mpr ⟨q, hqS⟩; omega
  · intro h; exact hnext (Finset.mem_of_mem_erase h)

private lemma sumVal_moveDown {n : ℕ} {S : Finset (Fin n)} {p : Fin n} (hp : 0 < p.val)
    (hpS : p ∈ S) (hprev : ⟨p.val - 1, by omega⟩ ∉ S) :
    sumVal (moveDown S p hp) + 1 = sumVal S := by
  unfold sumVal moveDown
  rw [Finset.sum_insert (fun h => hprev (Finset.mem_of_mem_erase h))]
  have hsum := Finset.add_sum_erase S (fun x : Fin n => x.val) hpS
  dsimp only
  omega

private lemma sumVal_moveUp {n : ℕ} {S : Finset (Fin n)} {q : Fin n} (hq : q.val + 1 < n)
    (hqS : q ∈ S) (hnext : ⟨q.val + 1, hq⟩ ∉ S) :
    sumVal (moveUp S q hq) = sumVal S + 1 := by
  unfold sumVal moveUp
  rw [Finset.sum_insert (fun h => hnext (Finset.mem_of_mem_erase h))]
  have hsum := Finset.add_sum_erase S (fun x : Fin n => x.val) hqS
  dsimp only
  omega

private lemma moveDown_moveUp {n : ℕ} {S : Finset (Fin n)} {q : Fin n} (hq : q.val + 1 < n)
    (hqS : q ∈ S) (hnext : ⟨q.val + 1, hq⟩ ∉ S) :
    moveDown (moveUp S q hq) ⟨q.val + 1, hq⟩ (by dsimp; omega) = S := by
  ext x
  simp only [moveDown, moveUp, mem_insert, mem_erase, ne_eq, Fin.ext_iff]
  constructor
  · rintro (hx | ⟨hne, hx | ⟨_, hxS⟩⟩)
    · have : x = q := Fin.ext (by simpa using hx)
      subst this; exact hqS
    · exact absurd hx hne
    · exact hxS
  · intro hxS
    by_cases hxq : x = q
    · left; subst hxq; simp
    · right
      refine ⟨?_, Or.inr ⟨fun h => hxq (Fin.ext h), hxS⟩⟩
      intro hxeq
      have h : x = ⟨q.val + 1, hq⟩ := Fin.ext hxeq
      exact hnext (h ▸ hxS)

private lemma moveUp_moveDown {n : ℕ} {S : Finset (Fin n)} {p : Fin n} (hp : 0 < p.val)
    (hpS : p ∈ S) (hprev : ⟨p.val - 1, by omega⟩ ∉ S) :
    moveUp (moveDown S p hp) ⟨p.val - 1, by omega⟩ (by dsimp; have := p.isLt; omega) = S := by
  ext x
  simp only [moveUp, moveDown, mem_insert, mem_erase, ne_eq, Fin.ext_iff]
  constructor
  · rintro (hx | ⟨hne, hx | ⟨_, hxS⟩⟩)
    · have : x = p := Fin.ext (by omega)
      subst this; exact hpS
    · exact absurd hx hne
    · exact hxS
  · intro hxS
    by_cases hxp : x = p
    · left; subst hxp; omega
    · right
      refine ⟨?_, Or.inr ⟨fun h => hxp (Fin.ext h), hxS⟩⟩
      intro hxeq
      have h : x = ⟨p.val - 1, by omega⟩ := Fin.ext hxeq
      exact hprev (h ▸ hxS)

private lemma moveDown_moveUp_comm {n : ℕ} {S : Finset (Fin n)} {q p : Fin n}
    (hq : q.val + 1 < n) (hp : 0 < p.val)
    (hpq : p ≠ q) (hpq1 : p.val ≠ q.val + 1) (hpq2 : p.val ≠ q.val + 2) :
    moveDown (moveUp S q hq) p hp = moveUp (moveDown S p hp) q hq := by
  ext x
  simp only [moveDown, moveUp, mem_insert, mem_erase, Fin.ext_iff]
  have h1 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  constructor
  · rintro (hx | ⟨hne_p, hx | ⟨hne_q, hxS⟩⟩)
    · right; refine ⟨by omega, Or.inl hx⟩
    · left; exact hx
    · right; refine ⟨hne_q, Or.inr ⟨hne_p, hxS⟩⟩
  · rintro (hx | ⟨hne_q, hx | ⟨hne_p, hxS⟩⟩)
    · right; refine ⟨by omega, Or.inl hx⟩
    · left; exact hx
    · right; refine ⟨hne_p, Or.inr ⟨hne_q, hxS⟩⟩

private def cover {n a : ℕ} (S T : P n a) : Prop :=
  ∃ (p : Fin n) (hp : 0 < p.val),
    p ∈ S.1 ∧ ⟨p.val - 1, by omega⟩ ∉ S.1 ∧ T.1 = moveDown S.1 p hp

private def ltP {n a : ℕ} : P n a → P n a → Prop := Relation.TransGen cover

private lemma cover_iff_moveUp {n a : ℕ} (S T : P n a) :
    cover S T ↔
      ∃ (q : Fin n) (hq : q.val + 1 < n),
        q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 ∧ S.1 = moveUp T.1 q hq := by
  constructor
  · rintro ⟨p, hp, hpS, hprev, hT⟩
    have hp_lt := p.isLt
    refine ⟨⟨p.val - 1, by omega⟩, by dsimp; omega, ?_, ?_, ?_⟩
    · rw [hT]; unfold moveDown; exact mem_insert_self _ _
    · rw [hT]; unfold moveDown
      simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    · rw [hT, moveUp_moveDown hp hpS hprev]
  · rintro ⟨q, hq, hqT, hnext, hS⟩
    refine ⟨⟨q.val + 1, hq⟩, by dsimp; omega, ?_, ?_, ?_⟩
    · rw [hS]; unfold moveUp; exact mem_insert_self _ _
    · rw [hS]; unfold moveUp
      simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    · rw [hS, moveDown_moveUp hq hqT hnext]

private lemma rk_of_cover {n a : ℕ} (ha : a ≤ n) {S T : P n a} (h : cover S T) :
    rk T = rk S + 1 := by
  obtain ⟨p, hp, hpS, hprev, hT⟩ := h
  have hsum : sumVal T.1 + 1 = sumVal S.1 := by rw [hT]; exact sumVal_moveDown hp hpS hprev
  have hle := sumVal_le_maxSum ha S
  unfold rk
  omega

private lemma rk_lt_of_ltP {n a : ℕ} (ha : a ≤ n) {S T : P n a} (h : ltP S T) :
    rk S < rk T := by
  induction h with
  | single hcov => rw [rk_of_cover ha hcov]; omega
  | tail _ hcov ih => rw [rk_of_cover ha hcov]; omega

-- Clean step helpers to keep terms small and fast!

private noncomputable def stepUp {n a : ℕ} (v : P n a → ℝ) (T : P n a) (q : Fin n) : ℝ :=
  if hq : q.val + 1 < n then
    if hmem : q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 then
      v ⟨moveUp T.1 q hq, (card_moveUp hq hmem.1 hmem.2).trans T.2⟩
    else 0
  else 0

private noncomputable def stepDown {n a : ℕ} (v : P n a → ℝ) (T : P n a) (p : Fin n) : ℝ :=
  if hp : 0 < p.val then
    if hmem : p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∉ T.1 then
      v ⟨moveDown T.1 p hp, (card_moveDown hp hmem.1 hmem.2).trans T.2⟩
    else 0
  else 0

private lemma stepUp_add {n a : ℕ} (u v : P n a → ℝ) (T : P n a) (q : Fin n) :
    stepUp (u + v) T q = stepUp u T q + stepUp v T q := by
  unfold stepUp; split_ifs <;> simp

private lemma stepUp_smul {n a : ℕ} (c : ℝ) (v : P n a → ℝ) (T : P n a) (q : Fin n) :
    stepUp (c • v) T q = c * stepUp v T q := by
  unfold stepUp; split_ifs <;> simp

private lemma stepDown_add {n a : ℕ} (u v : P n a → ℝ) (T : P n a) (p : Fin n) :
    stepDown (u + v) T p = stepDown u T p + stepDown v T p := by
  unfold stepDown; split_ifs <;> simp

private lemma stepDown_smul {n a : ℕ} (c : ℝ) (v : P n a → ℝ) (T : P n a) (p : Fin n) :
    stepDown (c • v) T p = c * stepDown v T p := by
  unfold stepDown; split_ifs <;> simp

private noncomputable def opE (n a : ℕ) : (P n a → ℝ) →ₗ[ℝ] (P n a → ℝ) where
  toFun v T := ∑ q : Fin n, ((q.val + 1 : ℕ) : ℝ) * stepUp v T q
  map_add' u v := by
    ext T; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => by rw [stepUp_add]; ring)
  map_smul' c v := by
    ext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => by rw [stepUp_smul]; ring)

private noncomputable def opF (n a : ℕ) : (P n a → ℝ) →ₗ[ℝ] (P n a → ℝ) where
  toFun v T := ∑ p : Fin n, ((n - p.val : ℕ) : ℝ) * stepDown v T p
  map_add' u v := by
    ext T; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => by rw [stepDown_add]; ring)
  map_smul' c v := by
    ext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => by rw [stepDown_smul]; ring)

private noncomputable def opH (n a : ℕ) : (P n a → ℝ) →ₗ[ℝ] (P n a → ℝ) where
  toFun v T := (2 * (rk T : ℝ) - ((a * (n - a) : ℕ) : ℝ)) * v T
  map_add' u v := by ext T; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext T; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def opET (n a : ℕ) : (P n a → ℝ) →ₗ[ℝ] (P n a → ℝ) where
  toFun u S := ∑ p : Fin n, (p.val : ℝ) * stepDown u S p
  map_add' u v := by
    ext S; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => by rw [stepDown_add]; ring)
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => by rw [stepDown_smul]; ring)

private noncomputable def opFT (n a : ℕ) : (P n a → ℝ) →ₗ[ℝ] (P n a → ℝ) where
  toFun u S := ∑ q : Fin n, ((n - 1 - q.val : ℕ) : ℝ) * stepUp u S q
  map_add' u v := by
    ext S; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => by rw [stepUp_add]; ring)
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => by rw [stepUp_smul]; ring)

-- Generic adjoint lemma for stepUp / stepDown weighted by c(q) / c(p-1)!

private lemma inner_stepUp_eq_stepDown {n a : ℕ} (c : ℕ → ℝ) (u v : P n a → ℝ) :
    ∑ T : P n a, u T * (∑ q : Fin n, c (q.val + 1) * stepUp v T q) =
    ∑ S : P n a, (∑ p : Fin n, c p.val * stepDown u S p) * v S := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_product']
  let A := ((Finset.univ : Finset (P n a)) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun x =>
    ∃ hq : x.2.val + 1 < n, x.2 ∈ x.1.1 ∧ ⟨x.2.val + 1, hq⟩ ∉ x.1.1)
  let B := ((Finset.univ : Finset (P n a)) ×ˢ (Finset.univ : Finset (Fin n))).filter (fun y =>
    ∃ hp : 0 < y.2.val, y.2 ∈ y.1.1 ∧ ⟨y.2.val - 1, by omega⟩ ∉ y.1.1)
  have hL : (∑ x ∈ (Finset.univ : Finset (P n a)) ×ˢ (Finset.univ : Finset (Fin n)),
      u x.1 * (c (x.2.val + 1) * stepUp v x.1 x.2)) =
      ∑ x ∈ A, u x.1 * (c (x.2.val + 1) * stepUp v x.1 x.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hxA => ?_)
    simp only [A, mem_filter, mem_product, mem_univ, and_self, true_and, not_exists] at hxA
    unfold stepUp
    split_ifs with hq hmem
    · exact absurd hmem (hxA hq)
    · ring
    · ring
  have hR : (∑ y ∈ (Finset.univ : Finset (P n a)) ×ˢ (Finset.univ : Finset (Fin n)),
      c y.2.val * stepDown u y.1 y.2 * v y.1) =
      ∑ y ∈ B, c y.2.val * stepDown u y.1 y.2 * v y.1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hyB => ?_)
    simp only [B, mem_filter, mem_product, mem_univ, and_self, true_and, not_exists] at hyB
    unfold stepDown
    split_ifs with hp hmem
    · exact absurd hmem (hyB hp)
    · ring
    · ring
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun x => if h : ∃ hq : x.2.val + 1 < n, x.2 ∈ x.1.1 ∧ ⟨x.2.val + 1, hq⟩ ∉ x.1.1 then
      (⟨moveUp x.1.1 x.2 h.1, (card_moveUp h.1 h.2.1 h.2.2).trans x.1.2⟩, ⟨x.2.val + 1, h.1⟩)
      else x)
    (fun y => if h : ∃ hp : 0 < y.2.val, y.2 ∈ y.1.1 ∧ ⟨y.2.val - 1, by omega⟩ ∉ y.1.1 then
      (⟨moveDown y.1.1 y.2 h.1, (card_moveDown h.1 h.2.1 h.2.2).trans y.1.2⟩, ⟨y.2.val - 1, by omega⟩)
      else y)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hq, hqT, hnext⟩ := (mem_filter.mp hx).2
    rw [dif_pos ⟨hq, hqT, hnext⟩]
    simp only [B, mem_filter, mem_product, mem_univ, and_self, true_and]
    refine ⟨by omega, mem_insert_self _ _, ?_⟩
    unfold moveUp; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
    rintro (h | ⟨h, _⟩) <;> omega
  · intro y hy
    obtain ⟨hp, hpS, hprev⟩ := (mem_filter.mp hy).2
    rw [dif_pos ⟨hp, hpS, hprev⟩]
    simp only [A, mem_filter, mem_product, mem_univ, and_self, true_and]
    have hp_lt := y.2.isLt
    refine ⟨by omega, mem_insert_self _ _, ?_⟩
    unfold moveDown; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
    rintro (h | ⟨h, _⟩) <;> omega
  · intro x hx
    obtain ⟨hq, hqT, hnext⟩ := (mem_filter.mp hx).2
    have h' : ∃ hq : x.2.val + 1 < n, x.2 ∈ x.1.1 ∧ ⟨x.2.val + 1, hq⟩ ∉ x.1.1 := ⟨hq, hqT, hnext⟩
    simp only [dif_pos h']
    have hcond : ∃ hp : 0 < (⟨x.2.val + 1, hq⟩ : Fin n).val,
        ⟨x.2.val + 1, hq⟩ ∈ moveUp x.1.1 x.2 hq ∧
        ⟨(⟨x.2.val + 1, hq⟩ : Fin n).val - 1, by omega⟩ ∉ moveUp x.1.1 x.2 hq := by
      refine ⟨by dsimp; omega, mem_insert_self _ _, ?_⟩
      unfold moveUp; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    rw [dif_pos hcond]
    apply Prod.ext
    · apply Subtype.ext; exact moveDown_moveUp hq hqT hnext
    · apply Fin.ext; simp
  · intro y hy
    obtain ⟨hp, hpS, hprev⟩ := (mem_filter.mp hy).2
    have h' : ∃ hp : 0 < y.2.val, y.2 ∈ y.1.1 ∧ ⟨y.2.val - 1, by omega⟩ ∉ y.1.1 := ⟨hp, hpS, hprev⟩
    simp only [dif_pos h']
    have hp_lt := y.2.isLt
    have hcond : ∃ hq : (⟨y.2.val - 1, by omega⟩ : Fin n).val + 1 < n,
        ⟨y.2.val - 1, by omega⟩ ∈ moveDown y.1.1 y.2 hp ∧
        ⟨(⟨y.2.val - 1, by omega⟩ : Fin n).val + 1, hq⟩ ∉ moveDown y.1.1 y.2 hp := by
      refine ⟨by dsimp; omega, mem_insert_self _ _, ?_⟩
      unfold moveDown; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    rw [dif_pos hcond]
    apply Prod.ext
    · apply Subtype.ext; exact moveUp_moveDown hp hpS hprev
    · apply Fin.ext; dsimp; omega
  · intro x hx
    obtain ⟨hq, hqT, hnext⟩ := (mem_filter.mp hx).2
    rw [dif_pos ⟨hq, hqT, hnext⟩]
    unfold stepUp stepDown
    rw [dif_pos hq, dif_pos ⟨hqT, hnext⟩]
    have hcond : ∃ hp : 0 < (⟨x.2.val + 1, hq⟩ : Fin n).val,
        ⟨x.2.val + 1, hq⟩ ∈ moveUp x.1.1 x.2 hq ∧
        ⟨(⟨x.2.val + 1, hq⟩ : Fin n).val - 1, by omega⟩ ∉ moveUp x.1.1 x.2 hq := by
      refine ⟨by dsimp; omega, mem_insert_self _ _, ?_⟩
      unfold moveUp; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
      rintro (h | ⟨h, _⟩) <;> omega
    rw [dif_pos hcond.1, dif_pos hcond.2]
    have hback : (⟨moveDown (moveUp x.1.1 x.2 hq) ⟨x.2.val + 1, hq⟩ hcond.1,
        (card_moveDown hcond.1 hcond.2.1 hcond.2.2).trans
          ((card_moveUp hq hqT hnext).trans x.1.2)⟩ : P n a) = x.1 :=
      Subtype.ext (moveDown_moveUp hq hqT hnext)
    rw [hback]; ring

private lemma inner_opE {n a : ℕ} (u v : P n a → ℝ) :
    ∑ T : P n a, u T * opE n a v T = ∑ S : P n a, opET n a u S * v S :=
  inner_stepUp_eq_stepDown (fun k => (k : ℝ)) u v

private lemma inner_opF {n a : ℕ} (u v : P n a → ℝ) :
    ∑ T : P n a, u T * opF n a v T = ∑ S : P n a, opFT n a u S * v S := by
  have h := (inner_stepUp_eq_stepDown (fun k => ((n - k : ℕ) : ℝ)) v u).symm
  have h1 : ∀ q : Fin n, ((n - (q.val + 1) : ℕ) : ℝ) = ((n - 1 - q.val : ℕ) : ℝ) := by
    intro q; congr 1; omega
  simp_rw [h1] at h
  simp only [opF, opFT, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ T : P n a, u T * ∑ p : Fin n, ((n - p.val : ℕ) : ℝ) * stepDown v T p
      = ∑ T : P n a, (∑ p : Fin n, ((n - p.val : ℕ) : ℝ) * stepDown v T p) * u T :=
        Finset.sum_congr rfl (fun T _ => mul_comm _ _)
    _ = ∑ S : P n a, v S * ∑ q : Fin n, ((n - 1 - q.val : ℕ) : ℝ) * stepUp u S q := h
    _ = ∑ S : P n a, (∑ q : Fin n, ((n - 1 - q.val : ℕ) : ℝ) * stepUp u S q) * v S :=
        Finset.sum_congr rfl (fun S _ => mul_comm _ _)

-- Modular proof of [E, F] = H!

private noncomputable def offTerm {n a : ℕ} (v : P n a → ℝ) (T : P n a) (q p : Fin n) : ℝ :=
  if hq : q.val + 1 < n then
    if hp : 0 < p.val then
      if hcond : q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 ∧ p ∈ T.1 ∧
          ⟨p.val - 1, by omega⟩ ∉ T.1 ∧ p ≠ q ∧ p.val ≠ q.val + 2 then
        ((q.val + 1 : ℕ) : ℝ) * ((n - p.val : ℕ) : ℝ) *
          v ⟨moveDown (moveUp T.1 q hq) p hp,
            (by
              have hp_in : p ∈ moveUp T.1 q hq := by
                unfold moveUp; exact mem_insert_of_mem (mem_erase.mpr ⟨hcond.2.2.2.2.1, hcond.2.2.1⟩)
              have hpm_out : ⟨p.val - 1, by omega⟩ ∉ moveUp T.1 q hq := by
                unfold moveUp; simp only [mem_insert, mem_erase, Fin.ext_iff, not_or, not_and]
                exact ⟨by omega, fun _ hmem' => hcond.2.2.2.1 hmem'⟩
              exact (card_moveDown hp hp_in hpm_out).trans
                ((card_moveUp hq hcond.1 hcond.2.1).trans T.2))⟩
      else 0
    else 0
  else 0

private lemma opE_opF_expand {n a : ℕ} (v : P n a → ℝ) (T : P n a) :
    opE n a (opF n a v) T =
      (∑ q : Fin n,
        if hq : q.val + 1 < n then
          if q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 then
            ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T
          else 0 else 0) +
      ∑ q : Fin n, ∑ p : Fin n, offTerm v T q p := by
  simp only [opE, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold stepUp
  by_cases hq : q.val + 1 < n
  · rw [dif_pos hq, dif_pos hq]
    by_cases hmem : q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1
    · rw [dif_pos hmem, if_pos hmem]
      simp only [opF, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      let p0 : Fin n := ⟨q.val + 1, hq⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ p0)]
      have hp0 : ((q.val + 1 : ℕ) : ℝ) * (((n - p0.val : ℕ) : ℝ) *
          stepDown v ⟨moveUp T.1 q hq, (card_moveUp hq hmem.1 hmem.2).trans T.2⟩ p0) =
          ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T := by
        unfold stepDown
        have hp0_pos : 0 < p0.val := by simp [p0]
        have hp0_mem : p0 ∈ moveUp T.1 q hq ∧ ⟨p0.val - 1, by omega⟩ ∉ moveUp T.1 q hq := by
          refine ⟨mem_insert_self _ _, ?_⟩
          unfold moveUp; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff, p0]
          rintro (h | ⟨h, _⟩) <;> omega
        rw [dif_pos hp0_pos, dif_pos hp0_mem]
        have hback : (⟨moveDown (moveUp T.1 q hq) p0 hp0_pos,
            (card_moveDown hp0_pos hp0_mem.1 hp0_mem.2).trans
              ((card_moveUp hq hmem.1 hmem.2).trans T.2)⟩ : P n a) = T :=
          Subtype.ext (moveDown_moveUp hq hmem.1 hmem.2)
        rw [hback]; simp only [p0]; ring
      rw [hp0]
      congr 1
      rw [← Finset.add_sum_erase _ _ (mem_univ p0)]
      have hp0_off : offTerm v T q p0 = 0 := by
        unfold offTerm
        rw [dif_pos hq, dif_pos (by simp [p0]), dif_neg]
        intro hc; exact hmem.2 hc.2.2.1
      rw [hp0_off, zero_add]
      refine Finset.sum_congr rfl (fun p hp_er => ?_)
      have hp_ne : p ≠ p0 := (mem_erase.mp hp_er).1
      have hp_val_ne : p.val ≠ q.val + 1 := fun h => hp_ne (Fin.ext h)
      unfold stepDown offTerm
      rw [dif_pos hq]
      by_cases hp : 0 < p.val
      · rw [dif_pos hp, dif_pos hp]
        have heq : (p ∈ moveUp T.1 q hq ∧ ⟨p.val - 1, by omega⟩ ∉ moveUp T.1 q hq) ↔
            (q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 ∧ p ∈ T.1 ∧
              ⟨p.val - 1, by omega⟩ ∉ T.1 ∧ p ≠ q ∧ p.val ≠ q.val + 2) := by
          unfold moveUp
          simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
          constructor
          · rintro ⟨(h1 | ⟨h1, h2⟩), h3⟩
            · exact absurd h1 hp_val_ne
            · refine ⟨hmem.1, hmem.2, h2, ?_, h1, ?_⟩
              · intro hpm; apply h3; right; exact ⟨by omega, hpm⟩
              · intro h2q; apply h3; left; omega
          · rintro ⟨_, _, hpT, hpm, hpq, hpq2⟩
            refine ⟨Or.inr ⟨hpq, hpT⟩, ?_⟩
            rintro (h1 | ⟨_, h2⟩)
            · omega
            · exact hpm h2
        by_cases h1 : p ∈ moveUp T.1 q hq ∧ ⟨p.val - 1, by omega⟩ ∉ moveUp T.1 q hq
        · rw [dif_pos h1, dif_pos (heq.mp h1)]; ring
        · rw [dif_neg h1, dif_neg (fun h => h1 (heq.mpr h))]; ring
      · rw [dif_neg hp, dif_neg hp]; ring
    · rw [dif_neg hmem, if_neg hmem, mul_zero, zero_add]
      symm
      refine Finset.sum_eq_zero (fun p _ => ?_)
      unfold offTerm
      rw [dif_pos hq]
      split_ifs with hp hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hmem
      · rfl
      · rfl
  · rw [dif_neg hq, dif_neg hq, mul_zero, zero_add]
    symm
    refine Finset.sum_eq_zero (fun p _ => ?_)
    unfold offTerm; rw [dif_neg hq]

private lemma opF_opE_expand {n a : ℕ} (v : P n a → ℝ) (T : P n a) :
    opF n a (opE n a v) T =
      (∑ p : Fin n,
        if hp : 0 < p.val then
          if p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∉ T.1 then
            ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T
          else 0 else 0) +
      ∑ p : Fin n, ∑ q : Fin n, offTerm v T q p := by
  simp only [opF, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold stepDown
  by_cases hp : 0 < p.val
  · rw [dif_pos hp, dif_pos hp]
    by_cases hmem : p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∉ T.1
    · rw [dif_pos hmem, if_pos hmem]
      simp only [opE, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      let q0 : Fin n := ⟨p.val - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ q0)]
      have hq0 : ((n - p.val : ℕ) : ℝ) * (((q0.val + 1 : ℕ) : ℝ) *
          stepUp v ⟨moveDown T.1 p hp, (card_moveDown hp hmem.1 hmem.2).trans T.2⟩ q0) =
          ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T := by
        unfold stepUp
        have hp_lt := p.isLt
        have hq0_lt : q0.val + 1 < n := by simp [q0]; omega
        have hq0_mem : q0 ∈ moveDown T.1 p hp ∧ ⟨q0.val + 1, hq0_lt⟩ ∉ moveDown T.1 p hp := by
          refine ⟨mem_insert_self _ _, ?_⟩
          unfold moveDown; simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff, q0]
          rintro (h | ⟨h, _⟩) <;> omega
        rw [dif_pos hq0_lt, dif_pos hq0_mem]
        have hback : (⟨moveUp (moveDown T.1 p hp) q0 hq0_lt,
            (card_moveUp hq0_lt hq0_mem.1 hq0_mem.2).trans
              ((card_moveDown hp hmem.1 hmem.2).trans T.2)⟩ : P n a) = T :=
          Subtype.ext (moveUp_moveDown hp hmem.1 hmem.2)
        rw [hback]
        have hq0_val : q0.val + 1 = p.val := by simp [q0]; omega
        rw [hq0_val]; ring
      rw [hq0]
      congr 1
      rw [← Finset.add_sum_erase _ _ (mem_univ q0)]
      have hq0_off : offTerm v T q0 p = 0 := by
        unfold offTerm
        have hp_lt := p.isLt
        rw [dif_pos (by simp [q0]; omega), dif_pos hp, dif_neg]
        intro hc; exact hmem.2 hc.1
      rw [hq0_off, zero_add]
      refine Finset.sum_congr rfl (fun q hq_er => ?_)
      have hq_ne : q ≠ q0 := (mem_erase.mp hq_er).1
      have hq_val_ne : q.val + 1 ≠ p.val := fun h => hq_ne (Fin.ext (by simp [q0]; omega))
      unfold stepUp offTerm
      by_cases hq : q.val + 1 < n
      · rw [dif_pos hq, dif_pos hq, dif_pos hp]
        have heq : (q ∈ moveDown T.1 p hp ∧ ⟨q.val + 1, hq⟩ ∉ moveDown T.1 p hp) ↔
            (q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 ∧ p ∈ T.1 ∧
              ⟨p.val - 1, by omega⟩ ∉ T.1 ∧ p ≠ q ∧ p.val ≠ q.val + 2) := by
          unfold moveDown
          simp only [mem_insert, mem_erase, ne_eq, Fin.ext_iff]
          constructor
          · rintro ⟨(h1 | ⟨h1, h2⟩), h3⟩
            · exact absurd (by omega) hq_val_ne
            · refine ⟨h2, ?_, hmem.1, hmem.2, Ne.symm h1, ?_⟩
              · intro hqp; apply h3; right; exact ⟨by omega, hqp⟩
              · intro h2q; apply h3; left; omega
          · rintro ⟨hqT, hqp, _, _, hpq, hpq2⟩
            refine ⟨Or.inr ⟨Ne.symm hpq, hqT⟩, ?_⟩
            rintro (h1 | ⟨_, h2⟩)
            · omega
            · exact hqp h2
        by_cases h1 : q ∈ moveDown T.1 p hp ∧ ⟨q.val + 1, hq⟩ ∉ moveDown T.1 p hp
        · have hc := heq.mp h1
          rw [dif_pos h1, dif_pos hc]
          have hpq1 : p.val ≠ q.val + 1 := by
            intro h
            have heq' : (⟨q.val + 1, hq⟩ : Fin n) = p := Fin.ext h.symm
            exact hc.2.1 (heq' ▸ hc.2.2.1)
          have hcomm_val : moveUp (moveDown T.1 p hp) q hq = moveDown (moveUp T.1 q hq) p hp :=
            (moveDown_moveUp_comm hq hp hc.2.2.2.2.1 hpq1 hc.2.2.2.2.2).symm
          have hcard_rhs : (moveDown (moveUp T.1 q hq) p hp).card = a := by
            rw [← hcomm_val]
            exact (card_moveUp hq h1.1 h1.2).trans ((card_moveDown hp hmem.1 hmem.2).trans T.2)
          have hcomm : (⟨moveUp (moveDown T.1 p hp) q hq,
              (card_moveUp hq h1.1 h1.2).trans ((card_moveDown hp hmem.1 hmem.2).trans T.2)⟩ : P n a) =
              ⟨moveDown (moveUp T.1 q hq) p hp, hcard_rhs⟩ :=
            Subtype.ext hcomm_val
          rw [hcomm]; ring
        · rw [dif_neg h1, dif_neg (fun h => h1 (heq.mpr h))]; ring
      · rw [dif_neg hq, dif_neg hq]; ring
    · rw [dif_neg hmem, if_neg hmem, mul_zero, zero_add]
      symm
      refine Finset.sum_eq_zero (fun q _ => ?_)
      unfold offTerm
      by_cases hq : q.val + 1 < n
      · rw [dif_pos hq, dif_pos hp, dif_neg]
        intro hc; exact hmem ⟨hc.2.2.1, hc.2.2.2.1⟩
      · rw [dif_neg hq]
  · rw [dif_neg hp, dif_neg hp, mul_zero, zero_add]
    symm
    refine Finset.sum_eq_zero (fun q _ => ?_)
    unfold offTerm
    by_cases hq : q.val + 1 < n
    · rw [dif_pos hq, dif_neg hp]
    · rw [dif_neg hq]

private lemma diag_sub_eq_opH {n a : ℕ} (ha : a ≤ n) (v : P n a → ℝ) (T : P n a) :
    (∑ q : Fin n,
      if hq : q.val + 1 < n then
        if q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 then
          ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T
        else 0 else 0) -
    (∑ p : Fin n,
      if hp : 0 < p.val then
        if p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∉ T.1 then
          ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T
        else 0 else 0) =
    opH n a v T := by
  simp only [opH, LinearMap.coe_mk, AddHom.coe_mk]
  rw [two_mul_rk_sub_eq ha T, Finset.sum_mul]
  let S1 := Finset.univ.filter (fun q : Fin n => ∃ hq : q.val + 1 < n, q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∈ T.1)
  let S2 := Finset.univ.filter (fun p : Fin n => ∃ hp : 0 < p.val, p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∈ T.1)
  have hA :
      (∑ q : Fin n,
        if hq : q.val + 1 < n then
          if q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∉ T.1 then
            ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T
          else 0 else 0) +
      (∑ q ∈ S1, ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T) =
      ∑ q ∈ T.1, ((q.val : ℝ) + 1) * ((n : ℝ) - 1 - (q.val : ℝ)) * v T := by
    have hS1 : (∑ q ∈ S1, ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T) =
        ∑ q : Fin n,
          if hq : q.val + 1 < n then
            if q ∈ T.1 ∧ ⟨q.val + 1, hq⟩ ∈ T.1 then
              ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T
            else 0 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S1)]
      · refine Finset.sum_congr rfl (fun q hq => ?_)
        by_cases h : q ∈ S1
        · obtain ⟨h1, h2⟩ := (mem_filter.mp h).2
          rw [dif_pos h1, if_pos h2]
        · exact absurd hq h
      · intro q _ hq
        simp only [S1, mem_filter, mem_univ, true_and, not_exists] at hq
        split_ifs with h1 h2
        · exact absurd h2 (hq h1)
        · rfl
        · rfl
    rw [hS1, ← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ T.1)]
    · refine Finset.sum_congr rfl (fun q hqT => ?_)
      by_cases hq : q.val + 1 < n
      · rw [dif_pos hq, dif_pos hq]
        have hcast : ((n - (q.val + 1) : ℕ) : ℝ) = (n : ℝ) - 1 - (q.val : ℝ) := by
          rw [Nat.cast_sub (by omega : q.val + 1 ≤ n)]; push_cast; ring
        have hcast1 : ((q.val + 1 : ℕ) : ℝ) = (q.val : ℝ) + 1 := by push_cast; ring
        by_cases hnext : ⟨q.val + 1, hq⟩ ∈ T.1
        · rw [if_neg (by tauto), if_pos ⟨hqT, hnext⟩, zero_add, hcast, hcast1]
        · rw [if_pos ⟨hqT, hnext⟩, if_neg (by tauto), add_zero, hcast, hcast1]
      · rw [dif_neg hq, dif_neg hq, zero_add]
        have htop : (q.val : ℝ) = (n : ℝ) - 1 := by
          have hq_lt := q.isLt
          have hR : ((q.val + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : q.val + 1 = n)
          push_cast at hR; linarith
        rw [htop]; ring
    · intro q _ hqT
      split_ifs <;> simp_all
  have hB :
      (∑ p : Fin n,
        if hp : 0 < p.val then
          if p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∉ T.1 then
            ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T
          else 0 else 0) +
      (∑ p ∈ S2, ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T) =
      ∑ p ∈ T.1, ((n : ℝ) - (p.val : ℝ)) * (p.val : ℝ) * v T := by
    have hS2 : (∑ p ∈ S2, ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T) =
        ∑ p : Fin n,
          if hp : 0 < p.val then
            if p ∈ T.1 ∧ ⟨p.val - 1, by omega⟩ ∈ T.1 then
              ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T
            else 0 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S2)]
      · refine Finset.sum_congr rfl (fun p hp => ?_)
        obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
        rw [dif_pos h1, if_pos h2]
      · intro p _ hp
        simp only [S2, mem_filter, mem_univ, true_and, not_exists] at hp
        split_ifs with h1 h2
        · exact absurd h2 (hp h1)
        · rfl
        · rfl
    rw [hS2, ← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ T.1)]
    · refine Finset.sum_congr rfl (fun p hpT => ?_)
      by_cases hp : 0 < p.val
      · rw [dif_pos hp, dif_pos hp]
        have hcast : ((n - p.val : ℕ) : ℝ) = (n : ℝ) - (p.val : ℝ) :=
          Nat.cast_sub (by omega : p.val ≤ n)
        by_cases hprev : ⟨p.val - 1, by omega⟩ ∈ T.1
        · rw [if_neg (by tauto), if_pos ⟨hpT, hprev⟩, zero_add, hcast]
        · rw [if_pos ⟨hpT, hprev⟩, if_neg (by tauto), add_zero, hcast]
      · rw [dif_neg hp, dif_neg hp, zero_add]
        have hbot : p.val = 0 := by omega
        simp [hbot]
    · intro p _ hpT
      split_ifs <;> simp_all
  have hmatch :
      (∑ q ∈ S1, ((q.val + 1 : ℕ) : ℝ) * ((n - (q.val + 1) : ℕ) : ℝ) * v T) =
      (∑ p ∈ S2, ((n - p.val : ℕ) : ℝ) * (p.val : ℝ) * v T) := by
    refine Finset.sum_nbij'
      (fun q => if h : q.val + 1 < n then ⟨q.val + 1, h⟩ else q)
      (fun p => if h : 0 < p.val then ⟨p.val - 1, by omega⟩ else p)
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hq).2
      rw [dif_pos h1]
      simp only [S2, mem_filter, mem_univ, true_and]
      exact ⟨by omega, h3, by simpa using h2⟩
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hp).2
      have hp_lt := p.isLt
      rw [dif_pos h1]
      simp only [S1, mem_filter, mem_univ, true_and]
      refine ⟨by omega, h3, ?_⟩
      convert h2 using 1; ext; dsimp; omega
    · intro q hq
      obtain ⟨h1, _, _⟩ := (mem_filter.mp hq).2
      rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; simp
    · intro p hp
      obtain ⟨h1, _, _⟩ := (mem_filter.mp hp).2
      have hp_lt := p.isLt
      rw [dif_pos h1, dif_pos (by dsimp; omega)]; ext; dsimp; omega
    · intro q hq
      obtain ⟨h1, _, _⟩ := (mem_filter.mp hq).2
      rw [dif_pos h1]; dsimp; ring
  have hsub :
      (∑ q ∈ T.1, ((q.val : ℝ) + 1) * ((n : ℝ) - 1 - (q.val : ℝ)) * v T) -
      (∑ p ∈ T.1, ((n : ℝ) - (p.val : ℝ)) * (p.val : ℝ) * v T) =
      ∑ x ∈ T.1, ((n : ℝ) - 1 - 2 * (x.val : ℝ)) * v T := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  linarith

private lemma comm_EF {n a : ℕ} (ha : a ≤ n) (v : P n a → ℝ) :
    opE n a (opF n a v) - opF n a (opE n a v) = opH n a v := by
  ext T
  simp only [Pi.sub_apply]
  rw [opE_opF_expand, opF_opE_expand, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have := diag_sub_eq_opH ha v T
  linarith

private lemma comm_FT_ET {n a : ℕ} (ha : a ≤ n) (u : P n a → ℝ) :
    opFT n a (opET n a u) - opET n a (opFT n a u) = opH n a u := by
  ext S
  let δ : P n a → ℝ := fun X => if X = S then 1 else 0
  have h1 : ∑ X : P n a, (opFT n a (opET n a u) - opET n a (opFT n a u)) X * δ X =
      ∑ X : P n a, u X * (opE n a (opF n a δ) - opF n a (opE n a δ)) X := by
    simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← inner_opF, ← inner_opE, ← inner_opE, ← inner_opF]
  rw [comm_EF ha δ] at h1
  have hL : ∑ X : P n a, (opFT n a (opET n a u) - opET n a (opFT n a u)) X * δ X =
      (opFT n a (opET n a u) - opET n a (opFT n a u)) S := by
    rw [Finset.sum_eq_single S]
    · simp [δ]
    · intro X _ hX; simp [δ, hX]
    · intro h; exact absurd (mem_univ S) h
  have hR : ∑ X : P n a, u X * opH n a δ X = opH n a u S := by
    rw [Finset.sum_eq_single S]
    · simp [opH, δ]; ring
    · intro X _ hX; simp [opH, δ, hX]
    · intro h; exact absurd (mem_univ S) h
  rw [hL, hR] at h1
  exact h1

-- Support / grading properties of E, F, ET, FT

private lemma opE_support {n a k : ℕ} (ha : a ≤ n) {v : P n a → ℝ}
    (hv : ∀ S, rk S ≠ k → v S = 0) {T : P n a} (hT : rk T ≠ k + 1) :
    opE n a v T = 0 := by
  simp only [opE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  unfold stepUp
  split_ifs with hq hmem
  · let S : P n a := ⟨moveUp T.1 q hq, (card_moveUp hq hmem.1 hmem.2).trans T.2⟩
    have hcov : cover S T := (cover_iff_moveUp S T).mpr ⟨q, hq, hmem.1, hmem.2, rfl⟩
    have hrk : rk T = rk S + 1 := rk_of_cover ha hcov
    rw [hv S (by omega), mul_zero]
  · simp
  · simp

private lemma opF_support {n a k : ℕ} (ha : a ≤ n) {v : P n a → ℝ}
    (hv : ∀ S, rk S ≠ k → v S = 0) {T : P n a} (hT : rk T + 1 ≠ k) :
    opF n a v T = 0 := by
  simp only [opF, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  unfold stepDown
  split_ifs with hp hmem
  · let S : P n a := ⟨moveDown T.1 p hp, (card_moveDown hp hmem.1 hmem.2).trans T.2⟩
    have hcov : cover T S := ⟨p, hp, hmem.1, hmem.2, rfl⟩
    have hrk : rk S = rk T + 1 := rk_of_cover ha hcov
    rw [hv S (by omega), mul_zero]
  · simp
  · simp

private lemma opET_support {n a k : ℕ} (ha : a ≤ n) {u : P n a → ℝ}
    (hu : ∀ T, rk T ≠ k → u T = 0) {S : P n a} (hS : rk S + 1 ≠ k) :
    opET n a u S = 0 := by
  simp only [opET, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  unfold stepDown
  split_ifs with hp hmem
  · let T : P n a := ⟨moveDown S.1 p hp, (card_moveDown hp hmem.1 hmem.2).trans S.2⟩
    have hcov : cover S T := ⟨p, hp, hmem.1, hmem.2, rfl⟩
    have hrk : rk T = rk S + 1 := rk_of_cover ha hcov
    rw [hu T (by omega), mul_zero]
  · simp
  · simp

private lemma opFT_support {n a k : ℕ} (ha : a ≤ n) {u : P n a → ℝ}
    (hu : ∀ T, rk T ≠ k → u T = 0) {S : P n a} (hS : rk S ≠ k + 1) :
    opFT n a u S = 0 := by
  simp only [opFT, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  unfold stepUp
  split_ifs with hq hmem
  · let T : P n a := ⟨moveUp S.1 q hq, (card_moveUp hq hmem.1 hmem.2).trans S.2⟩
    have hcov : cover T S := (cover_iff_moveUp T S).mpr ⟨q, hq, hmem.1, hmem.2, rfl⟩
    have hrk : rk S = rk T + 1 := rk_of_cover ha hcov
    rw [hu T (by omega), mul_zero]
  · simp
  · simp

private lemma opF_pow_support {n a k : ℕ} (ha : a ≤ n) :
    ∀ (m : ℕ) {v : P n a → ℝ}, (∀ S, rk S ≠ k → v S = 0) →
      ∀ S, rk S + m ≠ k → ((opF n a) ^ m) v S = 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv S hS
    simp only [pow_zero, Module.End.one_apply]
    exact hv S (by omega)
  | succ m ih =>
    intro v hv S hS
    rw [pow_succ', Module.End.mul_apply]
    by_cases hmk : m ≤ k
    · exact opF_support ha (k := k - m) (fun T hT => ih hv T (by omega)) (by omega)
    · have hz : ((opF n a) ^ m) v = 0 := by
        ext T; exact ih hv T (by omega)
      rw [hz, map_zero, Pi.zero_apply]

private lemma opFT_pow_support {n a k : ℕ} (ha : a ≤ n) :
    ∀ (m : ℕ) {u : P n a → ℝ}, (∀ S, rk S ≠ k → u S = 0) →
      ∀ S, rk S ≠ k + m → ((opFT n a) ^ m) u S = 0 := by
  intro m
  induction m with
  | zero =>
    intro u hu S hS
    simp only [pow_zero, Module.End.one_apply]
    exact hu S (by omega)
  | succ m ih =>
    intro u hu S hS
    rw [pow_succ', Module.End.mul_apply]
    exact opFT_support ha (ih hu) (by omega)

-- Core sl_2 commutator identities for powers

private lemma opE_comp_opF_pow {n a k : ℕ} (ha : a ≤ n) {v : P n a → ℝ}
    (hv : ∀ S, rk S ≠ k → v S = 0) :
    ∀ m : ℕ,
      opE n a (((opF n a) ^ m) v) =
        ((opF n a) ^ m) (opE n a v) +
        ((m : ℝ) * (2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) - ((m : ℝ) - 1))) •
          (((opF n a) ^ (m - 1)) v) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hcomm : opE n a (opF n a (((opF n a) ^ m) v)) =
        opF n a (opE n a (((opF n a) ^ m) v)) + opH n a (((opF n a) ^ m) v) := by
      have := comm_EF ha (((opF n a) ^ m) v)
      rw [← this]; abel
    rw [hcomm, ih, map_add, map_smul]
    have hH : opH n a (((opF n a) ^ m) v) =
        (2 * ((k : ℝ) - (m : ℝ)) - ((a * (n - a) : ℕ) : ℝ)) • (((opF n a) ^ m) v) := by
      ext S
      simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hSm : rk S + m = k
      · have hR : (rk S : ℝ) = (k : ℝ) - (m : ℝ) := by
          have : (rk S : ℝ) + (m : ℝ) = (k : ℝ) := by exact_mod_cast hSm
          linarith
        rw [hR]
      · rw [opF_pow_support ha m hv S hSm, mul_zero, mul_zero]
    rw [hH]
    cases m with
    | zero =>
      simp
    | succ m' =>
      have hpow : opF n a (((opF n a) ^ m') v) = ((opF n a) ^ (m' + 1)) v := by
        rw [pow_succ', Module.End.mul_apply]
      have hpow2 : opF n a (((opF n a) ^ (m' + 1)) (opE n a v)) =
          ((opF n a) ^ (m' + 2)) (opE n a v) := by
        rw [← Module.End.mul_apply, ← pow_succ']
      simp only [Nat.add_sub_cancel] at hpow ⊢
      rw [hpow, hpow2, add_assoc, ← add_smul]
      congr 1
      · rw [pow_succ', Module.End.mul_apply]
      · congr 1; push_cast; ring

private lemma opET_comp_opFT_pow {n a k : ℕ} (ha : a ≤ n) {u : P n a → ℝ}
    (hu : ∀ S, rk S ≠ k → u S = 0) :
    ∀ m : ℕ,
      opET n a (((opFT n a) ^ m) u) =
        ((opFT n a) ^ m) (opET n a u) -
        ((m : ℝ) * (2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) + ((m : ℝ) - 1))) •
          (((opFT n a) ^ (m - 1)) u) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hcomm : opET n a (opFT n a (((opFT n a) ^ m) u)) =
        opFT n a (opET n a (((opFT n a) ^ m) u)) - opH n a (((opFT n a) ^ m) u) := by
      have := comm_FT_ET ha (((opFT n a) ^ m) u)
      exact eq_sub_of_add_eq (by rw [← this]; abel)
    rw [hcomm, ih, map_sub, map_smul]
    have hH : opH n a (((opFT n a) ^ m) u) =
        (2 * ((k : ℝ) + (m : ℝ)) - ((a * (n - a) : ℕ) : ℝ)) • (((opFT n a) ^ m) u) := by
      ext S
      simp only [opH, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hSm : rk S = k + m
      · have hR : (rk S : ℝ) = (k : ℝ) + (m : ℝ) := by exact_mod_cast hSm
        rw [hR]
      · rw [opFT_pow_support ha m hu S hSm, mul_zero, mul_zero]
    rw [hH]
    cases m with
    | zero =>
      simp
    | succ m' =>
      have hpow : opFT n a (((opFT n a) ^ m') u) = ((opFT n a) ^ (m' + 1)) u := by
        rw [pow_succ', Module.End.mul_apply]
      have hpow2 : opFT n a (((opFT n a) ^ (m' + 1)) (opET n a u)) =
          ((opFT n a) ^ (m' + 2)) (opET n a u) := by
        rw [← Module.End.mul_apply, ← pow_succ']
      simp only [Nat.add_sub_cancel] at hpow ⊢
      rw [hpow, hpow2, sub_sub, ← add_smul]
      congr 1
      · rw [pow_succ', Module.End.mul_apply]
      · congr 1; push_cast; ring

private lemma opE_inj_of_support {n a k : ℕ} (ha : a ≤ n) (hk : 2 * k < a * (n - a))
    {v : P n a → ℝ} (hv : ∀ S, rk S ≠ k → v S = 0) (hEv : opE n a v = 0) :
    v = 0 := by
  classical
  by_contra hne
  have hex : ∃ m : ℕ, ((opF n a) ^ m) v = 0 := by
    refine ⟨k + 1, ?_⟩
    ext S
    exact opF_pow_support ha (k + 1) hv S (by omega)
  let m0 := Nat.find hex
  have hm0_spec : ((opF n a) ^ m0) v = 0 := Nat.find_spec hex
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hm00 : m0 = 0 := by omega
    rw [hm00, pow_zero, Module.End.one_apply] at hm0_spec
    exact hne hm0_spec
  have hprev_ne : ((opF n a) ^ (m0 - 1)) v ≠ 0 :=
    Nat.find_min hex (by omega : m0 - 1 < m0)
  have hstep := opE_comp_opF_pow ha hv m0
  rw [hm0_spec, map_zero, hEv, map_zero, zero_add] at hstep
  have hcoef_ne : ((m0 : ℝ) * (2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) - ((m0 : ℝ) - 1))) ≠ 0 := by
    have hm0R : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_pos
    have hkR : 2 * (k : ℝ) < ((a * (n - a) : ℕ) : ℝ) := by exact_mod_cast hk
    have h2 : 2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) - ((m0 : ℝ) - 1) < 0 := by linarith
    exact mul_ne_zero (by linarith) (ne_of_lt h2)
  exact hprev_ne ((smul_eq_zero.mp hstep.symm).resolve_left hcoef_ne)

private lemma opET_inj_of_support {n a k : ℕ} (ha : a ≤ n) (hk : a * (n - a) < 2 * k)
    {u : P n a → ℝ} (hu : ∀ S, rk S ≠ k → u S = 0) (hETu : opET n a u = 0) :
    u = 0 := by
  classical
  by_contra hne
  have hex : ∃ m : ℕ, ((opFT n a) ^ m) u = 0 := by
    refine ⟨a * (n - a) + 1, ?_⟩
    ext S
    have hrk := rk_le_mul ha S
    exact opFT_pow_support ha (a * (n - a) + 1) hu S (by omega)
  let m0 := Nat.find hex
  have hm0_spec : ((opFT n a) ^ m0) u = 0 := Nat.find_spec hex
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hm00 : m0 = 0 := by omega
    rw [hm00, pow_zero, Module.End.one_apply] at hm0_spec
    exact hne hm0_spec
  have hprev_ne : ((opFT n a) ^ (m0 - 1)) u ≠ 0 :=
    Nat.find_min hex (by omega : m0 - 1 < m0)
  have hstep := opET_comp_opFT_pow ha hu m0
  rw [hm0_spec, map_zero, hETu, map_zero, zero_sub] at hstep
  have hstep' : ((m0 : ℝ) * (2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) + ((m0 : ℝ) - 1))) •
      (((opFT n a) ^ (m0 - 1)) u) = 0 := neg_eq_zero.mp hstep.symm
  have hcoef_ne : ((m0 : ℝ) * (2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) + ((m0 : ℝ) - 1))) ≠ 0 := by
    have hm0R : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_pos
    have hkR : ((a * (n - a) : ℕ) : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk
    have h2 : 0 < 2 * (k : ℝ) - ((a * (n - a) : ℕ) : ℝ) + ((m0 : ℝ) - 1) := by linarith
    exact mul_ne_zero (by linarith) (ne_of_gt h2)
  exact hprev_ne ((smul_eq_zero.mp hstep').resolve_left hcoef_ne)

-- Hall's Marriage matchings between consecutive ranks

private abbrev Pk (n a k : ℕ) := {S : P n a // rk S = k}

private lemma exists_up_matching {n a k : ℕ} (ha : a ≤ n) (hk : 2 * k < a * (n - a)) :
    ∃ f : Pk n a k → Pk n a (k + 1), Function.Injective f ∧ ∀ x, cover x.1 (f x).1 := by
  classical
  let t : Pk n a k → Finset (Pk n a (k + 1)) :=
    fun x => Finset.univ.filter (fun y => cover x.1 y.1)
  have hhall : ∀ s : Finset (Pk n a k), s.card ≤ (s.biUnion t).card := by
    intro s
    let B := s.biUnion t
    let L : (s → ℝ) →ₗ[ℝ] (B → ℝ) :=
      { toFun := fun c y =>
          opE n a (fun S => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
            c ⟨⟨S, h.1⟩, h.2⟩ else 0) y.1.1
        map_add' := fun c1 c2 => by
          ext y
          have hadd : (fun S : P n a => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
              (c1 + c2) ⟨⟨S, h.1⟩, h.2⟩ else 0) =
            (fun S => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
              c1 ⟨⟨S, h.1⟩, h.2⟩ else 0) +
            (fun S => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
              c2 ⟨⟨S, h.1⟩, h.2⟩ else 0) := by
            ext S; simp only [Pi.add_apply]; split_ifs <;> ring
          rw [hadd, map_add]; rfl
        map_smul' := fun r c => by
          ext y
          have hsmul : (fun S : P n a => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
              (r • c) ⟨⟨S, h.1⟩, h.2⟩ else 0) =
            r • (fun S => if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then
              c ⟨⟨S, h.1⟩, h.2⟩ else 0) := by
            ext S; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
          rw [hsmul, map_smul]; rfl }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let v : P n a → ℝ := fun S =>
        if h : ∃ hS : rk S = k, (⟨S, hS⟩ : Pk n a k) ∈ s then c ⟨⟨S, h.1⟩, h.2⟩ else 0
      have hv_supp : ∀ S, rk S ≠ k → v S = 0 := by
        intro S hSk
        exact dif_neg (fun h => hSk h.1)
      have hEv : opE n a v = 0 := by
        ext T
        by_cases hT : rk T = k + 1
        · by_cases hTB : (⟨T, hT⟩ : Pk n a (k + 1)) ∈ B
          · exact congrFun hc ⟨⟨T, hT⟩, hTB⟩
          · simp only [opE, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            refine Finset.sum_eq_zero (fun q _ => ?_)
            unfold stepUp
            split_ifs with hq hmem
            · let S : P n a := ⟨moveUp T.1 q hq, (card_moveUp hq hmem.1 hmem.2).trans T.2⟩
              have hcov : cover S T := (cover_iff_moveUp S T).mpr ⟨q, hq, hmem.1, hmem.2, rfl⟩
              have hSv : v S = 0 := by
                apply dif_neg
                rintro ⟨hSk, hSs⟩
                apply hTB
                exact mem_biUnion.mpr ⟨⟨S, hSk⟩, hSs, mem_filter.mpr ⟨mem_univ _, hcov⟩⟩
              rw [hSv, mul_zero]
            · simp
            · simp
        · exact opE_support ha hv_supp hT
      have hv0 : v = 0 := opE_inj_of_support ha hk hv_supp hEv
      ext x
      have hx : v x.1.1 = 0 := congrFun hv0 x.1.1
      have hcond : ∃ hS : rk x.1.1 = k, (⟨x.1.1, hS⟩ : Pk n a k) ∈ s := ⟨x.1.2, x.2⟩
      simp only [v, dif_pos hcond] at hx
      exact hx
    have hfr := LinearMap.finrank_le_finrank_of_injective hLinj
    simpa only [Module.finrank_pi, Fintype.card_coe] using hfr
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨f, hfinj, fun x => (mem_filter.mp (hft x)).2⟩

private lemma exists_down_matching {n a k : ℕ} (ha : a ≤ n) (hk : a * (n - a) < 2 * (k + 1)) :
    ∃ g : Pk n a (k + 1) → Pk n a k, Function.Injective g ∧ ∀ y, cover (g y).1 y.1 := by
  classical
  let t : Pk n a (k + 1) → Finset (Pk n a k) :=
    fun y => Finset.univ.filter (fun x => cover x.1 y.1)
  have hhall : ∀ s : Finset (Pk n a (k + 1)), s.card ≤ (s.biUnion t).card := by
    intro s
    let B := s.biUnion t
    let L : (s → ℝ) →ₗ[ℝ] (B → ℝ) :=
      { toFun := fun c x =>
          opET n a (fun T => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
            c ⟨⟨T, h.1⟩, h.2⟩ else 0) x.1.1
        map_add' := fun c1 c2 => by
          ext x
          have hadd : (fun T : P n a => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
              (c1 + c2) ⟨⟨T, h.1⟩, h.2⟩ else 0) =
            (fun T => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
              c1 ⟨⟨T, h.1⟩, h.2⟩ else 0) +
            (fun T => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
              c2 ⟨⟨T, h.1⟩, h.2⟩ else 0) := by
            ext T; simp only [Pi.add_apply]; split_ifs <;> ring
          rw [hadd, map_add]; rfl
        map_smul' := fun r c => by
          ext x
          have hsmul : (fun T : P n a => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
              (r • c) ⟨⟨T, h.1⟩, h.2⟩ else 0) =
            r • (fun T => if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then
              c ⟨⟨T, h.1⟩, h.2⟩ else 0) := by
            ext T; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
          rw [hsmul, map_smul]; rfl }
    have hLinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let u : P n a → ℝ := fun T =>
        if h : ∃ hT : rk T = k + 1, (⟨T, hT⟩ : Pk n a (k + 1)) ∈ s then c ⟨⟨T, h.1⟩, h.2⟩ else 0
      have hu_supp : ∀ T, rk T ≠ k + 1 → u T = 0 := by
        intro T hTk
        exact dif_neg (fun h => hTk h.1)
      have hETu : opET n a u = 0 := by
        ext S
        by_cases hS : rk S = k
        · by_cases hSB : (⟨S, hS⟩ : Pk n a k) ∈ B
          · exact congrFun hc ⟨⟨S, hS⟩, hSB⟩
          · simp only [opET, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            refine Finset.sum_eq_zero (fun p _ => ?_)
            unfold stepDown
            split_ifs with hp hmem
            · let T : P n a := ⟨moveDown S.1 p hp, (card_moveDown hp hmem.1 hmem.2).trans S.2⟩
              have hcov : cover S T := ⟨p, hp, hmem.1, hmem.2, rfl⟩
              have hTu : u T = 0 := by
                apply dif_neg
                rintro ⟨hTk, hTs⟩
                apply hSB
                exact mem_biUnion.mpr ⟨⟨T, hTk⟩, hTs, mem_filter.mpr ⟨mem_univ _, hcov⟩⟩
              rw [hTu, mul_zero]
            · simp
            · simp
        · exact opET_support ha hu_supp (by omega)
      have hu0 : u = 0 := opET_inj_of_support ha hk hu_supp hETu
      ext y
      have hy : u y.1.1 = 0 := congrFun hu0 y.1.1
      have hcond : ∃ hT : rk y.1.1 = k + 1, (⟨y.1.1, hT⟩ : Pk n a (k + 1)) ∈ s := ⟨y.1.2, y.2⟩
      simp only [u, dif_pos hcond] at hy
      exact hy
    have hfr := LinearMap.finrank_le_finrank_of_injective hLinj
    simpa only [Module.finrank_pi, Fintype.card_coe] using hfr
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨g, hginj, fun y => (mem_filter.mp (hgt y)).2⟩

-- Chain decomposition and Sperner theorem for P n a using plain Function.iterate!

private lemma sperner_card_le {n a : ℕ} (ha : a ≤ n) (A : Finset (P n a))
    (hanti : ∀ S ∈ A, ∀ T ∈ A, ¬ ltP S T) :
    A.card ≤ (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
  classical
  let N := a * (n - a)
  let M := N / 2
  have hup : ∀ k : ℕ, k < M →
      ∃ f : Pk n a k → Pk n a (k + 1), Function.Injective f ∧ ∀ x, cover x.1 (f x).1 :=
    fun k hk => exists_up_matching ha (by omega)
  have hdn : ∀ k : ℕ, M ≤ k →
      ∃ g : Pk n a (k + 1) → Pk n a k, Function.Injective g ∧ ∀ y, cover (g y).1 y.1 :=
    fun k hk => exists_down_matching ha (by omega)
  let upMap : P n a → P n a := fun S =>
    if h : rk S < M then ((hup (rk S) h).choose ⟨S, rfl⟩).1 else S
  have upMap_rk : ∀ S, rk S < M → rk (upMap S) = rk S + 1 := by
    intro S h; simp only [upMap, dif_pos h]; exact ((hup (rk S) h).choose ⟨S, rfl⟩).2
  have upMap_cov : ∀ S, rk S < M → cover S (upMap S) := by
    intro S h; simp only [upMap, dif_pos h]; exact (hup (rk S) h).choose_spec.2 ⟨S, rfl⟩
  have upMap_inj : ∀ S T, rk S < M → rk T < M → upMap S = upMap T → S = T := by
    intro S T hS hT hEq
    have hrk : rk S = rk T := by
      have h1 := upMap_rk S hS; have h2 := upMap_rk T hT; rw [hEq] at h1; omega
    have hEq' : ((hup (rk S) hS).choose ⟨S, rfl⟩) = ((hup (rk S) hS).choose ⟨T, hrk.symm⟩) := by
      apply Subtype.ext
      have hS1 : upMap S = ((hup (rk S) hS).choose ⟨S, rfl⟩).1 := dif_pos hS
      have hT1 : upMap T = ((hup (rk S) hS).choose ⟨T, hrk.symm⟩).1 := by
        simp only [upMap, dif_pos hT]
        have : ∀ k1 k2 (hk : k1 = k2) (h1 : k1 < M) (h2 : k2 < M) (z1 : Pk n a k1) (z2 : Pk n a k2),
            z1.1 = z2.1 → ((hup k1 h1).choose z1).1 = ((hup k2 h2).choose z2).1 := by
          rintro k1 _ rfl _ _ z1 z2 hz; rw [Subtype.ext hz]
        exact this (rk T) (rk S) hrk.symm hT hS ⟨T, rfl⟩ ⟨T, hrk.symm⟩ rfl
      rw [← hS1, hEq, hT1]
    exact congrArg Subtype.val ((hup (rk S) hS).choose_spec.1 hEq')
  let dnMap : P n a → P n a := fun S =>
    if h : M < rk S then ((hdn (rk S - 1) (by omega)).choose ⟨S, by omega⟩).1 else S
  have dnMap_rk : ∀ S, M < rk S → rk (dnMap S) = rk S - 1 := by
    intro S h; simp only [dnMap, dif_pos h]
    exact ((hdn (rk S - 1) (by omega)).choose ⟨S, by omega⟩).2
  have dnMap_cov : ∀ S, M < rk S → cover (dnMap S) S := by
    intro S h; simp only [dnMap, dif_pos h]
    exact (hdn (rk S - 1) (by omega)).choose_spec.2 ⟨S, by omega⟩
  have dnMap_inj : ∀ S T, M < rk S → M < rk T → dnMap S = dnMap T → S = T := by
    intro S T hS hT hEq
    have hrk : rk S = rk T := by
      have h1 := dnMap_rk S hS; have h2 := dnMap_rk T hT; rw [hEq] at h1; omega
    have hEq' : ((hdn (rk S - 1) (by omega)).choose ⟨S, by omega⟩) =
        ((hdn (rk S - 1) (by omega)).choose ⟨T, by omega⟩) := by
      apply Subtype.ext
      have hS1 : dnMap S = ((hdn (rk S - 1) (by omega)).choose ⟨S, by omega⟩).1 := dif_pos hS
      have hT1 : dnMap T = ((hdn (rk S - 1) (by omega)).choose ⟨T, by omega⟩).1 := by
        simp only [dnMap, dif_pos hT]
        have : ∀ k1 k2 (hk : k1 = k2) (h1 : M ≤ k1) (h2 : M ≤ k2)
            (z1 : Pk n a (k1 + 1)) (z2 : Pk n a (k2 + 1)),
            z1.1 = z2.1 → ((hdn k1 h1).choose z1).1 = ((hdn k2 h2).choose z2).1 := by
          rintro k1 _ rfl _ _ z1 z2 hz; rw [Subtype.ext hz]
        exact this (rk T - 1) (rk S - 1) (by omega) (by omega) (by omega)
          ⟨T, by omega⟩ ⟨T, by omega⟩ rfl
      rw [← hS1, hEq, hT1]
    exact congrArg Subtype.val ((hdn (rk S - 1) (by omega)).choose_spec.1 hEq')
  -- Iterate properties
  have upIter_rk : ∀ d S, rk S + d ≤ M → rk (upMap^[d] S) = rk S + d := by
    intro d
    induction d with
    | zero => intro S _; simp
    | succ d ih =>
      intro S h
      rw [Function.iterate_succ_apply']
      have h1 := ih S (by omega)
      rw [upMap_rk _ (by omega), h1]; omega
  have upIter_lt : ∀ d S, 0 < d → rk S + d ≤ M → ltP S (upMap^[d] S) := by
    intro d
    induction d with
    | zero => intro _ h _; omega
    | succ d ih =>
      intro S _ h
      rw [Function.iterate_succ_apply']
      have h1 := upIter_rk d S (by omega)
      have hcov := upMap_cov (upMap^[d] S) (by omega)
      cases d with
      | zero => exact Relation.TransGen.single hcov
      | succ d' => exact Relation.TransGen.tail (ih S (by omega) (by omega)) hcov
  have upIter_inj : ∀ d S T, rk S + d ≤ M → rk T + d ≤ M →
      upMap^[d] S = upMap^[d] T → S = T := by
    intro d
    induction d with
    | zero => intro S T _ _ h; simpa using h
    | succ d ih =>
      intro S T hS hT h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h1 := upIter_rk d S (by omega)
      have h2 := upIter_rk d T (by omega)
      exact ih S T (by omega) (by omega) (upMap_inj _ _ (by omega) (by omega) h)
  have dnIter_rk : ∀ d S, M + d ≤ rk S → rk (dnMap^[d] S) = rk S - d := by
    intro d
    induction d with
    | zero => intro S _; simp
    | succ d ih =>
      intro S h
      rw [Function.iterate_succ_apply']
      have h1 := ih S (by omega)
      rw [dnMap_rk _ (by omega), h1]; omega
  have dnIter_lt : ∀ d S, 0 < d → M + d ≤ rk S → ltP (dnMap^[d] S) S := by
    intro d
    induction d with
    | zero => intro _ h _; omega
    | succ d ih =>
      intro S _ h
      rw [Function.iterate_succ_apply']
      have h1 := dnIter_rk d S (by omega)
      have hcov := dnMap_cov (dnMap^[d] S) (by omega)
      cases d with
      | zero => exact Relation.TransGen.single hcov
      | succ d' => exact Relation.TransGen.head hcov (ih S (by omega) (by omega))
  have dnIter_inj : ∀ d S T, M + d ≤ rk S → M + d ≤ rk T →
      dnMap^[d] S = dnMap^[d] T → S = T := by
    intro d
    induction d with
    | zero => intro S T _ _ h; simpa using h
    | succ d ih =>
      intro S T hS hT h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h1 := dnIter_rk d S (by omega)
      have h2 := dnIter_rk d T (by omega)
      exact ih S T (by omega) (by omega) (dnMap_inj _ _ (by omega) (by omega) h)
  -- Projection onto rank M
  let proj : P n a → P n a := fun S =>
    if rk S ≤ M then upMap^[M - rk S] S else dnMap^[rk S - M] S
  have proj_mem : ∀ S : P n a, proj S ∈ Finset.univ.filter (fun X : P n a => rk X = M) := by
    intro S
    simp only [mem_filter, mem_univ, true_and, proj]
    split_ifs with h
    · rw [upIter_rk _ _ (by omega)]; omega
    · rw [dnIter_rk _ _ (by omega)]; omega
  have proj_inj : Set.InjOn proj (A : Set (P n a)) := by
    intro S hS T hT hproj
    by_contra hne
    have hord : ∀ X Y : P n a, proj X = proj Y → X ≠ Y → rk X ≤ rk Y → ltP X Y := by
      intro X Y hXY hXneY hrk
      by_cases hYM : rk Y ≤ M
      · have hXM : rk X ≤ M := by omega
        simp only [proj, if_pos hXM, if_pos hYM] at hXY
        by_cases heq : rk X = rk Y
        · rw [heq] at hXY
          exact absurd (upIter_inj (M - rk Y) X Y (by omega) (by omega) hXY) hXneY
        · have hsplit : M - rk X = (M - rk Y) + (rk Y - rk X) := by omega
          rw [hsplit, Function.iterate_add_apply] at hXY
          have hrk1 := upIter_rk (rk Y - rk X) X (by omega)
          have hmid := upIter_inj (M - rk Y) (upMap^[rk Y - rk X] X) Y (by omega) (by omega) hXY
          have hlt := upIter_lt (rk Y - rk X) X (by omega) (by omega)
          rw [hmid] at hlt
          exact hlt
      · by_cases hXM : rk X ≤ M
        · simp only [proj, if_pos hXM, if_neg hYM] at hXY
          have h2 := dnIter_lt (rk Y - M) Y (by omega) (by omega)
          rw [← hXY] at h2
          by_cases hXeqM : rk X = M
          · simp [hXeqM] at h2; exact h2
          · exact Relation.TransGen.trans (upIter_lt (M - rk X) X (by omega) (by omega)) h2
        · simp only [proj, if_neg hXM, if_neg hYM] at hXY
          by_cases heq : rk X = rk Y
          · rw [heq] at hXY
            exact absurd (dnIter_inj (rk Y - M) X Y (by omega) (by omega) hXY) hXneY
          · have hsplit : rk Y - M = (rk X - M) + (rk Y - rk X) := by omega
            rw [hsplit, Function.iterate_add_apply] at hXY
            have hrk1 := dnIter_rk (rk Y - rk X) Y (by omega)
            have hmid := dnIter_inj (rk X - M) X (dnMap^[rk Y - rk X] Y) (by omega) (by omega) hXY
            have hlt := dnIter_lt (rk Y - rk X) Y (by omega) (by omega)
            rw [← hmid] at hlt
            exact hlt
    by_cases hrk : rk S ≤ rk T
    · exact hanti S hS T hT (hord S T hproj hne hrk)
    · exact hanti T hT S hS (hord T S hproj.symm (Ne.symm hne) (by omega))
  exact Finset.card_le_card_of_injOn proj (fun S _ => proj_mem S) proj_inj

/-!
## Part 3: Middle Coefficient Bound for L(a, n - a)
-/

private def sumFiber (n a s : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powersetCard a).filter (fun S => ∑ x ∈ S, x = s)

private lemma card_finFiber_eq_sumFiber (n a s : ℕ) :
    (Finset.univ.filter (fun S : P n a => sumVal S.1 = s)).card = (sumFiber n a s).card := by
  classical
  refine Finset.card_bij (fun S _ => S.1.image Fin.val) ?_ ?_ ?_
  · intro S hS
    have hsum : sumVal S.1 = s := (mem_filter.mp hS).2
    simp only [sumFiber, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr i.isLt
    · rw [Finset.card_image_of_injective _ Fin.val_injective, S.2]
    · rw [Finset.sum_image (fun x _ y _ h => Fin.val_injective h)]
      exact hsum
  · intro S1 _ S2 _ h
    apply Subtype.ext
    ext i
    have hmem : i.val ∈ S1.1.image Fin.val ↔ i.val ∈ S2.1.image Fin.val := by rw [h]
    simp only [mem_image, Fin.val_inj, exists_eq_right] at hmem
    exact hmem
  · intro T hT
    simp only [sumFiber, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hT
    let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val ∈ T)
    have himg : S0.image Fin.val = T := by
      ext x
      simp only [S0, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨⟨x, mem_range.mp (hsub hx)⟩, hx, rfl⟩
    have hS0card : S0.card = a := by
      have := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ Fin.val_injective] at this
      exact this.trans hcard
    refine ⟨⟨S0, hS0card⟩, ?_, himg⟩
    simp only [mem_filter, mem_univ, true_and]
    have hsum' := congrArg (fun X : Finset ℕ => ∑ x ∈ X, x) himg
    rw [Finset.sum_image (fun x _ y _ h => Fin.val_injective h)] at hsum'
    exact hsum'.trans hsum

private lemma card_rk_eq_sumFiber {n a k : ℕ} (ha : a ≤ n) (hk : k ≤ maxSum n a) :
    (Finset.univ.filter (fun S : P n a => rk S = k)).card =
      (sumFiber n a (maxSum n a - k)).card := by
  rw [← card_finFiber_eq_sumFiber]
  congr 1
  refine Finset.filter_congr (fun S _ => ?_)
  unfold rk
  have hle := sumVal_le_maxSum ha S
  constructor
  · intro h
    have h1 : maxSum n a = k + sumVal S.1 := (Nat.sub_eq_iff_eq_add hle).mp h
    exact Nat.eq_sub_of_add_eq' h1.symm
  · intro h
    have h1 : sumVal S.1 + k = maxSum n a := by rw [h, Nat.sub_add_cancel hk]
    exact Nat.sub_eq_of_eq_add' h1.symm

private lemma sumFiber_card_le_mid {n a s : ℕ} (ha : a ≤ n) :
    (sumFiber n a s).card ≤
      (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
  rw [← card_finFiber_eq_sumFiber]
  refine sperner_card_le ha _ ?_
  intro S hS T hT hlt
  have h1 : sumVal S.1 = s := (mem_filter.mp hS).2
  have h2 : sumVal T.1 = s := (mem_filter.mp hT).2
  have hrk := rk_lt_of_ltP ha hlt
  unfold rk at hrk
  omega

private lemma card_sumFiber_one (n s : ℕ) : (sumFiber n 1 s).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro S1 hS1 S2 hS2
  simp only [sumFiber, mem_filter, mem_powersetCard] at hS1 hS2
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1.1.2
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hS2.1.2
  simp only [Finset.sum_singleton] at hS1 hS2
  rw [hS1.2, hS2.2]

private lemma card_sumFiber_two (n s : ℕ) : (sumFiber n 2 s).card ≤ n / 2 := by
  classical
  have hcard : (Finset.Ico (s - (n - 1)) ((s + 1) / 2)).card ≤ n / 2 := by
    rw [Nat.card_Ico]
    omega
  refine le_trans ?_ hcard
  let f : Finset ℕ → ℕ := fun S => if h : S.Nonempty then S.min' h else 0
  have hf_pair : ∀ x y : ℕ, f {x, y} = min x y := by
    intro x y
    have hne : ({x, y} : Finset ℕ).Nonempty := ⟨x, mem_insert_self _ _⟩
    simp only [f, dif_pos hne]
    apply le_antisymm
    · rcases le_total x y with h | h
      · rw [min_eq_left h]; exact Finset.min'_le _ x (mem_insert_self _ _)
      · rw [min_eq_right h]; exact Finset.min'_le _ y (mem_insert_of_mem (mem_singleton_self _))
    · refine Finset.le_min' _ _ _ (fun z hz => ?_)
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, sumFiber, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hsub, hcard2⟩, hsum⟩ := hS
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hxlt : x < n := mem_range.mp (hsub (mem_insert_self _ _))
    have hylt : y < n := mem_range.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))
    have hsum' : x + y = s := by simpa [Finset.sum_pair hxy] using hsum
    rw [hf_pair, Finset.mem_coe, mem_Ico]
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left (le_of_lt h)]; omega
    · rw [min_eq_right (le_of_lt h)]; omega
  · intro S1 hS1 S2 hS2 hf
    simp only [Finset.mem_coe, sumFiber, mem_filter, mem_powersetCard] at hS1 hS2
    obtain ⟨x1, y1, hxy1, rfl⟩ := Finset.card_eq_two.mp hS1.1.2
    obtain ⟨x2, y2, hxy2, rfl⟩ := Finset.card_eq_two.mp hS2.1.2
    have hsum1 : x1 + y1 = s := by simpa [Finset.sum_pair hxy1] using hS1.2
    have hsum2 : x2 + y2 = s := by simpa [Finset.sum_pair hxy2] using hS2.2
    rw [hf_pair, hf_pair] at hf
    rcases lt_or_gt_of_ne hxy1 with h1 | h1 <;> rcases lt_or_gt_of_ne hxy2 with h2 | h2
    · rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)] at hf
      have : y1 = y2 := by omega
      rw [hf, this]
    · rw [min_eq_left (le_of_lt h1), min_eq_right (le_of_lt h2)] at hf
      have : y1 = x2 := by omega
      rw [hf, this, Finset.pair_comm]
    · rw [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)] at hf
      have : x1 = y2 := by omega
      rw [hf, this, Finset.pair_comm]
    · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)] at hf
      have : x1 = x2 := by omega
      rw [hf, this]

private lemma exists_compl_sumFiber {n a s : ℕ} (ha : a ≤ n) :
    ∃ s', (sumFiber n a s).card = (sumFiber n (n - a) s').card := by
  by_cases hs : s ≤ ∑ x ∈ Finset.range n, x
  · refine ⟨(∑ x ∈ Finset.range n, x) - s, ?_⟩
    refine Finset.card_bij (fun S _ => Finset.range n \ S) ?_ ?_ ?_
    · intro S hS
      simp only [sumFiber, mem_filter, mem_powersetCard] at hS ⊢
      obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hS
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]
      · have htot := Finset.sum_sdiff hsub (f := id)
        simp only [id_eq] at htot
        omega
    · intro S1 hS1 S2 hS2 heq
      have h1 : S1 ⊆ Finset.range n := (mem_powersetCard.mp (mem_filter.mp hS1).1).1
      have h2 : S2 ⊆ Finset.range n := (mem_powersetCard.mp (mem_filter.mp hS2).1).1
      calc S1 = Finset.range n \ (Finset.range n \ S1) := (Finset.sdiff_sdiff_eq_self h1).symm
        _ = Finset.range n \ (Finset.range n \ S2) := by rw [heq]
        _ = S2 := Finset.sdiff_sdiff_eq_self h2
    · intro T hT
      simp only [sumFiber, mem_filter, mem_powersetCard] at hT
      obtain ⟨⟨hsub, hcard⟩, hsum⟩ := hT
      refine ⟨Finset.range n \ T, ?_, Finset.sdiff_sdiff_eq_self hsub⟩
      simp only [sumFiber, mem_filter, mem_powersetCard]
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range, hcard]; omega
      · have htot := Finset.sum_sdiff hsub (f := id)
        simp only [id_eq] at htot
        omega
  · refine ⟨(∑ x ∈ Finset.range n, x) + 1, ?_⟩
    have hL : sumFiber n a s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      simp only [sumFiber, mem_filter, mem_powersetCard] at hS
      have hle : ∑ x ∈ S, x ≤ ∑ x ∈ Finset.range n, x :=
        Finset.sum_le_sum_of_subset hS.1.1
      omega
    have hR : sumFiber n (n - a) ((∑ x ∈ Finset.range n, x) + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      simp only [sumFiber, mem_filter, mem_powersetCard] at hS
      have hle : ∑ x ∈ S, x ≤ ∑ x ∈ Finset.range n, x :=
        Finset.sum_le_sum_of_subset hS.1.1
      omega
    rw [hL, hR]

-- Polynomial & roots-of-unity Fourier identity

private lemma coeff_prod_one_add_C_mul_X :
    ∀ (n a : ℕ) (f : ℕ → ℂ),
      (∏ i ∈ Finset.range n, (1 + Polynomial.C (f i) * Polynomial.X)).coeff a =
        ∑ S ∈ (Finset.range n).powersetCard a, ∏ i ∈ S, f i := by
  intro n
  induction n with
  | zero =>
    intro a f
    cases a with
    | zero => simp
    | succ a =>
      have hempty : (∅ : Finset ℕ).powersetCard (a + 1) = ∅ := by
        ext S; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; simp
      simp [Polynomial.coeff_one, hempty]
  | succ n ih =>
    intro a f
    rw [Finset.prod_range_succ, Finset.range_add_one]
    have hmul : ((∏ i ∈ Finset.range n, (1 + Polynomial.C (f i) * Polynomial.X)) *
        (1 + Polynomial.C (f n) * Polynomial.X)).coeff a =
        (∏ i ∈ Finset.range n, (1 + Polynomial.C (f i) * Polynomial.X)).coeff a +
        if a = 0 then 0 else
          f n * (∏ i ∈ Finset.range n, (1 + Polynomial.C (f i) * Polynomial.X)).coeff (a - 1) := by
      rw [mul_add, mul_one, Polynomial.coeff_add]
      congr 1
      rw [← mul_assoc, mul_comm _ (Polynomial.C (f n)), mul_assoc]
      rw [Polynomial.coeff_C_mul]
      cases a with
      | zero => simp
      | succ a' => simp [Polynomial.coeff_mul_X]
    rw [hmul, ih a f]
    cases a with
    | zero =>
      simp only [↓reduceIte, add_zero, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty]
    | succ a' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih a' f, Finset.powersetCard_succ_insert Finset.notMem_range_self]
      have hdisj : Disjoint ((Finset.range n).powersetCard (a' + 1))
          (Finset.image (insert n) ((Finset.range n).powersetCard a')) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := mem_image.mp hS2
        exact Finset.notMem_range_self ((mem_powersetCard.mp hS1).1 (mem_insert_self _ _))
      rw [Finset.sum_union hdisj]
      congr 1
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hnT : n ∉ T := fun h => Finset.notMem_range_self ((mem_powersetCard.mp hT).1 h)
        rw [Finset.prod_insert hnT]
      · intro T1 hT1 T2 hT2 heq
        have hn1 : n ∉ T1 := fun h => Finset.notMem_range_self ((mem_powersetCard.mp hT1).1 h)
        have hn2 : n ∉ T2 := fun h => Finset.notMem_range_self ((mem_powersetCard.mp hT2).1 h)
        have := congrArg (fun X => X.erase n) heq
        simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this

private lemma poly_prod_roots_odd {m : ℕ} (hm : Odd m) {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    ∏ r ∈ Finset.range m, (1 + Polynomial.C (ω ^ r) * Polynomial.X) = 1 + Polynomial.X ^ m := by
  classical
  let P : Polynomial ℂ := ∏ r ∈ Finset.range m, (1 + Polynomial.C (ω ^ r) * Polynomial.X)
  let Q : Polynomial ℂ := 1 + Polynomial.X ^ m
  have hdegP : P.natDegree ≤ m := by
    calc P.natDegree
        ≤ ∑ r ∈ Finset.range m, (1 + Polynomial.C (ω ^ r) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _r ∈ Finset.range m, 1 := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          calc (1 + Polynomial.C (ω ^ r) * Polynomial.X).natDegree
              ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.C (ω ^ r) * Polynomial.X).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by
                simp only [Polynomial.natDegree_one, zero_le, max_le_iff, true_and]
                exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      _ = m := by simp
  have hdegQ : Q.natDegree ≤ m := by
    calc Q.natDegree
        ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.X ^ m : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ m := by simp
  have hdegSub : (P - Q).natDegree ≤ m := (Polynomial.natDegree_sub_le P Q).trans (max_le hdegP hdegQ)
  let R : Finset ℂ := insert 0 ((Finset.range m).image (fun r => -(ω ^ r)))
  have h0not : (0 : ℂ) ∉ (Finset.range m).image (fun r => -(ω ^ r)) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    intro r _ hr
    have h0 : ω ^ r = 0 := neg_eq_zero.mp hr
    exact pow_ne_zero r (hω.ne_zero hm.pos.ne') h0
  have hRcard : R.card = m + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn, Finset.card_range]
    intro r1 hr1 r2 hr2 heq
    have hpow : ω ^ r1 = ω ^ r2 := neg_injective heq
    exact hω.injOn_pow hr1 hr2 hpow
  have hzero : ∀ z ∈ R, Polynomial.eval z (P - Q) = 0 := by
    intro z hz
    simp only [R, mem_insert, mem_image, mem_range] at hz
    rw [Polynomial.eval_sub, sub_eq_zero]
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · simp only [P, Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
        Finset.prod_const_one, Polynomial.eval_pow, zero_pow hm.pos.ne']
    · have hQ : Polynomial.eval (-(ω ^ r)) Q = 0 := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [hm.neg_pow, ← pow_mul, mul_comm r m, pow_mul, hω.pow_eq_one, one_pow]
        ring
      have hP : Polynomial.eval (-(ω ^ r)) P = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        let j : ℕ := if r = 0 then 0 else m - r
        have hj : j ∈ Finset.range m := by
          rw [mem_range]; dsimp only [j]; split_ifs <;> omega
        refine Finset.prod_eq_zero hj ?_
        have hjr : ω ^ j * ω ^ r = 1 := by
          rw [← pow_add]
          dsimp only [j]
          split_ifs with hr0
          · subst hr0; simp
          · have : m - r + r = m := by omega
            rw [this, hω.pow_eq_one]
        calc 1 + ω ^ j * -(ω ^ r) = 1 - ω ^ j * ω ^ r := by ring
          _ = 1 - 1 := by rw [hjr]
          _ = 0 := sub_self 1
      rw [hP, hQ]
  have hPQ : P - Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q) R hzero (by omega)
  exact sub_eq_zero.mp hPQ

private lemma prod_periodic_pow {d m : ℕ} {ω : ℂ} (hωm : ω ^ m = 1) :
    ∏ i ∈ Finset.range (d * m), (1 + Polynomial.C (ω ^ i) * Polynomial.X) =
      (∏ r ∈ Finset.range m, (1 + Polynomial.C (ω ^ r) * Polynomial.X)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.range ((d + 1) * m) =
        Finset.range (d * m) ∪ (Finset.range m).image (fun r => d * m + r) := by
      ext x
      simp only [mem_union, mem_range, mem_image]
      constructor
      · intro hx
        by_cases h : x < d * m
        · exact Or.inl h
        · right
          have hmul : (d + 1) * m = d * m + m := by ring
          refine ⟨x - d * m, by omega, by omega⟩
      · rintro (h | ⟨r, hr, rfl⟩)
        · have : d * m ≤ (d + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ d); omega
        · have h1 : (d + 1) * m = d * m + m := by ring
          omega
    have hdisj : Disjoint (Finset.range (d * m)) ((Finset.range m).image (fun r => d * m + r)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_range] at hx1
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx2
      omega
    rw [hsplit, Finset.prod_union hdisj, ih, pow_succ]
    congr 1
    rw [Finset.prod_image (fun r1 _ r2 _ h => by omega)]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    have hpow : ω ^ (d * m + r) = ω ^ r := by
      rw [pow_add, mul_comm d m, pow_mul, hωm, one_pow, one_mul]
    rw [hpow]

private lemma coeff_one_add_X_pow_pow (m d a : ℕ) (hm : 0 < m) :
    ((1 + Polynomial.X ^ m : Polynomial ℂ) ^ d).coeff a =
      if m ∣ a then (d.choose (a / m) : ℂ) else 0 := by
  rw [add_comm (1 : Polynomial ℂ), add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
    ← pow_mul, Polynomial.coeff_X_pow]
  by_cases hdiv : m ∣ a
  · rw [if_pos hdiv]
    obtain ⟨k, rfl⟩ := hdiv
    have hkm : m * k / m = k := Nat.mul_div_cancel_left k hm
    rw [hkm]
    by_cases hkd : k ≤ d
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        have hne : m * b ≠ m * k := fun h => hb (Nat.eq_of_mul_eq_mul_left hm h)
        rw [if_neg hne.symm, zero_mul]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega : d < k), Nat.cast_zero]
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hblt : b < d + 1 := mem_range.mp hb
      have hne : m * b ≠ m * k := by nlinarith
      rw [if_neg hne.symm, zero_mul]
  · rw [if_neg hdiv]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    have hne : m * b ≠ a := fun h => hdiv ⟨b, h.symm⟩
    rw [if_neg hne.symm, zero_mul]

private lemma sum_pow_sum_eq_choose {n a j : ℕ} (hn : Odd n) (hj : j < n) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    let d := Nat.gcd j n
    let m := n / d
    ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x) =
      if m ∣ a then (d.choose (a / m) : ℂ) else 0 := by
  intro ζ d m
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right j n
  have hd_dvd_j : d ∣ j := Nat.gcd_dvd_left j n
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n hn.pos
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hm_pos : 0 < m := by nlinarith [hn.pos]
  have hm_odd : Odd m := by
    have : Odd (d * m) := hdm.symm ▸ hn
    exact (Nat.odd_mul.mp this).2
  have hω : IsPrimitiveRoot (ζ ^ j) m := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · rw [← pow_mul]
      have hdvd : n ∣ j * m := by
        obtain ⟨j', hj'⟩ := hd_dvd_j
        refine ⟨j', ?_⟩
        calc j * m = (d * j') * m := by rw [hj']
          _ = (d * m) * j' := by ring
          _ = n * j' := by rw [hdm]
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hζ.pow_eq_one, one_pow]
    · intro l hl
      rw [← pow_mul] at hl
      have hdvd : n ∣ j * l := hζ.dvd_of_pow_eq_one (j * l) hl
      obtain ⟨j', hj'⟩ := hd_dvd_j
      have hcop : Nat.Coprime j' m := by
        have hg : Nat.gcd j n = d := rfl
        rw [hj', ← hdm, Nat.gcd_mul_left] at hg
        have h1 : Nat.gcd j' m = 1 := by nlinarith
        exact h1
      have hm_dvd : m ∣ j' * l := by
        rw [← hdm, hj'] at hdvd
        have : d * m ∣ d * (j' * l) := by simpa [mul_assoc] using hdvd
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp this
      exact hcop.symm.dvd_of_dvd_mul_left hm_dvd
  have hsum_eq : ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x) =
      ∑ S ∈ (Finset.range n).powersetCard a, ∏ x ∈ S, (ζ ^ j) ^ x := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hsum_eq, ← coeff_prod_one_add_C_mul_X n a (fun i => (ζ ^ j) ^ i)]
  rw [← hdm, prod_periodic_pow hω.pow_eq_one, poly_prod_roots_odd hm_odd hω,
      coeff_one_add_X_pow_pow m d a hm_pos]

private lemma choose_le_choose_of_dvd_le {n a m0 m : ℕ}
    (ha : a ≤ n) (hm0_pos : 0 < m0) (hm0_le : m0 ≤ m)
    (hm0_a : m0 ∣ a) (hm0_n : m0 ∣ n) (hm_a : m ∣ a) (hm_n : m ∣ n) :
    (n / m).choose (a / m) ≤ (n / m0).choose (a / m0) := by
  have hm_pos : 0 < m := lt_of_lt_of_le hm0_pos hm0_le
  have hk_le : a / m ≤ a / m0 := Nat.div_le_div_left hm0_le hm0_pos
  have hr_le : n / m - a / m ≤ n / m0 - a / m0 := by
    have h1 : n / m - a / m = (n - a) / m := by
      obtain ⟨q, hq⟩ := hm_n
      obtain ⟨k, hk⟩ := hm_a
      have hkq : k ≤ q := by nlinarith
      rw [hq, hk, Nat.mul_div_cancel_left _ hm_pos, Nat.mul_div_cancel_left _ hm_pos,
          ← Nat.mul_sub, Nat.mul_div_cancel_left _ hm_pos]
    have h2 : n / m0 - a / m0 = (n - a) / m0 := by
      obtain ⟨q, hq⟩ := hm0_n
      obtain ⟨k, hk⟩ := hm0_a
      have hkq : k ≤ q := by nlinarith
      rw [hq, hk, Nat.mul_div_cancel_left _ hm0_pos, Nat.mul_div_cancel_left _ hm0_pos,
          ← Nat.mul_sub, Nat.mul_div_cancel_left _ hm0_pos]
    rw [h1, h2]
    exact Nat.div_le_div_left hm0_le hm0_pos
  have ha_m : a / m ≤ n / m := Nat.div_le_div_right ha
  have ha_m0 : a / m0 ≤ n / m0 := Nat.div_le_div_right ha
  set k1 := a / m
  set r1 := n / m - a / m
  set k2 := a / m0
  set r2 := n / m0 - a / m0
  have hn1 : n / m = k1 + r1 := (Nat.add_sub_of_le ha_m).symm
  have hn2 : n / m0 = k2 + r2 := (Nat.add_sub_of_le ha_m0).symm
  rw [hn1, hn2]
  calc (k1 + r1).choose k1
      ≤ (k1 + r2).choose k1 := Nat.choose_le_choose k1 (Nat.add_le_add_left hr_le k1)
    _ = (k1 + r2).choose r2 := by
        rw [← Nat.choose_symm (Nat.le_add_left r2 k1), Nat.add_sub_cancel]
    _ ≤ (k2 + r2).choose r2 := Nat.choose_le_choose r2 (Nat.add_le_add_right hk_le r2)
    _ = (k2 + r2).choose k2 := by
        rw [← Nat.choose_symm (Nat.le_add_right k2 r2), Nat.add_sub_cancel_left]

private lemma fourier_mod_bound_odd {n a s : ℕ} (hn : Odd n) (ha1 : 1 ≤ a) (han : a < n) :
    let g := Nat.gcd a n
    let m0 := g.minFac
    n * (((Finset.range n).powersetCard a).filter (fun S => (∑ x ∈ S, x) % n = s % n)).card ≤
      n.choose a + (g - 1) * (n / m0).choose (a / m0) := by
  intro g m0
  have hn0 : n ≠ 0 := hn.pos.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ_norm : ‖ζ‖ = 1 := by
    have hrew : (2 * Real.pi * Complex.I / n : ℂ) = ↑(2 * Real.pi / n : ℝ) * Complex.I := by
      push_cast; ring
    simp only [ζ, hrew, Complex.norm_exp_ofReal_mul_I]
  let cntMod := (((Finset.range n).powersetCard a).filter (fun S => (∑ x ∈ S, x) % n = s % n)).card
  -- Evaluate double sum two ways
  have hdouble :
      ((n * cntMod : ℕ) : ℂ) =
        ∑ j ∈ Finset.range n,
          ζ ^ (j * (n - s % n)) *
            ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x) := by
    have hswap :
        ∑ j ∈ Finset.range n,
          ζ ^ (j * (n - s % n)) *
            ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x) =
        ∑ S ∈ (Finset.range n).powersetCard a,
          ∑ j ∈ Finset.range n, (ζ ^ ((∑ x ∈ S, x) + (n - s % n))) ^ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1; ring
    rw [hswap]
    have hinner : ∀ S ∈ (Finset.range n).powersetCard a,
        ∑ j ∈ Finset.range n, (ζ ^ ((∑ x ∈ S, x) + (n - s % n))) ^ j =
          if (∑ x ∈ S, x) % n = s % n then (n : ℂ) else 0 := by
      intro S _
      set t := (∑ x ∈ S, x) + (n - s % n)
      have hmod : n ∣ t ↔ (∑ x ∈ S, x) % n = s % n := by
        have hlt : s % n < n := Nat.mod_lt s hn.pos
        constructor
        · intro hdvd
          have h0 : t % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have h1 : ((∑ x ∈ S, x) % n + (n - s % n)) % n = 0 := by
            simpa [t, Nat.add_mod] using h0
          have h2 : (∑ x ∈ S, x) % n < n := Nat.mod_lt _ hn.pos
          by_contra hne
          have hpos : 0 < (∑ x ∈ S, x) % n + (n - s % n) := by omega
          have hlt2 : (∑ x ∈ S, x) % n + (n - s % n) < 2 * n := by omega
          have hne_n : (∑ x ∈ S, x) % n + (n - s % n) ≠ n := by omega
          have : ((∑ x ∈ S, x) % n + (n - s % n)) % n ≠ 0 := by
            intro hz
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq
            omega
          exact this h1
        · intro heq
          have hsum_eq : (∑ x ∈ S, x) % n + (n - s % n) = n := by omega
          have hdiv_mod := Nat.div_add_mod (∑ x ∈ S, x) n
          have ht_eq : t = n * ((∑ x ∈ S, x) / n + 1) := by
            have : t = n * ((∑ x ∈ S, x) / n) + ((∑ x ∈ S, x) % n + (n - s % n)) := by omega
            rw [this, hsum_eq]; ring
          exact ⟨(∑ x ∈ S, x) / n + 1, ht_eq⟩
      by_cases h : (∑ x ∈ S, x) % n = s % n
      · rw [if_pos h]
        obtain ⟨q, hq⟩ := hmod.mpr h
        have h1 : ζ ^ t = 1 := by rw [hq, pow_mul, hζ.pow_eq_one, one_pow]
        simp [h1]
      · rw [if_neg h]
        have hne1 : ζ ^ t ≠ 1 := fun h1 => h (hmod.mp (hζ.dvd_of_pow_eq_one t h1))
        rw [geom_sum_eq hne1 n, ← pow_mul, mul_comm t n, pow_mul, hζ.pow_eq_one, one_pow,
            sub_self, zero_div]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  -- Bound norm of RHS
  have hnorm_lhs : ‖((n * cntMod : ℕ) : ℂ)‖ = ((n * cntMod : ℕ) : ℝ) := by
    simp
  have hdouble_split :
      ((n * cntMod : ℕ) : ℂ) =
        (n.choose a : ℂ) + ∑ j ∈ (Finset.range n).erase 0,
          ζ ^ (j * (n - s % n)) *
            ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x) := by
    rw [hdouble, ← Finset.add_sum_erase _ _ (mem_range.mpr hn.pos)]
    congr 1
    simp [Finset.card_powersetCard]
  have htri : ((n * cntMod : ℕ) : ℝ) ≤
      (n.choose a : ℝ) + ∑ j ∈ (Finset.range n).erase 0,
        ‖ζ ^ (j * (n - s % n)) * ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x)‖ := by
    rw [← hnorm_lhs, hdouble_split]
    let gTerm : ℕ → ℂ := fun j =>
      ζ ^ (j * (n - s % n)) * ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x)
    calc ‖(n.choose a : ℂ) + ∑ j ∈ (Finset.range n).erase 0, gTerm j‖
        ≤ ‖(n.choose a : ℂ)‖ + ‖∑ j ∈ (Finset.range n).erase 0, gTerm j‖ := norm_add_le _ _
      _ ≤ (n.choose a : ℝ) + ∑ j ∈ (Finset.range n).erase 0, ‖gTerm j‖ := by
          simp only [Complex.norm_natCast]
          gcongr
          exact norm_sum_le ((Finset.range n).erase 0) gTerm
  have hrest :
      ∑ j ∈ (Finset.range n).erase 0,
        ‖ζ ^ (j * (n - s % n)) * ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x)‖ ≤
      (((g - 1) * (n / m0).choose (a / m0) : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ (Finset.range n).erase 0,
        ‖ζ ^ (j * (n - s % n)) * ∑ S ∈ (Finset.range n).powersetCard a, (ζ ^ j) ^ (∑ x ∈ S, x)‖ =
        if (n / Nat.gcd j n) ∣ a then (((Nat.gcd j n).choose (a / (n / Nat.gcd j n)) : ℕ) : ℝ) else 0 := by
      intro j hj
      have hjlt : j < n := mem_range.mp (mem_of_mem_erase hj)
      rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul, sum_pow_sum_eq_choose hn hjlt]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    let Good := ((Finset.range n).erase 0).filter (fun j => (n / Nat.gcd j n) ∣ a)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hn.pos
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right a n
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a n
    -- Bound Good.card ≤ g - 1
    have hGood_sub : Good ⊆ (Finset.Ico 1 g).image (fun t => t * (n / g)) := by
      intro j hj
      have hj_er := (mem_filter.mp hj).1
      have hj_dvd : (n / Nat.gcd j n) ∣ a := (mem_filter.mp hj).2
      have hj_ne0 : j ≠ 0 := (mem_erase.mp hj_er).1
      have hj_lt : j < n := mem_range.mp (mem_of_mem_erase hj_er)
      have hd_dvd_n : Nat.gcd j n ∣ n := Nat.gcd_dvd_right j n
      have hm_dvd_n : (n / Nat.gcd j n) ∣ n := Nat.div_dvd_of_dvd hd_dvd_n
      have hm_dvd_g : (n / Nat.gcd j n) ∣ g := Nat.dvd_gcd hj_dvd hm_dvd_n
      have hu_dvd_d : (n / g) ∣ Nat.gcd j n := by
        obtain ⟨u, hu⟩ := hg_dvd_n
        obtain ⟨q, hq⟩ := hm_dvd_g
        have h1 : n / g = u := by rw [hu, Nat.mul_div_cancel_left _ hg_pos]
        rw [h1]
        have hd_pos : 0 < Nat.gcd j n := Nat.pos_of_dvd_of_pos hd_dvd_n hn.pos
        have hmul : Nat.gcd j n * (n / Nat.gcd j n) = g * u := by
          rw [Nat.mul_div_cancel' hd_dvd_n, ← hu]
        have hmul2 : Nat.gcd j n * (n / Nat.gcd j n) = (n / Nat.gcd j n) * (q * u) := by
          rw [hmul, hq]; ring
        have hm_pos : 0 < n / Nat.gcd j n := by
          have := Nat.mul_div_cancel' hd_dvd_n; nlinarith [hn.pos]
        exact ⟨q, by nlinarith⟩
      have hu_dvd_j : (n / g) ∣ j := dvd_trans hu_dvd_d (Nat.gcd_dvd_left j n)
      obtain ⟨t, ht⟩ := hu_dvd_j
      rw [mem_image]
      refine ⟨t, mem_Ico.mpr ⟨?_, ?_⟩, by rw [ht, mul_comm]⟩
      · by_contra ht0; have : t = 0 := by omega
        subst this; simp at ht; exact hj_ne0 ht
      · have hng : g * (n / g) = n := Nat.mul_div_cancel' hg_dvd_n
        have hng_pos : 0 < n / g := by nlinarith [hn.pos]
        have hlt_mul : t * (n / g) < g * (n / g) := by
          rw [hng]; rw [mul_comm] at ht; omega
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
    have hGood_card : Good.card ≤ g - 1 := by
      calc Good.card
          ≤ ((Finset.Ico 1 g).image (fun t => t * (n / g))).card := Finset.card_le_card hGood_sub
        _ ≤ (Finset.Ico 1 g).card := Finset.card_image_le
        _ = g - 1 := Nat.card_Ico 1 g
    -- Each term in Good is ≤ (n / m0).choose (a / m0)
    have hGood_le : ∀ j ∈ Good,
        (((Nat.gcd j n).choose (a / (n / Nat.gcd j n)) : ℕ) : ℝ) ≤
          (((n / m0).choose (a / m0) : ℕ) : ℝ) := by
      intro j hj
      have hj_er := (mem_filter.mp hj).1
      have hj_dvd : (n / Nat.gcd j n) ∣ a := (mem_filter.mp hj).2
      have hj_ne0 : j ≠ 0 := (mem_erase.mp hj_er).1
      have hj_lt : j < n := mem_range.mp (mem_of_mem_erase hj_er)
      have hd_dvd_n : Nat.gcd j n ∣ n := Nat.gcd_dvd_right j n
      have hd_le_j : Nat.gcd j n ≤ j := Nat.gcd_le_left n (by omega)
      have hd_lt_n : Nat.gcd j n < n := lt_of_le_of_lt hd_le_j hj_lt
      have hm_dvd_n : (n / Nat.gcd j n) ∣ n := Nat.div_dvd_of_dvd hd_dvd_n
      have hm_dvd_g : (n / Nat.gcd j n) ∣ g := Nat.dvd_gcd hj_dvd hm_dvd_n
      have hd_pos : 0 < Nat.gcd j n := Nat.pos_of_dvd_of_pos hd_dvd_n hn.pos
      have hm_ge2 : 2 ≤ n / Nat.gcd j n := by
        have h1 : Nat.gcd j n * (n / Nat.gcd j n) = n := Nat.mul_div_cancel' hd_dvd_n
        nlinarith
      have hm0_le : m0 ≤ n / Nat.gcd j n := Nat.minFac_le_of_dvd hm_ge2 hm_dvd_g
      have hm0_dvd_g : m0 ∣ g := Nat.minFac_dvd g
      have hm0_pos : 0 < m0 := Nat.minFac_pos g
      have hd_eq : Nat.gcd j n = n / (n / Nat.gcd j n) := by
        have h1 : Nat.gcd j n * (n / Nat.gcd j n) = n := Nat.mul_div_cancel' hd_dvd_n
        have hm_pos : 0 < n / Nat.gcd j n := by omega
        exact (Nat.div_eq_of_eq_mul_left hm_pos h1.symm).symm
      have hch := choose_le_choose_of_dvd_le (le_of_lt han) hm0_pos hm0_le
        (dvd_trans hm0_dvd_g hg_dvd_a) (dvd_trans hm0_dvd_g hg_dvd_n) hj_dvd hm_dvd_n
      rw [← hd_eq] at hch
      exact_mod_cast hch
    calc ∑ j ∈ Good, (((Nat.gcd j n).choose (a / (n / Nat.gcd j n)) : ℕ) : ℝ)
        ≤ ∑ _j ∈ Good, (((n / m0).choose (a / m0) : ℕ) : ℝ) := Finset.sum_le_sum hGood_le
      _ = (Good.card : ℝ) * (((n / m0).choose (a / m0) : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((g - 1 : ℕ) : ℝ) * (((n / m0).choose (a / m0) : ℕ) : ℝ) := by
          gcongr
      _ = (((g - 1) * (n / m0).choose (a / m0) : ℕ) : ℝ) := by push_cast; rfl
  have hR : ((n * cntMod : ℕ) : ℝ) ≤
      ((n.choose a + (g - 1) * (n / m0).choose (a / m0) : ℕ) : ℝ) := by
    push_cast at htri hrest ⊢
    linarith
  exact_mod_cast hR

-- Existence of a-subsets of range n achieving any sum between min and max

private lemma exists_subset_sum (n a s : ℕ) (ha : a ≤ n)
    (hlo : a * (a - 1) / 2 ≤ s) (hhi : s ≤ a * (2 * n - a - 1) / 2) :
    ∃ S ∈ (Finset.range n).powersetCard a, ∑ x ∈ S, x = s := by
  have hbase : ∑ x ∈ Finset.range a, x = a * (a - 1) / 2 := Finset.sum_range_id a
  have haux : ∀ d : ℕ, a * (a - 1) / 2 + d ≤ a * (2 * n - a - 1) / 2 →
      ∃ S ∈ (Finset.range n).powersetCard a, ∑ x ∈ S, x = a * (a - 1) / 2 + d := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨Finset.range a, mem_powersetCard.mpr ⟨Finset.range_mono ha, Finset.card_range a⟩, ?_⟩
      simpa using hbase
    | succ d ih =>
      intro hd
      obtain ⟨S, hS, hsum⟩ := ih (by omega)
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
      -- If no q ∈ S has q + 1 < n and q + 1 ∉ S, then S = Ico (n - a) n
      by_cases hex : ∃ q ∈ S, q + 1 < n ∧ q + 1 ∉ S
      · obtain ⟨q, hqS, hqlt, hqnext⟩ := hex
        let S' := insert (q + 1) (S.erase q)
        refine ⟨S', mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [S', mem_insert, mem_erase] at hx
          rcases hx with rfl | ⟨_, hxS⟩
          · exact mem_range.mpr hqlt
          · exact hsub hxS
        · dsimp only [S']
          rw [Finset.card_insert_of_notMem (fun h => hqnext (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hqS, hcard]
          have : 0 < a := by rw [← hcard]; exact Finset.card_pos.mpr ⟨q, hqS⟩
          omega
        · dsimp only [S']
          rw [Finset.sum_insert (fun h => hqnext (Finset.mem_of_mem_erase h))]
          have h1 := Finset.add_sum_erase S id hqS
          simp only [id_eq] at h1
          omega
      · -- Contradiction: S must equal Ico (n - a) n, so its sum is a * (2 * n - a - 1) / 2
        push Not at hex
        have hS_top : S = Finset.Ico (n - a) n := by
          have hup : ∀ x ∈ S, ∀ y, x ≤ y → y < n → y ∈ S := by
            intro x hx y hxy hy
            induction hdiff : y - x generalizing y with
            | zero => have : y = x := by omega
                      subst this; exact hx
            | succ k ihk =>
              have hprev : y - 1 ∈ S := ihk (y - 1) (by omega) (by omega) (by omega)
              have := hex (y - 1) hprev (by omega)
              rwa [Nat.sub_add_cancel (by omega : 1 ≤ y)] at this
          have hsub_ico : Finset.Ico (n - a) n ⊆ S := by
            by_contra hnot
            obtain ⟨y, hyIco, hyNot⟩ := Finset.not_subset.mp hnot
            have hy_ge : n - a ≤ y := (mem_Ico.mp hyIco).1
            have hy_lt : y < n := (mem_Ico.mp hyIco).2
            have hS_eq_sub : S ⊆ Finset.Ico (y + 1) n := by
              intro x hx
              have hx_lt : x < n := mem_range.mp (hsub hx)
              have hx_gt : y < x := by
                by_contra hle
                exact hyNot (hup x hx y (by omega) hy_lt)
              exact mem_Ico.mpr ⟨by omega, hx_lt⟩
            have hcard_ico : S.card ≤ n - (y + 1) := by
              simpa [Nat.card_Ico] using Finset.card_le_card hS_eq_sub
            omega
          exact (Finset.eq_of_subset_of_card_le hsub_ico (by rw [hcard, Nat.card_Ico]; omega)).symm
        have hsum_top : ∑ x ∈ S, x = a * (2 * n - a - 1) / 2 := by
          rw [hS_top]
          have h1 : Finset.Ico (n - a) n = (Finset.range a).image (fun j => n - a + j) := by
            ext x
            simp only [mem_Ico, mem_image, mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨x - (n - a), by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [h1, Finset.sum_image (fun i _ j _ h => by omega), Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
          have hev := Nat.even_mul_pred_self a
          have hmul2 : 2 * (a * (n - a) + a * (a - 1) / 2) = a * (2 * n - a - 1) := by
            have h2 := Nat.mul_div_cancel' hev.two_dvd
            rw [mul_add, h2]
            cases a with
            | zero => simp
            | succ a' =>
              have h2n : 2 * n - (a' + 1) - 1 = 2 * (n - (a' + 1)) + a' := by omega
              have hsub1 : a' + 1 - 1 = a' := by omega
              rw [h2n, hsub1]
              ring
          omega
        omega
  obtain ⟨S, hS, hsum⟩ := haux (s - a * (a - 1) / 2) (by omega)
  exact ⟨S, hS, by omega⟩

private lemma exists_symm_subset (q r : ℕ) (_hq : Odd q) (hr : r ≤ q) :
    ∃ R ∈ (Finset.range q).powersetCard r, ∑ x ∈ R, x = r * (q - 1) / 2 := by
  refine exists_subset_sum q r (r * (q - 1) / 2) hr ?_ ?_
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left r (by omega))
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left r (by omega))

-- Block construction helper for k ≥ 2 (kept separate so tactic contexts stay tiny and fast)

private lemma off_mid_block_card_ge {m0 q k : ℕ} (hm0_ge3 : 3 ≤ m0) (hq_odd : Odd q)
    (hk2 : 2 ≤ k) (h2kq : 2 * k + 1 ≤ q) :
    let n := m0 * q
    let a := m0 * k
    let mid := a * (n - 1) / 2
    q.choose (k - 1) ≤ (sumFiber n a (mid - n)).card := by
  intro n a mid
  have hq5 : 5 ≤ q := by omega
  have hk2_le_q : k + 2 ≤ q := by omega
  have hn_ge9 : 9 ≤ n := by
    have : 3 * 3 ≤ m0 * q := Nat.mul_le_mul hm0_ge3 (by omega)
    exact this
  obtain ⟨R0, hR0, hR0_sum⟩ := exists_symm_subset q (k + 2) hq_odd hk2_le_q
  obtain ⟨Rk, hRk, hRk_sum⟩ := exists_symm_subset q k hq_odd (by omega)
  obtain ⟨hR0_sub, hR0_card⟩ := mem_powersetCard.mp hR0
  obtain ⟨hRk_sub, hRk_card⟩ := mem_powersetCard.mp hRk
  let blockMid : Finset ℕ := (Finset.Ico 2 (m0 - 1)).biUnion (fun j => Rk.image (fun x => j * q + x))
  let blockSet : Finset ℕ → Finset ℕ := fun T =>
    R0 ∪ T.image (fun t => q + t) ∪
    T.image (fun t => (m0 - 1) * q + (q - 1 - t)) ∪ blockMid
  have hq_even : 2 ∣ q - 1 := by obtain ⟨t, ht⟩ := hq_odd; exact ⟨t, by omega⟩
  have hR0_sum2 : 2 * (∑ x ∈ R0, x) = (k + 2) * (q - 1) := by
    rw [hR0_sum]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hq_even _)
  have hRk_sum2 : 2 * (∑ x ∈ Rk, x) = k * (q - 1) := by
    rw [hRk_sum]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hq_even _)
  have h2q_le_m1q : 2 * q ≤ (m0 - 1) * q := Nat.mul_le_mul_right q (by omega)
  have hm1q_add_q : (m0 - 1) * q + q = m0 * q := by
    calc (m0 - 1) * q + q = (m0 - 1 + 1) * q := by ring
      _ = m0 * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m0)]
  have hpw : ((Finset.Ico 2 (m0 - 1)) : Set ℕ).PairwiseDisjoint
      (fun j => Rk.image (fun x => j * q + x)) := by
    intro j1 _ j2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hx1
    obtain ⟨r2, hr2, heq⟩ := mem_image.mp hx2
    have hr1q := mem_range.mp (hRk_sub hr1)
    have hr2q := mem_range.mp (hRk_sub hr2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j1 + 1) * q ≤ j2 * q := Nat.mul_le_mul_right q (by omega)
      have : j1 * q + q = (j1 + 1) * q := by ring
      omega
    · have : (j2 + 1) * q ≤ j1 * q := Nat.mul_le_mul_right q (by omega)
      have : j2 * q + q = (j2 + 1) * q := by ring
      omega
  have hMid_mem : ∀ x ∈ blockMid, 2 * q ≤ x ∧ x < (m0 - 1) * q := by
    intro x hx
    obtain ⟨j, hj, hx'⟩ := mem_biUnion.mp hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx'
    have hj1 := (mem_Ico.mp hj).1
    have hj2 := (mem_Ico.mp hj).2
    have hrq := mem_range.mp (hRk_sub hr)
    have h1 : 2 * q ≤ j * q := Nat.mul_le_mul_right q hj1
    have h2 : (j + 1) * q ≤ (m0 - 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : j * q + q = (j + 1) * q := by ring
    omega
  have hMid_card : blockMid.card = (m0 - 3) * k := by
    rw [Finset.card_biUnion hpw]
    have hcard_each : ∀ j ∈ Finset.Ico 2 (m0 - 1),
        (Rk.image (fun x => j * q + x)).card = k := by
      intro j _
      rw [Finset.card_image_of_injective _ (fun x y h => by omega), hRk_card]
    rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : m0 - 1 - 2 = m0 - 3 := by omega
    rw [this]
  have hMid_sum : 2 * (∑ x ∈ blockMid, x) =
      (m0 - 3) * k * (q - 1) + k * q * (m0 * (m0 - 3)) := by
    rw [Finset.sum_biUnion hpw]
    have hsum_each : ∀ j ∈ Finset.Ico 2 (m0 - 1),
        ∑ x ∈ Rk.image (fun x => j * q + x), x = k * (j * q) + ∑ x ∈ Rk, x := by
      intro j _
      rw [Finset.sum_image (fun x _ y _ h => by omega), Finset.sum_add_distrib,
          Finset.sum_const, hRk_card, smul_eq_mul]
    rw [Finset.sum_congr rfl hsum_each, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        smul_eq_mul]
    have hsum_j : 2 * (∑ j ∈ Finset.Ico 2 (m0 - 1), j) = m0 * (m0 - 3) := by
      have hico : Finset.Ico 2 (m0 - 1) = (Finset.range (m0 - 3)).image (fun i => 2 + i) := by
        ext j; simp only [mem_Ico, mem_image, mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨j - 2, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hico, Finset.sum_image (fun i _ j _ h => by omega), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
      have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (m0 - 3)).two_dvd
      have hmul_sub : 2 * ((m0 - 3) * 2 + (m0 - 3) * (m0 - 3 - 1) / 2) =
          (m0 - 3) * 4 + (m0 - 3) * (m0 - 3 - 1) := by omega
      rw [hmul_sub]
      obtain ⟨t, rfl⟩ : ∃ t, m0 = t + 3 := ⟨m0 - 3, by omega⟩
      simp only [Nat.add_sub_cancel]
      cases t with
      | zero => simp
      | succ t' =>
        simp only [Nat.add_sub_cancel]
        ring
    have hfac : ∑ j ∈ Finset.Ico 2 (m0 - 1), k * (j * q) =
        k * q * ∑ j ∈ Finset.Ico 2 (m0 - 1), j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hfac]
    have hsub3 : m0 - 1 - 2 = m0 - 3 := by omega
    rw [hsub3]
    calc 2 * (k * q * ∑ j ∈ Finset.Ico 2 (m0 - 1), j + (m0 - 3) * ∑ x ∈ Rk, x)
        = k * q * (2 * ∑ j ∈ Finset.Ico 2 (m0 - 1), j) + (m0 - 3) * (2 * ∑ x ∈ Rk, x) := by ring
      _ = k * q * (m0 * (m0 - 3)) + (m0 - 3) * (k * (q - 1)) := by rw [hsum_j, hRk_sum2]
      _ = (m0 - 3) * k * (q - 1) + k * q * (m0 * (m0 - 3)) := by ring
  -- Main injection
  rw [← Finset.card_range q, ← Finset.card_powersetCard (k - 1) (Finset.range q)]
  refine Finset.card_le_card_of_injOn blockSet ?_ ?_
  · intro T hT
    rw [Finset.mem_coe] at hT
    obtain ⟨hT_sub, hT_card⟩ := mem_powersetCard.mp hT
    let B1 := T.image (fun t => q + t)
    let B2 := T.image (fun t => (m0 - 1) * q + (q - 1 - t))
    have hB1_mem : ∀ x ∈ B1, q ≤ x ∧ x < 2 * q := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (hT_sub ht); omega
    have hB2_mem : ∀ x ∈ B2, (m0 - 1) * q ≤ x ∧ x < m0 * q := by
      intro x hx; obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      have := mem_range.mp (hT_sub ht); omega
    have hR0_mem : ∀ x ∈ R0, x < q := fun x hx => mem_range.mp (hR0_sub hx)
    have hd01 : Disjoint R0 B1 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := hR0_mem x hx1; have := hB1_mem x hx2; omega
    have hd01_2 : Disjoint (R0 ∪ B1) B2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h2 := hB2_mem x hx2
      rcases mem_union.mp hx1 with h0 | h1
      · have := hR0_mem x h0; omega
      · have := hB1_mem x h1; omega
    have hd012_m : Disjoint (R0 ∪ B1 ∪ B2) blockMid := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm := hMid_mem x hx2
      rcases mem_union.mp hx1 with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1
        · have := hR0_mem x h0; omega
        · have := hB1_mem x h1; omega
      · have := hB2_mem x h2; omega
    have hB1_card : B1.card = k - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => by omega), hT_card]
    have hB2_card : B2.card = k - 1 := by
      rw [Finset.card_image_of_injOn, hT_card]
      intro x hx y hy h
      dsimp only at h
      have hx' := mem_range.mp (hT_sub hx)
      have hy' := mem_range.mp (hT_sub hy)
      omega
    have hB1_sum : ∑ x ∈ B1, x = (k - 1) * q + ∑ t ∈ T, t := by
      rw [Finset.sum_image (fun x _ y _ h => by omega), Finset.sum_add_distrib,
          Finset.sum_const, hT_card, smul_eq_mul]
    have hB2_sum : ∑ x ∈ B2, x + ∑ t ∈ T, t = (k - 1) * ((m0 - 1) * q + (q - 1)) := by
      have hinj : Set.InjOn (fun t => (m0 - 1) * q + (q - 1 - t)) (T : Set ℕ) := by
        intro x hx y hy h
        dsimp only at h
        have hx' := mem_range.mp (hT_sub hx)
        have hy' := mem_range.mp (hT_sub hy)
        omega
      rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
      have hcongr : ∀ t ∈ T, (m0 - 1) * q + (q - 1 - t) + t = (m0 - 1) * q + (q - 1) := by
        intro t ht; have := mem_range.mp (hT_sub ht); omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hT_card, smul_eq_mul]
    simp only [Finset.mem_coe, sumFiber, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [mem_range]
      simp only [blockSet, mem_union] at hx
      rcases hx with ((h0 | h1) | h2) | hm
      · have := hR0_mem x h0; omega
      · have := hB1_mem x h1; omega
      · have := hB2_mem x h2; exact this.2
      · have := hMid_mem x hm; omega
    · simp only [blockSet]
      rw [Finset.card_union_of_disjoint hd012_m, Finset.card_union_of_disjoint hd01_2,
          Finset.card_union_of_disjoint hd01, hR0_card, hB1_card, hB2_card, hMid_card]
      have h1 : (m0 - 3) * k + 3 * k = m0 * k := by
        rw [← add_mul, Nat.sub_add_cancel hm0_ge3]
      omega
    · simp only [blockSet]
      rw [Finset.sum_union hd012_m, Finset.sum_union hd01_2, Finset.sum_union hd01]
      have hB12 : ∑ x ∈ B1, x + ∑ x ∈ B2, x = (k - 1) * (m0 * q + (q - 1)) := by
        have hmq1 : q + ((m0 - 1) * q + (q - 1)) = m0 * q + (q - 1) := by omega
        have h2 : ∑ x ∈ B1, x + ∑ x ∈ B2, x =
            (k - 1) * q + (k - 1) * ((m0 - 1) * q + (q - 1)) := by omega
        rw [h2, ← mul_add, hmq1]
      have htot2 : 2 * (∑ x ∈ R0, x + ∑ x ∈ B1, x + ∑ x ∈ B2, x + ∑ x ∈ blockMid, x) + 2 * n =
          a * (n - 1) := by
        have hL : 2 * (∑ x ∈ R0, x + ∑ x ∈ B1, x + ∑ x ∈ B2, x + ∑ x ∈ blockMid, x) =
            2 * (∑ x ∈ R0, x) + 2 * (∑ x ∈ B1, x + ∑ x ∈ B2, x) + 2 * (∑ x ∈ blockMid, x) := by
          ring
        rw [hL, hR0_sum2, hB12, hMid_sum]
        obtain ⟨t, rfl⟩ : ∃ t, m0 = t + 3 := ⟨m0 - 3, by omega⟩
        obtain ⟨u, rfl⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
        obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
        have h1 : t + 3 - 3 = t := Nat.add_sub_cancel t 3
        have h2 : s + 2 - 1 = s + 1 := by omega
        have h3 : u + 1 - 1 = u := Nat.add_sub_cancel u 1
        have h4 : (t + 3) * (u + 1) - 1 = (t + 3) * u + t + 2 := by
          have : (t + 3) * (u + 1) = (t + 3) * u + t + 2 + 1 := by ring
          omega
        change (s + 2 + 2) * (u + 1 - 1) + 2 * ((s + 2 - 1) * ((t + 3) * (u + 1) + (u + 1 - 1))) +
            ((t + 3 - 3) * (s + 2) * (u + 1 - 1) + (s + 2) * (u + 1) * ((t + 3) * (t + 3 - 3))) +
            2 * ((t + 3) * (u + 1)) = (t + 3) * (s + 2) * ((t + 3) * (u + 1) - 1)
        rw [h1, h2, h3, h4]
        ring
      have hmid2 : 2 * mid = a * (n - 1) := by
        have h2a_or_n : 2 ∣ a * (n - 1) := by
          rcases Nat.even_or_odd m0 with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * k * (n - 1), by dsimp only [a]; rw [hr]; ring⟩
          · have hn_odd : Odd n := Odd.mul ⟨r, hr⟩ hq_odd
            obtain ⟨z, hz⟩ := hn_odd
            have hnm1 : n - 1 = 2 * z := by omega
            exact ⟨a * z, by rw [hnm1]; ring⟩
        exact Nat.mul_div_cancel' h2a_or_n
      omega
  · intro T1 hT1 T2 hT2 heq
    rw [Finset.mem_coe] at hT1 hT2
    obtain ⟨hT1_sub, _⟩ := mem_powersetCard.mp hT1
    obtain ⟨hT2_sub, _⟩ := mem_powersetCard.mp hT2
    ext t
    have hmem_iff : ∀ T, T ⊆ Finset.range q → ∀ x < q,
        q + x ∈ blockSet T ↔ x ∈ T := by
      intro T hTsub x hx
      simp only [blockSet, mem_union, mem_image]
      constructor
      · rintro (((h0 | ⟨y, hy, hyx⟩) | ⟨y, hy, hyx⟩) | hm)
        · have := mem_range.mp (hR0_sub h0); omega
        · have : y = x := by omega
          subst this; exact hy
        · have := mem_range.mp (hTsub hy); omega
        · have := hMid_mem (q + x) hm; omega
      · intro hxT
        exact Or.inl (Or.inl (Or.inr ⟨x, hxT, rfl⟩))
    by_cases hlt : t < q
    · rw [← hmem_iff T1 hT1_sub t hlt, heq, hmem_iff T2 hT2_sub t hlt]
    · constructor
      · intro h; exact absurd (mem_range.mp (hT1_sub h)) hlt
      · intro h; exact absurd (mem_range.mp (hT2_sub h)) hlt

-- Block construction lower bound on sumFiber n a (mid - n) for Odd n, g = gcd(a, n) > 1

private lemma off_mid_lower_bound {n a : ℕ} (hn : Odd n) (ha3 : 3 ≤ a) (ha2 : 2 * a ≤ n)
    (hg1 : 1 < Nat.gcd a n) :
    let g := Nat.gcd a n
    let m0 := g.minFac
    let mid := a * (n - 1) / 2
    n ≤ mid ∧ (g - 1) * (n / m0).choose (a / m0) ≤ n * (sumFiber n a (mid - n)).card := by
  intro g m0 mid
  have hm0_prime : Nat.Prime m0 := Nat.minFac_prime (by omega)
  have hm0_dvd_g : m0 ∣ g := Nat.minFac_dvd g
  have hm0_dvd_a : m0 ∣ a := dvd_trans hm0_dvd_g (Nat.gcd_dvd_left a n)
  have hm0_dvd_n : m0 ∣ n := dvd_trans hm0_dvd_g (Nat.gcd_dvd_right a n)
  have hm0_odd : Odd m0 := by
    obtain ⟨q0, hq0⟩ := hm0_dvd_n
    exact (Nat.odd_mul.mp (hq0 ▸ hn)).1
  have hm0_ge3 : 3 ≤ m0 := by
    have := hm0_prime.two_le
    obtain ⟨t, ht⟩ := hm0_odd
    omega
  set q := n / m0
  set k := a / m0
  have hmq : m0 * q = n := Nat.mul_div_cancel' hm0_dvd_n
  have hmk : m0 * k = a := Nat.mul_div_cancel' hm0_dvd_a
  have hq_odd : Odd q := (Nat.odd_mul.mp (hmq.symm ▸ hn)).2
  have hk_pos : 1 ≤ k := by nlinarith
  have h2kq : 2 * k + 1 ≤ q := by
    have h1 : 2 * k ≤ q := by nlinarith
    obtain ⟨t, ht⟩ := hq_odd
    omega
  have hq_ge3 : 3 ≤ q := by omega
  have hn_ge9 : 9 ≤ n := by
    have : 3 * 3 ≤ m0 * q := Nat.mul_le_mul hm0_ge3 hq_ge3
    omega
  have hmid_ge_n : n ≤ mid := by
    have hev : 2 ∣ n - 1 := by obtain ⟨t, ht⟩ := hn; exact ⟨t, by omega⟩
    have hmid_mul : 2 * mid = a * (n - 1) :=
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hev a)
    have h3 : 3 * (n - 1) ≤ a * (n - 1) := Nat.mul_le_mul_right (n - 1) ha3
    omega
  refine ⟨hmid_ge_n, ?_⟩
  by_cases hk1 : k = 1
  · have ha_eq : a = m0 := by rw [← hmk, hk1, mul_one]
    have hg_eq : g = m0 := by
      have h1 : g ≤ a := Nat.gcd_le_left n (by omega)
      have h2 : m0 ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hn.pos) hm0_dvd_g
      omega
    have hcard1 : 1 ≤ (sumFiber n a (mid - n)).card := by
      have hlo : a * (a - 1) / 2 ≤ mid - n := by
        have hev1 : 2 ∣ n - 1 := by obtain ⟨t, ht⟩ := hn; exact ⟨t, by omega⟩
        have hmid2 : 2 * mid = a * (n - 1) :=
          Nat.mul_div_cancel' (dvd_mul_of_dvd_right hev1 a)
        have hmin2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
        have hna : n - a = m0 * (q - 1) := by
          rw [← hmq, ha_eq, ← Nat.mul_sub_one]
        have hq1 : 2 * q ≤ m0 * (q - 1) := by
          have hadd : m0 * (q - 1) + m0 = m0 * q := by
            calc m0 * (q - 1) + m0 = m0 * (q - 1 + 1) := by ring
              _ = m0 * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
          have : 3 * (q - 1) ≤ m0 * (q - 1) := Nat.mul_le_mul_right _ hm0_ge3
          omega
        have hdiff : 2 * n ≤ a * (n - a) := by
          calc 2 * n = m0 * (2 * q) := by rw [← hmq]; ring
            _ ≤ m0 * (m0 * (q - 1)) := Nat.mul_le_mul_left m0 hq1
            _ = a * (n - a) := by rw [hna, ha_eq]
        have hident : a * (n - a) + a * (a - 1) = a * (n - 1) := by
          have : (n - a) + (a - 1) = n - 1 := by omega
          rw [← mul_add, this]
        omega
      have hhi : mid - n ≤ a * (2 * n - a - 1) / 2 := by
        have h1 : mid ≤ a * (2 * n - a - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega))
        omega
      obtain ⟨S, hS, hsum⟩ := exists_subset_sum n a (mid - n) (by omega) hlo hhi
      exact Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hsum⟩⟩
    rw [hk1, Nat.choose_one_right, hg_eq]
    have h1 : (m0 - 1) * q ≤ m0 * q := Nat.mul_le_mul_right q (by omega)
    rw [hmq] at h1
    exact le_trans h1 (Nat.le_mul_of_pos_right n hcard1)
  · have hk2 : 2 ≤ k := by omega
    have hcard_ge : q.choose (k - 1) ≤ (sumFiber n a (mid - n)).card := by
      have h := off_mid_block_card_ge hm0_ge3 hq_odd hk2 h2kq
      simpa only [hmq, hmk, mid] using h
    have hchoose_id : k * q.choose k = (q - k + 1) * q.choose (k - 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ q)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ q)
      have hf1 : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hf2 : (q - (k - 1)).factorial = (q - k + 1) * (q - k).factorial := by
        have : q - (k - 1) = (q - k) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hpos : 0 < (k - 1).factorial * (q - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul : (k * q.choose k) * ((k - 1).factorial * (q - k).factorial) =
          ((q - k + 1) * q.choose (k - 1)) * ((k - 1).factorial * (q - k).factorial) := by
        calc (k * q.choose k) * ((k - 1).factorial * (q - k).factorial)
            = q.choose k * (k * (k - 1).factorial) * (q - k).factorial := by ring
          _ = q.choose k * k.factorial * (q - k).factorial := by rw [← hf1]
          _ = q.factorial := h1
          _ = q.choose (k - 1) * (k - 1).factorial * (q - (k - 1)).factorial := h2.symm
          _ = q.choose (k - 1) * (k - 1).factorial * ((q - k + 1) * (q - k).factorial) := by
              rw [hf2]
          _ = ((q - k + 1) * q.choose (k - 1)) * ((k - 1).factorial * (q - k).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hg_le_a : g ≤ a := Nat.gcd_le_left n (by omega)
    have hstep1 : (g - 1) * q.choose k ≤ n * q.choose (k - 1) := by
      have hmul : k * ((g - 1) * q.choose k) ≤ k * (n * q.choose (k - 1)) := by
        calc k * ((g - 1) * q.choose k)
            = (g - 1) * (k * q.choose k) := by ring
          _ = (g - 1) * ((q - k + 1) * q.choose (k - 1)) := by rw [hchoose_id]
          _ = ((g - 1) * (q - k + 1)) * q.choose (k - 1) := by ring
          _ ≤ (k * n) * q.choose (k - 1) := by
              refine Nat.mul_le_mul_right _ ?_
              calc (g - 1) * (q - k + 1) ≤ (m0 * k) * q := Nat.mul_le_mul (by omega) (by omega)
                _ = k * (m0 * q) := by ring
                _ = k * n := by rw [hmq]
          _ = k * (n * q.choose (k - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact le_trans hstep1 (Nat.mul_le_mul_left n hcard_ge)

-- Main middle-coefficient bound for Odd n

private lemma card_sumFiber_odd {n a : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    ∀ s : ℕ, n * (sumFiber n a s).card ≤ n.choose a := by
  -- First prove for 2 * a ≤ n, then deduce general a by complement symmetry
  have hhalf : ∀ a', 1 ≤ a' → 2 * a' ≤ n → ∀ s : ℕ, n * (sumFiber n a' s).card ≤ n.choose a' := by
    intro a' ha'1 ha'2 s
    by_cases ha'1_eq : a' = 1
    · subst ha'1_eq
      rw [Nat.choose_one_right]
      have := card_sumFiber_one n s
      nlinarith
    · by_cases ha'2_eq : a' = 2
      · subst ha'2_eq
        have h2 := card_sumFiber_two n s
        have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
        have hev : 2 ∣ n - 1 := by obtain ⟨t, ht⟩ := hn; exact ⟨t, by omega⟩
        have hdiv : n * (n / 2) = n * (n - 1) / 2 := by
          obtain ⟨t, ht⟩ := hn
          have h1 : n / 2 = t := by omega
          have h2' : (n - 1) = 2 * t := by omega
          rw [h1, h2']
          have : n * (2 * t) = (n * t) * 2 := by ring
          rw [this, Nat.mul_div_cancel _ (by omega)]
        rw [hch, ← hdiv]
        exact Nat.mul_le_mul_left n h2
      · -- 3 ≤ a' and 2 * a' ≤ n: reduce to s = mid via Sperner!
        have ha'3 : 3 ≤ a' := by omega
        have hle_mid : (sumFiber n a' s).card ≤ (sumFiber n a' (a' * (n - 1) / 2)).card := by
          have h1 := sumFiber_card_le_mid (n := n) (a := a') (s := s) (by omega)
          have hN : a' * (n - a') / 2 ≤ maxSum n a' := by
            have hsum_le : a' * (n - a') ≤ maxSum n a' := by
              unfold maxSum
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
              omega
            omega
          rw [card_rk_eq_sumFiber (by omega) hN] at h1
          have hmid_eq : maxSum n a' - a' * (n - a') / 2 = a' * (n - 1) / 2 := by
            have hmax : 2 * maxSum n a' = 2 * a' * (n - a') + a' * (a' - 1) := by
              unfold maxSum
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
              have hsumj : 2 * ∑ j : Fin a', j.val = a' * (a' - 1) := by
                rw [Fin.sum_univ_eq_sum_range (fun k => k) a', Finset.sum_range_id]
                exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a').two_dvd
              linarith
            have hNa_even : 2 ∣ a' * (n - a') := by
              obtain ⟨t, ht⟩ := hn
              rcases Nat.even_or_odd a' with ⟨r, hr⟩ | ⟨r, hr⟩
              · exact ⟨r * (n - a'), by rw [hr]; ring⟩
              · exact ⟨a' * (t - r), by have : n - a' = 2 * (t - r) := by omega
                                        rw [this]; ring⟩
            have hN2 : 2 * (a' * (n - a') / 2) = a' * (n - a') := Nat.mul_div_cancel' hNa_even
            have hn1_even : 2 ∣ n - 1 := by obtain ⟨t, ht⟩ := hn; exact ⟨t, by omega⟩
            have hM2 : 2 * (a' * (n - 1) / 2) = a' * (n - 1) :=
              Nat.mul_div_cancel' (dvd_mul_of_dvd_right hn1_even a')
            have hident : a' * (n - a') + a' * (a' - 1) = a' * (n - 1) := by
              have : (n - a') + (a' - 1) = n - 1 := by omega
              rw [← mul_add, this]
            have hsub2 : 2 * (maxSum n a' - a' * (n - a') / 2) = 2 * (a' * (n - 1) / 2) := by
              rw [Nat.mul_sub_left_distrib]
              rw [mul_assoc 2 a' (n - a')] at hmax
              omega
            omega
          rw [hmid_eq] at h1
          exact h1
        refine le_trans (Nat.mul_le_mul_left n hle_mid) ?_
        set mid := a' * (n - 1) / 2
        have hf := fourier_mod_bound_odd hn ha'1 (by omega : a' < n) (s := mid)
        by_cases hg1 : Nat.gcd a' n = 1
        · have hsub : sumFiber n a' mid ⊆
              ((Finset.range n).powersetCard a').filter (fun S => (∑ x ∈ S, x) % n = mid % n) := by
            intro S hS
            simp only [sumFiber, mem_filter] at hS ⊢
            exact ⟨hS.1, by rw [hS.2]⟩
          have hle := Finset.card_le_card hsub
          simp only [hg1, Nat.sub_self, zero_mul, add_zero] at hf
          exact le_trans (Nat.mul_le_mul_left n hle) hf
        · have hg_gt1 : 1 < Nat.gcd a' n := by
            have := Nat.gcd_pos_of_pos_right a' hn.pos; omega
          obtain ⟨hmid_ge, hoff⟩ := off_mid_lower_bound hn ha'3 ha'2 hg_gt1
          have hdisj : Disjoint (sumFiber n a' mid) (sumFiber n a' (mid - n)) := by
            rw [Finset.disjoint_left]
            intro S h1 h2
            have hs1 := (mem_filter.mp h1).2
            have hs2 := (mem_filter.mp h2).2
            have := hn.pos
            omega
          have hsub : sumFiber n a' mid ∪ sumFiber n a' (mid - n) ⊆
              ((Finset.range n).powersetCard a').filter (fun S => (∑ x ∈ S, x) % n = mid % n) := by
            intro S hS
            rcases mem_union.mp hS with h1 | h2
            · simp only [sumFiber, mem_filter] at h1 ⊢
              exact ⟨h1.1, by rw [h1.2]⟩
            · simp only [sumFiber, mem_filter] at h2 ⊢
              refine ⟨h2.1, ?_⟩
              rw [h2.2]
              have hadd : mid - n + n = mid := Nat.sub_add_cancel hmid_ge
              conv_rhs => rw [← hadd]
              rw [Nat.add_mod_right]
          have hcard_union : (sumFiber n a' mid).card + (sumFiber n a' (mid - n)).card ≤
              (((Finset.range n).powersetCard a').filter
                (fun S => (∑ x ∈ S, x) % n = mid % n)).card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card hsub
          have hmul_le := Nat.mul_le_mul_left n hcard_union
          rw [mul_add] at hmul_le
          dsimp only [mid] at hmul_le hf ⊢
          omega
  intro s
  by_cases ha2 : 2 * a ≤ n
  · exact hhalf a ha1 ha2 s
  · obtain ⟨s', hs'⟩ := exists_compl_sumFiber (n := n) (a := a) (s := s) (le_of_lt han)
    rw [hs', ← Nat.choose_symm (le_of_lt han)]
    exact hhalf (n - a) (by omega) (by omega) s'

-- Even n follows in 10 lines from Odd (n - 1) via Pascal!

private lemma sumFiber_card_pascal (m a s : ℕ) (_ha1 : 1 ≤ a) :
    (sumFiber (m + 1) a s).card ≤
      (sumFiber m a s).card + (sumFiber m (a - 1) (s - m)).card := by
  have hsplit : sumFiber (m + 1) a s =
      (sumFiber (m + 1) a s).filter (fun S => m ∉ S) ∪
      (sumFiber (m + 1) a s).filter (fun S => m ∈ S) := by
    ext S; simp only [mem_union, mem_filter]; tauto
  rw [hsplit]
  refine le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_)
  · refine Finset.card_le_card ?_
    intro S hS
    simp only [sumFiber, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨⟨hsub, hcard⟩, hsum⟩, hm_not⟩ := hS
    refine ⟨⟨?_, hcard⟩, hsum⟩
    intro x hx
    have hlt := mem_range.mp (hsub hx)
    have hne : x ≠ m := fun h => hm_not (h ▸ hx)
    exact mem_range.mpr (by omega)
  · refine Finset.card_le_card_of_injOn (fun S => S.erase m) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, sumFiber, mem_filter, mem_powersetCard] at hS ⊢
      obtain ⟨⟨⟨hsub, hcard⟩, hsum⟩, hm_in⟩ := hS
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        have hlt := mem_range.mp (hsub (mem_of_mem_erase hx))
        have hne := (mem_erase.mp hx).1
        exact mem_range.mpr (by omega)
      · rw [Finset.card_erase_of_mem hm_in, hcard]
      · have h1 := Finset.add_sum_erase S id hm_in
        simp only [id_eq] at h1
        omega
    · intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      have h1 : m ∈ S1 := (mem_filter.mp (Finset.mem_coe.mp hS1)).2
      have h2 : m ∈ S2 := (mem_filter.mp (Finset.mem_coe.mp hS2)).2
      rw [← Finset.insert_erase h1, heq, Finset.insert_erase h2]

private lemma card_sumFiber_even {n a : ℕ} (hn : Even n) (hn4 : 4 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    ∀ s : ℕ, (n - 1) * (sumFiber n a s).card ≤ n.choose a := by
  intro s
  by_cases ha1_eq : a = 1
  · subst ha1_eq
    rw [Nat.choose_one_right]
    have h1 := card_sumFiber_one n s
    calc (n - 1) * (sumFiber n 1 s).card ≤ (n - 1) * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ n := by omega
  · by_cases ha_top : a = n - 1
    · subst ha_top
      have hch : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (by omega : n - 1 ≤ n), Nat.sub_sub_self (by omega),
            Nat.choose_one_right]
      obtain ⟨s', hs'⟩ := exists_compl_sumFiber (n := n) (a := n - 1) (s := s) (by omega)
      have hsub1 : n - (n - 1) = 1 := by omega
      rw [hsub1] at hs'
      have h1 := card_sumFiber_one n s'
      rw [hch, hs']
      calc (n - 1) * (sumFiber n 1 s').card ≤ (n - 1) * 1 := Nat.mul_le_mul_left _ h1
        _ ≤ n := by omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm_odd : Odd m := by obtain ⟨t, ht⟩ := hn; exact ⟨t - 1, by omega⟩
      have hm3 : 3 ≤ m := by omega
      have h1 := card_sumFiber_odd hm_odd hm3 (by omega : 1 ≤ a) (by omega : a < m) s
      have h2 := card_sumFiber_odd hm_odd hm3 (by omega : 1 ≤ a - 1) (by omega : a - 1 < m) (s - m)
      have hp := sumFiber_card_pascal m a s ha1
      have hch : (m + 1).choose a = m.choose a + m.choose (a - 1) := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [Nat.choose_succ_succ, Nat.add_sub_cancel, add_comm]
      rw [Nat.add_sub_cancel, hch]
      calc m * (sumFiber (m + 1) a s).card
          ≤ m * ((sumFiber m a s).card + (sumFiber m (a - 1) (s - m)).card) :=
            Nat.mul_le_mul_left m hp
        _ = m * (sumFiber m a s).card + m * (sumFiber m (a - 1) (s - m)).card := mul_add _ _ _
        _ ≤ m.choose a + m.choose (a - 1) := add_le_add h1 h2

private lemma fact_mul_mid_le {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    a.factorial * (n - a).factorial *
      (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card ≤
      if Odd n then (n - 1).factorial else n * (n - 2).factorial := by
  have hN : a * (n - a) / 2 ≤ maxSum n a := by
    have : a * (n - a) ≤ maxSum n a := by
      unfold maxSum
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    omega
  rw [card_rk_eq_sumFiber (le_of_lt han) hN]
  have hch_fact : n.choose a * (a.factorial * (n - a).factorial) = n.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (le_of_lt han)
  split_ifs with hodd
  · have hb := card_sumFiber_odd hodd hn ha1 han (maxSum n a - a * (n - a) / 2)
    have hmul : n * (a.factorial * (n - a).factorial *
        (sumFiber n a (maxSum n a - a * (n - a) / 2)).card) ≤ n * (n - 1).factorial := by
      calc n * (a.factorial * (n - a).factorial *
            (sumFiber n a (maxSum n a - a * (n - a) / 2)).card)
          = (n * (sumFiber n a (maxSum n a - a * (n - a) / 2)).card) *
              (a.factorial * (n - a).factorial) := by ring
        _ ≤ n.choose a * (a.factorial * (n - a).factorial) := Nat.mul_le_mul_right _ hb
        _ = n.factorial := hch_fact
        _ = n * (n - 1).factorial := Nat.mul_factorial_pred (by omega) |>.symm
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn4 : 4 ≤ n := by obtain ⟨t, ht⟩ := heven; omega
    have hb := card_sumFiber_even heven hn4 ha1 han (maxSum n a - a * (n - a) / 2)
    have hmul : (n - 1) * (a.factorial * (n - a).factorial *
        (sumFiber n a (maxSum n a - a * (n - a) / 2)).card) ≤
        (n - 1) * (n * (n - 2).factorial) := by
      calc (n - 1) * (a.factorial * (n - a).factorial *
            (sumFiber n a (maxSum n a - a * (n - a) / 2)).card)
          = ((n - 1) * (sumFiber n a (maxSum n a - a * (n - a) / 2)).card) *
              (a.factorial * (n - a).factorial) := by ring
        _ ≤ n.choose a * (a.factorial * (n - a).factorial) := Nat.mul_le_mul_right _ hb
        _ = n.factorial := hch_fact
        _ = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
        _ = n * ((n - 1) * (n - 2).factorial) := by
            have hf : (n - 1) * (n - 1 - 1).factorial = (n - 1).factorial :=
              Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
            have hsub2 : n - 1 - 1 = n - 2 := by omega
            rw [hsub2] at hf
            rw [hf]
        _ = (n - 1) * (n * (n - 2).factorial) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-!
## Part 4: Reduction from Hyperplane-Orbit Intersection to L(a, n - a)
-/

private lemma compl_orderEmb_moveDown {n b : ℕ} {S : Finset (Fin n)} {p : Fin n}
    (hp : 0 < p.val) (hpS : p ∈ S) (hprev : ⟨p.val - 1, by omega⟩ ∉ S)
    (hSc : Sᶜ.card = b) (hS'c : (moveDown S p hp)ᶜ.card = b) :
    let p' : Fin n := ⟨p.val - 1, by omega⟩
    ∃ k0 : Fin b,
      Sᶜ.orderEmbOfFin hSc k0 = p' ∧
      (moveDown S p hp)ᶜ.orderEmbOfFin hS'c k0 = p ∧
      ∀ k : Fin b, k ≠ k0 →
        (moveDown S p hp)ᶜ.orderEmbOfFin hS'c k = Sᶜ.orderEmbOfFin hSc k := by
  intro p'
  have hp'_in : p' ∈ Sᶜ := mem_compl.mpr hprev
  have hrange := Finset.range_orderEmbOfFin Sᶜ hSc
  have hex : p' ∈ Set.range (Sᶜ.orderEmbOfFin hSc) := by rw [hrange]; exact hp'_in
  obtain ⟨k0, hk0⟩ := hex
  let f : Fin b → Fin n := fun k => if k = k0 then p else Sᶜ.orderEmbOfFin hSc k
  have hf_mem : ∀ k : Fin b, f k ∈ (moveDown S p hp)ᶜ := by
    intro k
    simp only [f, mem_compl, moveDown, mem_insert, mem_erase, ne_eq]
    split_ifs with hk
    · push Not
      refine ⟨?_, fun h => absurd rfl h⟩
      intro heq
      have : p.val = p.val - 1 := congrArg Fin.val heq
      omega
    · have hmem : Sᶜ.orderEmbOfFin hSc k ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc k
      have hne_p' : Sᶜ.orderEmbOfFin hSc k ≠ p' := by
        intro h; exact hk ((Sᶜ.orderEmbOfFin hSc).injective (h.trans hk0.symm))
      push Not
      exact ⟨hne_p', fun _ => mem_compl.mp hmem⟩
  have hf_strict : StrictMono f := by
    intro k1 k2 hlt
    simp only [f]
    by_cases h1 : k1 = k0 <;> by_cases h2 : k2 = k0
    · subst h1 h2; exact absurd hlt (lt_irrefl _)
    · subst h1
      simp only [↓reduceIte, h2]
      have hlt2 : p' < Sᶜ.orderEmbOfFin hSc k2 := by
        rw [← hk0]; exact (Sᶜ.orderEmbOfFin hSc).strictMono hlt
      have hne2 : Sᶜ.orderEmbOfFin hSc k2 ≠ p := by
        intro h
        have := mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc k2)
        exact this (h ▸ hpS)
      rw [Fin.lt_def] at hlt2 ⊢
      have hval_ne : (Sᶜ.orderEmbOfFin hSc k2).val ≠ p.val := fun h => hne2 (Fin.ext h)
      simp only [p'] at hlt2
      omega
    · subst h2
      simp only [h1, ↓reduceIte]
      have hlt1 : Sᶜ.orderEmbOfFin hSc k1 < p' := by
        rw [← hk0]; exact (Sᶜ.orderEmbOfFin hSc).strictMono hlt
      rw [Fin.lt_def] at hlt1 ⊢
      simp only [p'] at hlt1
      omega
    · simp only [h1, h2, ↓reduceIte]
      exact (Sᶜ.orderEmbOfFin hSc).strictMono hlt
  have hfeq : f = ⇑((moveDown S p hp)ᶜ.orderEmbOfFin hS'c) :=
    Finset.orderEmbOfFin_unique hS'c hf_mem hf_strict
  refine ⟨k0, hk0, ?_, ?_⟩
  · have := congrFun hfeq k0
    simpa [f] using this.symm
  · intro k hk
    have := congrFun hfeq k
    simpa [f, hk] using this.symm

private lemma cnt_le_of_strictMono {n : ℕ} (hn : 3 ≤ n) (w v : Fin n → ℝ)
    (hv : StrictMono v) (hw : ∃ i j : Fin n, w i ≠ w j) :
    OMA.S_arxiv_2001_09123.cnt n w v ≤
      if Odd n then (n - 1).factorial else n * (n - 2).factorial := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ w hne
  let M : ℝ := w imax
  let B : Finset (Fin n) := Finset.univ.filter (fun i => w i = M)
  let Bc : Finset (Fin n) := Bᶜ
  set a := B.card
  set b := Bc.card
  have ha1 : 1 ≤ a := Finset.card_pos.mpr ⟨imax, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have han : a < n := by
    obtain ⟨i1, i2, hne12⟩ := hw
    have hex_not : ∃ j : Fin n, j ∉ B := by
      by_cases h1 : w i1 = M
      · exact ⟨i2, fun h => hne12 (h1.trans (mem_filter.mp h).2.symm)⟩
      · exact ⟨i1, fun h => h1 (mem_filter.mp h).2⟩
    obtain ⟨j, hj⟩ := hex_not
    have hlt : B.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B,
        fun h => hj (h ▸ mem_univ j)⟩)
    simpa [a] using hlt
  have hab : a + b = n := by
    have := Finset.card_add_card_compl B
    simp only [Fintype.card_fin] at this
    exact this
  have hb_eq : b = n - a := by omega
  -- Decompose each σ ∈ Perm (Fin n) into (S, πB, πBc)
  let σS : Equiv.Perm (Fin n) → P n a := fun σ =>
    ⟨B.image σ, by rw [Finset.card_image_of_injective _ σ.injective]⟩
  let σπB : Equiv.Perm (Fin n) → (B → Fin a) := fun σ i =>
    ((σS σ).1.orderIsoOfFin (σS σ).2).symm ⟨σ i.1, mem_image_of_mem σ i.2⟩
  let σπBc : Equiv.Perm (Fin n) → (Bc → Fin b) := fun σ i =>
    have hSc : (σS σ).1ᶜ.card = b := by
      have := Finset.card_add_card_compl (σS σ).1
      rw [(σS σ).2] at this
      simp only [Fintype.card_fin] at this
      omega
    have hmem : σ i.1 ∈ (σS σ).1ᶜ := by
      rw [mem_compl]
      intro h
      obtain ⟨j, hjB, hj⟩ := mem_image.mp h
      exact (mem_compl.mp i.2) (σ.injective hj ▸ hjB)
    ((σS σ).1ᶜ.orderIsoOfFin hSc).symm ⟨σ i.1, hmem⟩
  -- For any σ, πB is a bijection B ≃ Fin a and πBc is a bijection Bc ≃ Fin b
  let toTriple : Equiv.Perm (Fin n) → P n a × (B ≃ Fin a) × (Bc ≃ Fin b) := fun σ =>
    have hSc : (σS σ).1ᶜ.card = b := by
      have := Finset.card_add_card_compl (σS σ).1
      rw [(σS σ).2] at this
      simp only [Fintype.card_fin] at this
      omega
    let eB : B ≃ Fin a :=
      Equiv.ofBijective (σπB σ) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
        fun i1 i2 h => by
          have h1 := ((σS σ).1.orderIsoOfFin (σS σ).2).symm.injective h
          exact Subtype.ext (σ.injective (congrArg Subtype.val h1)),
        by simp [a]⟩)
    let eBc : Bc ≃ Fin b :=
      Equiv.ofBijective (σπBc σ) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
        fun i1 i2 h => by
          have h1 := ((σS σ).1ᶜ.orderIsoOfFin hSc).symm.injective h
          exact Subtype.ext (σ.injective (congrArg Subtype.val h1)),
        by simp [b]⟩)
    (σS σ, eB, eBc)
  -- Express ∑ w i * v (σ i) solely in terms of (σS σ, (toTriple σ).2)
  let evalTriple : P n a → (B ≃ Fin a) × (Bc ≃ Fin b) → ℝ := fun S ⟨_, eBc⟩ =>
    have hSc : S.1ᶜ.card = b := by
      have := Finset.card_add_card_compl S.1
      rw [S.2] at this; simp only [Fintype.card_fin] at this; omega
    M * (∑ x ∈ S.1, v x) + ∑ i : Bc, w i.1 * v (S.1ᶜ.orderEmbOfFin hSc (eBc i))
  have heval_eq : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, w i * v (σ i) = evalTriple (σS σ) (toTriple σ).2 := by
    intro σ
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ B))]
    have hBfilt : Finset.univ.filter (· ∈ B) = B := by ext x; simp
    have hBcfilt : Finset.univ.filter (fun x => x ∉ B) = Bc := by ext x; simp [Bc]
    rw [hBfilt, hBcfilt]
    dsimp only [evalTriple]
    congr 1
    · have hwB : ∀ i ∈ B, w i * v (σ i) = M * v (σ i) := by
        intro i hi; rw [(mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hwB, ← Finset.mul_sum]
      congr 1
      symm
      exact Finset.sum_image (fun x _ y _ h => σ.injective h)
    · rw [← Finset.sum_coe_sort Bc]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      have hSc : (σS σ).1ᶜ.card = b := by
        have := Finset.card_add_card_compl (σS σ).1
        rw [(σS σ).2] at this; simp only [Fintype.card_fin] at this; omega
      have hmem : σ i.1 ∈ (σS σ).1ᶜ := by
        rw [mem_compl]; intro h
        obtain ⟨j, hjB, hj⟩ := mem_image.mp h
        exact (mem_compl.mp i.2) (σ.injective hj ▸ hjB)
      exact (congrArg Subtype.val (((σS σ).1ᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨σ i.1, hmem⟩)).symm
  -- toTriple is injective!
  have htriple_inj : Function.Injective toTriple := by
    intro σ1 σ2 heq
    have hS : σS σ1 = σS σ2 := congrArg Prod.fst heq
    have hB : (toTriple σ1).2.1 = (toTriple σ2).2.1 := congrArg (fun x => x.2.1) heq
    have hBc : (toTriple σ1).2.2 = (toTriple σ2).2.2 := congrArg (fun x => x.2.2) heq
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ B
    · have h1 := congrArg (fun e : B ≃ Fin a => e ⟨i, hi⟩) hB
      have hval1 : σ1 i = ((σS σ1).1.orderEmbOfFin (σS σ1).2 ((toTriple σ1).2.1 ⟨i, hi⟩)) :=
        (congrArg Subtype.val
          (((σS σ1).1.orderIsoOfFin (σS σ1).2).apply_symm_apply ⟨σ1 i, mem_image_of_mem σ1 hi⟩)).symm
      have hval2 : σ2 i = ((σS σ2).1.orderEmbOfFin (σS σ2).2 ((toTriple σ2).2.1 ⟨i, hi⟩)) :=
        (congrArg Subtype.val
          (((σS σ2).1.orderIsoOfFin (σS σ2).2).apply_symm_apply ⟨σ2 i, mem_image_of_mem σ2 hi⟩)).symm
      rw [hval1, hval2, h1]
      have hgen : ∀ (X Y : P n a) (hXY : X = Y) (k : Fin a),
          X.1.orderEmbOfFin X.2 k = Y.1.orderEmbOfFin Y.2 k := by
        rintro X _ rfl _; rfl
      exact hgen _ _ hS _
    · have hi' : i ∈ Bc := mem_compl.mpr hi
      have h1 := congrArg (fun e : Bc ≃ Fin b => e ⟨i, hi'⟩) hBc
      have hSc1 : (σS σ1).1ᶜ.card = b := by
        have := Finset.card_add_card_compl (σS σ1).1
        rw [(σS σ1).2] at this; simp only [Fintype.card_fin] at this; omega
      have hSc2 : (σS σ2).1ᶜ.card = b := by
        have := Finset.card_add_card_compl (σS σ2).1
        rw [(σS σ2).2] at this; simp only [Fintype.card_fin] at this; omega
      have hmem1 : σ1 i ∈ (σS σ1).1ᶜ := by
        rw [mem_compl]; intro h
        obtain ⟨j, hjB, hj⟩ := mem_image.mp h
        exact hi (σ1.injective hj ▸ hjB)
      have hmem2 : σ2 i ∈ (σS σ2).1ᶜ := by
        rw [mem_compl]; intro h
        obtain ⟨j, hjB, hj⟩ := mem_image.mp h
        exact hi (σ2.injective hj ▸ hjB)
      have hval1 : σ1 i = ((σS σ1).1ᶜ.orderEmbOfFin hSc1 ((toTriple σ1).2.2 ⟨i, hi'⟩)) :=
        (congrArg Subtype.val
          (((σS σ1).1ᶜ.orderIsoOfFin hSc1).apply_symm_apply ⟨σ1 i, hmem1⟩)).symm
      have hval2 : σ2 i = ((σS σ2).1ᶜ.orderEmbOfFin hSc2 ((toTriple σ2).2.2 ⟨i, hi'⟩)) :=
        (congrArg Subtype.val
          (((σS σ2).1ᶜ.orderIsoOfFin hSc2).apply_symm_apply ⟨σ2 i, hmem2⟩)).symm
      rw [hval1, hval2, h1]
      have hgen : ∀ (X Y : P n a) (hXY : X = Y) (h1 : X.1ᶜ.card = b) (h2 : Y.1ᶜ.card = b)
          (k : Fin b), X.1ᶜ.orderEmbOfFin h1 k = Y.1ᶜ.orderEmbOfFin h2 k := by
        rintro X _ rfl _ _ _; rfl
      exact hgen _ _ hS hSc1 hSc2 _
  -- Strict monotonicity of evalTriple in S along cover relations!
  have heval_cover : ∀ (pair : (B ≃ Fin a) × (Bc ≃ Fin b)) {S T : P n a},
      cover S T → evalTriple T pair < evalTriple S pair := by
    intro ⟨eB, eBc⟩ S T ⟨p, hp, hpS, hprev, hT⟩
    have hSc : S.1ᶜ.card = b := by
      have := Finset.card_add_card_compl S.1
      rw [S.2] at this; simp only [Fintype.card_fin] at this; omega
    have hTc : T.1ᶜ.card = b := by
      have := Finset.card_add_card_compl T.1
      rw [T.2] at this; simp only [Fintype.card_fin] at this; omega
    have hTc' : (moveDown S.1 p hp)ᶜ.card = b := hT ▸ hTc
    obtain ⟨k0, hk0S, hk0T, hk_other⟩ := compl_orderEmb_moveDown hp hpS hprev hSc hTc'
    let p' : Fin n := ⟨p.val - 1, by omega⟩
    let i0 : Bc := eBc.symm k0
    have hsumB : ∑ x ∈ T.1, v x - ∑ x ∈ S.1, v x = v p' - v p := by
      rw [hT]; unfold moveDown
      rw [Finset.sum_insert (fun h => hprev (mem_of_mem_erase h))]
      have h1 := Finset.add_sum_erase S.1 v hpS
      linarith
    have hgenT : ∀ (k : Fin b),
        T.1ᶜ.orderEmbOfFin hTc k = (moveDown S.1 p hp)ᶜ.orderEmbOfFin hTc' k := by
      have haux : ∀ (X Y : Finset (Fin n)) (hXY : X = Y) (hX : Xᶜ.card = b) (hY : Yᶜ.card = b)
          (k : Fin b), Xᶜ.orderEmbOfFin hX k = Yᶜ.orderEmbOfFin hY k := by
        rintro X _ rfl _ _ _; rfl
      exact haux T.1 (moveDown S.1 p hp) hT hTc hTc'
    have hsumBc :
        (∑ i : Bc, w i.1 * v (T.1ᶜ.orderEmbOfFin hTc (eBc i))) -
        (∑ i : Bc, w i.1 * v (S.1ᶜ.orderEmbOfFin hSc (eBc i))) =
        w i0.1 * (v p - v p') := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
      · have heqT : T.1ᶜ.orderEmbOfFin hTc (eBc i0) = p := by
          rw [hgenT, eBc.apply_symm_apply k0]; exact hk0T
        have heqS : S.1ᶜ.orderEmbOfFin hSc (eBc i0) = p' := by
          rw [eBc.apply_symm_apply k0]; exact hk0S
        rw [heqT, heqS]; ring
      · intro i _ hi
        have hne : eBc i ≠ k0 := fun h => hi (eBc.injective (h.trans (eBc.apply_symm_apply k0).symm))
        rw [hgenT, hk_other (eBc i) hne, sub_self]
      · intro h; exact absurd (mem_univ i0) h
    have hdiff : evalTriple T (eB, eBc) - evalTriple S (eB, eBc) =
        (M - w i0.1) * (v p' - v p) := by
      dsimp only [evalTriple]
      calc M * (∑ x ∈ T.1, v x) + ∑ i : Bc, w i.1 * v (T.1ᶜ.orderEmbOfFin hTc (eBc i)) -
            (M * (∑ x ∈ S.1, v x) + ∑ i : Bc, w i.1 * v (S.1ᶜ.orderEmbOfFin hSc (eBc i)))
          = M * (∑ x ∈ T.1, v x - ∑ x ∈ S.1, v x) +
            ((∑ i : Bc, w i.1 * v (T.1ᶜ.orderEmbOfFin hTc (eBc i))) -
             (∑ i : Bc, w i.1 * v (S.1ᶜ.orderEmbOfFin hSc (eBc i)))) := by ring
        _ = M * (v p' - v p) + w i0.1 * (v p - v p') := by rw [hsumB, hsumBc]
        _ = (M - w i0.1) * (v p' - v p) := by ring
    have hw_lt : w i0.1 < M := by
      have hle : w i0.1 ≤ M := himax i0.1 (mem_univ _)
      have hne : w i0.1 ≠ M := fun h => (mem_compl.mp i0.2) (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact lt_of_le_of_ne hle hne
    have hv_lt : v p' < v p := hv (by simp only [Fin.lt_def, p']; omega)
    nlinarith
  have heval_ltP : ∀ (pair : (B ≃ Fin a) × (Bc ≃ Fin b)) {S T : P n a},
      ltP S T → evalTriple T pair < evalTriple S pair := by
    intro pair S T h
    induction h with
    | single hc => exact heval_cover pair hc
    | tail _ hc ih => exact lt_trans (heval_cover pair hc) ih
  -- Bound cnt n w v via sum of fiber sizes over all pairs (eB, eBc)
  unfold OMA.S_arxiv_2001_09123.cnt
  rw [Set.ncard_eq_toFinset_card']
  let ZeroPerms := ({σ : Equiv.Perm (Fin n) | ∑ i : Fin n, w i * v (σ i) = 0} : Set _).toFinset
  let GoodTriples :=
    (Finset.univ : Finset ((B ≃ Fin a) × (Bc ≃ Fin b))).sigma (fun pair =>
      (Finset.univ : Finset (P n a)).filter (fun S => evalTriple S pair = 0))
  have hle_sigma : ZeroPerms.card ≤ GoodTriples.card := by
    refine Finset.card_le_card_of_injOn
      (fun σ => Sigma.mk (toTriple σ).2 (σS σ)) ?_ ?_
    · intro σ hσ
      have h0 : ∑ i : Fin n, w i * v (σ i) = 0 := by
        simpa [ZeroPerms] using hσ
      rw [heval_eq] at h0
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h0⟩⟩)
    · intro σ1 _ σ2 _ heq
      have hp : (toTriple σ1).2 = (toTriple σ2).2 := congrArg Sigma.fst heq
      have hS : σS σ1 = σS σ2 := by
        have := congrArg Sigma.snd heq
        simpa [hp] using this
      exact htriple_inj (Prod.ext hS hp)
  have hsigma_le : GoodTriples.card ≤
      a.factorial * (n - a).factorial *
        (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
    rw [Finset.card_sigma]
    have hfiber : ∀ pair ∈ (Finset.univ : Finset ((B ≃ Fin a) × (Bc ≃ Fin b))),
        ((Finset.univ : Finset (P n a)).filter (fun S => evalTriple S pair = 0)).card ≤
          (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
      intro pair _
      refine sperner_card_le (le_of_lt han) _ ?_
      intro S hS T hT hlt
      have h1 : evalTriple S pair = 0 := (mem_filter.mp hS).2
      have h2 : evalTriple T pair = 0 := (mem_filter.mp hT).2
      have h3 := heval_ltP pair hlt
      linarith
    calc ∑ pair : (B ≃ Fin a) × (Bc ≃ Fin b),
          ((Finset.univ : Finset (P n a)).filter (fun S => evalTriple S pair = 0)).card
        ≤ ∑ _pair : (B ≃ Fin a) × (Bc ≃ Fin b),
            (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card :=
          Finset.sum_le_sum hfiber
      _ = Fintype.card ((B ≃ Fin a) × (Bc ≃ Fin b)) *
            (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = a.factorial * (n - a).factorial *
            (Finset.univ.filter (fun S : P n a => rk S = a * (n - a) / 2)).card := by
          congr 1
          rw [Fintype.card_prod]
          have hB_card : Fintype.card (B ≃ Fin a) = a.factorial := by
            let e : B ≃ Fin a := (B.orderIsoOfFin rfl).symm.toEquiv
            rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin a))),
                Fintype.card_perm, Fintype.card_fin]
          have hBc_card : Fintype.card (Bc ≃ Fin b) = (n - a).factorial := by
            let e : Bc ≃ Fin b := (Bc.orderIsoOfFin rfl).symm.toEquiv
            rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin b))),
                Fintype.card_perm, Fintype.card_fin, hb_eq]
          rw [hB_card, hBc_card]
  exact le_trans (le_trans hle_sigma hsigma_le) (fact_mul_mid_le hn ha1 han)

private lemma cnt_le_bound {n : ℕ} (hn : 3 ≤ n) (w v : Fin n → ℝ)
    (hw : w ≠ 0) (hv : Function.Injective v) (hsum : ∑ i, v i ≠ 0) :
    OMA.S_arxiv_2001_09123.cnt n w v ≤
      if Odd n then (n - 1).factorial else n * (n - 2).factorial := by
  by_cases hconst : ∃ i j : Fin n, w i ≠ w j
  · -- Sort v strictly increasing using Tuple.sort v
    let τ : Equiv.Perm (Fin n) := Tuple.sort v
    let v' : Fin n → ℝ := v ∘ τ
    have hv'_strict : StrictMono v' := by
      have hmono : Monotone v' := Tuple.monotone_sort v
      have hinj : Function.Injective v' := hv.comp τ.injective
      exact hmono.strictMono_of_injective hinj
    have hcnt_eq : OMA.S_arxiv_2001_09123.cnt n w v = OMA.S_arxiv_2001_09123.cnt n w v' := by
      unfold OMA.S_arxiv_2001_09123.cnt
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hσ ⊢
        simpa [v', Equiv.Perm.coe_mul, Function.comp_apply] using hσ
      · intro σ1 _ σ2 _ h
        exact mul_left_cancel h
      · intro σ' hσ'
        refine ⟨τ * σ', ?_, by simp⟩
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hσ' ⊢
        simpa [v', Equiv.Perm.coe_mul, Function.comp_apply] using hσ'
    rw [hcnt_eq]
    exact cnt_le_of_strictMono hn w v' hv'_strict hconst
  · -- w is constant and nonzero, so ∑ w i * v (σ i) = c * ∑ v i ≠ 0
    push Not at hconst
    let c : ℝ := w ⟨0, by omega⟩
    have hc : c ≠ 0 := by
      intro hc0
      apply hw
      ext i
      rw [hconst i ⟨0, by omega⟩]
      exact hc0
    have hempty : {σ : Equiv.Perm (Fin n) | ∑ i : Fin n, w i * v (σ i) = 0} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have heq : ∑ i : Fin n, w i * v (σ i) = c * ∑ i : Fin n, v i := by
        calc ∑ i : Fin n, w i * v (σ i)
            = ∑ i : Fin n, c * v (σ i) :=
              Finset.sum_congr rfl (fun i _ => by rw [hconst i ⟨0, by omega⟩])
          _ = c * ∑ i : Fin n, v (σ i) := (Finset.mul_sum _ _ _).symm
          _ = c * ∑ i : Fin n, v i := by rw [Equiv.sum_comp σ v]
      rw [heq]
      exact mul_ne_zero hc hsum
    unfold OMA.S_arxiv_2001_09123.cnt
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

end OMA_2001_09123

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_09123.main := by
  intro n hn
  constructor
  · split_ifs with hodd
    · exact OMA_2001_09123.attain_odd n hn hodd
    · exact OMA_2001_09123.attain_even n hn (Nat.not_odd_iff_even.mp hodd)
  · rintro k ⟨w, v, hw, hv, hsum, rfl⟩
    exact OMA_2001_09123.cnt_le_bound hn w v hw hv hsum
