import OMAStatements.S_oeis_a098926
import Mathlib

namespace OMA.A098926Proof

open OMA.S_oeis_a098926 Finset

/-! ## Section 1: Forbidden staircase board and rook placements -/

/-- The forbidden cells of the 3-right-3-down staircase (0-based indices). -/
def forb (i j : ℕ) : Prop :=
  (Even i ∧ i ≤ j ∧ j ≤ i + 2) ∨ (Odd i ∧ j = i + 1)

instance instDecidableForb (i j : ℕ) : Decidable (forb i j) := by
  unfold forb
  infer_instance

lemma forb_shift (i j : ℕ) : forb (i + 2) (j + 2) ↔ forb i j := by
  simp only [forb, Nat.even_iff, Nat.odd_iff]
  omega

lemma forb_le {i j : ℕ} (h : forb i j) : i ≤ j := by
  rcases h with ⟨_, h1, _⟩ | ⟨_, rfl⟩ <;> omega

lemma forb_zero_iff (j : ℕ) : forb 0 j ↔ j ≤ 2 := by
  unfold forb
  constructor
  · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
    · exact h
    · simp [Nat.odd_iff] at h
  · intro h
    left
    exact ⟨⟨0, rfl⟩, Nat.zero_le j, h⟩

lemma forb_one_iff (j : ℕ) : forb 1 j ↔ j = 2 := by
  unfold forb
  constructor
  · rintro (⟨h, _, _⟩ | ⟨_, h⟩)
    · simp [Nat.even_iff] at h
    · exact h
  · intro h
    right
    exact ⟨⟨0, rfl⟩, h⟩

/-- A rook placement on the forbidden `n × n` staircase board. -/
def IsRook (n : ℕ) (ρ : Fin n → Option (Fin n)) : Prop :=
  (∀ i j, ρ i = some j → forb i.val j.val) ∧
  (∀ i₁ i₂ j, ρ i₁ = some j → ρ i₂ = some j → i₁ = i₂)

instance instDecidableIsRook (n : ℕ) (ρ : Fin n → Option (Fin n)) : Decidable (IsRook n ρ) := by
  unfold IsRook
  infer_instance

/-- A rook placement on the forbidden `n × n` board that does not use column 0. -/
def IsRookNoCol0 (n : ℕ) (ρ : Fin n → Option (Fin n)) : Prop :=
  IsRook n ρ ∧ ∀ i j, ρ i = some j → j.val ≠ 0

instance instDecidableIsRookNoCol0 (n : ℕ) (ρ : Fin n → Option (Fin n)) :
    Decidable (IsRookNoCol0 n ρ) := by
  unfold IsRookNoCol0
  infer_instance

/-- Number of rooks placed in `ρ`. -/
def rookCount (n : ℕ) (ρ : Fin n → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (ρ i).isSome).card

lemma rookCount_le (n : ℕ) (ρ : Fin n → Option (Fin n)) : rookCount n ρ ≤ n := by
  simpa [rookCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)

/-- Number of `k`-rook placements on the forbidden `n × n` board. -/
def rookNum (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun ρ : Fin n → Option (Fin n) => IsRook n ρ ∧ rookCount n ρ = k).card

/-- Rook polynomial of the forbidden `n × n` board. -/
noncomputable def R (n : ℕ) : Polynomial ℤ :=
  ∑ ρ ∈ Finset.univ.filter (IsRook n), Polynomial.X ^ (rookCount n ρ)

/-- Rook polynomial of the forbidden `n × n` board excluding column 0. -/
noncomputable def Q (n : ℕ) : Polynomial ℤ :=
  ∑ ρ ∈ Finset.univ.filter (IsRookNoCol0 n), Polynomial.X ^ (rookCount n ρ)

lemma coeff_R (n k : ℕ) : (R n).coeff k = (rookNum n k : ℤ) := by
  rw [R, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext ρ
  simp [Finset.mem_filter, eq_comm]

lemma rookNum_eq_zero_of_gt {n k : ℕ} (h : n < k) : rookNum n k = 0 := by
  rw [rookNum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ _ hρ
  have := rookCount_le n ρ
  omega

lemma rookNum_zero (n : ℕ) : rookNum n 0 = 1 := by
  rw [rookNum]
  have hset : (Finset.univ.filter fun ρ : Fin n → Option (Fin n) => IsRook n ρ ∧ rookCount n ρ = 0)
      = {fun _ => none} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩
      rw [rookCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
      funext i
      cases h : ρ i with
      | none => rfl
      | some j =>
        exfalso
        exact hc (Finset.mem_univ i) (by simp [h])
    · rintro rfl
      refine ⟨⟨by simp, by simp⟩, ?_⟩
      simp [rookCount]
  rw [hset, Finset.card_singleton]

/-! ## Section 2: Inclusion-exclusion for `a n = (M n).permanent` -/

private def extendRookFun {n : ℕ} (ρ : Fin n → Option (Fin n))
    (e : {i : Fin n // ρ i = none} ≃ {j : Fin n // ∀ i, ρ i ≠ some j}) (i : Fin n) : Fin n :=
  match h : ρ i with
  | some j => j
  | none => (e ⟨i, h⟩).val

private lemma extendRookFun_injective {n : ℕ} {ρ : Fin n → Option (Fin n)} (hρ : IsRook n ρ)
    (e : {i : Fin n // ρ i = none} ≃ {j : Fin n // ∀ i, ρ i ≠ some j}) :
    Function.Injective (extendRookFun ρ e) := by
  intro i₁ i₂ heq
  unfold extendRookFun at heq
  split at heq
  · rename_i j₁ h₁
    split at heq
    · rename_i j₂ h₂
      subst heq
      exact hρ.2 i₁ i₂ j₁ h₁ h₂
    · rename_i h₂
      exact False.elim ((e ⟨i₂, h₂⟩).prop i₁ (by rwa [← heq]))
  · rename_i h₁
    split at heq
    · rename_i j₂ h₂
      exact False.elim ((e ⟨i₁, h₁⟩).prop i₂ (by rwa [heq]))
    · rename_i h₂
      have := e.injective (Subtype.ext heq)
      exact congrArg Subtype.val this

private lemma card_perm_extending_rook {n : ℕ} {ρ : Fin n → Option (Fin n)} (hρ : IsRook n ρ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i j, ρ i = some j → σ i = j} =
      (n - rookCount n ρ).factorial := by
  classical
  let U := {i : Fin n // ρ i = none}
  let V := {j : Fin n // ∀ i, ρ i ≠ some j}
  have hcardU : Fintype.card U = n - rookCount n ρ := by
    have h1 : Fintype.card U = (Finset.univ.filter fun i : Fin n => ρ i = none).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter fun i : Fin n => ρ i = none).card +
        (Finset.univ.filter fun i : Fin n => (ρ i).isSome).card = n := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => ρ i = none)
          (Finset.univ.filter fun i : Fin n => (ρ i).isSome) := by
        rw [Finset.disjoint_filter]
        intro i _ hnone hsome
        simp [hnone] at hsome
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun i : Fin n => ρ i = none) ∪
          (Finset.univ.filter fun i : Fin n => (ρ i).isSome) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ρ i <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    unfold rookCount
    omega
  have hcardV : Fintype.card V = n - rookCount n ρ := by
    let usedCols : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ∃ i, ρ i = some j
    have hused : usedCols.card = rookCount n ρ := by
      unfold rookCount usedCols
      refine Finset.card_bij (fun j hj => Classical.choose (Finset.mem_filter.mp hj).2) ?_ ?_ ?_
      · intro j hj
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hj).2
        simp [hspec]
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
      · intro i hi
        have hi' : (ρ i).isSome := (Finset.mem_filter.mp hi).2
        cases h : ρ i with
        | none => simp [h] at hi'
        | some j =>
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, h⟩⟩, ?_⟩
          have hspec := Classical.choose_spec (⟨i, h⟩ : ∃ i', ρ i' = some j)
          exact hρ.2 _ i j hspec h
    have h1 : Fintype.card V = (Finset.univ.filter fun j : Fin n => ∀ i, ρ i ≠ some j).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter fun j : Fin n => ∀ i, ρ i ≠ some j).card + usedCols.card = n := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => ∀ i, ρ i ≠ some j) usedCols := by
        rw [Finset.disjoint_filter]
        intro j _ hall ⟨i, hi⟩
        exact hall i hi
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter fun j : Fin n => ∀ i, ρ i ≠ some j) ∪ usedCols =
          Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, usedCols, iff_true]
        by_cases h : ∃ i, ρ i = some j
        · exact Or.inr h
        · left; intro i hi; exact h ⟨i, hi⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    rw [h1]
    omega
  have hequiv : {σ : Equiv.Perm (Fin n) // ∀ i j, ρ i = some j → σ i = j} ≃ (U ≃ V) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun i' hi' => by
            have := hσ i' (σ i) hi'
            have hEq : i' = i := σ.injective this
            subst hEq
            simp [hi] at hi'⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
            cases h : ρ (σ.symm j) with
            | none => rfl
            | some j' =>
              have hjj' : j = j' := by
                have := hσ (σ.symm j) j' h
                simpa using this
              exact False.elim (hj (σ.symm j) (by rw [h, hjj']))⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
      invFun := fun e =>
        ⟨Equiv.ofBijective (extendRookFun ρ e)
          (Finite.injective_iff_bijective.mp (extendRookFun_injective hρ e)),
          fun i j hij => by
            simp only [Equiv.ofBijective_apply, extendRookFun]
            split
            · rename_i j' hj'
              exact Option.some.inj (hj'.symm.trans hij)
            · rename_i hnone
              rw [hij] at hnone
              cases hnone⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        simp only [Equiv.ofBijective_apply, extendRookFun]
        split
        · rename_i j hj
          exact (hσ i j hj).symm
        · rfl
      right_inv := fun e => by
        apply Equiv.ext
        intro ⟨i, hi⟩
        apply Subtype.ext
        change extendRookFun ρ e i = (e ⟨i, hi⟩).val
        unfold extendRookFun
        split
        · rename_i j hj
          rw [hi] at hj
          cases hj
        · rfl }
  rw [Fintype.card_congr hequiv]
  let eUV : U ≃ V := Fintype.equivOfCardEq (hcardU.trans hcardV.symm)
  have hperm : (U ≃ V) ≃ Equiv.Perm U :=
    { toFun := fun e => e.trans eUV.symm
      invFun := fun p => p.trans eUV
      left_inv := fun e => by ext u; simp
      right_inv := fun p => by ext u; simp }
  rw [Fintype.card_congr hperm, Fintype.card_perm, hcardU]

theorem a_eq_sum_rook (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (rookNum n k : ℤ) * ((n - k).factorial : ℤ) := by
  classical
  have h1 : (a n : ℤ) = ∑ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, ((if forb i.val (σ i).val then (-1 : ℤ) else 0) + 1) := by
    rw [a, ← Matrix.permanent_transpose, Matrix.permanent]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    by_cases h : forb i.val (σ i).val
    · have hM : M n i (σ i) = 0 := by
        simp only [M, Matrix.of_apply]
        exact if_pos h
      simp [Matrix.transpose_apply, hM, h]
    · have hM : M n i (σ i) = 1 := by
        simp only [M, Matrix.of_apply]
        exact if_neg h
      simp [Matrix.transpose_apply, hM, h]
  rw [h1]
  have h2 : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, ((if forb i.val (σ i).val then (-1 : ℤ) else 0) + 1) =
        ∑ S : Finset (Fin n), if ∀ i ∈ S, forb i.val (σ i).val then (-1 : ℤ) ^ S.card else 0 := by
    intro σ
    rw [Finset.prod_add]
    simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [Finset.prod_congr rfl (fun i hi => if_pos (hS i hi)), Finset.prod_const]
    · push Not at hS
      obtain ⟨i, hi, hni⟩ := hS
      exact Finset.prod_eq_zero hi (if_neg hni)
  simp_rw [h2]
  rw [← Fintype.sum_prod_type']
  let GoodPairs : Finset (Equiv.Perm (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => ∀ i ∈ p.2, forb i.val (p.1 i).val
  have h3 : (∑ p : Equiv.Perm (Fin n) × Finset (Fin n),
        if ∀ i ∈ p.2, forb i.val (p.1 i).val then (-1 : ℤ) ^ p.2.card else 0) =
      ∑ p ∈ GoodPairs, (-1 : ℤ) ^ p.2.card := by
    rw [Finset.sum_filter]
  rw [h3]
  let toRook (p : Equiv.Perm (Fin n) × Finset (Fin n)) : Fin n → Option (Fin n) :=
    fun i => if i ∈ p.2 then some (p.1 i) else none
  let GoodRooks : Finset (Fin n → Option (Fin n)) := Finset.univ.filter (IsRook n)
  have hmaps : ∀ p ∈ GoodPairs, toRook p ∈ GoodRooks := by
    intro p hp
    have hforb : ∀ i ∈ p.2, forb i.val (p.1 i).val := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
    · intro i j hij
      simp only [toRook] at hij
      split_ifs at hij with hi
      · cases hij
        exact hforb i hi
    · intro i₁ i₂ j h₁ h₂
      simp only [toRook] at h₁ h₂
      split_ifs at h₁ h₂ with hi₁ hi₂
      · cases h₁; exact p.1.injective (Option.some.inj h₂.symm)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ ρ ∈ GoodRooks,
      (∑ p ∈ GoodPairs.filter (fun p => toRook p = ρ), (-1 : ℤ) ^ p.2.card) =
        (-1 : ℤ) ^ rookCount n ρ * ((n - rookCount n ρ).factorial : ℤ) := by
    intro ρ hρmem
    have hρ : IsRook n ρ := (Finset.mem_filter.mp hρmem).2
    have hp2 : ∀ p ∈ GoodPairs.filter (fun p => toRook p = ρ),
        p.2 = Finset.univ.filter (fun i : Fin n => (ρ i).isSome) := by
      intro p hp
      have heq : toRook p = ρ := (Finset.mem_filter.mp hp).2
      ext i
      have hi := congrFun heq i
      simp only [toRook] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hi]
      by_cases hmem : i ∈ p.2 <;> simp [hmem]
    have hconst : (∑ p ∈ GoodPairs.filter (fun p => toRook p = ρ), (-1 : ℤ) ^ p.2.card) =
        ((GoodPairs.filter (fun p => toRook p = ρ)).card : ℤ) * (-1 : ℤ) ^ rookCount n ρ := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [hp2 p hp])]
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hconst, mul_comm]
    congr 1
    norm_cast
    rw [← card_perm_extending_rook hρ]
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have heq : toRook p = ρ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
      have hi := congrFun heq i
      simp only [toRook] at hi
      rw [hij] at hi
      split_ifs at hi with hmem
      · exact Option.some.inj hi
    · intro p₁ hp₁ p₂ hp₂ hEq
      ext1
      · exact hEq
      · rw [hp2 p₁ hp₁, hp2 p₂ hp₂]
    · intro σ hσ
      have hσ' : ∀ i j, ρ i = some j → σ i = j := (Finset.mem_filter.mp hσ).2
      let S : Finset (Fin n) := Finset.univ.filter fun i => (ρ i).isSome
      refine ⟨(σ, S), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i hi
        have his : (ρ i).isSome := (Finset.mem_filter.mp hi).2
        cases h : ρ i with
        | none => simp [h] at his
        | some j =>
          rw [hσ' i j h]
          exact hρ.1 i j h
      · funext i
        simp only [toRook, S, Finset.mem_filter, Finset.mem_univ, true_and]
        cases h : ρ i with
        | none => simp
        | some j => simp [hσ' i j h]
  rw [Finset.sum_congr rfl hfiber]
  have hmaps2 : ∀ ρ ∈ GoodRooks, rookCount n ρ ∈ Finset.range (n + 1) := by
    intro ρ _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (rookCount_le n ρ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : (∑ ρ ∈ GoodRooks.filter (fun ρ => rookCount n ρ = k),
        (-1 : ℤ) ^ rookCount n ρ * ((n - rookCount n ρ).factorial : ℤ)) =
      ((GoodRooks.filter (fun ρ => rookCount n ρ = k)).card : ℤ) *
        ((-1 : ℤ) ^ k * ((n - k).factorial : ℤ)) := by
    rw [Finset.sum_congr rfl (fun ρ hρ => by rw [(Finset.mem_filter.mp hρ).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (GoodRooks.filter (fun ρ => rookCount n ρ = k)).card = rookNum n k := by
    unfold GoodRooks rookNum
    congr 1
    ext ρ
    simp [Finset.mem_filter]
  rw [hcard]
  ring

/-! ## Section 3: Transfer-matrix recurrence for the rook polynomials `R n` -/

private def consRook {n : ℕ} (a b : Option (Fin (n + 2)))
    (τ : Fin n → Option (Fin n)) (i : Fin (n + 2)) : Option (Fin (n + 2)) :=
  if _ : i.val = 0 then a
  else if _ : i.val = 1 then b
  else (τ ⟨i.val - 2, by omega⟩).map fun j => ⟨j.val + 2, by omega⟩

private def tailRook {n : ℕ} (ρ : Fin (n + 2) → Option (Fin (n + 2)))
    (i : Fin n) : Option (Fin n) :=
  match ρ ⟨i.val + 2, by omega⟩ with
  | none => none
  | some j => if _ : 2 ≤ j.val then some ⟨j.val - 2, by omega⟩ else none

private lemma consRook_zero {n : ℕ} (a b : Option (Fin (n + 2))) (τ : Fin n → Option (Fin n)) :
    consRook a b τ ⟨0, by omega⟩ = a := by
  simp [consRook]

private lemma consRook_one {n : ℕ} (a b : Option (Fin (n + 2))) (τ : Fin n → Option (Fin n)) :
    consRook a b τ ⟨1, by omega⟩ = b := by
  simp [consRook]

private lemma consRook_add_two {n : ℕ} (a b : Option (Fin (n + 2))) (τ : Fin n → Option (Fin n))
    (i : Fin n) :
    consRook a b τ ⟨i.val + 2, by omega⟩ = (τ i).map fun j => ⟨j.val + 2, by omega⟩ := by
  simp [consRook]

private lemma tailRook_consRook {n : ℕ} (a b : Option (Fin (n + 2)))
    (τ : Fin n → Option (Fin n)) :
    tailRook (consRook a b τ) = τ := by
  funext i
  simp only [tailRook, consRook_add_two]
  cases τ i with
  | none => rfl
  | some j => simp

private lemma consRook_tailRook {n : ℕ} {ρ : Fin (n + 2) → Option (Fin (n + 2))}
    (hρ : IsRook (n + 2) ρ) :
    consRook (ρ ⟨0, by omega⟩) (ρ ⟨1, by omega⟩) (tailRook ρ) = ρ := by
  funext i
  unfold consRook
  split_ifs with h0 h1
  · congr 1; exact Fin.ext h0.symm
  · congr 1; exact Fin.ext h1.symm
  · have hi2 : 2 ≤ i.val := by omega
    have hiEq : (⟨(i.val - 2) + 2, by omega⟩ : Fin (n + 2)) = i := Fin.ext (by simp; omega)
    simp only [tailRook, hiEq]
    cases h : ρ i with
    | none => rfl
    | some j =>
      have hj : 2 ≤ j.val := le_trans hi2 (forb_le (hρ.1 i j h))
      simp only [hj, ↓reduceDIte, Option.map_some]
      congr 1
      exact Fin.ext (by simp; omega)

private lemma rookCount_consRook {n : ℕ} (a b : Option (Fin (n + 2)))
    (τ : Fin n → Option (Fin n)) :
    rookCount (n + 2) (consRook a b τ) =
      (if a.isSome then 1 else 0) + (if b.isSome then 1 else 0) + rookCount n τ := by
  unfold rookCount
  rw [Finset.card_filter, Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : consRook a b τ 0 = a := by simp [consRook]
  have h1 : consRook a b τ (Fin.succ 0) = b := by simp [consRook]
  have h2 : ∀ i : Fin n, (consRook a b τ (Fin.succ (Fin.succ i))).isSome = (τ i).isSome := by
    intro i
    have hEq : Fin.succ (Fin.succ i) = (⟨i.val + 2, by omega⟩ : Fin (n + 2)) := Fin.ext (by simp)
    rw [hEq, consRook_add_two]
    cases τ i <;> rfl
  simp only [h0, h1, h2]
  omega

private lemma isRook_consRook_iff {n : ℕ} (hn : 1 ≤ n)
    {a b : Option (Fin (n + 2))}
    (ha : ∀ j, a = some j → j.val ≤ 2)
    (hb : ∀ j, b = some j → j.val = 2)
    (hab : ∀ j, a = some j → b ≠ some j)
    (τ : Fin n → Option (Fin n)) :
    IsRook (n + 2) (consRook a b τ) ↔
      if a = some ⟨2, by omega⟩ ∨ b = some ⟨2, by omega⟩
      then IsRookNoCol0 n τ
      else IsRook n τ := by
  constructor
  · intro h
    have hτ : IsRook n τ := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have := h.1 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ (by rw [consRook_add_two, hij]; rfl)
        exact (forb_shift i.val j.val).mp this
      · intro i₁ i₂ j h₁ h₂
        have := h.2 ⟨i₁.val + 2, by omega⟩ ⟨i₂.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
          (by rw [consRook_add_two, h₁]; rfl) (by rw [consRook_add_two, h₂]; rfl)
        exact Fin.ext (by simpa [Fin.ext_iff] using this)
    split_ifs with h2
    · refine ⟨hτ, fun i j hij hj0 => ?_⟩
      rcases h2 with rfl | rfl
      · have := h.2 ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨2, by omega⟩
          (consRook_zero _ _ _) (by rw [consRook_add_two, hij]; simp [hj0])
        simp [Fin.ext_iff] at this
      · have := h.2 ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ ⟨2, by omega⟩
          (consRook_one _ _ _) (by rw [consRook_add_two, hij]; simp [hj0])
        simp [Fin.ext_iff] at this
    · exact hτ
  · intro h
    have hτ : IsRook n τ := by split_ifs at h <;> [exact h.1; exact h]
    refine ⟨?_, ?_⟩
    · intro i j hij
      unfold consRook at hij
      split_ifs at hij with h0 h1
      · rw [h0, forb_zero_iff]; exact ha j hij
      · rw [h1, forb_one_iff]; exact hb j hij
      · cases hτi : τ ⟨i.val - 2, by omega⟩ with
        | none => simp [hτi] at hij
        | some j' =>
          simp only [hτi, Option.map_some, Option.some.injEq] at hij
          subst hij
          have hf := hτ.1 ⟨i.val - 2, by omega⟩ j' hτi
          have := (forb_shift (i.val - 2) j'.val).mpr hf
          rwa [Nat.sub_add_cancel (by omega)] at this
    · intro i₁ i₂ j h₁ h₂
      unfold consRook at h₁ h₂
      split_ifs at h₁ h₂ with h10 h20 h21 h11 h20' h21' h20'' h21''
      · exact Fin.ext (by omega)
      · exact False.elim (hab j h₁ h₂)
      · cases hτ2 : τ ⟨i₂.val - 2, by omega⟩ with
        | none => simp [hτ2] at h₂
        | some j' =>
          simp only [hτ2, Option.map_some, Option.some.injEq] at h₂
          have hjval : j'.val + 2 = j.val := by
            have := congrArg Fin.val h₂; simpa using this
          have hjle := ha j h₁
          have hj'0 : j'.val = 0 := by omega
          have ha2 : a = some ⟨2, by omega⟩ := by
            rw [h₁]; congr 1; exact Fin.ext (by simp; omega)
          rw [if_pos (Or.inl ha2)] at h
          exact False.elim (h.2 _ _ hτ2 hj'0)
      · exact False.elim (hab j h₂ h₁)
      · exact Fin.ext (by omega)
      · cases hτ2 : τ ⟨i₂.val - 2, by omega⟩ with
        | none => simp [hτ2] at h₂
        | some j' =>
          simp only [hτ2, Option.map_some, Option.some.injEq] at h₂
          have hjval : j'.val + 2 = j.val := by
            have := congrArg Fin.val h₂; simpa using this
          have hj2 := hb j h₁
          have hj'0 : j'.val = 0 := by omega
          have hb2 : b = some ⟨2, by omega⟩ := by
            rw [h₁]; congr 1; exact Fin.ext (by simp; omega)
          rw [if_pos (Or.inr hb2)] at h
          exact False.elim (h.2 _ _ hτ2 hj'0)
      · cases hτ1 : τ ⟨i₁.val - 2, by omega⟩ with
        | none => simp [hτ1] at h₁
        | some j' =>
          simp only [hτ1, Option.map_some, Option.some.injEq] at h₁
          have hjval : j'.val + 2 = j.val := by
            have := congrArg Fin.val h₁; simpa using this
          have hjle := ha j h₂
          have hj'0 : j'.val = 0 := by omega
          have ha2 : a = some ⟨2, by omega⟩ := by
            rw [h₂]; congr 1; exact Fin.ext (by simp; omega)
          rw [if_pos (Or.inl ha2)] at h
          exact False.elim (h.2 _ _ hτ1 hj'0)
      · cases hτ1 : τ ⟨i₁.val - 2, by omega⟩ with
        | none => simp [hτ1] at h₁
        | some j' =>
          simp only [hτ1, Option.map_some, Option.some.injEq] at h₁
          have hjval : j'.val + 2 = j.val := by
            have := congrArg Fin.val h₁; simpa using this
          have hj2 := hb j h₂
          have hj'0 : j'.val = 0 := by omega
          have hb2 : b = some ⟨2, by omega⟩ := by
            rw [h₂]; congr 1; exact Fin.ext (by simp; omega)
          rw [if_pos (Or.inr hb2)] at h
          exact False.elim (h.2 _ _ hτ1 hj'0)
      · cases hτ1 : τ ⟨i₁.val - 2, by omega⟩ with
        | none => simp [hτ1] at h₁
        | some j₁ =>
          cases hτ2 : τ ⟨i₂.val - 2, by omega⟩ with
          | none => simp [hτ2] at h₂
          | some j₂ =>
            simp only [hτ1, hτ2, Option.map_some, Option.some.injEq] at h₁ h₂
            have hjEq : j₁ = j₂ := Fin.ext (by
              have := congrArg Fin.val (h₁.trans h₂.symm)
              simp at this; omega)
            subst hjEq
            have hiEq := hτ.2 ⟨i₁.val - 2, by omega⟩ ⟨i₂.val - 2, by omega⟩ j₁ hτ1 hτ2
            simp only [Fin.mk.injEq] at hiEq
            exact Fin.ext (by omega)

private lemma sum_fiber_head {n : ℕ} (hn : 1 ≤ n)
    (a b : Option (Fin (n + 2)))
    (ha : ∀ j, a = some j → j.val ≤ 2)
    (hb : ∀ j, b = some j → j.val = 2)
    (hab : ∀ j, a = some j → b ≠ some j) :
    (∑ ρ ∈ (Finset.univ.filter (IsRook (n + 2))).filter
        (fun ρ => ρ ⟨0, by omega⟩ = a ∧ ρ ⟨1, by omega⟩ = b),
        Polynomial.X ^ (rookCount (n + 2) ρ)) =
      Polynomial.X ^ ((if a.isSome then 1 else 0) + (if b.isSome then 1 else 0)) *
        (if a = some ⟨2, by omega⟩ ∨ b = some ⟨2, by omega⟩ then Q n else R n) := by
  let S : Finset (Fin n → Option (Fin n)) :=
    if a = some ⟨2, by omega⟩ ∨ b = some ⟨2, by omega⟩
    then Finset.univ.filter (IsRookNoCol0 n)
    else Finset.univ.filter (IsRook n)
  have hRHS : (if a = some ⟨2, by omega⟩ ∨ b = some ⟨2, by omega⟩ then Q n else R n) =
      ∑ τ ∈ S, Polynomial.X ^ (rookCount n τ) := by
    unfold S Q R
    split_ifs <;> rfl
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_bij (fun ρ _ => tailRook ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
    rcases (Finset.mem_filter.mp hρ).2 with ⟨h2a, h2b⟩
    have hcons : consRook a b (tailRook ρ) = ρ := by
      rw [← h2a, ← h2b]
      exact consRook_tailRook h1
    have := (isRook_consRook_iff hn ha hb hab (tailRook ρ)).mp (by rwa [hcons])
    unfold S
    split_ifs at this ⊢ <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
  · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₂).1).2
    rcases (Finset.mem_filter.mp hρ₁).2 with ⟨h1a, h1b⟩
    rcases (Finset.mem_filter.mp hρ₂).2 with ⟨h2a, h2b⟩
    rw [← consRook_tailRook h1, ← consRook_tailRook h2, h1a, h1b, h2a, h2b, heq]
  · intro τ hτ
    have hτ' : if a = some ⟨2, by omega⟩ ∨ b = some ⟨2, by omega⟩
        then IsRookNoCol0 n τ else IsRook n τ := by
      unfold S at hτ
      split_ifs at hτ ⊢ <;> exact (Finset.mem_filter.mp hτ).2
    refine ⟨consRook a b τ, ?_, tailRook_consRook a b τ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isRook_consRook_iff hn ha hb hab τ).mpr hτ'⟩, ?_⟩
    exact ⟨consRook_zero a b τ, consRook_one a b τ⟩
  · intro ρ hρ
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
    rcases (Finset.mem_filter.mp hρ).2 with ⟨h2a, h2b⟩
    have hcons : consRook a b (tailRook ρ) = ρ := by
      rw [← h2a, ← h2b]
      exact consRook_tailRook h1
    conv_lhs => rw [← hcons]
    rw [rookCount_consRook, pow_add]

private lemma head_mem_validHeads {n : ℕ} (hn : 1 ≤ n) {ρ : Fin (n + 2) → Option (Fin (n + 2))}
    (hρ : IsRook (n + 2) ρ) :
    let c0 : Fin (n + 2) := ⟨0, by omega⟩
    let c1 : Fin (n + 2) := ⟨1, by omega⟩
    let c2 : Fin (n + 2) := ⟨2, by omega⟩
    (ρ c0, ρ c1) ∈ ({(none, none), (some c0, none), (some c1, none),
      (some c2, none), (none, some c2), (some c0, some c2), (some c1, some c2)} :
      Finset (Option (Fin (n + 2)) × Option (Fin (n + 2)))) := by
  intro c0 c1 c2
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases ha : ρ c0 with
  | none =>
    cases hb : ρ c1 with
    | none => left; exact ⟨rfl, rfl⟩
    | some j =>
      have hj := (forb_one_iff j.val).mp (hρ.1 c1 j hb)
      have hj2 : j = c2 := Fin.ext hj
      subst hj2
      right; right; right; right; left; exact ⟨rfl, rfl⟩
  | some j₀ =>
    have hj₀ : j₀.val ≤ 2 := (forb_zero_iff j₀.val).mp (hρ.1 c0 j₀ ha)
    cases hb : ρ c1 with
    | none =>
      have hcases : j₀ = c0 ∨ j₀ = c1 ∨ j₀ = c2 := by
        simp only [Fin.ext_iff, c0, c1, c2]; omega
      rcases hcases with rfl | rfl | rfl
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; left; exact ⟨rfl, rfl⟩
    | some j₁ =>
      have hj₁ : j₁ = c2 := Fin.ext ((forb_one_iff j₁.val).mp (hρ.1 c1 j₁ hb))
      subst hj₁
      have hne : j₀ ≠ c2 := by
        intro heq; subst heq
        have := hρ.2 c0 c1 c2 ha hb
        simp [c0, c1] at this
      have hneval : j₀.val ≠ 2 := fun hv => hne (Fin.ext hv)
      have hcases : j₀ = c0 ∨ j₀ = c1 := by
        simp only [Fin.ext_iff, c0, c1]; omega
      rcases hcases with rfl | rfl
      · right; right; right; right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; right; right; right; exact ⟨rfl, rfl⟩

lemma R_step (n : ℕ) (hn : 1 ≤ n) :
    R (n + 2) = (1 + 2 * Polynomial.X) * R n + (2 * Polynomial.X + 2 * Polynomial.X ^ 2) * Q n := by
  let c0 : Fin (n + 2) := ⟨0, by omega⟩
  let c1 : Fin (n + 2) := ⟨1, by omega⟩
  let c2 : Fin (n + 2) := ⟨2, by omega⟩
  let H : Finset (Option (Fin (n + 2)) × Option (Fin (n + 2))) :=
    {(none, none), (some c0, none), (some c1, none),
      (some c2, none), (none, some c2), (some c0, some c2), (some c1, some c2)}
  rw [R, ← Finset.sum_fiberwise_of_maps_to (g := fun ρ => (ρ c0, ρ c1)) (t := H)
    (fun ρ hρ => head_mem_validHeads hn (Finset.mem_filter.mp hρ).2)]
  have hc01 : c0 ≠ c1 := by simp [c0, c1]
  have hc02 : c0 ≠ c2 := by simp [c0, c2]
  have hc12 : c1 ≠ c2 := by simp [c1, c2]
  simp only [H, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Option.some.injEq, Finset.sum_singleton, hc01, hc02, hc12, hc01.symm, hc02.symm, hc12.symm,
    or_self, and_false, false_and, not_false_eq_true, reduceCtorEq]
  rw [sum_fiber_head hn none none (by simp) (by simp) (by simp)]
  rw [sum_fiber_head hn (some c0) none (by intro j h; cases h; simp [c0]) (by simp) (by simp)]
  rw [sum_fiber_head hn (some c1) none (by intro j h; cases h; simp [c1]) (by simp) (by simp)]
  rw [sum_fiber_head hn (some c2) none (by intro j h; cases h; simp [c2]) (by simp) (by simp)]
  rw [sum_fiber_head hn none (some c2) (by simp) (by intro j h; cases h; simp [c2]) (by simp)]
  rw [sum_fiber_head hn (some c0) (some c2)
    (by intro j h; cases h; simp [c0]) (by intro j h; cases h; simp [c2])
    (by intro j h; cases h; simp [hc02.symm])]
  rw [sum_fiber_head hn (some c1) (some c2)
    (by intro j h; cases h; simp [c1]) (by intro j h; cases h; simp [c2])
    (by intro j h; cases h; simp [hc12.symm])]
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq, c0, c1, c2, Fin.mk.injEq, reduceCtorEq, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, or_self, or_true, true_or, Nat.add_zero, Nat.zero_add]
  ring

lemma Q_step (n : ℕ) (hn : 1 ≤ n) :
    Q (n + 2) = (1 + Polynomial.X) * R n + (2 * Polynomial.X + Polynomial.X ^ 2) * Q n := by
  let c0 : Fin (n + 2) := ⟨0, by omega⟩
  let c1 : Fin (n + 2) := ⟨1, by omega⟩
  let c2 : Fin (n + 2) := ⟨2, by omega⟩
  let H : Finset (Option (Fin (n + 2)) × Option (Fin (n + 2))) :=
    {(none, none), (some c1, none), (some c2, none), (none, some c2), (some c1, some c2)}
  have hfilter : Finset.univ.filter (IsRookNoCol0 (n + 2)) =
      (Finset.univ.filter (IsRook (n + 2))).filter (fun ρ => ρ c0 ≠ some c0) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsRookNoCol0]
    constructor
    · rintro ⟨hρ, hno0⟩
      exact ⟨hρ, fun h => hno0 c0 c0 h rfl⟩
    · rintro ⟨hρ, hne⟩
      refine ⟨hρ, fun i j hij hj0 => ?_⟩
      have hi0 : i.val = 0 := by have := forb_le (hρ.1 i j hij); omega
      have : i = c0 := Fin.ext hi0
      have : j = c0 := Fin.ext hj0
      subst ‹i = c0›; subst ‹j = c0›
      exact hne hij
  rw [Q, hfilter]
  have hmaps : ∀ ρ ∈ (Finset.univ.filter (IsRook (n + 2))).filter (fun ρ => ρ c0 ≠ some c0),
      (ρ c0, ρ c1) ∈ H := by
    intro ρ hρ
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
    have h2 := (Finset.mem_filter.mp hρ).2
    have hm := head_mem_validHeads hn h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, H] at hm ⊢
    rcases hm with h | h | h | h | h | h | h
    · left; exact h
    · exact False.elim (h2 h.1)
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; left; exact h
    · exact False.elim (h2 h.1)
    · right; right; right; right; exact h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hdrop : ∀ p ∈ H,
      ((Finset.univ.filter (IsRook (n + 2))).filter (fun ρ => ρ c0 ≠ some c0)).filter
        (fun ρ => (ρ c0, ρ c1) = p) =
      (Finset.univ.filter (IsRook (n + 2))).filter (fun ρ => (ρ c0, ρ c1) = p) := by
    intro p hp
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have hc01 : c0 ≠ c1 := by simp [c0, c1]
      have hc02 : c0 ≠ c2 := by simp [c0, c2]
      have hne : p.1 ≠ some c0 := by
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [hc01.symm, hc02.symm]
      have hfst : ρ c0 = p.1 := congrArg Prod.fst h2
      rw [hfst]
      exact hne
  rw [Finset.sum_congr rfl (fun p hp => by rw [hdrop p hp])]
  have hc12 : c1 ≠ c2 := by simp [c1, c2]
  simp only [H, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Option.some.injEq, Finset.sum_singleton, hc12, hc12.symm,
    or_self, and_false, false_and, not_false_eq_true, reduceCtorEq]
  rw [sum_fiber_head hn none none (by simp) (by simp) (by simp)]
  rw [sum_fiber_head hn (some c1) none (by intro j h; cases h; simp [c1]) (by simp) (by simp)]
  rw [sum_fiber_head hn (some c2) none (by intro j h; cases h; simp [c2]) (by simp) (by simp)]
  rw [sum_fiber_head hn none (some c2) (by simp) (by intro j h; cases h; simp [c2]) (by simp)]
  rw [sum_fiber_head hn (some c1) (some c2)
    (by intro j h; cases h; simp [c1]) (by intro j h; cases h; simp [c2])
    (by intro j h; cases h; simp [hc12.symm])]
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq, c1, c2, Fin.mk.injEq, reduceCtorEq,
    OfNat.one_ne_ofNat, or_self, or_true, true_or, Nat.add_zero, Nat.zero_add]
  ring

private lemma R_zero : R 0 = 1 := by
  unfold R
  have h : Finset.univ.filter (IsRook 0) = {Fin.elim0} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · rintro rfl; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [h, Finset.sum_singleton]
  have hc : rookCount 0 Fin.elim0 = 0 := by simp [rookCount]
  rw [hc, pow_zero]

private lemma R_one : R 1 = 1 + Polynomial.X := by
  unfold R
  let ρ0 : Fin 1 → Option (Fin 1) := fun _ => none
  let ρ1 : Fin 1 → Option (Fin 1) := fun _ => some 0
  have h : Finset.univ.filter (IsRook 1) = {ρ0, ρ1} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _
      cases h0 : ρ 0 with
      | none => left; funext i; fin_cases i; exact h0
      | some j => right; funext i; fin_cases i; fin_cases j; exact h0
    · rintro (rfl | rfl)
      · exact ⟨by simp [ρ0], by simp [ρ0]⟩
      · refine ⟨?_, ?_⟩
        · intro i j hij; fin_cases i; fin_cases j; simp [forb_zero_iff]
        · intro i₁ i₂ _ _ _; fin_cases i₁; fin_cases i₂; rfl
  have hne : ρ0 ≠ ρ1 := by intro h; exact absurd (congrFun h 0) (by simp [ρ0, ρ1])
  rw [h, Finset.sum_pair hne]
  have hc0 : rookCount 1 ρ0 = 0 := by decide
  have hc1 : rookCount 1 ρ1 = 1 := by decide
  rw [hc0, hc1, pow_zero, pow_one]

private lemma Q_one : Q 1 = 1 := by
  unfold Q
  let ρ0 : Fin 1 → Option (Fin 1) := fun _ => none
  have h : Finset.univ.filter (IsRookNoCol0 1) = {ρ0} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hno0⟩
      funext i; fin_cases i
      cases h0 : ρ 0 with
      | none => exact h0
      | some j => fin_cases j; exact False.elim (hno0 0 0 h0 rfl)
    · rintro rfl; exact ⟨⟨by simp [ρ0], by simp [ρ0]⟩, by simp [ρ0]⟩
  rw [h, Finset.sum_singleton]
  have hc0 : rookCount 1 ρ0 = 0 := by decide
  rw [hc0, pow_zero]

private lemma R_two : R 2 = 1 + 2 * Polynomial.X := by
  unfold R
  let ρ0 : Fin 2 → Option (Fin 2) := ![none, none]
  let ρ1 : Fin 2 → Option (Fin 2) := ![some 0, none]
  let ρ2 : Fin 2 → Option (Fin 2) := ![some 1, none]
  have h : Finset.univ.filter (IsRook 2) = {ρ0, ρ1, ρ2} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hρ
      have h1 : ρ 1 = none := by
        cases hb : ρ 1 with
        | none => rfl
        | some j =>
          have hj := (forb_one_iff j.val).mp (hρ.1 1 j hb)
          omega
      cases ha : ρ 0 with
      | none => left; funext i; fin_cases i <;> simp [ρ0, ha, h1]
      | some j =>
        fin_cases j
        · right; left; funext i; fin_cases i <;> simp [ρ1, ha, h1]
        · right; right; funext i; fin_cases i <;> simp [ρ2, ha, h1]
    · rintro (rfl | rfl | rfl)
      · refine ⟨?_, ?_⟩
        · intro i j hij; fin_cases i <;> simp [ρ0] at hij
        · intro i₁ i₂ j h₁ _; fin_cases i₁ <;> simp [ρ0] at h₁
      · refine ⟨?_, ?_⟩
        · intro i j hij; fin_cases i <;> simp [ρ1] at hij; subst hij; simp [forb_zero_iff]
        · intro i₁ i₂ j h₁ h₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [ρ1] at h₁ h₂ ⊢
      · refine ⟨?_, ?_⟩
        · intro i j hij; fin_cases i <;> simp [ρ2] at hij; subst hij; simp [forb_zero_iff]
        · intro i₁ i₂ j h₁ h₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [ρ2] at h₁ h₂ ⊢
  have h01 : ρ0 ≠ ρ1 := by intro h; exact absurd (congrFun h 0) (by simp [ρ0, ρ1])
  have h02 : ρ0 ≠ ρ2 := by intro h; exact absurd (congrFun h 0) (by simp [ρ0, ρ2])
  have h12 : ρ1 ≠ ρ2 := by intro h; exact absurd (congrFun h 0) (by simp [ρ1, ρ2])
  rw [h, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  have hc0 : rookCount 2 ρ0 = 0 := by decide
  have hc1 : rookCount 2 ρ1 = 1 := by decide
  have hc2 : rookCount 2 ρ2 = 1 := by decide
  rw [hc0, hc1, hc2, pow_zero, pow_one]
  ring

private lemma Q_two : Q 2 = 1 + Polynomial.X := by
  unfold Q
  let ρ0 : Fin 2 → Option (Fin 2) := ![none, none]
  let ρ2 : Fin 2 → Option (Fin 2) := ![some 1, none]
  have h : Finset.univ.filter (IsRookNoCol0 2) = {ρ0, ρ2} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hρ, hno0⟩
      have h1 : ρ 1 = none := by
        cases hb : ρ 1 with
        | none => rfl
        | some j =>
          have hj := (forb_one_iff j.val).mp (hρ.1 1 j hb)
          omega
      cases ha : ρ 0 with
      | none => left; funext i; fin_cases i <;> simp [ρ0, ha, h1]
      | some j =>
        fin_cases j
        · exact False.elim (hno0 0 0 ha rfl)
        · right; funext i; fin_cases i <;> simp [ρ2, ha, h1]
    · rintro (rfl | rfl)
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j hij; fin_cases i <;> simp [ρ0] at hij
        · intro i₁ i₂ j h₁ _; fin_cases i₁ <;> simp [ρ0] at h₁
        · intro i j hij; fin_cases i <;> simp [ρ0] at hij
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j hij; fin_cases i <;> simp [ρ2] at hij; subst hij; simp [forb_zero_iff]
        · intro i₁ i₂ j h₁ h₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [ρ2] at h₁ h₂ ⊢
        · intro i j hij; fin_cases i <;> simp [ρ2] at hij; subst hij; decide
  have h02 : ρ0 ≠ ρ2 := by intro h; exact absurd (congrFun h 0) (by simp [ρ0, ρ2])
  rw [h, Finset.sum_pair h02]
  have hc0 : rookCount 2 ρ0 = 0 := by decide
  have hc2 : rookCount 2 ρ2 = 1 := by decide
  rw [hc0, hc2, pow_zero, pow_one]

private lemma R_three : R 3 = 1 + 5 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [R_step 1 (by omega), R_one, Q_one]; ring

private lemma R_four : R 4 = 1 + 6 * Polynomial.X + 8 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  rw [R_step 2 (by omega), R_two, Q_two]; ring

/-- Universal 2-step recurrence for the rook polynomials `R n`. -/
theorem R_rec (n : ℕ) :
    R (n + 4) = (1 + 4 * Polynomial.X + Polynomial.X ^ 2) * R (n + 2) - Polynomial.X ^ 2 * R n := by
  cases n with
  | zero =>
    rw [R_four, R_two, R_zero]; ring
  | succ m =>
    have h1 := R_step (m + 1) (by omega)
    have h2 := Q_step (m + 1) (by omega)
    have h3 := R_step (m + 3) (by omega)
    rw [show m + 1 + 2 = m + 3 from rfl] at h1 h2
    rw [show m + 3 + 2 = m + 5 from rfl] at h3
    change R (m + 5) =
      (1 + 4 * Polynomial.X + Polynomial.X ^ 2) * R (m + 3) - Polynomial.X ^ 2 * R (m + 1)
    linear_combination h3 + (2 * Polynomial.X + 2 * Polynomial.X ^ 2) * h2 -
      (2 * Polynomial.X + Polynomial.X ^ 2) * h1

lemma rookNum_rec (n k : ℕ) :
    (rookNum (n + 4) (k + 2) : ℤ) =
      (rookNum (n + 2) (k + 2) : ℤ) + 4 * (rookNum (n + 2) (k + 1) : ℤ) +
        (rookNum (n + 2) k : ℤ) - (rookNum n k : ℤ) := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff (k + 2)) (R_rec n)
  have hexp : (1 + 4 * Polynomial.X + Polynomial.X ^ 2) * R (n + 2) =
      R (n + 2) + 4 * (R (n + 2) * Polynomial.X) + Polynomial.X ^ 2 * R (n + 2) := by ring
  rw [hexp] at h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_mul_X, Polynomial.coeff_X_pow_mul, coeff_R] at h
  exact h

lemma rookNum_one_step (n : ℕ) :
    (rookNum (n + 3) 1 : ℤ) = (rookNum (n + 1) 1 : ℤ) + 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have h3 : (rookNum 3 1 : ℤ) = 5 := by rw [← coeff_R, R_three]; simp [Polynomial.coeff_one]
      have h1 : (rookNum 1 1 : ℤ) = 1 := by rw [← coeff_R, R_one]; simp [Polynomial.coeff_one]
      change (rookNum 3 1 : ℤ) = (rookNum 1 1 : ℤ) + 4
      omega
    | 1 =>
      have h4 : (rookNum 4 1 : ℤ) = 6 := by rw [← coeff_R, R_four]; simp [Polynomial.coeff_one]
      have h2 : (rookNum 2 1 : ℤ) = 2 := by rw [← coeff_R, R_two]; simp [Polynomial.coeff_one]
      change (rookNum 4 1 : ℤ) = (rookNum 2 1 : ℤ) + 4
      omega
    | m + 2 =>
      have h := congrArg (fun p : Polynomial ℤ => p.coeff 1) (R_rec (m + 1))
      have hexp : (1 + 4 * Polynomial.X + Polynomial.X ^ 2) * R (m + 3) =
          R (m + 3) + 4 * (R (m + 3) * Polynomial.X) + Polynomial.X ^ 2 * R (m + 3) := by ring
      rw [show m + 1 + 4 = m + 5 from rfl, show m + 1 + 2 = m + 3 from rfl, hexp] at h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_mul_X, coeff_R] at h
      have hz1 : (Polynomial.X ^ 2 * R (m + 3)).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      have hz2 : (Polynomial.X ^ 2 * R (m + 1)).coeff 1 = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp
      rw [hz1, hz2, rookNum_zero] at h
      simp only [Nat.cast_one] at h
      change (rookNum (m + 5) 1 : ℤ) = (rookNum (m + 3) 1 : ℤ) + 4
      linarith

lemma rookNum_diag_eq_zero (j : ℕ) : rookNum (j + 2) (j + 2) = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      have : (rookNum 2 2 : ℤ) = 0 := by
        rw [← coeff_R, R_two]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
      change rookNum 2 2 = 0
      omega
    | 1 =>
      have : (rookNum 3 3 : ℤ) = 0 := by
        rw [← coeff_R, R_three]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
      change rookNum 3 3 = 0
      omega
    | m + 2 =>
      have h := rookNum_rec m (m + 2)
      rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at h
      have h1 : rookNum (m + 2) (m + 4) = 0 := rookNum_eq_zero_of_gt (by omega)
      have h2 : rookNum (m + 2) (m + 3) = 0 := rookNum_eq_zero_of_gt (by omega)
      have h3 : rookNum m (m + 2) = 0 := rookNum_eq_zero_of_gt (by omega)
      have h4 : rookNum (m + 2) (m + 2) = 0 := ih m (by omega)
      change rookNum (m + 4) (m + 4) = 0
      omega

lemma rookNum_subdiag_step (j : ℕ) : rookNum (j + 4) (j + 3) = rookNum (j + 2) (j + 1) := by
  have h := rookNum_rec j (j + 1)
  rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega] at h
  have h1 : rookNum (j + 2) (j + 3) = 0 := rookNum_eq_zero_of_gt (by omega)
  have h2 : rookNum (j + 2) (j + 2) = 0 := rookNum_diag_eq_zero j
  have h3 : rookNum j (j + 1) = 0 := rookNum_eq_zero_of_gt (by omega)
  omega

/-! ## Section 4: Diagonal power series `C_ser` and closed form `2 * F = (2 - X) * U - X * V` -/

open PowerSeries in
private lemma coeff_natCast_mul_ps (c : ℕ) (n : ℕ) (g : PowerSeries ℚ) :
    PowerSeries.coeff n ((c : PowerSeries ℚ) * g) = (c : ℚ) * PowerSeries.coeff n g := by
  rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by simp, PowerSeries.coeff_C_mul]

open PowerSeries in
private lemma coeff_natCast_ps (c : ℕ) (n : ℕ) :
    PowerSeries.coeff n (c : PowerSeries ℚ) = if n = 0 then (c : ℚ) else 0 := by
  rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by simp, PowerSeries.coeff_C]

open PowerSeries in
private lemma derivative_natCast_ps (c : ℕ) : derivative ℚ (c : PowerSeries ℚ) = 0 := by
  rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by simp, PowerSeries.derivative_C]

open PowerSeries in
private lemma derivative_natCast_mul_ps (c : ℕ) (g : PowerSeries ℚ) :
    derivative ℚ ((c : PowerSeries ℚ) * g) = (c : PowerSeries ℚ) * derivative ℚ g := by
  rw [Derivation.leibniz, derivative_natCast_ps]
  simp [smul_eq_mul]

open PowerSeries in
/-- The formal inverse of `1 + X` in `ℚ⟦X⟧`. -/
noncomputable def inv1pX : PowerSeries ℚ :=
  PowerSeries.mk fun k => (-1 : ℚ) ^ k

open PowerSeries in
/-- The formal inverse of `1 - X` in `ℚ⟦X⟧`. -/
noncomputable def inv1mX : PowerSeries ℚ :=
  PowerSeries.mk fun _ => (1 : ℚ)

open PowerSeries in
lemma one_add_X_mul_inv1pX : (1 + X) * inv1pX = (1 : PowerSeries ℚ) := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
  cases n with
  | zero => simp [inv1pX]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [inv1pX, pow_succ]

open PowerSeries in
lemma one_sub_X_mul_inv1mX : (1 - X) * inv1mX = (1 : PowerSeries ℚ) := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => simp [inv1mX]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [inv1mX]

open PowerSeries in
lemma one_sub_X_sq_mul_invs : (1 - X ^ 2) * (inv1pX * inv1mX) = (1 : PowerSeries ℚ) := by
  calc (1 - X ^ 2) * (inv1pX * inv1mX)
      = ((1 + X) * inv1pX) * ((1 - X) * inv1mX) := by ring
    _ = 1 * 1 := by rw [one_add_X_mul_inv1pX, one_sub_X_mul_inv1mX]
    _ = 1 := mul_one 1

open PowerSeries in
/-- First characteristic root `r1 = (1 - X) / (1 + X)`. -/
noncomputable def r1 : PowerSeries ℚ := (1 - X) * inv1pX

open PowerSeries in
/-- Second characteristic root `r2 = -(1 + X) / (1 - X)`. -/
noncomputable def r2 : PowerSeries ℚ := -(1 + X) * inv1mX

open PowerSeries in
lemma r1_quad : (1 - X ^ 2) * r1 ^ 2 + 4 * X * r1 - (1 - X ^ 2) = 0 := by
  have h1 : (1 + X) * r1 = 1 - X := by
    calc (1 + X) * r1 = (1 - X) * ((1 + X) * inv1pX) := by unfold r1; ring
      _ = 1 - X := by rw [one_add_X_mul_inv1pX, mul_one]
  have h2 : (1 + X) * ((1 - X ^ 2) * r1 ^ 2 + 4 * X * r1 - (1 - X ^ 2)) = 0 := by
    calc (1 + X) * ((1 - X ^ 2) * r1 ^ 2 + 4 * X * r1 - (1 - X ^ 2))
        = (1 - X) * ((1 + X) * r1) ^ 2 + 4 * X * ((1 + X) * r1) - (1 + X) * (1 - X ^ 2) := by ring
      _ = (1 - X) * (1 - X) ^ 2 + 4 * X * (1 - X) - (1 + X) * (1 - X ^ 2) := by rw [h1]
      _ = 0 := by ring
  calc (1 - X ^ 2) * r1 ^ 2 + 4 * X * r1 - (1 - X ^ 2)
      = inv1pX * ((1 + X) * ((1 - X ^ 2) * r1 ^ 2 + 4 * X * r1 - (1 - X ^ 2))) := by
        rw [← mul_assoc, mul_comm inv1pX (1 + X), one_add_X_mul_inv1pX, one_mul]
    _ = 0 := by rw [h2, mul_zero]

open PowerSeries in
lemma r2_quad : (1 - X ^ 2) * r2 ^ 2 + 4 * X * r2 - (1 - X ^ 2) = 0 := by
  have h1 : (1 - X) * r2 = -(1 + X) := by
    calc (1 - X) * r2 = -(1 + X) * ((1 - X) * inv1mX) := by unfold r2; ring
      _ = -(1 + X) := by rw [one_sub_X_mul_inv1mX, mul_one]
  have h2 : (1 - X) * ((1 - X ^ 2) * r2 ^ 2 + 4 * X * r2 - (1 - X ^ 2)) = 0 := by
    calc (1 - X) * ((1 - X ^ 2) * r2 ^ 2 + 4 * X * r2 - (1 - X ^ 2))
        = (1 + X) * ((1 - X) * r2) ^ 2 + 4 * X * ((1 - X) * r2) - (1 - X) * (1 - X ^ 2) := by ring
      _ = (1 + X) * (-(1 + X)) ^ 2 + 4 * X * (-(1 + X)) - (1 - X) * (1 - X ^ 2) := by rw [h1]
      _ = 0 := by ring
  calc (1 - X ^ 2) * r2 ^ 2 + 4 * X * r2 - (1 - X ^ 2)
      = inv1mX * ((1 - X) * ((1 - X ^ 2) * r2 ^ 2 + 4 * X * r2 - (1 - X ^ 2))) := by
        rw [← mul_assoc, mul_comm inv1mX (1 - X), one_sub_X_mul_inv1mX, one_mul]
    _ = 0 := by rw [h2, mul_zero]

open PowerSeries in
/-- Diagonal rook series `C_ser m = ∑_{j ≥ 0} (-1)^j r(m + j, j) X^j`. -/
noncomputable def C_ser (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => (-1 : ℚ) ^ j * (rookNum (m + j) j : ℚ)

open PowerSeries in
lemma coeff_X_pow_mul_ps (k n : ℕ) (g : PowerSeries ℚ) :
    PowerSeries.coeff (n + k) (X ^ k * g) = PowerSeries.coeff n g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, show n + (k + 1) = (n + k) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, ih]

open PowerSeries in
lemma coeff_X_pow_mul_ps_of_lt {k n : ℕ} (h : n < k) (g : PowerSeries ℚ) :
    PowerSeries.coeff n (X ^ k * g) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
      exact ih (by omega)

open PowerSeries in
lemma C_ser_rec (m : ℕ) :
    (1 - X ^ 2) * C_ser (m + 2) + 4 * X * C_ser (m + 1) - (1 - X ^ 2) * C_ser m = 0 := by
  ext j
  rw [map_zero, map_sub, map_add, sub_mul, sub_mul, one_mul, one_mul, map_sub, map_sub,
    mul_assoc (4 : PowerSeries ℚ), show (4 : PowerSeries ℚ) = ((4 : ℕ) : PowerSeries ℚ) by norm_num,
    coeff_natCast_mul_ps]
  norm_num only
  match j with
  | 0 =>
    rw [coeff_X_pow_mul_ps_of_lt (by omega : 0 < 2),
      coeff_X_pow_mul_ps_of_lt (by omega : 0 < 2), PowerSeries.coeff_zero_X_mul]
    simp [C_ser, rookNum_zero]
  | 1 =>
    rw [coeff_X_pow_mul_ps_of_lt (by omega : 1 < 2),
      coeff_X_pow_mul_ps_of_lt (by omega : 1 < 2), PowerSeries.coeff_succ_X_mul]
    simp only [C_ser, PowerSeries.coeff_mk, pow_zero, one_mul, pow_one, neg_mul,
      rookNum_zero, Nat.cast_one, sub_zero, add_zero]
    have h1 : (rookNum (m + 3) 1 : ℚ) = (rookNum (m + 1) 1 : ℚ) + 4 := by
      exact_mod_cast rookNum_one_step m
    rw [show m + 2 + 1 = m + 3 by omega]
    linarith
  | k + 2 =>
    rw [coeff_X_pow_mul_ps 2 k, coeff_X_pow_mul_ps 2 k, PowerSeries.coeff_succ_X_mul]
    simp only [C_ser, PowerSeries.coeff_mk]
    have hrec : (rookNum (m + k + 4) (k + 2) : ℚ) =
        (rookNum (m + k + 2) (k + 2) : ℚ) + 4 * (rookNum (m + k + 2) (k + 1) : ℚ) +
          (rookNum (m + k + 2) k : ℚ) - (rookNum (m + k) k : ℚ) := by
      exact_mod_cast rookNum_rec (m + k) k
    have hidx1 : m + 2 + (k + 2) = m + k + 4 := by omega
    have hidx2 : m + 2 + k = m + k + 2 := by omega
    have hidx3 : m + 1 + (k + 1) = m + k + 2 := by omega
    have hidx4 : m + (k + 2) = m + k + 2 := by omega
    rw [hidx1, hidx2, hidx3, hidx4, hrec]
    have hp1 : (-1 : ℚ) ^ (k + 2) = (-1 : ℚ) ^ k := by ring
    have hp2 : (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) := by ring
    rw [hp1, hp2]
    ring

open PowerSeries in
lemma two_mul_C_ser_zero : 2 * C_ser 0 = (2 - X) * r1 ^ 0 - X * r2 ^ 0 := by
  rw [pow_zero, pow_zero, mul_one, mul_one]
  ext j
  rw [show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
    coeff_natCast_mul_ps, map_sub, map_sub, coeff_natCast_ps, PowerSeries.coeff_X]
  norm_num only
  simp only [C_ser, PowerSeries.coeff_mk, Nat.zero_add]
  match j with
  | 0 => simp [rookNum_zero]
  | 1 =>
    have h1 : rookNum 1 1 = 1 := by
      have : (rookNum 1 1 : ℤ) = 1 := by rw [← coeff_R, R_one]; simp [Polynomial.coeff_one]
      omega
    simp [h1]; norm_num
  | k + 2 =>
    have hk : rookNum (k + 2) (k + 2) = 0 := rookNum_diag_eq_zero k
    simp [hk]

open PowerSeries in
lemma two_mul_C_ser_one : 2 * C_ser 1 = (2 - X) * r1 ^ 1 - X * r2 ^ 1 := by
  rw [pow_one, pow_one]
  have hmul : (1 - X ^ 2) * (2 * C_ser 1) = (1 - X ^ 2) * ((2 - X) * r1 - X * r2) := by
    have hRHS : (1 - X ^ 2) * ((2 - X) * r1 - X * r2) = 2 - 4 * X + 6 * X ^ 2 := by
      have hr1 : (1 - X ^ 2) * r1 = (1 - X) ^ 2 := by
        calc (1 - X ^ 2) * r1 = (1 - X) ^ 2 * ((1 + X) * inv1pX) := by unfold r1; ring
          _ = (1 - X) ^ 2 := by rw [one_add_X_mul_inv1pX, mul_one]
      have hr2 : (1 - X ^ 2) * r2 = -(1 + X) ^ 2 := by
        calc (1 - X ^ 2) * r2 = -(1 + X) ^ 2 * ((1 - X) * inv1mX) := by unfold r2; ring
          _ = -(1 + X) ^ 2 := by rw [one_sub_X_mul_inv1mX, mul_one]
      calc (1 - X ^ 2) * ((2 - X) * r1 - X * r2)
          = (2 - X) * ((1 - X ^ 2) * r1) - X * ((1 - X ^ 2) * r2) := by ring
        _ = (2 - X) * (1 - X) ^ 2 - X * (-(1 + X) ^ 2) := by rw [hr1, hr2]
        _ = 2 - 4 * X + 6 * X ^ 2 := by ring
    rw [hRHS]
    have hLHS : (1 - X ^ 2) * (2 * C_ser 1) =
        ((2 : ℕ) : PowerSeries ℚ) * C_ser 1 - ((2 : ℕ) : PowerSeries ℚ) * (X ^ 2 * C_ser 1) := by
      push_cast; ring
    have hRHS2 : (2 - 4 * X + 6 * X ^ 2 : PowerSeries ℚ) =
        ((2 : ℕ) : PowerSeries ℚ) - ((4 : ℕ) : PowerSeries ℚ) * X + ((6 : ℕ) : PowerSeries ℚ) * X ^ 2 := by
      push_cast; ring
    rw [hLHS, hRHS2]
    ext j
    simp only [map_add, map_sub, coeff_natCast_mul_ps, coeff_natCast_ps,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    norm_num only
    match j with
    | 0 =>
      rw [coeff_X_pow_mul_ps_of_lt (by omega : 0 < 2)]
      simp [C_ser, rookNum_zero]
    | 1 =>
      rw [coeff_X_pow_mul_ps_of_lt (by omega : 1 < 2)]
      have h21 : (rookNum 2 1 : ℚ) = 2 := by
        have : (rookNum 2 1 : ℤ) = 2 := by rw [← coeff_R, R_two]; simp [Polynomial.coeff_one]
        exact_mod_cast this
      simp [C_ser, h21]; norm_num
    | 2 =>
      rw [coeff_X_pow_mul_ps 2 0]
      have h32 : (rookNum 3 2 : ℚ) = 4 := by
        have : (rookNum 3 2 : ℤ) = 4 := by
          rw [← coeff_R, R_three]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
        exact_mod_cast this
      simp [C_ser, h32, rookNum_zero]; norm_num
    | 3 =>
      rw [coeff_X_pow_mul_ps 2 1]
      have h43 : (rookNum 4 3 : ℚ) = 2 := by
        have : (rookNum 4 3 : ℤ) = 2 := by
          rw [← coeff_R, R_four]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
        exact_mod_cast this
      have h21 : (rookNum 2 1 : ℚ) = 2 := by
        have : (rookNum 2 1 : ℤ) = 2 := by rw [← coeff_R, R_two]; simp [Polynomial.coeff_one]
        exact_mod_cast this
      simp [C_ser, h43, h21]; norm_num
    | k + 4 =>
      rw [coeff_X_pow_mul_ps 2 (k + 2)]
      have hstep : rookNum (1 + (k + 4)) (k + 4) = rookNum (1 + (k + 2)) (k + 2) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using rookNum_subdiag_step (k + 1)
      simp only [C_ser, PowerSeries.coeff_mk, hstep]
      have hp : (-1 : ℚ) ^ (k + 4) = (-1 : ℚ) ^ (k + 2) := by ring
      rw [hp]
      have hne1 : (k + 4 ≠ 1) := by omega
      have hne2 : (k + 4 ≠ 2) := by omega
      simp [hne1, hne2]
  calc 2 * C_ser 1
      = (inv1pX * inv1mX) * ((1 - X ^ 2) * (2 * C_ser 1)) := by
        rw [← mul_assoc, mul_comm (inv1pX * inv1mX), one_sub_X_sq_mul_invs, one_mul]
    _ = (inv1pX * inv1mX) * ((1 - X ^ 2) * ((2 - X) * r1 - X * r2)) := by rw [hmul]
    _ = (2 - X) * r1 - X * r2 := by
        rw [← mul_assoc, mul_comm (inv1pX * inv1mX), one_sub_X_sq_mul_invs, one_mul]

open PowerSeries in
theorem two_mul_C_ser (m : ℕ) : 2 * C_ser m = (2 - X) * r1 ^ m - X * r2 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => exact two_mul_C_ser_zero
    | 1 => exact two_mul_C_ser_one
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      have hrec := C_ser_rec k
      have hmul : (1 - X ^ 2) * (2 * C_ser (k + 2)) =
          (1 - X ^ 2) * ((2 - X) * r1 ^ (k + 2) - X * r2 ^ (k + 2)) := by
        calc (1 - X ^ 2) * (2 * C_ser (k + 2))
            = -4 * X * (2 * C_ser (k + 1)) + (1 - X ^ 2) * (2 * C_ser k) := by
              linear_combination 2 * hrec
          _ = -4 * X * ((2 - X) * r1 ^ (k + 1) - X * r2 ^ (k + 1)) +
              (1 - X ^ 2) * ((2 - X) * r1 ^ k - X * r2 ^ k) := by rw [hk0, hk1]
          _ = (1 - X ^ 2) * ((2 - X) * r1 ^ (k + 2) - X * r2 ^ (k + 2)) := by
              linear_combination -(2 - X) * r1 ^ k * r1_quad + X * r2 ^ k * r2_quad
      calc 2 * C_ser (k + 2)
          = (inv1pX * inv1mX) * ((1 - X ^ 2) * (2 * C_ser (k + 2))) := by
            rw [← mul_assoc, mul_comm (inv1pX * inv1mX), one_sub_X_sq_mul_invs, one_mul]
        _ = (inv1pX * inv1mX) * ((1 - X ^ 2) * ((2 - X) * r1 ^ (k + 2) - X * r2 ^ (k + 2))) := by
            rw [hmul]
        _ = (2 - X) * r1 ^ (k + 2) - X * r2 ^ (k + 2) := by
            rw [← mul_assoc, mul_comm (inv1pX * inv1mX), one_sub_X_sq_mul_invs, one_mul]

/-- The sign-flip automorphism `g(X) ↦ g(-X)` on `ℚ⟦X⟧`. -/
noncomputable def negX : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun g := PowerSeries.mk fun k => (-1 : ℚ) ^ k * PowerSeries.coeff k g
  map_one' := by
    ext k
    cases k <;> simp
  map_mul' g h := by
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have hsum : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hsum, pow_add]
    ring
  map_zero' := by
    ext k; simp
  map_add' g h := by
    ext k; simp [mul_add]

open PowerSeries in
lemma coeff_negX (k : ℕ) (g : PowerSeries ℚ) :
    PowerSeries.coeff k (negX g) = (-1 : ℚ) ^ k * PowerSeries.coeff k g := by
  simp [negX]

open PowerSeries in
lemma negX_X : negX (X : PowerSeries ℚ) = -X := by
  ext k
  rw [coeff_negX, map_neg, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

open PowerSeries in
lemma negX_inv1pX : negX inv1pX = inv1mX := by
  ext k
  rw [coeff_negX]
  simp [inv1pX, inv1mX, ← mul_pow]

open PowerSeries in
lemma negX_r1 : negX r1 = -r2 := by
  unfold r1 r2
  rw [map_mul, map_sub, map_one, negX_X, negX_inv1pX]
  ring

open PowerSeries in
lemma coeff_r2_pow (m j : ℕ) :
    PowerSeries.coeff j (r2 ^ m) = (-1 : ℚ) ^ (m + j) * PowerSeries.coeff j (r1 ^ m) := by
  have h : negX (r1 ^ m) = (-1 : PowerSeries ℚ) ^ m * r2 ^ m := by
    rw [map_pow, negX_r1]
    have : (-r2) ^ m = (-1 : PowerSeries ℚ) ^ m * r2 ^ m := by
      rw [← neg_one_mul, mul_pow]
    exact this
  have hc := congrArg (PowerSeries.coeff j) h
  rw [coeff_negX] at hc
  have hconst : PowerSeries.coeff j ((-1 : PowerSeries ℚ) ^ m * r2 ^ m) =
      (-1 : ℚ) ^ m * PowerSeries.coeff j (r2 ^ m) := by
    have : (-1 : PowerSeries ℚ) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) := by simp
    rw [this, PowerSeries.coeff_C_mul]
  rw [hconst] at hc
  calc PowerSeries.coeff j (r2 ^ m)
      = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * PowerSeries.coeff j (r2 ^ m)) := by
        rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : ℚ) ^ m * ((-1 : ℚ) ^ j * PowerSeries.coeff j (r1 ^ m)) := by rw [← hc]
    _ = (-1 : ℚ) ^ (m + j) * PowerSeries.coeff j (r1 ^ m) := by rw [← mul_assoc, pow_add]

open PowerSeries in
/-- The auxiliary sequence `u n = [X^n] E(X (1 - X) / (1 + X))`. -/
noncomputable def u (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), (m.factorial : ℚ) * PowerSeries.coeff (n - m) (r1 ^ m)

open PowerSeries in
/-- The generating series `U(X) = ∑ u n X^n`. -/
noncomputable def U : PowerSeries ℚ := PowerSeries.mk u

open PowerSeries in
/-- The sign-flipped series `V(X) = U(-X)`. -/
noncomputable def V : PowerSeries ℚ := negX U

open PowerSeries in
lemma two_mul_a_eq_u_zero : (2 : ℚ) * (a 0 : ℚ) = 2 * u 0 := by
  have ha0 : (a 0 : ℤ) = 1 := by
    rw [a_eq_sum_rook 0]
    simp [rookNum_zero]
  have hu0 : u 0 = 1 := by simp [u]
  have : (a 0 : ℚ) = 1 := by exact_mod_cast ha0
  rw [this, hu0]

open PowerSeries in
lemma two_mul_a_eq_u_succ (n : ℕ) :
    (2 : ℚ) * (a (n + 1) : ℚ) = 2 * u (n + 1) - (1 + (-1 : ℚ) ^ n) * u n := by
  have ha : (a (n + 1) : ℚ) =
      ∑ m ∈ Finset.range (n + 2), (m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) (C_ser m) := by
    have hZ := a_eq_sum_rook (n + 1)
    have hQ : (a (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 2),
        (-1 : ℚ) ^ k * (rookNum (n + 1) k : ℚ) * (((n + 1 - k).factorial : ℕ) : ℚ) := by
      exact_mod_cast hZ
    rw [hQ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [C_ser, PowerSeries.coeff_mk]
    have hsub1 : n + 2 - 1 - m = n + 1 - m := by omega
    have hsub2 : n + 1 - (n + 1 - m) = m := by omega
    have hadd : m + (n + 1 - m) = n + 1 := by omega
    rw [hsub1, hsub2, hadd]
    ring
  rw [ha, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (n + 2),
      2 * ((m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) (C_ser m)) =
        (m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) ((2 - X) * r1 ^ m - X * r2 ^ m) := by
    intro m _
    rw [← two_mul_C_ser m, show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
      coeff_natCast_mul_ps]
    norm_num; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  have hlast : ((n + 1).factorial : ℚ) *
      PowerSeries.coeff (n + 1 - (n + 1)) ((2 - X) * r1 ^ (n + 1) - X * r2 ^ (n + 1)) =
      2 * (((n + 1).factorial : ℚ) * PowerSeries.coeff 0 (r1 ^ (n + 1))) := by
    rw [Nat.sub_self, map_sub, sub_mul, map_sub,
      show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
      coeff_natCast_mul_ps, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
    norm_num; ring
  rw [hlast]
  have hbody : ∀ m ∈ Finset.range (n + 1),
      (m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) ((2 - X) * r1 ^ m - X * r2 ^ m) =
        2 * ((m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) (r1 ^ m)) -
          (1 + (-1 : ℚ) ^ n) * ((m.factorial : ℚ) * PowerSeries.coeff (n - m) (r1 ^ m)) := by
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : n + 1 - m = (n - m) + 1 := by omega
    rw [hsub, map_sub, sub_mul, map_sub,
      show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
      coeff_natCast_mul_ps, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_r2_pow]
    have hexp : m + (n - m) = n := by omega
    rw [hexp]
    norm_num; ring
  rw [Finset.sum_congr rfl hbody, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hu_split : u (n + 1) =
      (∑ m ∈ Finset.range (n + 1), (m.factorial : ℚ) * PowerSeries.coeff (n + 1 - m) (r1 ^ m)) +
      ((n + 1).factorial : ℚ) * PowerSeries.coeff 0 (r1 ^ (n + 1)) := by
    unfold u
    rw [Finset.sum_range_succ, Nat.sub_self]
  rw [hu_split]
  unfold u
  ring

lemma a_even (k : ℕ) : (a (2 * k) : ℚ) = u (2 * k) := by
  cases k with
  | zero =>
    have := two_mul_a_eq_u_zero
    linarith
  | succ m =>
    have h := two_mul_a_eq_u_succ (2 * m + 1)
    have hp : (-1 : ℚ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hp] at h
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    linarith

lemma a_odd (k : ℕ) : (a (2 * k + 1) : ℚ) = u (2 * k + 1) - u (2 * k) := by
  have h := two_mul_a_eq_u_succ (2 * k)
  have hp : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hp] at h
  linarith

open PowerSeries in
theorem two_mul_f : 2 * f = (2 - X) * U - X * V - 2 := by
  ext n
  rw [map_sub, map_sub, sub_mul, map_sub,
    show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num,
    coeff_natCast_mul_ps, coeff_natCast_mul_ps, coeff_natCast_ps]
  norm_num only
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
    have hu0 : u 0 = 1 := by simp [u]
    simp [f, U, hu0]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    simp only [f, U, V, coeff_negX, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    have h := two_mul_a_eq_u_succ k
    linarith

/-! ## Section 5: First-order ODE for `U(X)` via finite truncation -/

open PowerSeries in
/-- Argument `z = X * (1 - X) / (1 + X)` of the Euler series. -/
noncomputable def z : PowerSeries ℚ := X * r1

open PowerSeries in
lemma derivative_inv1pX : derivative ℚ inv1pX = -inv1pX ^ 2 := by
  have h := congrArg (derivative ℚ) one_add_X_mul_inv1pX
  rw [Derivation.leibniz, map_add, derivative_one, derivative_X, zero_add,
    smul_eq_mul, smul_eq_mul, mul_one] at h
  calc derivative ℚ inv1pX
      = inv1pX * ((1 + X) * derivative ℚ inv1pX) := by
        rw [← mul_assoc, mul_comm inv1pX, one_add_X_mul_inv1pX, one_mul]
    _ = inv1pX * (-inv1pX) := by
        have h' : (1 + X) * derivative ℚ inv1pX = -inv1pX := by linear_combination h
        rw [h']
    _ = -inv1pX ^ 2 := by ring

open PowerSeries in
lemma one_add_X_sq_mul_derivative_z :
    (1 + X) ^ 2 * derivative ℚ z = 1 - 2 * X - X ^ 2 := by
  unfold z r1
  rw [← mul_assoc, Derivation.leibniz, Derivation.leibniz,
    map_sub, derivative_one, derivative_X, derivative_inv1pX]
  simp only [smul_eq_mul]
  calc (1 + X) ^ 2 *
        (X * (1 - X) * -inv1pX ^ 2 + inv1pX * (X * (0 - 1) + (1 - X) * 1))
      = -X * (1 - X) * ((1 + X) * inv1pX) ^ 2 +
          (1 + X) * ((1 + X) * inv1pX) * (1 - 2 * X) := by ring
    _ = -X * (1 - X) * 1 ^ 2 + (1 + X) * 1 * (1 - 2 * X) := by rw [one_add_X_mul_inv1pX]
    _ = 1 - 2 * X - X ^ 2 := by ring

open PowerSeries in
lemma one_add_X_mul_z : (1 + X) * z = X * (1 - X) := by
  unfold z r1
  calc (1 + X) * (X * ((1 - X) * inv1pX))
      = X * (1 - X) * ((1 + X) * inv1pX) := by ring
    _ = X * (1 - X) := by rw [one_add_X_mul_inv1pX, mul_one]

open PowerSeries in
/-- Finite partial sum `U_trunc N = ∑_{m=0}^{N+1} m! z^m`. -/
noncomputable def U_trunc (N : ℕ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range (N + 2), (m.factorial : ℚ) • z ^ m

open PowerSeries in
lemma coeff_z_pow (m n : ℕ) :
    PowerSeries.coeff n (z ^ m) = if m ≤ n then PowerSeries.coeff (n - m) (r1 ^ m) else 0 := by
  have hz : z ^ m = X ^ m * r1 ^ m := by unfold z; rw [mul_pow]
  rw [hz]
  split_ifs with h
  · have hadd : n = (n - m) + m := by omega
    conv_lhs => rw [hadd]
    exact coeff_X_pow_mul_ps m (n - m) (r1 ^ m)
  · exact coeff_X_pow_mul_ps_of_lt (by omega) (r1 ^ m)

open PowerSeries in
lemma coeff_U_trunc_eq (N n : ℕ) (hn : n ≤ N + 1) :
    PowerSeries.coeff n (U_trunc N) = PowerSeries.coeff n U := by
  rw [U_trunc, map_sum]
  simp only [map_smul, smul_eq_mul, coeff_z_pow, U, PowerSeries.coeff_mk, u]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 2))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [hmle]
  · intro m _ hmnot
    have hgt : ¬ m ≤ n := by
      rw [Finset.mem_range] at hmnot; omega
    simp [hgt]

open PowerSeries in
lemma U_trunc_ode (N : ℕ) :
    z ^ 2 * derivative ℚ (U_trunc N) + (z - 1) * derivative ℚ z * U_trunc N + derivative ℚ z =
      ((N + 2).factorial : ℚ) • (derivative ℚ z * z ^ (N + 2)) := by
  have hderiv : z ^ 2 * derivative ℚ (U_trunc N) =
      derivative ℚ z * ∑ m ∈ Finset.range (N + 2), ((m * m.factorial : ℚ) • z ^ (m + 1)) := by
    rw [U_trunc, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.map_smul, PowerSeries.derivative_pow]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Algebra.mul_smul_comm]
      have hsmul : ((k + 1 : ℕ) : PowerSeries ℚ) * z ^ k * derivative ℚ z =
          ((k + 1 : ℕ) : ℚ) • (z ^ k * derivative ℚ z) := by
        rw [Algebra.smul_def]
        have : algebraMap ℚ (PowerSeries ℚ) ((k + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : PowerSeries ℚ) := by
          simp
        rw [this, mul_assoc]
      rw [hsmul, Algebra.mul_smul_comm, smul_smul]
      have hpow : z ^ 2 * (z ^ k * derivative ℚ z) = derivative ℚ z * z ^ (k + 1 + 1) := by ring
      rw [hpow]
      congr 1
      push_cast
      ring
  have hmul : z * derivative ℚ z * U_trunc N =
      derivative ℚ z * ∑ m ∈ Finset.range (N + 2), ((m.factorial : ℚ) • z ^ (m + 1)) := by
    rw [U_trunc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Algebra.mul_smul_comm]
    congr 1
    ring
  have hsum : (∑ m ∈ Finset.range (N + 2), ((m * m.factorial : ℚ) • z ^ (m + 1))) +
      (∑ m ∈ Finset.range (N + 2), ((m.factorial : ℚ) • z ^ (m + 1))) =
      U_trunc N - 1 + ((N + 2).factorial : ℚ) • z ^ (N + 2) := by
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ m ∈ Finset.range (N + 2),
        (m * m.factorial : ℚ) • z ^ (m + 1) + (m.factorial : ℚ) • z ^ (m + 1) =
          ((m + 1).factorial : ℚ) • z ^ (m + 1) := by
      intro m _
      rw [← add_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hcomb, Finset.sum_range_succ]
    have hu : U_trunc N = 1 + ∑ m ∈ Finset.range (N + 1), ((m + 1).factorial : ℚ) • z ^ (m + 1) := by
      unfold U_trunc
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hu]
    ring
  calc z ^ 2 * derivative ℚ (U_trunc N) + (z - 1) * derivative ℚ z * U_trunc N + derivative ℚ z
      = (z ^ 2 * derivative ℚ (U_trunc N) + z * derivative ℚ z * U_trunc N) -
          derivative ℚ z * (U_trunc N - 1) := by ring
    _ = derivative ℚ z * ((∑ m ∈ Finset.range (N + 2), ((m * m.factorial : ℚ) • z ^ (m + 1))) +
          (∑ m ∈ Finset.range (N + 2), ((m.factorial : ℚ) • z ^ (m + 1))) - (U_trunc N - 1)) := by
        rw [hderiv, hmul]; ring
    _ = derivative ℚ z * (((N + 2).factorial : ℚ) • z ^ (N + 2)) := by
        rw [hsum]; ring
    _ = ((N + 2).factorial : ℚ) • (derivative ℚ z * z ^ (N + 2)) := by
        rw [Algebra.mul_smul_comm]

open PowerSeries in
lemma coeff_mul_eq_of_coeff_eq {N : ℕ} {P g₁ g₂ : PowerSeries ℚ}
    (h : ∀ k ≤ N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    PowerSeries.coeff N (P * g₁) = PowerSeries.coeff N (P * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have hj : j ≤ N := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    omega
  rw [h j hj]

open PowerSeries in
/-- The exact 1st-order polynomial ODE satisfied by `U(X)`. -/
theorem U_ode :
    X ^ 2 * (1 - X) ^ 2 * (1 + X) * derivative ℚ U =
      (1 - 2 * X - X ^ 2) * (1 + X ^ 2) * U - (1 - 2 * X - X ^ 2) * (1 + X) := by
  ext N
  have h1 := congrArg (fun s => (1 + X) ^ 3 * s) (U_trunc_ode N)
  have hLHS : (1 + X) ^ 3 * (z ^ 2 * derivative ℚ (U_trunc N) +
        (z - 1) * derivative ℚ z * U_trunc N + derivative ℚ z) =
      X ^ 2 * (1 - X) ^ 2 * (1 + X) * derivative ℚ (U_trunc N) -
        (1 - 2 * X - X ^ 2) * (1 + X ^ 2) * U_trunc N + (1 - 2 * X - X ^ 2) * (1 + X) := by
    calc (1 + X) ^ 3 * (z ^ 2 * derivative ℚ (U_trunc N) +
            (z - 1) * derivative ℚ z * U_trunc N + derivative ℚ z)
        = (1 + X) * ((1 + X) * z) ^ 2 * derivative ℚ (U_trunc N) +
            ((1 + X) * z - (1 + X)) * ((1 + X) ^ 2 * derivative ℚ z) * U_trunc N +
            (1 + X) * ((1 + X) ^ 2 * derivative ℚ z) := by ring
      _ = (1 + X) * (X * (1 - X)) ^ 2 * derivative ℚ (U_trunc N) +
            (X * (1 - X) - (1 + X)) * (1 - 2 * X - X ^ 2) * U_trunc N +
            (1 + X) * (1 - 2 * X - X ^ 2) := by
          rw [one_add_X_mul_z, one_add_X_sq_mul_derivative_z]
      _ = X ^ 2 * (1 - X) ^ 2 * (1 + X) * derivative ℚ (U_trunc N) -
            (1 - 2 * X - X ^ 2) * (1 + X ^ 2) * U_trunc N +
            (1 - 2 * X - X ^ 2) * (1 + X) := by ring
  rw [hLHS] at h1
  have hcoeff := congrArg (PowerSeries.coeff N) h1
  have hRHS0 : PowerSeries.coeff N
      ((1 + X) ^ 3 * (((N + 2).factorial : ℚ) • (derivative ℚ z * z ^ (N + 2)))) = 0 := by
    have hz : z ^ (N + 2) = X ^ (N + 2) * r1 ^ (N + 2) := by unfold z; rw [mul_pow]
    rw [Algebra.mul_smul_comm, hz]
    have hfac : (1 + X) ^ 3 * (derivative ℚ z * (X ^ (N + 2) * r1 ^ (N + 2))) =
        X ^ (N + 2) * ((1 + X) ^ 3 * derivative ℚ z * r1 ^ (N + 2)) := by ring
    rw [hfac, map_smul, coeff_X_pow_mul_ps_of_lt (by omega : N < N + 2), smul_zero]
  rw [hRHS0] at hcoeff
  have hDU : ∀ k ≤ N, PowerSeries.coeff k (derivative ℚ (U_trunc N)) =
      PowerSeries.coeff k (derivative ℚ U) := by
    intro k hk
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      coeff_U_trunc_eq N (k + 1) (by omega)]
  have hU : ∀ k ≤ N, PowerSeries.coeff k (U_trunc N) = PowerSeries.coeff k U :=
    fun k hk => coeff_U_trunc_eq N k (by omega)
  simp only [map_add, map_sub] at hcoeff ⊢
  rw [coeff_mul_eq_of_coeff_eq hDU, coeff_mul_eq_of_coeff_eq hU] at hcoeff
  linarith

/-! ## Section 6: Part 1 — Order-8 degree-7 polynomial recurrence for `a n` -/

open PowerSeries in
lemma u_rec (n : ℕ) :
    u (n + 4) = ((n : ℚ) + 5) * u (n + 3) - ((n : ℚ) + 2) * u (n + 2) -
      ((n : ℚ) - 1) * u (n + 1) + ((n : ℚ) + 1) * u n := by
  have h := congrArg (PowerSeries.coeff (n + 4)) U_ode
  have hL : X ^ 2 * (1 - X) ^ 2 * (1 + X) * derivative ℚ U =
      X ^ 2 * derivative ℚ U - X ^ 3 * derivative ℚ U -
        X ^ 4 * derivative ℚ U + X ^ 5 * derivative ℚ U := by ring
  have hR : (1 - 2 * X - X ^ 2) * (1 + X ^ 2) * U - (1 - 2 * X - X ^ 2) * (1 + X) =
      U - ((2 : ℕ) : PowerSeries ℚ) * (X * U) - ((2 : ℕ) : PowerSeries ℚ) * (X ^ 3 * U) -
        X ^ 4 * U - (1 - X - ((3 : ℕ) : PowerSeries ℚ) * X ^ 2 - X ^ 3) := by
    push_cast; ring
  rw [hL, hR] at h
  simp only [map_add, map_sub, coeff_natCast_mul_ps] at h
  norm_num only at h
  have hX2D : PowerSeries.coeff (n + 4) (X ^ 2 * derivative ℚ U) = ((n : ℚ) + 3) * u (n + 3) := by
    have := coeff_X_pow_mul_ps 2 (n + 2) (derivative ℚ U)
    rw [show n + 2 + 2 = n + 4 by omega] at this
    rw [this, PowerSeries.coeff_derivative]
    simp only [U, PowerSeries.coeff_mk]
    push_cast; ring
  have hX3D : PowerSeries.coeff (n + 4) (X ^ 3 * derivative ℚ U) = ((n : ℚ) + 2) * u (n + 2) := by
    have := coeff_X_pow_mul_ps 3 (n + 1) (derivative ℚ U)
    rw [show n + 1 + 3 = n + 4 by omega] at this
    rw [this, PowerSeries.coeff_derivative]
    simp only [U, PowerSeries.coeff_mk]
    push_cast; ring
  have hX4D : PowerSeries.coeff (n + 4) (X ^ 4 * derivative ℚ U) = ((n : ℚ) + 1) * u (n + 1) := by
    have := coeff_X_pow_mul_ps 4 n (derivative ℚ U)
    rw [this, PowerSeries.coeff_derivative]
    simp only [U, PowerSeries.coeff_mk]
    ring
  have hX5D : PowerSeries.coeff (n + 4) (X ^ 5 * derivative ℚ U) = (n : ℚ) * u n := by
    cases n with
    | zero =>
      rw [coeff_X_pow_mul_ps_of_lt (by omega : 4 < 5)]
      simp
    | succ m =>
      have := coeff_X_pow_mul_ps 5 m (derivative ℚ U)
      rw [show m + 5 = m + 1 + 4 by omega] at this
      rw [this, PowerSeries.coeff_derivative]
      simp only [U, PowerSeries.coeff_mk]
      push_cast; ring
  have hX1U : PowerSeries.coeff (n + 4) (X * U) = u (n + 3) := by
    rw [PowerSeries.coeff_succ_X_mul]; simp [U]
  have hX3U : PowerSeries.coeff (n + 4) (X ^ 3 * U) = u (n + 1) := by
    have := coeff_X_pow_mul_ps 3 (n + 1) U
    rw [show n + 1 + 3 = n + 4 by omega] at this
    rw [this]; simp [U]
  have hX4U : PowerSeries.coeff (n + 4) (X ^ 4 * U) = u n := by
    rw [coeff_X_pow_mul_ps 4 n U]; simp [U]
  have h1 : PowerSeries.coeff (n + 4) (1 : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_one]; simp
  have hX : PowerSeries.coeff (n + 4) (X : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_X]; simp
  have hX2 : PowerSeries.coeff (n + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp
  have hX3 : PowerSeries.coeff (n + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp
  have hU0 : PowerSeries.coeff (n + 4) U = u (n + 4) := by simp [U]
  rw [hX2D, hX3D, hX4D, hX5D, hX1U, hX3U, hX4U, h1, hX, hX2, hX3, hU0] at h
  linarith

theorem part1 (n : ℕ) :
    (3 * (n : ℤ) ^ 5 + 80 * n ^ 4 + 763 * n ^ 3 + 3184 * n ^ 2 + 5915 * n + 4080) * a (n + 8)
    + (-3 * (n : ℤ) ^ 5 - 83 * n ^ 4 - 833 * n ^ 3 - 3663 * n ^ 2 - 6967 * n - 4465) * a (n + 7)
    + (-3 * (n : ℤ) ^ 7 - 122 * n ^ 6 - 2039 * n ^ 5 - 18038 * n ^ 4 - 90333 * n ^ 3
        - 252920 * n ^ 2 - 364438 * n - 211080) * a (n + 6)
    + (17 * (n : ℤ) ^ 5 + 445 * n ^ 4 + 4253 * n ^ 3 + 17161 * n ^ 2 + 24893 * n + 1765) * a (n + 5)
    + (9 * (n : ℤ) ^ 7 + 318 * n ^ 6 + 4409 * n ^ 5 + 30672 * n ^ 4 + 113879 * n ^ 3
        + 219268 * n ^ 2 + 186788 * n + 35600) * a (n + 4)
    + (-(n : ℤ) ^ 5 + 103 * n ^ 4 + 2125 * n ^ 3 + 14395 * n ^ 2 + 38283 * n + 32845) * a (n + 3)
    + (-9 * (n : ℤ) ^ 7 - 294 * n ^ 6 - 3677 * n ^ 5 - 22722 * n ^ 4 - 76591 * n ^ 3
        - 146304 * n ^ 2 - 157554 * n - 81720) * a (n + 2)
    - ((n : ℤ) + 1) * (13 * n ^ 4 + 388 * n ^ 3 + 3717 * n ^ 2 + 13424 * n + 16865) * a (n + 1)
    + (n : ℤ) * (n + 1) * (3 * n ^ 5 + 95 * n ^ 4 + 1113 * n ^ 3 + 5983 * n ^ 2 + 14907 * n
        + 14025) * a n = 0 := by
  suffices hQ :
      (3 * (n : ℚ) ^ 5 + 80 * n ^ 4 + 763 * n ^ 3 + 3184 * n ^ 2 + 5915 * n + 4080) * (a (n + 8) : ℚ)
      + (-3 * (n : ℚ) ^ 5 - 83 * n ^ 4 - 833 * n ^ 3 - 3663 * n ^ 2 - 6967 * n - 4465) * (a (n + 7) : ℚ)
      + (-3 * (n : ℚ) ^ 7 - 122 * n ^ 6 - 2039 * n ^ 5 - 18038 * n ^ 4 - 90333 * n ^ 3
          - 252920 * n ^ 2 - 364438 * n - 211080) * (a (n + 6) : ℚ)
      + (17 * (n : ℚ) ^ 5 + 445 * n ^ 4 + 4253 * n ^ 3 + 17161 * n ^ 2 + 24893 * n + 1765) * (a (n + 5) : ℚ)
      + (9 * (n : ℚ) ^ 7 + 318 * n ^ 6 + 4409 * n ^ 5 + 30672 * n ^ 4 + 113879 * n ^ 3
          + 219268 * n ^ 2 + 186788 * n + 35600) * (a (n + 4) : ℚ)
      + (-(n : ℚ) ^ 5 + 103 * n ^ 4 + 2125 * n ^ 3 + 14395 * n ^ 2 + 38283 * n + 32845) * (a (n + 3) : ℚ)
      + (-9 * (n : ℚ) ^ 7 - 294 * n ^ 6 - 3677 * n ^ 5 - 22722 * n ^ 4 - 76591 * n ^ 3
          - 146304 * n ^ 2 - 157554 * n - 81720) * (a (n + 2) : ℚ)
      - ((n : ℚ) + 1) * (13 * n ^ 4 + 388 * n ^ 3 + 3717 * n ^ 2 + 13424 * n + 16865) * (a (n + 1) : ℚ)
      + (n : ℚ) * (n + 1) * (3 * n ^ 5 + 95 * n ^ 4 + 1113 * n ^ 3 + 5983 * n ^ 2 + 14907 * n
          + 14025) * (a n : ℚ) = 0 by
    exact_mod_cast hQ
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hn : k + k = 2 * k := by omega
    rw [hn]
    have ha0 : (a (2 * k) : ℚ) = u (2 * k) := a_even k
    have ha1 : (a (2 * k + 1) : ℚ) = u (2 * k + 1) - u (2 * k) := a_odd k
    have ha2 : (a (2 * k + 2) : ℚ) = u (2 * k + 2) := by simpa [Nat.mul_add] using a_even (k + 1)
    have ha3 : (a (2 * k + 3) : ℚ) = u (2 * k + 3) - u (2 * k + 2) := by
      simpa [Nat.mul_add] using a_odd (k + 1)
    have ha4 : (a (2 * k + 4) : ℚ) = u (2 * k + 4) := by simpa [Nat.mul_add] using a_even (k + 2)
    have ha5 : (a (2 * k + 5) : ℚ) = u (2 * k + 5) - u (2 * k + 4) := by
      simpa [Nat.mul_add] using a_odd (k + 2)
    have ha6 : (a (2 * k + 6) : ℚ) = u (2 * k + 6) := by simpa [Nat.mul_add] using a_even (k + 3)
    have ha7 : (a (2 * k + 7) : ℚ) = u (2 * k + 7) - u (2 * k + 6) := by
      simpa [Nat.mul_add] using a_odd (k + 3)
    have ha8 : (a (2 * k + 8) : ℚ) = u (2 * k + 8) := by simpa [Nat.mul_add] using a_even (k + 4)
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
    have hu4 := u_rec (2 * k)
    have hu5 := u_rec (2 * k + 1)
    have hu6 := u_rec (2 * k + 2)
    have hu7 := u_rec (2 * k + 3)
    have hu8 := u_rec (2 * k + 4)
    rw [show 2 * k + 1 + 4 = 2 * k + 5 by omega, show 2 * k + 1 + 3 = 2 * k + 4 by omega,
      show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hu5
    rw [show 2 * k + 2 + 4 = 2 * k + 6 by omega, show 2 * k + 2 + 3 = 2 * k + 5 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hu6
    rw [show 2 * k + 3 + 4 = 2 * k + 7 by omega, show 2 * k + 3 + 3 = 2 * k + 6 by omega,
      show 2 * k + 3 + 2 = 2 * k + 5 by omega, show 2 * k + 3 + 1 = 2 * k + 4 by omega] at hu7
    rw [show 2 * k + 4 + 4 = 2 * k + 8 by omega, show 2 * k + 4 + 3 = 2 * k + 7 by omega,
      show 2 * k + 4 + 2 = 2 * k + 6 by omega, show 2 * k + 4 + 1 = 2 * k + 5 by omega] at hu8
    rw [hu8, hu7, hu6, hu5, hu4]
    push_cast
    ring
  · have ha0 : (a (2 * k + 1) : ℚ) = u (2 * k + 1) - u (2 * k) := a_odd k
    have ha1 : (a (2 * k + 1 + 1) : ℚ) = u (2 * k + 2) := by simpa [Nat.mul_add] using a_even (k + 1)
    have ha2 : (a (2 * k + 1 + 2) : ℚ) = u (2 * k + 3) - u (2 * k + 2) := by
      simpa [Nat.mul_add] using a_odd (k + 1)
    have ha3 : (a (2 * k + 1 + 3) : ℚ) = u (2 * k + 4) := by simpa [Nat.mul_add] using a_even (k + 2)
    have ha4 : (a (2 * k + 1 + 4) : ℚ) = u (2 * k + 5) - u (2 * k + 4) := by
      simpa [Nat.mul_add] using a_odd (k + 2)
    have ha5 : (a (2 * k + 1 + 5) : ℚ) = u (2 * k + 6) := by simpa [Nat.mul_add] using a_even (k + 3)
    have ha6 : (a (2 * k + 1 + 6) : ℚ) = u (2 * k + 7) - u (2 * k + 6) := by
      simpa [Nat.mul_add] using a_odd (k + 3)
    have ha7 : (a (2 * k + 1 + 7) : ℚ) = u (2 * k + 8) := by simpa [Nat.mul_add] using a_even (k + 4)
    have ha8 : (a (2 * k + 1 + 8) : ℚ) = u (2 * k + 9) - u (2 * k + 8) := by
      simpa [Nat.mul_add] using a_odd (k + 4)
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
    have hu4 := u_rec (2 * k)
    have hu5 := u_rec (2 * k + 1)
    have hu6 := u_rec (2 * k + 2)
    have hu7 := u_rec (2 * k + 3)
    have hu8 := u_rec (2 * k + 4)
    have hu9 := u_rec (2 * k + 5)
    rw [show 2 * k + 1 + 4 = 2 * k + 5 by omega, show 2 * k + 1 + 3 = 2 * k + 4 by omega,
      show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hu5
    rw [show 2 * k + 2 + 4 = 2 * k + 6 by omega, show 2 * k + 2 + 3 = 2 * k + 5 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hu6
    rw [show 2 * k + 3 + 4 = 2 * k + 7 by omega, show 2 * k + 3 + 3 = 2 * k + 6 by omega,
      show 2 * k + 3 + 2 = 2 * k + 5 by omega, show 2 * k + 3 + 1 = 2 * k + 4 by omega] at hu7
    rw [show 2 * k + 4 + 4 = 2 * k + 8 by omega, show 2 * k + 4 + 3 = 2 * k + 7 by omega,
      show 2 * k + 4 + 2 = 2 * k + 6 by omega, show 2 * k + 4 + 1 = 2 * k + 5 by omega] at hu8
    rw [show 2 * k + 5 + 4 = 2 * k + 9 by omega, show 2 * k + 5 + 3 = 2 * k + 8 by omega,
      show 2 * k + 5 + 2 = 2 * k + 7 by omega, show 2 * k + 5 + 1 = 2 * k + 6 by omega] at hu9
    rw [hu9, hu8, hu7, hu6, hu5, hu4]
    push_cast
    ring

/-! ## Section 7: Part 2 — Third-order differential equation for `f` -/

open PowerSeries in
private lemma derivative_negX (g : PowerSeries ℚ) :
    derivative ℚ (negX g) = -negX (derivative ℚ g) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_negX, map_neg, coeff_negX,
    PowerSeries.coeff_derivative, pow_succ]
  ring

open PowerSeries in
private lemma derivative_ofNat_ps (c : ℕ) : derivative ℚ (c : PowerSeries ℚ) = 0 :=
  derivative_natCast_ps c

open PowerSeries in
private lemma derivative_two_ps : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  rw [show (2 : PowerSeries ℚ) = ((2 : ℕ) : PowerSeries ℚ) by norm_num]
  exact derivative_natCast_ps 2

open PowerSeries in
private lemma derivative_two_mul_ps (g : PowerSeries ℚ) :
    derivative ℚ (2 * g) = 2 * derivative ℚ g := by
  rw [Derivation.leibniz, derivative_two_ps]
  simp [smul_eq_mul]

open PowerSeries in
private lemma derivative_monom_ps (c : ℕ) (k : ℕ) :
    derivative ℚ ((c : PowerSeries ℚ) * X ^ k) = (c : PowerSeries ℚ) * (k : PowerSeries ℚ) * X ^ (k - 1) := by
  rw [derivative_natCast_mul_ps, PowerSeries.derivative_pow, derivative_X]
  ring

open PowerSeries in
private lemma deriv_Q_poly :
    derivative ℚ (X ^ 2 * (1 - X) ^ 2 * (1 + X) : PowerSeries ℚ) =
      2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4 := by
  have h : (X ^ 2 * (1 - X) ^ 2 * (1 + X) : PowerSeries ℚ) =
      X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 := by ring
  rw [h, map_add, map_sub, map_sub, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
    PowerSeries.derivative_pow, PowerSeries.derivative_pow, PowerSeries.derivative_X]
  ring

open PowerSeries in
private lemma U_ode2 :
    (X ^ 2 * (1 - X) ^ 2 * (1 + X)) ^ 2 * derivative ℚ (derivative ℚ U) =
      (1 - 6 * X + 9 * X ^ 2 - 4 * X ^ 3 - 7 * X ^ 4 + 10 * X ^ 5 + 3 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8) * U +
      (-1 + 5 * X - 3 * X ^ 2 - 5 * X ^ 3 + 9 * X ^ 4 - 5 * X ^ 5 - 13 * X ^ 6 - 3 * X ^ 7) := by
  set Qp : PowerSeries ℚ := X ^ 2 * (1 - X) ^ 2 * (1 + X)
  set Ap : PowerSeries ℚ := (1 - 2 * X - X ^ 2) * (1 + X ^ 2)
  set Bp : PowerSeries ℚ := -(1 - 2 * X - X ^ 2) * (1 + X)
  have h1 : Qp * derivative ℚ U = Ap * U + Bp := by
    change X ^ 2 * (1 - X) ^ 2 * (1 + X) * derivative ℚ U = _
    rw [U_ode]; ring
  have hAp : derivative ℚ Ap = -2 - 6 * X ^ 2 - 4 * X ^ 3 := by
    have : Ap = 1 - ((2 : ℕ) : PowerSeries ℚ) * X ^ 1 -
        ((2 : ℕ) : PowerSeries ℚ) * X ^ 3 - ((1 : ℕ) : PowerSeries ℚ) * X ^ 4 := by
      unfold Ap; push_cast; ring
    rw [this, map_sub, map_sub, map_sub, derivative_one,
      derivative_monom_ps, derivative_monom_ps, derivative_monom_ps]
    push_cast; ring
  have hBp : derivative ℚ Bp = 1 + 6 * X + 3 * X ^ 2 := by
    have : Bp = -1 + ((1 : ℕ) : PowerSeries ℚ) * X ^ 1 +
        ((3 : ℕ) : PowerSeries ℚ) * X ^ 2 + ((1 : ℕ) : PowerSeries ℚ) * X ^ 3 := by
      unfold Bp; push_cast; ring
    rw [this, map_add, map_add, map_add, map_neg, derivative_one,
      derivative_monom_ps, derivative_monom_ps, derivative_monom_ps]
    push_cast; ring
  have hd := congrArg (derivative ℚ) h1
  rw [(derivative ℚ).leibniz Qp (derivative ℚ U), map_add, (derivative ℚ).leibniz Ap U,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, deriv_Q_poly, hAp, hBp] at hd
  linear_combination Qp * hd + (Ap - (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4)) * h1

open PowerSeries in
private lemma U_ode3 :
    (X ^ 2 * (1 - X) ^ 2 * (1 + X)) ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ U)) =
      (1 - 12 * X + 45 * X ^ 2 - 64 * X ^ 3 + 108 * X ^ 5 - 114 * X ^ 6 + 36 * X ^ 7 +
        69 * X ^ 8 - 64 * X ^ 9 - 27 * X ^ 10 - 36 * X ^ 11 - 6 * X ^ 12) * U +
      (-1 + 11 * X - 33 * X ^ 2 + 19 * X ^ 3 + 62 * X ^ 4 - 98 * X ^ 5 - 6 * X ^ 6 +
        58 * X ^ 7 - 53 * X ^ 8 + 31 * X ^ 9 + 63 * X ^ 10 + 11 * X ^ 11) := by
  set Qp : PowerSeries ℚ := X ^ 2 * (1 - X) ^ 2 * (1 + X)
  set A2p : PowerSeries ℚ :=
    1 - 6 * X + 9 * X ^ 2 - 4 * X ^ 3 - 7 * X ^ 4 + 10 * X ^ 5 + 3 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8
  set B2p : PowerSeries ℚ :=
    -1 + 5 * X - 3 * X ^ 2 - 5 * X ^ 3 + 9 * X ^ 4 - 5 * X ^ 5 - 13 * X ^ 6 - 3 * X ^ 7
  have h1 : Qp * derivative ℚ U =
      (1 - 2 * X - X ^ 2) * (1 + X ^ 2) * U - (1 - 2 * X - X ^ 2) * (1 + X) := U_ode
  have h2 : Qp ^ 2 * derivative ℚ (derivative ℚ U) = A2p * U + B2p := U_ode2
  have hQp2 : derivative ℚ (Qp ^ 2) = 2 * Qp * (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4) := by
    rw [PowerSeries.derivative_pow, deriv_Q_poly]; ring
  have hA2p : derivative ℚ A2p =
      -6 + 18 * X - 12 * X ^ 2 - 28 * X ^ 3 + 50 * X ^ 4 + 18 * X ^ 5 + 56 * X ^ 6 + 16 * X ^ 7 := by
    have heq : A2p = 1 - ((6 : ℕ) : PowerSeries ℚ) * X ^ 1 + ((9 : ℕ) : PowerSeries ℚ) * X ^ 2 -
        ((4 : ℕ) : PowerSeries ℚ) * X ^ 3 - ((7 : ℕ) : PowerSeries ℚ) * X ^ 4 +
        ((10 : ℕ) : PowerSeries ℚ) * X ^ 5 + ((3 : ℕ) : PowerSeries ℚ) * X ^ 6 +
        ((8 : ℕ) : PowerSeries ℚ) * X ^ 7 + ((2 : ℕ) : PowerSeries ℚ) * X ^ 8 := by
      unfold A2p; push_cast; ring
    rw [heq]
    simp only [map_add, map_sub, derivative_one, derivative_monom_ps]
    push_cast; ring
  have hB2p : derivative ℚ B2p =
      5 - 6 * X - 15 * X ^ 2 + 36 * X ^ 3 - 25 * X ^ 4 - 78 * X ^ 5 - 21 * X ^ 6 := by
    have heq : B2p = -1 + ((5 : ℕ) : PowerSeries ℚ) * X ^ 1 - ((3 : ℕ) : PowerSeries ℚ) * X ^ 2 -
        ((5 : ℕ) : PowerSeries ℚ) * X ^ 3 + ((9 : ℕ) : PowerSeries ℚ) * X ^ 4 -
        ((5 : ℕ) : PowerSeries ℚ) * X ^ 5 - ((13 : ℕ) : PowerSeries ℚ) * X ^ 6 -
        ((3 : ℕ) : PowerSeries ℚ) * X ^ 7 := by
      unfold B2p; push_cast; ring
    rw [heq]
    simp only [map_add, map_sub, map_neg, derivative_one, derivative_monom_ps]
    push_cast; ring
  have hd := congrArg (derivative ℚ) h2
  rw [(derivative ℚ).leibniz (Qp ^ 2) (derivative ℚ (derivative ℚ U)), map_add,
    (derivative ℚ).leibniz A2p U, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hQp2, hA2p, hB2p] at hd
  linear_combination Qp * hd + A2p * h1 -
    2 * (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 5 * X ^ 4) * h2

open PowerSeries in
private lemma V_ode1 :
    X ^ 2 * (1 + X) ^ 2 * (1 - X) * derivative ℚ V =
      -(1 + 2 * X - X ^ 2) * (1 + X ^ 2) * V + (1 + 2 * X - X ^ 2) * (1 - X) := by
  have h := congrArg negX U_ode
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, negX_X] at h
  have hdV : negX (derivative ℚ U) = -derivative ℚ V := by
    unfold V; rw [derivative_negX, neg_neg]
  rw [hdV, show negX U = V from rfl] at h
  linear_combination -h

open PowerSeries in
private lemma V_ode2 :
    (X ^ 2 * (1 + X) ^ 2 * (1 - X)) ^ 2 * derivative ℚ (derivative ℚ V) =
      (1 + 6 * X + 9 * X ^ 2 + 4 * X ^ 3 - 7 * X ^ 4 - 10 * X ^ 5 + 3 * X ^ 6 - 8 * X ^ 7 + 2 * X ^ 8) * V +
      (-1 - 5 * X - 3 * X ^ 2 + 5 * X ^ 3 + 9 * X ^ 4 + 5 * X ^ 5 - 13 * X ^ 6 + 3 * X ^ 7) := by
  have h := congrArg negX U_ode2
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_ofNat, negX_X] at h
  have hd2V : negX (derivative ℚ (derivative ℚ U)) = derivative ℚ (derivative ℚ V) := by
    unfold V; rw [derivative_negX, map_neg, derivative_negX, neg_neg]
  rw [hd2V, show negX U = V from rfl] at h
  linear_combination h

open PowerSeries in
private lemma V_ode3 :
    (X ^ 2 * (1 + X) ^ 2 * (1 - X)) ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ V)) =
      -(1 + 12 * X + 45 * X ^ 2 + 64 * X ^ 3 - 108 * X ^ 5 - 114 * X ^ 6 - 36 * X ^ 7 +
        69 * X ^ 8 + 64 * X ^ 9 - 27 * X ^ 10 + 36 * X ^ 11 - 6 * X ^ 12) * V -
      (-1 - 11 * X - 33 * X ^ 2 - 19 * X ^ 3 + 62 * X ^ 4 + 98 * X ^ 5 - 6 * X ^ 6 -
        58 * X ^ 7 - 53 * X ^ 8 - 31 * X ^ 9 + 63 * X ^ 10 - 11 * X ^ 11) := by
  have h := congrArg negX U_ode3
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_ofNat, negX_X] at h
  have hd3V : negX (derivative ℚ (derivative ℚ (derivative ℚ U))) =
      -derivative ℚ (derivative ℚ (derivative ℚ V)) := by
    unfold V
    rw [derivative_negX, map_neg, derivative_negX, neg_neg, derivative_negX, neg_neg]
  rw [hd3V, show negX U = V from rfl] at h
  linear_combination -h

open PowerSeries in
private lemma ode_U_part :
    X * (1 - X) ^ 3 * (1 + X) *
      (P3 * derivative ℚ (derivative ℚ (derivative ℚ ((2 - X) * U)))
      + P2 * derivative ℚ (derivative ℚ ((2 - X) * U))
      + P1 * derivative ℚ ((2 - X) * U)
      + P0 * ((2 - X) * U)) =
    -8 * X - 23 * X ^ 2 + 49 * X ^ 3 + 461 * X ^ 4 - 633 * X ^ 5 - 1780 * X ^ 6 +
      3298 * X ^ 7 + 876 * X ^ 8 - 4950 * X ^ 9 + 3254 * X ^ 10 + 580 * X ^ 11 -
      2690 * X ^ 12 + 1976 * X ^ 13 - 244 * X ^ 14 - 50 * X ^ 15 - 52 * X ^ 16 -
      226 * X ^ 17 + 201 * X ^ 18 - 37 * X ^ 19 - 3 * X ^ 20 + X ^ 21 := by
  have hd1 : derivative ℚ ((2 - X) * U) = -U + (2 - X) * derivative ℚ U := by
    rw [Derivation.leibniz, map_sub, derivative_two_ps, derivative_X]
    simp [smul_eq_mul]; ring
  have hd2 : derivative ℚ (derivative ℚ ((2 - X) * U)) =
      -2 * derivative ℚ U + (2 - X) * derivative ℚ (derivative ℚ U) := by
    rw [hd1, map_add, map_neg, Derivation.leibniz, map_sub, derivative_two_ps, derivative_X]
    simp [smul_eq_mul]; ring
  have hd3 : derivative ℚ (derivative ℚ (derivative ℚ ((2 - X) * U))) =
      -3 * derivative ℚ (derivative ℚ U) + (2 - X) * derivative ℚ (derivative ℚ (derivative ℚ U)) := by
    rw [hd2, map_add, (derivative ℚ).leibniz (-2), (derivative ℚ).leibniz (2 - X),
      map_neg, map_sub, derivative_two_ps, derivative_X]
    simp [smul_eq_mul]; ring
  rw [hd3, hd2, hd1]
  set p3 : PowerSeries ℚ := X ^ 8 - 2 * X ^ 7 - 12 * X ^ 6 + 28 * X ^ 5 - 10 * X ^ 4 -
    22 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1
  set p2 : PowerSeries ℚ := 5 * X ^ 12 - 12 * X ^ 11 - 76 * X ^ 10 + 212 * X ^ 9 -
    143 * X ^ 8 - 156 * X ^ 7 + 80 * X ^ 6 + 36 * X ^ 5 + 7 * X ^ 4 - 24 * X ^ 3 -
    4 * X ^ 2 + 8 * X + 3
  set p1 : PowerSeries ℚ := 4 * X ^ 14 - 9 * X ^ 13 - 95 * X ^ 12 + 342 * X ^ 11 -
    288 * X ^ 10 - 29 * X ^ 9 - 75 * X ^ 8 - 336 * X ^ 7 + 252 * X ^ 6 + 121 * X ^ 5 -
    53 * X ^ 4 + 10 * X ^ 3 - 3 * X - 1
  set Qp : PowerSeries ℚ := X ^ 2 * (1 - X) ^ 2 * (1 + X)
  have hP3 : X * (1 - X) ^ 3 * (1 + X) * P3 = -(1 + X) * p3 * Qp ^ 3 := by
    unfold P3 p3 Qp; ring
  have hP2 : X * (1 - X) ^ 3 * (1 + X) * P2 = -X * p2 * Qp ^ 2 := by
    unfold P2 p2 Qp; ring
  have hP1 : X * (1 - X) ^ 3 * (1 + X) * P1 = -(1 - X) ^ 2 * (1 + X) * p1 * Qp := by
    unfold P1 p1 Qp; ring
  have hre : X * (1 - X) ^ 3 * (1 + X) *
      (P3 * (-3 * derivative ℚ (derivative ℚ U) + (2 - X) * derivative ℚ (derivative ℚ (derivative ℚ U)))
      + P2 * (-2 * derivative ℚ U + (2 - X) * derivative ℚ (derivative ℚ U))
      + P1 * (-U + (2 - X) * derivative ℚ U)
      + P0 * ((2 - X) * U)) =
    -(1 + X) * p3 * (-3 * Qp * (Qp ^ 2 * derivative ℚ (derivative ℚ U)) +
        (2 - X) * (Qp ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ U))))
    - X * p2 * (-2 * Qp * (Qp * derivative ℚ U) +
        (2 - X) * (Qp ^ 2 * derivative ℚ (derivative ℚ U)))
    - (1 - X) ^ 2 * (1 + X) * p1 * (-Qp * U + (2 - X) * (Qp * derivative ℚ U))
    + X * (1 - X) ^ 3 * (1 + X) * P0 * (2 - X) * U := by
    linear_combination
      (-3 * derivative ℚ (derivative ℚ U) + (2 - X) * derivative ℚ (derivative ℚ (derivative ℚ U))) * hP3 +
      (-2 * derivative ℚ U + (2 - X) * derivative ℚ (derivative ℚ U)) * hP2 +
      (-U + (2 - X) * derivative ℚ U) * hP1
  rw [hre, U_ode3, U_ode2, U_ode]
  unfold p3 p2 p1 P0 Qp
  ring

open PowerSeries in
private lemma ode_V_part :
    X * (1 + X) ^ 3 * (1 - X) *
      (P3 * derivative ℚ (derivative ℚ (derivative ℚ (-X * V)))
      + P2 * derivative ℚ (derivative ℚ (-X * V))
      + P1 * derivative ℚ (-X * V)
      + P0 * (-X * V)) =
    3 * X ^ 2 + 19 * X ^ 3 + 23 * X ^ 4 - 223 * X ^ 5 - 372 * X ^ 6 + 1014 * X ^ 7 +
      1292 * X ^ 8 - 2578 * X ^ 9 - 2150 * X ^ 10 + 3772 * X ^ 11 + 2146 * X ^ 12 -
      2880 * X ^ 13 - 1188 * X ^ 14 + 1050 * X ^ 15 + 252 * X ^ 16 - 206 * X ^ 17 -
      5 * X ^ 18 + 33 * X ^ 19 - X ^ 20 - X ^ 21 := by
  have hd1 : derivative ℚ (-X * V) = -V - X * derivative ℚ V := by
    rw [Derivation.leibniz, map_neg, derivative_X]
    simp [smul_eq_mul]; ring
  have hd2 : derivative ℚ (derivative ℚ (-X * V)) =
      -2 * derivative ℚ V - X * derivative ℚ (derivative ℚ V) := by
    rw [hd1, map_sub, map_neg, Derivation.leibniz, derivative_X]
    simp [smul_eq_mul]; ring
  have hd3 : derivative ℚ (derivative ℚ (derivative ℚ (-X * V))) =
      -3 * derivative ℚ (derivative ℚ V) - X * derivative ℚ (derivative ℚ (derivative ℚ V)) := by
    rw [hd2, map_sub, (derivative ℚ).leibniz (-2), (derivative ℚ).leibniz X,
      map_neg, derivative_two_ps, derivative_X]
    simp [smul_eq_mul]; ring
  rw [hd3, hd2, hd1]
  set p3 : PowerSeries ℚ := X ^ 8 - 2 * X ^ 7 - 12 * X ^ 6 + 28 * X ^ 5 - 10 * X ^ 4 -
    22 * X ^ 3 + 4 * X ^ 2 + 4 * X + 1
  set p2 : PowerSeries ℚ := 5 * X ^ 12 - 12 * X ^ 11 - 76 * X ^ 10 + 212 * X ^ 9 -
    143 * X ^ 8 - 156 * X ^ 7 + 80 * X ^ 6 + 36 * X ^ 5 + 7 * X ^ 4 - 24 * X ^ 3 -
    4 * X ^ 2 + 8 * X + 3
  set p1 : PowerSeries ℚ := 4 * X ^ 14 - 9 * X ^ 13 - 95 * X ^ 12 + 342 * X ^ 11 -
    288 * X ^ 10 - 29 * X ^ 9 - 75 * X ^ 8 - 336 * X ^ 7 + 252 * X ^ 6 + 121 * X ^ 5 -
    53 * X ^ 4 + 10 * X ^ 3 - 3 * X - 1
  set Qm : PowerSeries ℚ := X ^ 2 * (1 + X) ^ 2 * (1 - X)
  have hP3 : X * (1 + X) ^ 3 * (1 - X) * P3 = -(1 - X) * p3 * Qm ^ 3 := by
    unfold P3 p3 Qm; ring
  have hP2 : X * (1 + X) ^ 3 * (1 - X) * P2 = -X * p2 * Qm ^ 2 := by
    unfold P2 p2 Qm; ring
  have hP1 : X * (1 + X) ^ 3 * (1 - X) * P1 = -(1 + X) ^ 2 * (1 - X) * p1 * Qm := by
    unfold P1 p1 Qm; ring
  have hre : X * (1 + X) ^ 3 * (1 - X) *
      (P3 * (-3 * derivative ℚ (derivative ℚ V) - X * derivative ℚ (derivative ℚ (derivative ℚ V)))
      + P2 * (-2 * derivative ℚ V - X * derivative ℚ (derivative ℚ V))
      + P1 * (-V - X * derivative ℚ V)
      + P0 * (-X * V)) =
    -(1 - X) * p3 * (-3 * Qm * (Qm ^ 2 * derivative ℚ (derivative ℚ V)) -
        X * (Qm ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ V))))
    - X * p2 * (-2 * Qm * (Qm * derivative ℚ V) -
        X * (Qm ^ 2 * derivative ℚ (derivative ℚ V)))
    - (1 + X) ^ 2 * (1 - X) * p1 * (-Qm * V - X * (Qm * derivative ℚ V))
    + X * (1 + X) ^ 3 * (1 - X) * P0 * (-X) * V := by
    linear_combination
      (-3 * derivative ℚ (derivative ℚ V) - X * derivative ℚ (derivative ℚ (derivative ℚ V))) * hP3 +
      (-2 * derivative ℚ V - X * derivative ℚ (derivative ℚ V)) * hP2 +
      (-V - X * derivative ℚ V) * hP1
  rw [hre, V_ode3, V_ode2, V_ode1]
  unfold p3 p2 p1 P0 Qm
  ring

open PowerSeries in
theorem part2 :
    P3 * derivative ℚ (derivative ℚ (derivative ℚ f)) + P2 * derivative ℚ (derivative ℚ f)
      + P1 * derivative ℚ f + P0 * f = 0 := by
  set L : PowerSeries ℚ :=
    P3 * derivative ℚ (derivative ℚ (derivative ℚ f)) + P2 * derivative ℚ (derivative ℚ f) +
      P1 * derivative ℚ f + P0 * f
  have h2f : 2 * f = (2 - X) * U + (-X * V) - 2 := by
    rw [two_mul_f]; ring
  have hd1 : 2 * derivative ℚ f =
      derivative ℚ ((2 - X) * U) + derivative ℚ (-X * V) := by
    have h := congrArg (derivative ℚ) h2f
    rw [derivative_two_mul_ps, map_sub, map_add, derivative_two_ps, sub_zero] at h
    exact h
  have hd2 : 2 * derivative ℚ (derivative ℚ f) =
      derivative ℚ (derivative ℚ ((2 - X) * U)) + derivative ℚ (derivative ℚ (-X * V)) := by
    have h := congrArg (derivative ℚ) hd1
    rw [derivative_two_mul_ps, map_add] at h
    exact h
  have hd3 : 2 * derivative ℚ (derivative ℚ (derivative ℚ f)) =
      derivative ℚ (derivative ℚ (derivative ℚ ((2 - X) * U))) +
        derivative ℚ (derivative ℚ (derivative ℚ (-X * V))) := by
    have h := congrArg (derivative ℚ) hd2
    rw [derivative_two_mul_ps, map_add] at h
    exact h
  have h2L : 2 * L =
      (P3 * derivative ℚ (derivative ℚ (derivative ℚ ((2 - X) * U)))
        + P2 * derivative ℚ (derivative ℚ ((2 - X) * U))
        + P1 * derivative ℚ ((2 - X) * U)
        + P0 * ((2 - X) * U)) +
      (P3 * derivative ℚ (derivative ℚ (derivative ℚ (-X * V)))
        + P2 * derivative ℚ (derivative ℚ (-X * V))
        + P1 * derivative ℚ (-X * V)
        + P0 * (-X * V)) - 2 * P0 := by
    unfold L
    linear_combination P3 * hd3 + P2 * hd2 + P1 * hd1 + P0 * h2f
  have hmul : X * (1 - X) ^ 3 * (1 + X) ^ 3 * (2 * L) = 0 := by
    have hsplit : X * (1 - X) ^ 3 * (1 + X) ^ 3 * (2 * L) =
        (1 + X) ^ 2 * (X * (1 - X) ^ 3 * (1 + X) *
          (P3 * derivative ℚ (derivative ℚ (derivative ℚ ((2 - X) * U)))
            + P2 * derivative ℚ (derivative ℚ ((2 - X) * U))
            + P1 * derivative ℚ ((2 - X) * U)
            + P0 * ((2 - X) * U))) +
        (1 - X) ^ 2 * (X * (1 + X) ^ 3 * (1 - X) *
          (P3 * derivative ℚ (derivative ℚ (derivative ℚ (-X * V)))
            + P2 * derivative ℚ (derivative ℚ (-X * V))
            + P1 * derivative ℚ (-X * V)
            + P0 * (-X * V))) -
        2 * (X * (1 - X) ^ 3 * (1 + X) ^ 3 * P0) := by
      rw [h2L]; ring
    rw [hsplit, ode_U_part, ode_V_part]
    unfold P0
    ring
  have hXL : X * L = 0 := by
    calc X * L
        = PowerSeries.C (1 / 2 : ℚ) * (inv1pX * inv1mX) ^ 3 *
            (X * (1 - X) ^ 3 * (1 + X) ^ 3 * (2 * L)) := by
          have h2 : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
            rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from
              (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2).symm, ← map_mul]
            norm_num
          have hinv : (inv1pX * inv1mX) ^ 3 * ((1 - X) ^ 3 * (1 + X) ^ 3) = 1 := by
            calc (inv1pX * inv1mX) ^ 3 * ((1 - X) ^ 3 * (1 + X) ^ 3)
                = ((1 + X) * inv1pX) ^ 3 * ((1 - X) * inv1mX) ^ 3 := by ring
              _ = 1 ^ 3 * 1 ^ 3 := by rw [one_add_X_mul_inv1pX, one_sub_X_mul_inv1mX]
              _ = 1 := by ring
          calc X * L = 1 * 1 * (X * L) := by ring
            _ = (PowerSeries.C (1 / 2 : ℚ) * 2) *
                  ((inv1pX * inv1mX) ^ 3 * ((1 - X) ^ 3 * (1 + X) ^ 3)) * (X * L) := by
                rw [h2, hinv]
            _ = PowerSeries.C (1 / 2 : ℚ) * (inv1pX * inv1mX) ^ 3 *
                  (X * (1 - X) ^ 3 * (1 + X) ^ 3 * (2 * L)) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) hXL
  rw [PowerSeries.coeff_succ_X_mul, map_zero] at this
  exact this

end OMA.A098926Proof

open OMA.A098926Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a098926.main :=
  ⟨part1, part2⟩
