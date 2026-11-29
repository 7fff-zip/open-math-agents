import OMAStatements.S_oeis_a227604

namespace OMA_oeis_a227604_Proof

open OMA.S_oeis_a227604
open scoped Nat

-- Part 1: Bijection between monotone tuples `Fin n → ℕ` (≤ 7) and 7-row ballot sequences.

private def countGt (n : ℕ) (p : Fin n → ℕ) (r : Fin 7) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (r : ℕ) < p i).card

private def ballotPaths : ℕ → (Fin 7 → ℕ) → ℕ
  | 0, d => if d = (fun _ => 0) then 1 else 0
  | k + 1, d => ∑ s : Fin 7,
      if 1 ≤ d s ∧ (∀ a b : Fin 7, a ≤ b →
          Function.update d s (d s - 1) b ≤ Function.update d s (d s - 1) a)
      then ballotPaths k (Function.update d s (d s - 1)) else 0

private lemma downward_closed_card {n : ℕ} (T : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ T → a ∈ T) (j : Fin n) :
    j ∈ T ↔ (j : ℕ) < T.card := by
  have hsub : T ⊆ Finset.univ.filter fun k : Fin n => (k : ℕ) < T.card := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    have hle : Finset.univ.filter (fun a : Fin n => a ≤ k) ⊆ T := fun a ha =>
      hdown a k (Finset.mem_filter.mp ha).2 hk
    have hcard : (Finset.univ.filter fun a : Fin n => a ≤ k).card = (k : ℕ) + 1 := by
      have heq : (Finset.univ.filter fun a : Fin n => a ≤ k) =
          Finset.Iic k := by ext a; simp
      rw [heq, Fin.card_Iic]
    have hc := Finset.card_le_card hle
    omega
  have hcard_rhs : (Finset.univ.filter fun k : Fin n => (k : ℕ) < T.card).card ≤ T.card := by
    have hinj : Function.Injective (fun k : {k : Fin n // (k : ℕ) < T.card} =>
        (⟨k.1.1, k.2⟩ : Fin T.card)) := by
      intro a b hab
      ext
      simpa [Fin.ext_iff] using hab
    calc (Finset.univ.filter fun k : Fin n => (k : ℕ) < T.card).card
        = Fintype.card {k : Fin n // (k : ℕ) < T.card} := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (Fin T.card) := Fintype.card_le_of_injective _ hinj
      _ = T.card := Fintype.card_fin _
  have heq := Finset.eq_of_subset_of_card_le hsub hcard_rhs
  conv_lhs => rw [heq, Finset.mem_filter]
  simp

private lemma countGt_mem_iff {n : ℕ} {p : Fin n → ℕ} (hp : Monotone p) (s : Fin 7) (j : Fin n) :
    (s : ℕ) < p j ↔ n - countGt n p s ≤ (j : ℕ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => (s : ℕ) < p k
  have hdown : ∀ a b : Fin n, a ≤ b → b ∈ Sᶜ → a ∈ Sᶜ := by
    intro a b hab hb
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, S] at hb ⊢
    exact (hp hab).trans hb
  have hcard : Sᶜ.card = n - countGt n p s := by
    rw [Finset.card_compl, Fintype.card_fin]
    rfl
  have hiff := downward_closed_card Sᶜ hdown j
  rw [hcard] at hiff
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, S] at hiff
  omega

private lemma countGt_antitone {n : ℕ} {p : Fin n → ℕ} (a b : Fin 7) (hab : a ≤ b) :
    countGt n p b ≤ countGt n p a := by
  refine Finset.card_le_card ?_
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ i, lt_of_le_of_lt hab hi.2⟩

private lemma countGt_zero_iff {n : ℕ} (p : Fin n → ℕ) :
    countGt n p = (fun _ => 0) ↔ p = (fun _ => 0) := by
  constructor
  · intro h
    funext i
    have h0 : countGt n p 0 = 0 := congrFun h 0
    unfold countGt at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hnot := h0 (Finset.mem_univ i)
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, not_lt, Nat.le_zero] at hnot
    exact hnot
  · rintro rfl
    funext r
    simp [countGt]

private lemma countGt_update {n : ℕ} {p : Fin n → ℕ} {i : Fin n} (hpi : 1 ≤ p i)
    (hp7 : p i ≤ 7) :
    let s : Fin 7 := ⟨p i - 1, by omega⟩
    countGt n (Function.update p i (p i - 1)) =
      Function.update (countGt n p) s (countGt n p s - 1) := by
  intro s
  funext r
  by_cases hrs : r = s
  · subst hrs
    rw [Function.update_self]
    unfold countGt
    have himem : i ∈ Finset.univ.filter (fun j : Fin n => (s : ℕ) < p j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, by dsimp [s]; omega⟩
    have hsub : Finset.univ.filter (fun j : Fin n => (s : ℕ) < Function.update p i (p i - 1) j) =
        (Finset.univ.filter (fun j : Fin n => (s : ℕ) < p j)).erase i := by
      ext j
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
      by_cases hji : j = i
      · subst hji
        simp [s]
      · simp [hji, Function.update_of_ne]
    rw [hsub, Finset.card_erase_of_mem himem]
  · rw [Function.update_of_ne hrs]
    unfold countGt
    congr 1
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hji : j = i
    · subst hji
      simp only [Finset.mem_univ, true_and, Function.update_self]
      have hne : (r : ℕ) ≠ p j - 1 := fun h => hrs (Fin.ext h)
      omega
    · simp [hji, Function.update_of_ne]

private lemma paths_eq_ballotPaths :
    ∀ k n : ℕ, ∀ p : Fin n → ℕ, Monotone p → (∀ i, p i ≤ 7) →
      paths n k p = ballotPaths k (countGt n p)
  | 0, n, p, _, _ => by
      simp only [paths, ballotPaths, countGt_zero_iff]
  | k + 1, n, p, hp, hp7 => by
      rw [paths, ballotPaths]
      let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
        1 ≤ p i ∧ ∀ a b : Fin n, a ≤ b →
          Function.update p i (p i - 1) a ≤ Function.update p i (p i - 1) b
      let S2 : Finset (Fin 7) := Finset.univ.filter fun s : Fin 7 =>
        1 ≤ countGt n p s ∧ ∀ a b : Fin 7, a ≤ b →
          Function.update (countGt n p) s (countGt n p s - 1) b ≤
            Function.update (countGt n p) s (countGt n p s - 1) a
      have hlhs : ∑ i : Fin n,
          (if 1 ≤ p i ∧ (∀ a b : Fin n, a ≤ b →
              Function.update p i (p i - 1) a ≤ Function.update p i (p i - 1) b)
            then paths n k (Function.update p i (p i - 1)) else 0) =
          ∑ i ∈ S1, paths n k (Function.update p i (p i - 1)) := by
        rw [Finset.sum_filter]
      have hrhs : ∑ s : Fin 7,
          (if 1 ≤ countGt n p s ∧ (∀ a b : Fin 7, a ≤ b →
              Function.update (countGt n p) s (countGt n p s - 1) b ≤
                Function.update (countGt n p) s (countGt n p s - 1) a)
            then ballotPaths k (Function.update (countGt n p) s (countGt n p s - 1)) else 0) =
          ∑ s ∈ S2, ballotPaths k (Function.update (countGt n p) s (countGt n p s - 1)) := by
        rw [Finset.sum_filter]
      rw [hlhs, hrhs]
      refine Finset.sum_nbij (fun i => ⟨p i - 1, by have := hp7 i; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨_, hpi, hmono⟩ := hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hup := countGt_update hpi (hp7 i)
          have himem : i ∈ Finset.univ.filter (fun j : Fin n => p i - 1 < p j) := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, by omega⟩
          exact Finset.card_pos.mpr ⟨i, himem⟩
        · intro a b hab
          have hup := countGt_update hpi (hp7 i)
          dsimp only at hup
          rw [← hup]
          exact countGt_antitone a b hab
      · intro i1 hi1 i2 hi2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hi1 hi2
        obtain ⟨_, h1, hm1⟩ := hi1
        obtain ⟨_, h2, hm2⟩ := hi2
        have hpeq : p i1 = p i2 := by
          have : p i1 - 1 = p i2 - 1 := congrArg Fin.val heq
          omega
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have h := hm2 i1 i2 hlt.le
          rw [Function.update_of_ne (Fin.ne_of_lt hlt), Function.update_self] at h
          omega
        · have h := hm1 i2 i1 hlt.le
          rw [Function.update_of_ne (Fin.ne_of_lt hlt), Function.update_self] at h
          omega
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        obtain ⟨_, hs1, hanti⟩ := hs
        have hd_le : countGt n p s ≤ n := by
          unfold countGt
          exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
        let i : Fin n := ⟨n - countGt n p s, by omega⟩
        have hgt : (s : ℕ) < p i := by
          rw [countGt_mem_iff hp s i]
        have hle : p i ≤ (s : ℕ) + 1 := by
          by_cases hs6 : (s : ℕ) = 6
          · have := hp7 i
            omega
          · let s1 : Fin 7 := ⟨(s : ℕ) + 1, by omega⟩
            have hsle : s ≤ s1 := by change (s : ℕ) ≤ (s : ℕ) + 1; omega
            have hanti' := hanti s s1 hsle
            have hne : s1 ≠ s := by
              intro h; have hv := congrArg Fin.val h; dsimp [s1] at hv; omega
            rw [Function.update_self, Function.update_of_ne hne] at hanti'
            have hnot : ¬ (s1 : ℕ) < p i := by
              rw [countGt_mem_iff hp s1 i]
              dsimp [i]
              omega
            dsimp [s1] at hnot
            omega
        have hpi_eq : p i = (s : ℕ) + 1 := by omega
        have hmono : ∀ a b : Fin n, a ≤ b →
            Function.update p i (p i - 1) a ≤ Function.update p i (p i - 1) b := by
          intro a b hab
          by_cases hai : a = i <;> by_cases hbi : b = i
          · subst hai hbi; simp
          · subst hai
            rw [Function.update_self, Function.update_of_ne hbi]
            have hpb := hp hab
            omega
          · subst hbi
            rw [Function.update_of_ne hai, Function.update_self]
            have halt : (a : ℕ) < (i : ℕ) := by
              have : a < i := lt_of_le_of_ne hab hai
              exact this
            have hnot : ¬ (s : ℕ) < p a := by
              rw [countGt_mem_iff hp s a]
              dsimp [i] at halt
              omega
            omega
          · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
            exact hp hab
        exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, hmono⟩),
          Fin.ext (by dsimp; omega)⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨_, hpi, hmono⟩ := hi
        have hih := paths_eq_ballotPaths k n (Function.update p i (p i - 1)) hmono (fun j => by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; have := hp7 j; omega
          · rw [Function.update_of_ne hji]; exact hp7 j)
        rw [hih, countGt_update hpi (hp7 i)]

-- Part 2: 7-variable Lagrange polynomial identity and exact hook-length formula.

private lemma prod_lin_deg_coeffs (x : Fin 7 → ℚ) (s : Finset (Fin 7)) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j))).natDegree ≤ s.card ∧
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j))).coeff s.card = 1 ∧
      (s.Nonempty →
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j))).coeff (s.card - 1) = - ∑ j ∈ s, x j) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s has ih =>
      obtain ⟨hdeg, hlead, hsec⟩ := ih
      rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
      set Q := ∏ j ∈ s, (Polynomial.X - Polynomial.C (x j))
      have hdeg_lin : (Polynomial.X - Polynomial.C (x a)).natDegree ≤ 1 := by
        compute_degree!
      have hdeg' : ((Polynomial.X - Polynomial.C (x a)) * Q).natDegree ≤ s.card + 1 := by
        have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C (x a)) (q := Q)
        omega
      have hcoeff_mul : ∀ m : ℕ, ((Polynomial.X - Polynomial.C (x a)) * Q).coeff (m + 1) =
          Q.coeff m - x a * Q.coeff (m + 1) := by
        intro m
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hq_gt : Q.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_succ_self _))
      refine ⟨hdeg', ?_, ?_⟩
      · rw [hcoeff_mul s.card, hlead, hq_gt]
        ring
      · intro _
        rw [Nat.add_sub_cancel]
        rw [Finset.sum_insert has]
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, (Nat.sub_add_cancel hs.card_pos).symm⟩
          rw [hm, hcoeff_mul m]
          have hsec' := hsec hs
          rw [hm, Nat.add_sub_cancel] at hsec'
          rw [hm] at hlead
          rw [hsec', hlead]
          ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          simp [Q]

private lemma lagrange_seven_id (x : Fin 7 → ℚ) (hx : StrictMono x) :
    ∑ r : Fin 7, x r * ∏ j ∈ Finset.univ.erase r, ((x r - 1 - x j) / (x r - x j)) =
      ∑ j : Fin 7, (x j - (j : ℚ)) := by
  let P0 : Polynomial ℚ := ∏ j : Fin 7, (Polynomial.X - Polynomial.C (x j))
  let P1 : Polynomial ℚ := ∏ j : Fin 7, (Polynomial.X - Polynomial.C (x j + 1))
  have hP1_comp : P1 = P0.comp (Polynomial.X - Polynomial.C 1) := by
    dsimp [P1, P0]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [sub_sub, add_comm]
  obtain ⟨hdeg0, hlead0, hsec0⟩ := prod_lin_deg_coeffs x Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hdeg0 hlead0 hsec0
  have hsec0' := hsec0 Finset.univ_nonempty
  norm_num at hsec0'
  set c5 : ℚ := P0.coeff 5
  set c6 : ℚ := - ∑ j : Fin 7, x j
  have hP0_decomp : ∃ R : Polynomial ℚ, R.natDegree ≤ 4 ∧
      P0 = Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
        Polynomial.C c5 * Polynomial.X ^ 5 + R := by
    let R : Polynomial ℚ := P0 - (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
        Polynomial.C c5 * Polynomial.X ^ 5)
    refine ⟨R, ?_, by ring⟩
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    dsimp [R]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    rcases show k = 5 ∨ k = 6 ∨ k = 7 ∨ 8 ≤ k by omega with rfl | rfl | rfl | hk8
    · simp only [show (5 : ℕ) ≠ 7 by decide, show (5 : ℕ) ≠ 6 by decide, ↓reduceIte,
        zero_add, c5, sub_self]
    · simp only [show (6 : ℕ) ≠ 7 by decide, ↓reduceIte,
        show (6 : ℕ) ≠ 5 by decide, zero_add, add_zero, c6]
      rw [hsec0']
      exact sub_self _
    · simp only [↓reduceIte, show (7 : ℕ) ≠ 6 by decide,
        show (7 : ℕ) ≠ 5 by decide, add_zero]
      rw [hlead0]
      exact sub_self _
    · have hk0 : P0.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg0 (by omega))
      simp [hk0, show k ≠ 7 by omega, show k ≠ 6 by omega, show k ≠ 5 by omega]
  obtain ⟨R, hRdeg, hP0_eq⟩ := hP0_decomp
  let F : Polynomial ℚ := Polynomial.X * P1 - (Polynomial.X - Polynomial.C 7) * P0
  have hRcomp_deg : (R.comp (Polynomial.X - Polynomial.C 1)).natDegree ≤ 4 := by
    calc (R.comp (Polynomial.X - Polynomial.C 1)).natDegree
        ≤ R.natDegree * (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ 4 * 1 := by
          gcongr
          compute_degree!
      _ = 4 := by norm_num
  have hP1_eq : P1 = (Polynomial.X - Polynomial.C 1) ^ 7 +
      Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
      Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5 +
      R.comp (Polynomial.X - Polynomial.C 1) := by
    rw [hP1_comp]
    conv_lhs => rw [hP0_eq]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp]
  have hF_split : F = (Polynomial.X * ((Polynomial.X - Polynomial.C 1) ^ 7 +
      Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
      Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5) -
      (Polynomial.X - Polynomial.C 7) * (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
        Polynomial.C c5 * Polynomial.X ^ 5)) +
      (Polynomial.X * R.comp (Polynomial.X - Polynomial.C 1) - (Polynomial.X - Polynomial.C 7) * R) := by
    dsimp [F]
    rw [hP1_eq]
    conv_lhs => rhs; rhs; rw [hP0_eq]
    ring
  have hrem_deg : (Polynomial.X * R.comp (Polynomial.X - Polynomial.C 1) -
      (Polynomial.X - Polynomial.C 7) * R).natDegree ≤ 5 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hx1 : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have hx7 : (Polynomial.X - Polynomial.C (7 : ℚ)).natDegree ≤ 1 := by compute_degree!
      omega
  have hmain_eq : Polynomial.X * ((Polynomial.X - Polynomial.C 1) ^ 7 +
      Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
      Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5) -
      (Polynomial.X - Polynomial.C 7) * (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
        Polynomial.C c5 * Polynomial.X ^ 5) =
      Polynomial.C (21 + c6) * Polynomial.X ^ 6 +
      (Polynomial.X * ((Polynomial.X - Polynomial.C 1) ^ 7 +
        Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
        Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5) -
        (Polynomial.X - Polynomial.C 7) * (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
          Polynomial.C c5 * Polynomial.X ^ 5) - Polynomial.C (21 + c6) * Polynomial.X ^ 6) := by
    ring
  have hexp : Polynomial.X * ((Polynomial.X - Polynomial.C 1) ^ 7 +
      Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
      Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5) -
      (Polynomial.X - Polynomial.C 7) * (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
        Polynomial.C c5 * Polynomial.X ^ 5) =
      Polynomial.C (21 + c6) * Polynomial.X ^ 6 +
      Polynomial.C (-35 + 15 * c6 + 2 * c5) * Polynomial.X ^ 5 +
      Polynomial.C (35 - 20 * c6 + 10 * c5) * Polynomial.X ^ 4 +
      Polynomial.C (-21 + 15 * c6 - 10 * c5) * Polynomial.X ^ 3 +
      Polynomial.C (7 - 6 * c6 + 5 * c5) * Polynomial.X ^ 2 +
      Polynomial.C (-1 + c6 - c5) * Polynomial.X := by
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Polynomial.C_1]
    ring
  have hF_deg : F.natDegree ≤ 6 := by
    rw [hF_split]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hdegp : (Polynomial.X * ((Polynomial.X - Polynomial.C 1) ^ 7 +
        Polynomial.C c6 * (Polynomial.X - Polynomial.C 1) ^ 6 +
        Polynomial.C c5 * (Polynomial.X - Polynomial.C 1) ^ 5) -
        (Polynomial.X - Polynomial.C 7) * (Polynomial.X ^ 7 + Polynomial.C c6 * Polynomial.X ^ 6 +
          Polynomial.C c5 * Polynomial.X ^ 5)).natDegree ≤ 6 := by
      rw [hexp]
      compute_degree!
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegp hk)
  have hF_c6 : F.coeff 6 = 21 + c6 := by
    rw [hF_split, Polynomial.coeff_add]
    have hrem0 : (Polynomial.X * R.comp (Polynomial.X - Polynomial.C 1) -
        (Polynomial.X - Polynomial.C 7) * R).coeff 6 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hrem0, add_zero, hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_mul_X,
      Polynomial.coeff_C]
    norm_num
  let L : Polynomial ℚ := ∑ r : Fin 7,
    Polynomial.C (F.eval (x r) / ∏ j ∈ Finset.univ.erase r, (x r - x j)) *
      ∏ j ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (x j))
  have hL_deg : L.natDegree ≤ 6 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun r _ => ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg_C : (Polynomial.C (F.eval (x r) /
        ∏ j ∈ Finset.univ.erase r, (x r - x j))).natDegree = 0 := Polynomial.natDegree_C _
    have hdeg_prod := (prod_lin_deg_coeffs x (Finset.univ.erase r)).1
    have hcard : (Finset.univ.erase r).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  have hFL_eval : ∀ r : Fin 7, (F - L).eval (x r) = 0 := by
    intro r
    rw [Polynomial.eval_sub, sub_eq_zero]
    dsimp [L]
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ r' : Fin 7,
        (Polynomial.C (F.eval (x r') / ∏ j ∈ Finset.univ.erase r', (x r' - x j)) *
          ∏ j ∈ Finset.univ.erase r', (Polynomial.X - Polynomial.C (x j))).eval (x r) =
          if r' = r then F.eval (x r) else 0 := by
      intro r'
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hrr : r' = r
      · subst hrr
        rw [if_pos rfl]
        have hnz : ∏ j ∈ Finset.univ.erase r', (x r' - x j) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          rw [Finset.mem_erase] at hj
          exact sub_ne_zero.mpr (hx.injective.ne hj.1.symm)
        field_simp
      · rw [if_neg hrr]
        have hmem : r ∈ Finset.univ.erase r' := Finset.mem_erase.mpr ⟨Ne.symm hrr, Finset.mem_univ r⟩
        have hprod0 : (∏ j ∈ Finset.univ.erase r', (x r - x j)) = 0 :=
          Finset.prod_eq_zero hmem (sub_self (x r))
        rw [hprod0, mul_zero]
    simp_rw [hterm]
    simp
  have hFL_zero : F = L := by
    rw [← sub_eq_zero]
    by_contra hnz
    have hroots := Polynomial.card_roots' (F - L)
    have hsub : Finset.univ.image x ⊆ (F - L).roots.toFinset := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨r, _, rfl⟩ := hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
      exact hFL_eval r
    have hcard_img : (Finset.univ.image x).card = 7 := by
      rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]
    have hle1 : (F - L).roots.toFinset.card ≤ (F - L).roots.card := Multiset.toFinset_card_le _
    have hle2 : (F - L).natDegree ≤ 6 := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hF_deg hL_deg)
    have hle3 := Finset.card_le_card hsub
    omega
  have hL_c6 : L.coeff 6 = ∑ r : Fin 7, F.eval (x r) / ∏ j ∈ Finset.univ.erase r, (x r - x j) := by
    dsimp [L]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hlead_r := (prod_lin_deg_coeffs x (Finset.univ.erase r)).2.1
    have hcard : (Finset.univ.erase r).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hlead_r
    rw [hlead_r, mul_one]
  have hF_eval : ∀ r : Fin 7,
      F.eval (x r) = - x r * ∏ j ∈ Finset.univ.erase r, (x r - 1 - x j) := by
    intro r
    dsimp [F, P1, P0]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h0 : ∏ j : Fin 7, (Polynomial.X - Polynomial.C (x j)).eval (x r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    rw [h0, mul_zero, sub_zero]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have heq : (x r - (x r + 1)) = -1 := by ring
    rw [heq]
    have hprod : ∏ j ∈ Finset.univ.erase r, (x r - (x j + 1)) =
        ∏ j ∈ Finset.univ.erase r, (x r - 1 - x j) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod]
    ring
  have heq6 := congrArg (fun p : Polynomial ℚ => p.coeff 6) hFL_zero
  rw [hF_c6, hL_c6] at heq6
  have hsum_neg : - ∑ r : Fin 7, x r * ∏ j ∈ Finset.univ.erase r, ((x r - 1 - x j) / (x r - x j)) =
      21 + c6 := by
    rw [← Finset.sum_neg_distrib]
    rw [heq6]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hF_eval r, Finset.prod_div_distrib]
    ring
  have hsum_j : ∑ j : Fin 7, (j : ℚ) = 21 := by
    norm_num [Fin.sum_univ_seven]
  have hfin : ∑ j : Fin 7, (x j - (j : ℚ)) = -(21 + c6) := by
    rw [Finset.sum_sub_distrib, hsum_j]
    dsimp [c6]
    ring
  linarith

private noncomputable def hookVal (x : Fin 7 → ℕ) : ℚ :=
  ((∑ r : Fin 7, (x r - (r : ℕ)))! : ℚ) *
    (∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), ((x j : ℚ) - x i)) /
    (∏ i : Fin 7, ((x i)! : ℚ))

private lemma hookVal_step (x : Fin 7 → ℕ) (hx : StrictMono x)
    (hpos : ∃ r : Fin 7, x r ≠ (r : ℕ)) :
    (∑ r : Fin 7,
      if 1 ≤ x r ∧ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ x r' + 1 ≤ x r - 1)
      then hookVal (Function.update x r (x r - 1)) else 0) = hookVal x := by
  have hx_ge : ∀ r : Fin 7, (r : ℕ) ≤ x r := by
    intro r
    induction r using Fin.inductionOn with
    | zero => exact Nat.zero_le _
    | succ r ih =>
        have hlt := hx (show r.castSucc < r.succ from Fin.castSucc_lt_succ)
        have hc : (r.castSucc : ℕ) = (r : ℕ) := Fin.val_castSucc r
        change (r : ℕ) + 1 ≤ x r.succ
        omega
  have hsum_pos : 0 < ∑ r : Fin 7, (x r - (r : ℕ)) := by
    obtain ⟨r0, hr0⟩ := hpos
    have h0 := hx_ge r0
    have hlt : 0 < x r0 - (r0 : ℕ) := by omega
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r0, Finset.mem_univ r0, hlt⟩
  have hden_nz : (∏ i : Fin 7, ((x i)! : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiff_nz : ∀ r : Fin 7, (∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - x j)) ≠ 0 := by
    intro r
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_erase] at hj
    exact sub_ne_zero.mpr (Nat.cast_injective.comp hx.injective |>.ne hj.1.symm)
  -- Express each summand (valid or not!) as `(hookVal x / S) * x_r * ∏_{j ≠ r} (x_r - 1 - x_j)/(x_r - x_j)`
  have hterm : ∀ r : Fin 7,
      (if 1 ≤ x r ∧ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ x r' + 1 ≤ x r - 1)
        then hookVal (Function.update x r (x r - 1)) else 0) =
      (hookVal x / ((∑ i : Fin 7, (x i - (i : ℕ)) : ℕ) : ℚ)) *
        ((x r : ℚ) * ∏ j ∈ Finset.univ.erase r, (((x r : ℚ) - 1 - x j) / ((x r : ℚ) - x j))) := by
    intro r
    by_cases hvalid : 1 ≤ x r ∧ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ x r' + 1 ≤ x r - 1)
    · rw [if_pos hvalid]
      have hxr1 : 1 ≤ x r := hvalid.1
      have hsum_upd : ∑ i : Fin 7, (Function.update x r (x r - 1) i - (i : ℕ)) + 1 =
          ∑ i : Fin 7, (x i - (i : ℕ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
        rw [Function.update_self]
        have hcongr : ∑ i ∈ Finset.univ.erase r, (Function.update x r (x r - 1) i - (i : ℕ)) =
            ∑ i ∈ Finset.univ.erase r, (x i - (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hcongr]
        have hr_ge := hx_ge r
        have hr_gt : (r : ℕ) < x r := by
          rcases hvalid.2 with rfl | ⟨r', hr', hle⟩
          · omega
          · have h1 := hx_ge r'
            have hrval : (r : ℕ) = (r' : ℕ) + 1 := by
              subst hr'
              have hr'lt : (r' : ℕ) < 6 := by
                by_contra hge
                have hr'6 : (r' : ℕ) = 6 := by omega
                have hz : r' + 1 = 0 := by ext; omega
                rw [hz] at hle
                have hlt0 : (0 : Fin 7) < r' := by change 0 < (r' : ℕ); omega
                have hx0 := hx hlt0
                omega
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (r' : ℕ) + 1 < 7)]
            omega
        omega
      have hfac_num : ((∑ i : Fin 7, (x i - (i : ℕ)))! : ℚ) =
          ((∑ i : Fin 7, (x i - (i : ℕ)) : ℕ) : ℚ) *
            ((∑ i : Fin 7, (Function.update x r (x r - 1) i - (i : ℕ)))! : ℚ) := by
        rw [← hsum_upd, Nat.factorial_succ]
        push_cast
        ring
      have hfac_den : ∏ i : Fin 7, ((Function.update x r (x r - 1) i)! : ℚ) =
          (∏ i : Fin 7, ((x i)! : ℚ)) / (x r : ℚ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        rw [Function.update_self]
        have hcongr : ∏ i ∈ Finset.univ.erase r, ((Function.update x r (x r - 1) i)! : ℚ) =
            ∏ i ∈ Finset.univ.erase r, ((x i)! : ℚ) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hcongr]
        have hxfac : ((x r)! : ℚ) = (x r : ℚ) * (((x r - 1)! : ℕ) : ℚ) := by
          obtain ⟨m, hm⟩ : ∃ m, x r = m + 1 := ⟨x r - 1, (Nat.sub_add_cancel hxr1).symm⟩
          rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          ring
        have hxr_nz : (x r : ℚ) ≠ 0 := by exact_mod_cast (by omega : x r ≠ 0)
        rw [hxfac]
        field_simp
      -- Compare Vandermonde products `∏_{i < j} (y j - y i)`:
      let V (y : Fin 7 → ℕ) : ℚ :=
        ∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), ((y j : ℚ) - y i)
      have hV_ratio : V (Function.update x r (x r - 1)) * ∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - x j) =
          V x * ∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - 1 - x j) := by
        let S : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun p => p.1 < p.2
        have hV_eq : ∀ y : Fin 7 → ℕ, V y = ∏ p ∈ S, ((y p.2 : ℚ) - y p.1) := by
          intro y
          dsimp [V, S]
          simp_rw [Finset.prod_filter]
          exact (Fintype.prod_prod_type (fun p : Fin 7 × Fin 7 =>
            if p.1 < p.2 then ((y p.2 : ℚ) - y p.1) else 1)).symm
        rw [hV_eq, hV_eq]
        let S1 := S.filter fun p => p.1 = r ∨ p.2 = r
        let S2 := S.filter fun p => ¬ (p.1 = r ∨ p.2 = r)
        have hpart : ∀ f : Fin 7 × Fin 7 → ℚ,
            ∏ p ∈ S, f p = (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) := by
          intro f
          exact (Finset.prod_filter_mul_prod_filter_not S (fun p => p.1 = r ∨ p.2 = r) f).symm
        rw [hpart, hpart]
        have hS2 : ∏ p ∈ S2, (((Function.update x r (x r - 1) p.2 : ℕ) : ℚ) -
              (Function.update x r (x r - 1) p.1 : ℕ)) =
            ∏ p ∈ S2, ((x p.2 : ℚ) - x p.1) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter, not_or, S2] at hp
          rw [Function.update_of_ne hp.2.2, Function.update_of_ne hp.2.1]
        rw [hS2]
        have hS1_bij : ∀ (g : Fin 7 × Fin 7 → ℚ),
            (∏ p ∈ S1, g p) =
            (∏ j ∈ Finset.univ.erase r, if j < r then g (j, r) else g (r, j)) := by
          intro g
          refine Finset.prod_bij (fun p _ => if p.1 = r then p.2 else p.1) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, S1, S, Finset.mem_univ, true_and] at hp
            rw [Finset.mem_erase]
            rcases hp.2 with h1 | h1
            · rw [if_pos h1]
              exact ⟨(h1 ▸ hp.1).ne', Finset.mem_univ _⟩
            · rw [if_neg (h1 ▸ hp.1).ne]
              exact ⟨(h1 ▸ hp.1).ne, Finset.mem_univ _⟩
          · intro p1 hp1 p2 hp2 heq
            simp only [Finset.mem_filter, S1, S, Finset.mem_univ, true_and] at hp1 hp2
            rcases hp1.2 with h1 | h1 <;> rcases hp2.2 with h2 | h2
            · simp only [h1, h2, ↓reduceIte] at heq; ext <;> simp [h1, h2, heq]
            · simp only [h1, if_neg (h2 ▸ hp2.1.ne)] at heq
              exfalso; rw [← heq] at hp2; exact absurd (h1 ▸ hp1.1) (lt_asymm (h2 ▸ hp2.1))
            · simp only [h2, if_neg (h1 ▸ hp1.1.ne)] at heq
              exfalso; rw [heq] at hp1; exact absurd (h2 ▸ hp2.1) (lt_asymm (h1 ▸ hp1.1))
            · simp only [if_neg (h1 ▸ hp1.1.ne), if_neg (h2 ▸ hp2.1.ne)] at heq
              ext <;> simp [h1, h2, heq]
          · intro j hj
            rw [Finset.mem_erase] at hj
            rcases lt_or_gt_of_ne hj.1 with hlt | hgt
            · exact ⟨(j, r), by simp [S1, S, hlt], by simp [hlt.ne]⟩
            · exact ⟨(r, j), by simp [S1, S, hgt], by simp⟩
          · intro p hp
            simp only [Finset.mem_filter, S1, S, Finset.mem_univ, true_and] at hp
            rcases hp.2 with h1 | h1
            · rw [if_pos h1, if_neg (not_lt.mpr (h1 ▸ hp.1.le)), ← h1]
            · have hne : p.1 ≠ r := (h1 ▸ hp.1).ne
              have hlt : p.1 < r := h1 ▸ hp.1
              rw [if_neg hne, if_pos hlt, ← h1]
        rw [hS1_bij, hS1_bij]
        dsimp only
        have hLHS_S1 :
            (∏ j ∈ Finset.univ.erase r,
              if j < r then (((Function.update x r (x r - 1) r : ℕ) : ℚ) -
                (Function.update x r (x r - 1) j : ℕ))
              else (((Function.update x r (x r - 1) j : ℕ) : ℚ) -
                (Function.update x r (x r - 1) r : ℕ))) *
            ∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - x j) =
            (∏ j ∈ Finset.univ.erase r,
              if j < r then ((x r : ℚ) - x j) else ((x j : ℚ) - x r)) *
            ∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - 1 - x j) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_erase] at hj
          rw [Function.update_self, Function.update_of_ne hj.1]
          have hxr1' : (((x r - 1 : ℕ) : ℚ)) = (x r : ℚ) - 1 := by
            zify [hxr1]
          by_cases hjr : j < r <;> simp only [hjr, ↓reduceIte, hxr1'] <;> ring
        calc (∏ j ∈ Finset.univ.erase r,
              if j < r then (((Function.update x r (x r - 1) r : ℕ) : ℚ) -
                (Function.update x r (x r - 1) j : ℕ))
              else (((Function.update x r (x r - 1) j : ℕ) : ℚ) -
                (Function.update x r (x r - 1) r : ℕ))) *
              (∏ p ∈ S2, ((x p.2 : ℚ) - x p.1)) *
              (∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - x j))
            = ((∏ j ∈ Finset.univ.erase r,
              if j < r then (((Function.update x r (x r - 1) r : ℕ) : ℚ) -
                (Function.update x r (x r - 1) j : ℕ))
              else (((Function.update x r (x r - 1) j : ℕ) : ℚ) -
                (Function.update x r (x r - 1) r : ℕ))) *
              (∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - x j))) *
              (∏ p ∈ S2, ((x p.2 : ℚ) - x p.1)) := by ring
          _ = ((∏ j ∈ Finset.univ.erase r,
                if j < r then ((x r : ℚ) - x j) else ((x j : ℚ) - x r)) *
              (∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - 1 - x j))) *
              (∏ p ∈ S2, ((x p.2 : ℚ) - x p.1)) := by rw [hLHS_S1]
          _ = ((∏ j ∈ Finset.univ.erase r,
                if j < r then ((x r : ℚ) - x j) else ((x j : ℚ) - x r)) *
              (∏ p ∈ S2, ((x p.2 : ℚ) - x p.1))) *
              (∏ j ∈ Finset.univ.erase r, ((x r : ℚ) - 1 - x j)) := by ring
      dsimp [hookVal]
      have hV_eq2 : V (Function.update x r (x r - 1)) =
          V x * (∏ j ∈ Finset.univ.erase r, (((x r : ℚ) - 1 - x j) / ((x r : ℚ) - x j))) := by
        rw [Finset.prod_div_distrib]
        have := hV_ratio
        have hnz := hdiff_nz r
        field_simp
        linarith
      change ((∑ i : Fin 7, (Function.update x r (x r - 1) i - (i : ℕ)))! : ℚ) *
          V (Function.update x r (x r - 1)) /
          (∏ i : Fin 7, ((Function.update x r (x r - 1) i)! : ℚ)) =
          (((∑ i : Fin 7, (x i - (i : ℕ)))! : ℚ) * V x / (∏ i : Fin 7, ((x i)! : ℚ)) /
            ((∑ i : Fin 7, (x i - (i : ℕ)) : ℕ) : ℚ)) *
            ((x r : ℚ) * ∏ j ∈ Finset.univ.erase r, (((x r : ℚ) - 1 - x j) / ((x r : ℚ) - x j)))
      rw [hV_eq2, hfac_den, hfac_num]
      have hS_nz : ((∑ i : Fin 7, (x i - (i : ℕ)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
      have hxr_nz : (x r : ℚ) ≠ 0 := by exact_mod_cast (by omega : x r ≠ 0)
      field_simp
    · rw [if_neg hvalid]
      -- Show RHS is 0!
      by_cases hxr0 : x r = 0
      · simp [hxr0]
      · have hnot : ¬ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ x r' + 1 ≤ x r - 1) := by
          intro h
          exact hvalid ⟨by omega, h⟩
        push Not at hnot
        obtain ⟨hr0, hpred⟩ := hnot
        obtain ⟨r', hr'⟩ : ∃ r' : Fin 7, r = r' + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
        have hr'lt : (r' : ℕ) < 6 := by
          by_contra hge
          have : r' = 6 := by ext; omega
          subst this
          have : r = 0 := by rw [hr']; decide
          exact hr0 this
        have hlt_r : r' < r := by
          rw [hr']
          change (r' : ℕ) < ((r' + 1 : Fin 7) : ℕ)
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (r' : ℕ) + 1 < 7)]
        have hnotle := hpred r' hr'
        have hxlt := hx hlt_r
        have heq_xr : x r' + 1 = x r := by omega
        have hzero_fac : ((x r : ℚ) - 1 - x r') / ((x r : ℚ) - x r') = 0 := by
          have : (x r : ℚ) - 1 - x r' = 0 := by exact_mod_cast (by omega : (x r : ℤ) - 1 - x r' = 0)
          simp [this]
        have hmem : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hlt_r.ne, Finset.mem_univ r'⟩
        rw [Finset.prod_eq_zero hmem hzero_fac, mul_zero, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]
  have hlag := lagrange_seven_id (fun i => (x i : ℚ)) (fun a b hab => Nat.cast_lt.mpr (hx hab))
  have hsum_cast : (∑ j : Fin 7, ((x j : ℚ) - (j : ℚ))) =
      ((∑ j : Fin 7, (x j - (j : ℕ)) : ℕ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := hx_ge j
    zify [hj]
  rw [hlag, hsum_cast]
  have hS_nz : ((∑ i : Fin 7, (x i - (i : ℕ)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hsum_pos.ne'
  field_simp

private def toX (d : Fin 7 → ℕ) : Fin 7 → ℕ :=
  fun r => d ⟨6 - r.val, by omega⟩ + r.val

private lemma update_antitone_iff (d : Fin 7 → ℕ) (hanti : ∀ a b : Fin 7, a ≤ b → d b ≤ d a)
    (s : Fin 7) (hs1 : 1 ≤ d s) :
    (∀ a b : Fin 7, a ≤ b →
      Function.update d s (d s - 1) b ≤ Function.update d s (d s - 1) a) ↔
      (s.val = 6 ∨ ∃ h : s.val + 1 < 7, d ⟨s.val + 1, h⟩ ≤ d s - 1) := by
  constructor
  · intro hup
    by_cases hs6 : s.val = 6
    · exact Or.inl hs6
    · have hlt7 : s.val + 1 < 7 := by omega
      right
      refine ⟨hlt7, ?_⟩
      let s1 : Fin 7 := ⟨s.val + 1, hlt7⟩
      have hss1 : s ≤ s1 := by change s.val ≤ s.val + 1; omega
      have hne : s1 ≠ s := by intro h; have := congrArg Fin.val h; dsimp [s1] at this; omega
      have h := hup s s1 hss1
      rwa [Function.update_self, Function.update_of_ne hne] at h
  · rintro hcond a b hab
    by_cases has : a = s <;> by_cases hbs : b = s
    · rw [has, hbs]
    · rw [has, Function.update_self, Function.update_of_ne hbs]
      rcases hcond with hs6 | ⟨hlt7, hle⟩
      · exfalso
        have h1 : a.val < b.val := lt_of_le_of_ne (has ▸ hab) (fun h => hbs (has ▸ Fin.ext h.symm))
        have h2 : a.val = 6 := has ▸ hs6
        omega
      · have h1 : a.val < b.val := lt_of_le_of_ne (has ▸ hab) (fun h => hbs (has ▸ Fin.ext h.symm))
        have hs1b : (⟨s.val + 1, hlt7⟩ : Fin 7) ≤ b := by
          change s.val + 1 ≤ b.val
          have : a.val = s.val := congrArg Fin.val has
          omega
        exact le_trans (hanti ⟨s.val + 1, hlt7⟩ b hs1b) hle
    · rw [hbs, Function.update_of_ne has, Function.update_self]
      have := hanti a s (hbs ▸ hab)
      omega
    · rw [Function.update_of_ne has, Function.update_of_ne hbs]
      exact hanti a b hab

private lemma ballotPaths_eq_hookVal :
    ∀ k : ℕ, ∀ d : Fin 7 → ℕ, (∀ a b : Fin 7, a ≤ b → d b ≤ d a) → k = ∑ s : Fin 7, d s →
      (ballotPaths k d : ℚ) = hookVal (toX d)
  | 0, d, hanti, hk => by
      have hd0 : d = (fun _ => 0) := by
        funext s
        have hsum : ∑ i : Fin 7, d i = 0 := hk.symm
        rw [Finset.sum_eq_zero_iff] at hsum
        exact hsum s (Finset.mem_univ s)
      subst hd0
      rw [ballotPaths, if_pos rfl]
      dsimp [hookVal, toX]
      have hV_nat : (∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ((j : ℕ) - (i : ℕ))) = 24883200 := by decide
      have hF_nat : (∏ i : Fin 7, (i : ℕ)!) = 24883200 := by decide
      have hV : (∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (((0 + (j : ℕ) : ℕ) : ℚ) - ((0 + (i : ℕ) : ℕ) : ℚ))) = 24883200 := by
        have hcongr : ∀ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
            (((0 + (j : ℕ) : ℕ) : ℚ) - ((0 + (i : ℕ) : ℕ) : ℚ)) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), ((j - i : ℕ) : ℚ) := by
          intro i
          refine Finset.prod_congr rfl fun j hj => ?_
          have hij : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2.le
          zify [hij]
          ring
        simp_rw [hcongr]
        exact_mod_cast hV_nat
      have hF : (∏ i : Fin 7, (((0 + (i : ℕ))! : ℕ) : ℚ)) = 24883200 := by
        simpa using (congrArg (Nat.cast : ℕ → ℚ) hF_nat)
      have hS : ∑ r : Fin 7, (0 + (r : ℕ) - (r : ℕ)) = 0 := by simp
      rw [hS, hV, hF]
      norm_num
  | k + 1, d, hanti, hk => by
      rw [ballotPaths]
      have hx_mono : StrictMono (toX d) := by
        intro a b hab
        dsimp [toX]
        have hle : (⟨6 - b.val, by omega⟩ : Fin 7) ≤ ⟨6 - a.val, by omega⟩ := by
          change 6 - b.val ≤ 6 - a.val
          omega
        have hda := hanti _ _ hle
        have hlt : a.val < b.val := hab
        omega
      have hx_pos : ∃ r : Fin 7, toX d r ≠ (r : ℕ) := by
        by_contra hall
        push Not at hall
        have hsum : ∑ s : Fin 7, d s = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have h := hall ⟨6 - s.val, by omega⟩
          dsimp [toX] at h
          have hs : (⟨6 - (6 - s.val), by omega⟩ : Fin 7) = s := by ext; simp; omega
          rw [hs] at h
          omega
        omega
      have hstep := hookVal_step (toX d) hx_mono hx_pos
      rw [← hstep]
      push_cast
      refine Finset.sum_bij (fun s _ => (⟨6 - s.val, by omega⟩ : Fin 7)) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_univ _
      · intro s1 _ s2 _ h
        ext
        have := congrArg Fin.val h
        dsimp at this
        omega
      · intro r _
        refine ⟨⟨6 - r.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp; omega
      · intro s _
        let r : Fin 7 := ⟨6 - s.val, by omega⟩
        have hanti_step : ∀ a b : Fin 7, a ≤ b → d b ≤ d a := hanti
        have h01 : d 1 ≤ d 0 := hanti 0 1 (by decide)
        have h12 : d 2 ≤ d 1 := hanti 1 2 (by decide)
        have h23 : d 3 ≤ d 2 := hanti 2 3 (by decide)
        have h34 : d 4 ≤ d 3 := hanti 3 4 (by decide)
        have h45 : d 5 ≤ d 4 := hanti 4 5 (by decide)
        have h56 : d 6 ≤ d 5 := hanti 5 6 (by decide)
        have hcond : (1 ≤ d s ∧ ∀ a b : Fin 7, a ≤ b →
              Function.update d s (d s - 1) b ≤ Function.update d s (d s - 1) a) ↔
            (1 ≤ toX d r ∧ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ toX d r' + 1 ≤ toX d r - 1)) := by
          fin_cases s <;> dsimp [r, toX] <;> constructor
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 0 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 1 ≤ d 0 - 1 at hle
              exact ⟨by omega, Or.inr ⟨5, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'5 : r' = 5 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'5
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 0 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 1 ≤ d 0 - 1; omega⟩)⟩
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 1 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 2 ≤ d 1 - 1 at hle
              exact ⟨by omega, Or.inr ⟨4, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'4 : r' = 4 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'4
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 1 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 2 ≤ d 1 - 1; omega⟩)⟩
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 2 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 3 ≤ d 2 - 1 at hle
              exact ⟨by omega, Or.inr ⟨3, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'3 : r' = 3 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'3
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 2 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 3 ≤ d 2 - 1; omega⟩)⟩
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 3 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 4 ≤ d 3 - 1 at hle
              exact ⟨by omega, Or.inr ⟨2, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'2 : r' = 2 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'2
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 3 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 4 ≤ d 3 - 1; omega⟩)⟩
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 4 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 5 ≤ d 4 - 1 at hle
              exact ⟨by omega, Or.inr ⟨1, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'1 : r' = 1 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'1
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 4 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 5 ≤ d 4 - 1; omega⟩)⟩
          · rintro ⟨hs1, hup⟩
            have h := (update_antitone_iff d hanti 5 hs1).mp hup
            rcases h with h6 | ⟨_, hle⟩
            · simp at h6
            · change d 6 ≤ d 5 - 1 at hle
              exact ⟨by omega, Or.inr ⟨0, by decide, by dsimp [toX]; omega⟩⟩
          · rintro ⟨_, h | ⟨r', hr', hle⟩⟩
            · simp at h
            · have hr'0 : r' = 0 := by fin_cases r' <;> simp at hr'; rfl
              subst hr'0
              dsimp [toX] at hle
              refine ⟨by omega, (update_antitone_iff d hanti 5 (by omega)).mpr
                (Or.inr ⟨by decide, by change d 6 ≤ d 5 - 1; omega⟩)⟩
          · rintro ⟨hs1, _⟩
            exact ⟨hs1, Or.inl rfl⟩
          · rintro ⟨hx1, _⟩
            exact ⟨hx1, (update_antitone_iff d hanti 6 hx1).mpr (Or.inl rfl)⟩
        by_cases hc : 1 ≤ d s ∧ ∀ a b : Fin 7, a ≤ b →
            Function.update d s (d s - 1) b ≤ Function.update d s (d s - 1) a
        · have hc' := hcond.mp hc
          rw [if_pos hc, if_pos hc']
          have hanti' : ∀ a b : Fin 7, a ≤ b →
              Function.update d s (d s - 1) b ≤ Function.update d s (d s - 1) a := hc.2
          have hsum' : k = ∑ i : Fin 7, Function.update d s (d s - 1) i := by
            have h1 : ∑ i : Fin 7, Function.update d s (d s - 1) i + 1 = ∑ i : Fin 7, d i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
              conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
              rw [Function.update_self]
              have hcongr : ∑ i ∈ Finset.univ.erase s, Function.update d s (d s - 1) i =
                  ∑ i ∈ Finset.univ.erase s, d i := by
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
              rw [hcongr]
              have := hc.1
              omega
            rw [← hk] at h1
            omega
          rw [ballotPaths_eq_hookVal k (Function.update d s (d s - 1)) hanti' hsum']
          congr 1
          ext j
          dsimp [toX]
          by_cases hjr : j = r
          · subst hjr
            have hseq : (⟨6 - r.val, by omega⟩ : Fin 7) = s := by ext; simp [r]; omega
            rw [hseq, Function.update_self, Function.update_self]
            have hds1 := hc.1
            dsimp [r]
            omega
          · have hjne : (⟨6 - j.val, by omega⟩ : Fin 7) ≠ s := by
              intro heq
              apply hjr
              ext
              have := congrArg Fin.val heq
              dsimp [r] at this ⊢
              omega
            rw [Function.update_of_ne hjne, Function.update_of_ne hjr]
            dsimp [toX]
        · have hc' : ¬ (1 ≤ toX d r ∧ (r = 0 ∨ ∃ r' : Fin 7, r = r' + 1 ∧ toX d r' + 1 ≤ toX d r - 1)) :=
            fun h => hc (hcond.mpr h)
          rw [if_neg hc, if_neg hc']

private lemma a_eq_hook (n : ℕ) :
    (a n : ℝ) = ((7 * n)! : ℝ) * 24883200 / ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℝ) := by
  have hp_mono : Monotone (fun _ : Fin n => (7 : ℕ)) := fun _ _ _ => le_rfl
  have hcg : countGt n (fun _ : Fin n => (7 : ℕ)) = fun _ : Fin 7 => n := by
    funext r
    simp [countGt, r.isLt]
  have ha : (a n : ℚ) = hookVal (toX (fun _ : Fin 7 => n)) := by
    rw [a, paths_eq_ballotPaths (7 * n) n _ hp_mono (fun _ => le_rfl), hcg]
    refine ballotPaths_eq_hookVal (7 * n) (fun _ => n) (fun _ _ _ => le_rfl) ?_
    simp [Finset.sum_const, smul_eq_mul]
  have hQ : (a n : ℚ) = ((7 * n)! : ℚ) * 24883200 / ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℚ) := by
    rw [ha]
    dsimp [hookVal, toX]
    have hsum : ∑ r : Fin 7, (n + (r : ℕ) - (r : ℕ)) = 7 * n := by
      simp [Finset.sum_const, smul_eq_mul]
    have hV : ∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
        (((n + (j : ℕ) : ℕ) : ℚ) - ((n + (i : ℕ) : ℕ) : ℚ)) = 24883200 := by
      have hV_nat : ∏ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          ((j : ℕ) - (i : ℕ)) = 24883200 := by decide
      have hcongr : ∀ i : Fin 7, ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j),
          (((n + (j : ℕ) : ℕ) : ℚ) - ((n + (i : ℕ) : ℕ) : ℚ)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), (((j - i : ℕ) : ℚ)) := by
        intro i
        refine Finset.prod_congr rfl fun j hj => ?_
        have hij : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2.le
        zify [hij]
        ring
      simp_rw [hcongr]
      exact_mod_cast hV_nat
    have hden : ∏ i : Fin 7, (((n + (i : ℕ))! : ℕ) : ℚ) =
        ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℚ) := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => (((n + i)! : ℕ) : ℚ))]
    rw [hsum, hV, hden]
  have hR := congrArg (Rat.cast : ℚ → ℝ) hQ
  simpa using hR

private lemma pow_mul_factorial_le_add : ∀ i n : ℕ, n ^ i * n ! ≤ (n + i)!
  | 0, n => by simp
  | i + 1, n => by
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ', mul_assoc]
      exact Nat.mul_le_mul (by omega) (pow_mul_factorial_le_add i n)

private lemma a_ratio_le_half (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / ((2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
      (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24)) ≤ 1 / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h7n_pos : 0 < 7 * n := by omega
  have hst_up : Stirling.stirlingSeq (7 * n) ≤ Stirling.stirlingSeq 1 := by
    have h7n_eq : 7 * n = (7 * n - 1) + 1 := by omega
    rw [h7n_eq]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le _)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hst_up
  have hfac7_le : ((7 * n)! : ℝ) ≤ Real.exp 1 * √(7 * (n : ℝ)) *
      ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) := by
    have hden_pos : 0 < √(2 * ((7 * n : ℕ) : ℝ)) * (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n) := by
      positivity
    have h1 : ((7 * n)! : ℝ) ≤ (Real.exp 1 / √2) *
        (√(2 * ((7 * n : ℕ) : ℝ)) * (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n)) :=
      (div_le_iff₀ hden_pos).mp hst_up
    have hsqrt : (Real.exp 1 / √2) * √(2 * ((7 * n : ℕ) : ℝ)) = Real.exp 1 * √(7 * (n : ℝ)) := by
      push_cast
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hs2 : √2 ≠ 0 := by positivity
      field_simp
    calc ((7 * n)! : ℝ) ≤ (Real.exp 1 / √2) *
          (√(2 * ((7 * n : ℕ) : ℝ)) * (((7 * n : ℕ) : ℝ) / Real.exp 1) ^ (7 * n)) := h1
      _ = ((Real.exp 1 / √2) * √(2 * ((7 * n : ℕ) : ℝ))) *
          ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) := by push_cast; ring
      _ = Real.exp 1 * √(7 * (n : ℝ)) * ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) := by rw [hsqrt]
  have hst_lo : √Real.pi ≤ Stirling.stirlingSeq n :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  rw [Stirling.stirlingSeq] at hst_lo
  have hfac_ge : √(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
    have hden_pos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
    have h1 := (le_div_iff₀ hden_pos).mp hst_lo
    have hsqrt : √Real.pi * √(2 * (n : ℝ)) = √(2 * Real.pi * n) := by
      rw [← Real.sqrt_mul (by positivity)]
      ring_nf
    calc √(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n
        = (√Real.pi * √(2 * (n : ℝ))) * ((n : ℝ) / Real.exp 1) ^ n := by rw [hsqrt]
      _ ≤ (n ! : ℝ) := by linarith
  have hprod_ge : (n : ℝ) ^ 21 * (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 ≤
      ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ^ 21 * (n ! : ℝ) ^ 7 ≤ ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℝ) := by
      have h2 : ∏ i ∈ Finset.range 7, ((n : ℝ) ^ i * (n ! : ℝ)) ≤
          ∏ i ∈ Finset.range 7, (((n + i)! : ℕ) : ℝ) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        exact_mod_cast pow_mul_factorial_le_add i n
      have h3 : ∏ i ∈ Finset.range 7, ((n : ℝ) ^ i * (n ! : ℝ)) = (n : ℝ) ^ 21 * (n ! : ℝ) ^ 7 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
          Finset.card_range]
        norm_num [Finset.sum_range_succ]
      linarith
    have hpow : (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 ≤ (n ! : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hfac_ge 7
    have hmul : (n : ℝ) ^ 21 * (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 ≤
        (n : ℝ) ^ 21 * (n ! : ℝ) ^ 7 := by gcongr
    exact hmul.trans h1
  have hprod_pos : 0 < (n : ℝ) ^ 21 * (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7 := by
    positivity
  have ha_ub : (a n : ℝ) ≤ (Real.exp 1 * √(7 * (n : ℝ)) *
      ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) * 24883200) /
      ((n : ℝ) ^ 21 * (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7) := by
    rw [a_eq_hook]
    exact div_le_div₀ (by positivity) (by gcongr) hprod_pos hprod_ge
  have hsim_ub : (Real.exp 1 * √(7 * (n : ℝ)) *
      ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) * 24883200) /
      ((n : ℝ) ^ 21 * (√(2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) ^ 7) =
      (Real.exp 1 * 3110400 * √7 / √(2 * Real.pi)) * (7 : ℝ) ^ (7 * n) /
        (Real.pi ^ 3 * (n : ℝ) ^ 24) := by
    have hs1 : √(7 * (n : ℝ)) = √7 * √n := Real.sqrt_mul (by norm_num) n
    have hs2 : √(2 * Real.pi * n) = √(2 * Real.pi) * √n :=
      Real.sqrt_mul (by positivity) n
    have hs2_pow : (√(2 * Real.pi) * √n) ^ 7 =
        8 * Real.pi ^ 3 * √(2 * Real.pi) * ((n : ℝ) ^ 3 * √n) := by
      have hsq1 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hsq2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
      calc (√(2 * Real.pi) * √n) ^ 7
          = (√(2 * Real.pi) ^ 2) ^ 3 * √(2 * Real.pi) * ((√n ^ 2) ^ 3 * √n) := by ring
        _ = (2 * Real.pi) ^ 3 * √(2 * Real.pi) * ((n : ℝ) ^ 3 * √n) := by rw [hsq1, hsq2]
        _ = 8 * Real.pi ^ 3 * √(2 * Real.pi) * ((n : ℝ) ^ 3 * √n) := by ring
    have hpow_ratio : ((7 * (n : ℝ)) / Real.exp 1) ^ (7 * n) =
        (7 : ℝ) ^ (7 * n) * ((n : ℝ) / Real.exp 1) ^ (7 * n) := by
      rw [mul_div_assoc, mul_pow]
    have hpow_n7 : (((n : ℝ) / Real.exp 1) ^ n) ^ 7 = ((n : ℝ) / Real.exp 1) ^ (7 * n) := by
      rw [← pow_mul, mul_comm n 7]
    rw [hs1, hs2, mul_pow, hs2_pow, hpow_ratio, hpow_n7]
    have hnz1 : ((n : ℝ) / Real.exp 1) ^ (7 * n) ≠ 0 := by positivity
    have hnz2 : √(n : ℝ) ≠ 0 := by positivity
    have hnz3 : √(2 * Real.pi) ≠ 0 := by positivity
    have hnz4 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hnz5 : (n : ℝ) ≠ 0 := hnR.ne'
    field_simp
    ring
  have hrhs_eq : (2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
      (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24) =
      (400 * 7 ^ 42 * √7 / 6 ^ 37) * (7 : ℝ) ^ (7 * n) / (Real.pi ^ 3 * (n : ℝ) ^ 24) := by
    have h7pow : (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) = (7 : ℝ) ^ (7 * n) * 7 ^ 42 * √7 := by
      have h85 : (85 / 2 : ℝ) = (42 : ℕ) + 1 / 2 := by norm_num
      have h7nR : (7 : ℝ) ^ (7 * (n : ℝ)) = (7 : ℝ) ^ (7 * n) := by
        rw [← Real.rpow_natCast]
        push_cast
        rfl
      rw [Real.rpow_add (by norm_num), h85, Real.rpow_add (by norm_num), h7nR,
        Real.rpow_natCast, Real.sqrt_eq_rpow]
      ring
    rw [h7pow]
    ring
  rw [hsim_ub] at ha_ub
  rw [hrhs_eq]
  have hrhs_pos : 0 < (400 * 7 ^ 42 * √7 / 6 ^ 37) * (7 : ℝ) ^ (7 * n) /
      (Real.pi ^ 3 * (n : ℝ) ^ 24) := by positivity
  rw [div_le_iff₀ hrhs_pos]
  have hconst : Real.exp 1 * 3110400 * √7 / √(2 * Real.pi) ≤
      (1 / 2 : ℝ) * (400 * 7 ^ 42 * √7 / 6 ^ 37) := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpi : 2 < √(2 * Real.pi) := by
      have h1 : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact (Real.lt_sqrt_of_sq_lt h1)
    have h1 : Real.exp 1 * 3110400 * √7 / √(2 * Real.pi) ≤ 3 * 3110400 * √7 / 2 := by
      gcongr
    have h2 : (3 : ℝ) * 3110400 * √7 / 2 ≤ (1 / 2 : ℝ) * (400 * 7 ^ 42 * √7 / 6 ^ 37) := by
      have hs7 : 0 ≤ √7 := Real.sqrt_nonneg 7
      nlinarith [show (3 : ℝ) * 3110400 / 2 ≤ (1 / 2 : ℝ) * (400 * 7 ^ 42 / 6 ^ 37) by norm_num]
    exact h1.trans h2
  calc (a n : ℝ) ≤ (Real.exp 1 * 3110400 * √7 / √(2 * Real.pi)) * (7 : ℝ) ^ (7 * n) /
        (Real.pi ^ 3 * (n : ℝ) ^ 24) := ha_ub
    _ ≤ ((1 / 2 : ℝ) * (400 * 7 ^ 42 * √7 / 6 ^ 37)) * (7 : ℝ) ^ (7 * n) /
        (Real.pi ^ 3 * (n : ℝ) ^ 24) := by gcongr
    _ = 1 / 2 * ((400 * 7 ^ 42 * √7 / 6 ^ 37) * (7 : ℝ) ^ (7 * n) /
        (Real.pi ^ 3 * (n : ℝ) ^ 24)) := by ring

end OMA_oeis_a227604_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227604.main) := by
  intro hmain
  have hratio : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a227604.a n : ℝ) /
      ((2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
        (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24))) Filter.atTop (nhds 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hmain
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) < (OMA.S_oeis_a227604.a n : ℝ) /
      ((2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
        (6 ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24)) :=
    hratio.eventually (Ioi_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hle := OMA_oeis_a227604_Proof.a_ratio_le_half (max N 1) (le_max_right N 1)
  have hgt := hN (max N 1) (le_max_left N 1)
  linarith
