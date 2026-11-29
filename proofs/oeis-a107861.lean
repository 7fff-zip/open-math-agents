import OMAStatements.S_oeis_a107861

-- Problem: oeis-a107861 (statement written in this run, statements/oeis-a107861.lean)
-- Credit: @julianibarz

open scoped BigOperators
open Finset

namespace A107861

def sums (n : ℕ) (ζ : ℂ) : Set ℂ :=
  Set.range (fun S : Finset (Fin n) => ∑ i ∈ S, ζ ^ (i : ℕ))

lemma prime_inj {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) :
    Set.InjOn (fun S : Finset (Fin p) => ∑ i ∈ S, ζ ^ (i : ℕ))
      {S | S ≠ univ} := by
  classical
  intro S hS T hT heq
  let coeff : Fin p → ℚ := fun i =>
    (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have hlin : ∑ i : Fin p, (coeff i : ℂ) *
        ζ ^ (i : ℕ) = 0 := by
    simp only [coeff, Rat.cast_sub, apply_ite (fun q : ℚ => (q : ℂ)),
      Rat.cast_one, Rat.cast_zero, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib]
    simpa using sub_eq_zero.mpr heq
  have hc := (hz.sum_eq_zero_iff_forall_eq hp coeff).mp hlin
  have hSi : ∃ i : Fin p, i ∉ S := by
    by_contra h
    apply hS
    ext i
    simp_all
  have hTj : ∃ j : Fin p, j ∉ T := by
    by_contra h
    apply hT
    ext j
    simp_all
  obtain ⟨i, hi⟩ := hSi
  obtain ⟨j, hj⟩ := hTj
  ext k
  have hik := hc i k
  have hjk := hc j k
  dsimp [coeff] at hik hjk
  by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;>
    simp_all only [if_pos, if_neg, sub_self, sub_zero, zero_sub]
  all_goals split_ifs at hik hjk <;> norm_num at *

lemma prime_count {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) :
    (sums p ζ).ncard = 2 ^ p - 1 := by
  classical
  have hall : (∑ i : Fin p, ζ ^ (i : ℕ)) = 0 := by
    simpa [Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero hp.one_lt
  have hrange : sums p ζ =
      (fun S : Finset (Fin p) => ∑ i ∈ S, ζ ^ (i : ℕ)) '' {S | S ≠ univ} := by
    ext x
    constructor
    · rintro ⟨S, rfl⟩
      by_cases hs : S = univ
      · subst S
        refine ⟨∅, ?_, ?_⟩
        · intro he
          have hi : (⟨0, hp.pos⟩ : Fin p) ∈ (∅ : Finset (Fin p)) := by rw [he]; simp
          simpa using hi
        · simpa using hall.symm
      · exact ⟨S, hs, rfl⟩
    · rintro ⟨S, _, rfl⟩
      exact ⟨S, rfl⟩
  rw [hrange, (prime_inj hp hz).ncard_image]
  have hset : {S : Finset (Fin p) | S ≠ univ} = Set.univ \ {univ} := by ext; simp
  rw [hset, Set.ncard_sdiff (Set.subset_univ _)]
  simp [Fintype.card_finset]

lemma sums_bool (n : ℕ) (ζ : ℂ) : sums n ζ =
    Set.range (fun b : Fin n → Bool => ∑ i, if b i then ζ ^ (i : ℕ) else 0) := by
  classical
  ext x
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨fun i => decide (i ∈ S), ?_⟩
    simp
  · rintro ⟨b, rfl⟩
    refine ⟨univ.filter (fun i => b i), ?_⟩
    simp [sum_filter]

lemma paired_sums (m : ℕ) (ζ : ℂ) (hm : ζ ^ m = -1) :
    sums (m + m) ζ = Set.range
      (fun c : Fin m → Fin 3 => ∑ i, (((c i : ℕ) : ℂ) - 1) * ζ ^ (i : ℕ)) := by
  classical
  rw [sums_bool]
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    let c : Fin m → Fin 3 := fun i =>
      if b (Fin.castAdd m i) then (if b (Fin.natAdd m i) then 1 else 2)
      else (if b (Fin.natAdd m i) then 0 else 1)
    refine ⟨c, ?_⟩
    dsimp only
    rw [Fin.sum_univ_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Fin.coe_castAdd, Fin.coe_natAdd, pow_add, hm]
    cases h1 : b (Fin.castAdd m i) <;> cases h2 : b (Fin.natAdd m i) <;>
      simp only [c, h1, h2, Bool.false_eq_true, if_true, if_false] <;>
      norm_num <;> ring
  · rintro ⟨c, rfl⟩
    let b : Fin (m + m) → Bool := Fin.addCases
      (fun i => decide (c i = 2)) (fun i => decide (c i = 0))
    refine ⟨b, ?_⟩
    dsimp only
    rw [Fin.sum_univ_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [b, Fin.addCases_left, Fin.addCases_right, Fin.coe_castAdd, Fin.coe_natAdd,
      pow_add, hm]
    generalize hc : c i = ci
    fin_cases ci <;> norm_num [Fin.ext_iff] <;> ring

lemma paired_count (m : ℕ) (ζ : ℂ) (hm : ζ ^ m = -1)
    (hl : LinearIndependent ℚ (fun i : Fin m => ζ ^ (i : ℕ))) :
    (sums (m + m) ζ).ncard = 3 ^ m := by
  rw [paired_sums m ζ hm]
  have hinj : Function.Injective
      (fun c : Fin m → Fin 3 => ∑ i, (((c i : ℕ) : ℂ) - 1) * ζ ^ (i : ℕ)) := by
    intro c d heq
    have hc : (fun i => ((c i : ℕ) : ℚ) - 1) = (fun i => ((d i : ℕ) : ℚ) - 1) := by
      apply hl.fintypeLinearCombination_injective
      simpa [Fintype.linearCombination_apply, Algebra.smul_def] using heq
    funext i
    have hi := congrFun hc i
    apply Fin.ext
    exact_mod_cast (sub_left_inj.mp hi)
  rw [Set.ncard_range_of_injective hinj]
  simp

lemma two_pow_independent (n : ℕ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 ^ (n + 1))) :
    LinearIndependent ℚ (fun i : Fin (2 ^ n) => ζ ^ (i : ℕ)) := by
  have hdeg : (minpoly ℚ ζ).natDegree = 2 ^ n := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz (pow_pos (by norm_num) _),
      Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [← hdeg]
  exact linearIndependent_pow (K := ℚ) ζ

lemma two_pow_half (n : ℕ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 ^ (n + 1))) :
    ζ ^ (2 ^ n) = -1 := by
  have hs : (ζ ^ (2 ^ n)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, hz.pow_eq_one]
  rcases sq_eq_one_iff.mp hs with h | h
  · have hd := (hz.pow_eq_one_iff_dvd (2 ^ n)).mp h
    have hlt : 2 ^ n < 2 ^ (n + 1) := by
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (pow_pos (by norm_num) _) hlt) hd)
  · exact h

lemma two_pow_count (n : ℕ) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2 ^ (n + 1))) :
    (sums (2 ^ (n + 1)) ζ).ncard = 3 ^ (2 ^ n) := by
  have hn : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  rw [hn]
  exact paired_count _ _ (two_pow_half n hz) (two_pow_independent n hz)

lemma sums_root_mul {n : ℕ} [NeZero n] {ζ : ℂ} (hz : IsPrimitiveRoot ζ n)
    (g : rootsOfUnity n ℂ) {z : ℂ} (hzs : z ∈ sums n ζ) :
    ((g : ℂˣ) : ℂ) * z ∈ sums n ζ := by
  classical
  obtain ⟨j, hj, hpow⟩ := hz.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n g.val).mp g.property)
  let jfin : Fin n := ⟨j, hj⟩
  obtain ⟨S, rfl⟩ := hzs
  refine ⟨S.image (fun i => jfin + i), ?_⟩
  dsimp only
  rw [sum_image]
  · have hmod (k : ℕ) : ζ ^ (k % n) = ζ ^ k := (pow_eq_pow_mod k hz.pow_eq_one).symm
    simp only [Fin.val_add, hmod, pow_add, ← mul_sum, jfin, hpow]
  · intro i _ k _ h
    exact add_left_cancel h

lemma divisibility {n : ℕ} [NeZero n] {ζ : ℂ} (hz : IsPrimitiveRoot ζ n) :
    n ∣ (sums n ζ).ncard - 1 := by
  classical
  let X := {z : ℂˣ // (z : ℂ) ∈ sums n ζ}
  let H := rootsOfUnity n ℂ
  letI : MulAction H X := {
    smul := fun g z => ⟨g.val * z.val, by
      simpa only [Units.val_mul] using sums_root_mul hz g z.property⟩
    one_smul := fun z => by apply Subtype.ext; exact one_mul z.val
    mul_smul := fun g h z => by apply Subtype.ext; exact mul_assoc g.val h.val z.val }
  have hstab (z : X) : MulAction.stabilizer H z = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    apply Subtype.ext
    have heq : g.val * z.val = z.val := congrArg Subtype.val hg
    exact mul_right_cancel (heq.trans (one_mul z.val).symm)
  have hdvd : Nat.card H ∣ Nat.card X := by
    rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab), Nat.card_prod]
    exact dvd_mul_left _ _
  have hH : Nat.card H = n := hz.card_rootsOfUnity
  rw [hH] at hdvd
  let Y := (sums n ζ) \ {0}
  let e : X ≃ Y := {
    toFun := fun z => ⟨(z.val : ℂ), z.property, by simpa using z.val.ne_zero⟩
    invFun := fun z => ⟨Units.mk0 z.val (by simpa using z.property.2), z.property.1⟩
    left_inv := fun z => by apply Subtype.ext; apply Units.ext; rfl
    right_inv := fun z => by apply Subtype.ext; rfl }
  have hz0 : (0 : ℂ) ∈ sums n ζ := ⟨∅, by simp⟩
  have hfin : (sums n ζ).Finite := Set.finite_range _
  have hcard : Nat.card X = (sums n ζ).ncard - 1 := by
    rw [Nat.card_congr e, Nat.card_coe_set_eq]
    dsimp only [Y]
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hz0), Set.ncard_singleton]
  rwa [hcard] at hdvd

lemma original_eq (n : ℕ) : OMA.S_oeis_a107861.a n =
    (sums n (Complex.exp (2 * Real.pi * Complex.I / n))).ncard := by
  unfold OMA.S_oeis_a107861.a sums
  congr 2
  funext S
  apply sum_congr rfl
  intro i _
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

end A107861

theorem OMA.solution : type_of% @OMA.S_oeis_a107861.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [A107861.original_eq]
    exact A107861.prime_count hp (Complex.isPrimitiveRoot_exp p hp.ne_zero)
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [A107861.original_eq]
    simpa using A107861.two_pow_count k
      (Complex.isPrimitiveRoot_exp (2 ^ (k + 1)) (by positivity))
  · intro n hn
    letI : NeZero n := ⟨by omega⟩
    rw [A107861.original_eq]
    exact A107861.divisibility (Complex.isPrimitiveRoot_exp n (by omega))
