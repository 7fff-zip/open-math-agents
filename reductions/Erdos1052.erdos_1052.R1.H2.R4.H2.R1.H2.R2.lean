import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

/-!
Write the even exponent of a source prime as e = u * m, with u its two-part
and m odd. The residue -q^u has order dividing m exactly when r divides
1 + q^e. Its order is either one or a nontrivial divisor of gcd(m,r-1).
Only repeated receiving primes congruent to one modulo four need these bounds.
Among half powers below r, at most one contributes, by parity of the two roots.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2

open scoped BigOperators Classical

/-- Contributions already present at the two-part of the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, r % 4 = 1 → 2 ≤ n.factorization r →
      (n.primeFactors.filter (fun q =>
        let e := n.factorization q
        q ≠ 2 ∧ 2 ≤ e ∧ Even e ∧ r ≤ q ^ (e / 2) ∧ r ∣ 1 + q ^ (ordProj[2] e))).card ≤ A

/-- Contributions with nontrivial odd order after removing the two-part. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, r % 4 = 1 → 2 ≤ n.factorization r →
      (n.primeFactors.filter (fun q =>
        let e := n.factorization q
        let d := orderOf (-((q : ZMod r) ^ (ordProj[2] e)))
        q ≠ 2 ∧ 2 ≤ e ∧ Even e ∧ r ≤ q ^ (e / 2) ∧
          1 < d ∧ d ∣ Nat.gcd (ordCompl[2] e) (r - 1))).card ≤ B

lemma count_le_valuation {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors.erase 2) (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    (hd : ∀ q ∈ S, r ∣ 1 + q ^ n.factorization q) : S.card ≤ n.factorization r := by
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hr
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdiv : r ^ S.card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hd).trans (Finset.prod_dvd_prod_of_subset _ _ _ hS)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hprime.ne_zero)
    (mul_ne_zero two_ne_zero hn.2.ne')).mpr hdiv r
  rw [Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    hprime.factorization_pow, Finsupp.single_eq_same, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hne, zero_add] at hle
  exact hle

private lemma cast_power {q r e : ℕ} :
    r ∣ 1 + q ^ e ↔ (q : ZMod r) ^ e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private lemma order_split {q r e : ℕ} [Fact r.Prime] (he : 0 < e) :
    r ∣ 1 + q ^ e ↔
      r ∣ 1 + q ^ (ordProj[2] e) ∨
        let d := orderOf (-((q : ZMod r) ^ (ordProj[2] e)))
        1 < d ∧ d ∣ Nat.gcd (ordCompl[2] e) (r - 1) := by
  let x := -((q : ZMod r) ^ (ordProj[2] e))
  have hm : Odd (ordCompl[2] e) := by
    rw [Nat.odd_iff, ← Nat.mod_two_ne_zero]
    exact fun h => Nat.not_dvd_ordCompl Nat.prime_two he.ne' (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hpow : x ^ (ordCompl[2] e) = -((q : ZMod r) ^ e) := by
    dsimp [x]
    rw [hm.neg_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hiff : r ∣ 1 + q ^ e ↔ orderOf x ∣ ordCompl[2] e := by
    rw [cast_power, orderOf_dvd_iff_pow_eq_one, hpow, neg_eq_iff_eq_neg]
  have hbase : r ∣ 1 + q ^ (ordProj[2] e) ↔ orderOf x = 1 := by
    rw [cast_power, orderOf_eq_one_iff]
    exact (neg_eq_iff_eq_neg).symm
  rw [hiff, hbase]
  change orderOf x ∣ ordCompl[2] e ↔ orderOf x = 1 ∨
    1 < orderOf x ∧ orderOf x ∣ Nat.gcd (ordCompl[2] e) (r - 1)
  constructor
  · intro hd
    have hmpos := Nat.ordCompl_pos 2 he.ne'
    have hpos := Nat.pos_of_dvd_of_pos hd hmpos
    by_cases hone : orderOf x = 1
    · exact Or.inl hone
    · have hx : x ≠ 0 := by
        intro hz
        have h := orderOf_dvd_iff_pow_eq_one.mp hd
        simp [hz, zero_pow hmpos.ne'] at h
      exact Or.inr ⟨by omega, Nat.dvd_gcd hd (ZMod.orderOf_dvd_card_sub_one hx)⟩
  · rintro (h | ⟨_, h⟩)
    · simp [h]
    · exact h.trans (Nat.gcd_dvd_left _ _)

private lemma half_root {q r e : ℕ} (he : Even e) (hd : r ∣ 1 + q ^ e) :
    ((q ^ (e / 2) : ℕ) : ZMod r) ^ 2 = -1 := by
  obtain ⟨k, hk⟩ := he
  rw [Nat.cast_pow, ← pow_mul, show e / 2 * 2 = e by omega]
  exact cast_power.mp hd

private lemma odd_root_unique {x y r : ℕ} [Fact r.Prime] (hr : Odd r)
    (hx : Odd x) (hy : Odd y) (hxr : x < r) (hyr : y < r)
    (h : (x : ZMod r) ^ 2 = (y : ZMod r) ^ 2) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with eq | neg
  · have hval := congrArg ZMod.val eq
    simpa [ZMod.val_natCast_of_lt hxr, ZMod.val_natCast_of_lt hyr] using hval
  · have hz : ((x + y : ℕ) : ZMod r) = 0 := by push_cast; rw [neg]; simp
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hklt : k < 2 := by
      by_contra! hge
      have := Nat.mul_le_mul_left r hge
      omega
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := hr
    interval_cases k <;> simp at hk <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨1 + A + B, fun n hn hs r hr => ?_⟩
  let e := n.factorization
  let S := (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ e q ∧ Even (e q))).filter
    (fun q => r ∣ 1 + q ^ e q)
  change S.card ≤ _
  have data {q} (hq : q ∈ S) :
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ≤ e q ∧ Even (e q) ∧ r ∣ 1 + q ^ e q := by
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hne, he, hev⟩ := Finset.mem_filter.mp hq
    exact ⟨hp, hne, he, hev, hd⟩
  by_cases hrep : 2 ≤ e r
  swap
  · have h := count_le_valuation hn hr S (fun _ hq => (data hq).1)
        (fun _ hq => (data hq).2.2.2.2)
    change S.card ≤ e r at h
    omega
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hr
  have prime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact r.Prime := ⟨prime⟩
  have odd := prime.odd_of_ne_two hne
  by_cases hS : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  obtain ⟨q, hq⟩ := hS
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (half_root (data hq).2.2.2.1 (data hq).2.2.2.2)
  have hfour : r % 4 = 1 := by obtain ⟨c, hc⟩ := odd; omega
  specialize hA n hn hs r hr hfour hrep
  specialize hB n hn hs r hr hfour hrep
  let T := S.filter (fun p => p ^ (e p / 2) < r)
  have hsmall : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp t ht
    obtain ⟨hpS, hpLt⟩ := Finset.mem_filter.mp hp
    obtain ⟨htS, htLt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hpn, hnep, hep, hevp, hdp⟩ := data hpS
    obtain ⟨htn, hnet, het, hevt, hdt⟩ := data htS
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hpt := Nat.prime_of_mem_primeFactors htn
    have same := odd_root_unique odd (hpp.odd_of_ne_two hnep).pow (hpt.odd_of_ne_two hnet).pow
      hpLt htLt ((half_root hevp hdp).trans (half_root hevt hdt).symm)
    have factors := congrArg Nat.primeFactors same
    rw [Nat.primeFactors_prime_pow (by omega : e p / 2 ≠ 0) hpp,
      Nat.primeFactors_prime_pow (by omega : e t / 2 ≠ 0) hpt] at factors
    exact Finset.singleton_inj.mp factors
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ e p ∧ Even (e p) ∧
    r ≤ p ^ (e p / 2) ∧ r ∣ 1 + p ^ (ordProj[2] (e p)))
  let V := n.primeFactors.filter (fun p : ℕ =>
    let d := orderOf (-((p : ZMod r) ^ (ordProj[2] (e p))))
    p ≠ 2 ∧ 2 ≤ e p ∧ Even (e p) ∧ r ≤ p ^ (e p / 2) ∧
      1 < d ∧ d ∣ Nat.gcd (ordCompl[2] (e p)) (r - 1))
  have cover : S ⊆ (T ∪ U) ∪ V := by
    intro p hp
    obtain ⟨hpn, hnep, hep, hevp, hdp⟩ := data hp
    simp only [Finset.mem_union]
    by_cases hlt : p ^ (e p / 2) < r
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp, hlt⟩))
    rcases (order_split (by omega : 0 < e p)).mp hdp with hb | hd
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hpn, hnep, hep, hevp, by omega, hb⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hpn, hnep, hep, hevp, by omega, hd⟩)
  calc
    S.card ≤ ((T ∪ U) ∪ V).card := Finset.card_le_card cover
    _ ≤ (T ∪ U).card + V.card := Finset.card_union_le _ _
    _ ≤ (T.card + U.card) + V.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + A + B := Nat.add_le_add (Nat.add_le_add hsmall hA) hB

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R2
