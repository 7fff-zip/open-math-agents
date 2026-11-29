import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1

/-!
# Fixed-degree bounds for suppliers in Erdős problem 1052

A congruence at depth K implies divisibility of p^d + 1, where 2*d is
the multiplicative order of the residue. The parity of d separates the
two bounds.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R1.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1

-- uses note #283198
-- Replace the varying power in the congruence by a fixed-degree divisibility test.
lemma half_order {r b j : ℕ} [hr : Fact r.Prime] (hr2 : 2 < r)
    (hb0 : 0 < b) (hb : b + 1 < r) (hj : r ∣ b ^ j + 1) :
    let d := orderOf (b : ZMod r) / 2
    1 < d ∧ orderOf (b : ZMod r) = 2 * d ∧ 2 * d ∣ r - 1 ∧
      j % (2 * d) = d ∧ r ∣ b ^ d + 1 := by
  let x : ZMod r := b
  have hx0 : x ≠ 0 := by
    intro h
    exact (not_le_of_gt (show b < r by omega))
      (Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff b r).mp h))
  have hfermat : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hfin : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨r - 1, by omega, hfermat⟩
  have hxj : x ^ j = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [x] using (ZMod.natCast_eq_zero_iff (b ^ j + 1) r).mpr hj
  have htwo : orderOf (x ^ j) = 2 :=
    (CharP.orderOf_eq_two_iff r (by omega)).mpr hxj
  have hdvd : 2 ∣ orderOf x := by
    simpa only [htwo] using orderOf_pow_dvd (x := x) j
  let d := orderOf x / 2
  change 1 < d ∧ orderOf x = 2 * d ∧ 2 * d ∣ r - 1 ∧
    j % (2 * d) = d ∧ r ∣ b ^ d + 1
  have hord : orderOf x = 2 * d := (Nat.mul_div_cancel' hdvd).symm
  have hpos : 0 < d := by
    have := hfin.orderOf_pos
    omega
  have hxdsq : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm d 2, ← hord, pow_orderOf_eq_one]
  have hxd : x ^ d = -1 :=
    (sq_eq_one_iff.mp hxdsq).resolve_left
      (pow_ne_one_of_lt_orderOf hpos.ne' (by omega : d < orderOf x))
  have hdegree : r ∣ b ^ d + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    change x ^ d + 1 = 0
    rw [hxd, neg_add_cancel]
  have hlarge : 1 < d := by
    by_contra! h
    have hd : d = 1 := by omega
    rw [hd, pow_one] at hdegree
    exact (not_le_of_gt hb) (Nat.le_of_dvd (by omega) hdegree)
  have hmod : j ≡ d [MOD orderOf x] := hfin.pow_eq_pow_iff_modEq.mp (hxj.trans hxd.symm)
  rw [hord] at hmod
  change j % (2 * d) = d % (2 * d) at hmod
  rw [Nat.mod_eq_of_lt (by omega : d < 2 * d)] at hmod
  have horderdiv := orderOf_dvd_of_pow_eq_one hfermat
  rw [hord] at horderdiv
  exact ⟨hlarge, hord, horderdiv, hmod, hdegree⟩

lemma lift_divides {r b d p K : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2)
    (hbd : r ∣ b ^ d + 1) (h : p ≡ b ^ (r ^ K) [MOD r ^ (K + 1)]) :
    r ^ (K + 1) ∣ p ^ d + 1 := by
  have hcop : ¬ r ∣ b ^ d := by
    intro hd
    exact hr.out.not_dvd_one (by simpa using Nat.dvd_sub hbd hd)
  have hone : 1 ≤ padicValNat r (b ^ d + 1) :=
    one_le_padicValNat_of_dvd (by omega) hbd
  have hval := padicValNat.pow_add_pow (hr.out.odd_of_ne_two hr2) hbd hcop
    ((hr.out.odd_of_ne_two hr2).pow (n := K))
  simp only [one_pow, padicValNat.pow, padicValNat.self hr.out.one_lt, mul_one] at hval
  have hdvd : r ^ (K + 1) ∣ (b ^ d) ^ (r ^ K) + 1 :=
    (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
  have hmod := (h.pow d).add_right 1
  rw [← pow_mul, mul_comm (r ^ K) d, pow_mul] at hmod
  exact (hmod.dvd_iff (dvd_refl _)).mpr hdvd

/-- Bound the fixed odd-degree factor for suppliers congruent to one modulo three. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∀ d : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p →
      1 < d → Odd d →
      orderOf (p : ZMod r) = 2 * d → n.factorization p % (2 * d) = d →
      p % 3 = 1 → ¬ r ^ (K + 1) ∣ p ^ d + 1

/-- Bound the fixed even-degree factor when four divides the residue field group order. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∀ d : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p →
      1 < d → Even d → 4 ∣ r - 1 →
      orderOf (p : ZMod r) = 2 * d → n.factorization p % (2 * d) = d →
      ¬ r ^ (K + 1) ∣ p ^ d + 1

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1.H2 := by
  intro hodd heven r hr U b
  let d := orderOf (b : ZMod r) / 2
  obtain ⟨Ko, ho⟩ := hodd r hr U d
  obtain ⟨Ke, he⟩ := heven r hr U d
  refine ⟨if Odd d then Ko else Ke, ?_⟩
  intro n hb0 hb hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31
    hlo h223 h991 h1783 h48 ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hpmod hj hdeep
  let : Fact r.Prime := ⟨((hS r).mp hrS).1⟩
  have hr2 : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (hadm r hrS).1
  obtain ⟨hd, hord, hdiv, hres, hbd⟩ := half_order hr2 (lt_of_lt_of_le (by decide : 0 < 2) hb0) hb hj
  change 1 < d at hd
  have hpord : orderOf (p : ZMod r) = 2 * d := by
    rw [← ZMod.natCast_mod p r, hpmod]
    exact hord
  have hres' : n.factorization p % (2 * d) = d := by
    rw [← Nat.mod_mod_of_dvd (n.factorization p) hdiv]
    exact hres
  have hforce := lift_divides (ne_of_gt hr2) hbd hdeep
  by_cases od : Odd d
  · rw [if_pos od] at hforce
    have hjodd : Odd (n.factorization p % (r - 1)) := by
      rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd (n.factorization p % (r - 1)) (dvd_mul_right 2 d),
        hres]
      exact Nat.odd_iff.mp od
    have hpEven := (hN S (by rfl) (fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩) hu).2
    have hp3 := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1.supplier_three
      ((hS r).mp hrS).1 hr2 ((hS p).mp hp).1 (hadm p hp).1 hjodd (hpEven p hp)).1
    exact ho n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783
      h48 ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hd od hpord hres' hp3 hforce
  · rw [if_neg od] at hforce
    have ed : Even d := Nat.not_odd_iff_even.mp od
    have hfour : 4 ∣ r - 1 := by
      obtain ⟨k, hk⟩ := ed
      have hdk : 2 * d = 4 * k := by
        rw [hk, ← two_mul k, ← Nat.mul_assoc]
        rfl
      exact (show 4 ∣ 2 * d from ⟨k, hdk⟩).trans hdiv
    exact he n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783
      h48 ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hd ed hfour hpord hres' hforce

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1
