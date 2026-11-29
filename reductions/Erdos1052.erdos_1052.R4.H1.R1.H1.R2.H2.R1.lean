import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

/-!
A prime divisor of the shortened seed determines an index d by the order of
2 modulo that prime. It divides the cyclotomic value at that index and is
1 modulo d. Within each index, two distinct primes in the class -1 modulo q
are at least d*q apart. This bounds small cyclotomic values to one prime each.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1

open Polynomial

/-- Bound the number of cyclotomic indices carrying a simple prime in the given
residue class. Only divisors of twice the shortened exponent that do not
divide the shortened exponent itself can occur as orders. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let b := ordCompl[q] a
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b →
    ((2 * b).divisors.filter (fun d => ¬ d ∣ b ∧ ∃ p ∈ n.primeFactors,
      n.factorization p = 1 ∧ q ∣ 1 + p ∧ d ∣ p - 1 ∧
      p ∣ ((cyclotomic d ℤ).eval 2).natAbs)).card ≤ D

/-- Bound the number of eligible prime factors in one cyclotomic value.
Two such factors must be separated by at least d*q, so only values large
enough to contain their product need a bound. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let b := ordCompl[q] a
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ 1 + 2 ^ b →
    ∀ d ∈ (2 * b).divisors, ¬ d ∣ b →
    let v := ((cyclotomic d ℤ).eval 2).natAbs
    let L := max (d + 1) (2 * q - 1)
    L * (L + d * q) ≤ v →
    (v.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p ∧ d ∣ p - 1)).card ≤ K

lemma order_at_seed {p b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hd : p ∣ 1 + 2 ^ b) :
    let d := orderOf (2 : ZMod p)
    d ∈ (2 * b).divisors ∧ ¬ d ∣ b ∧ d ∣ p - 1 ∧
      p ∣ ((cyclotomic d ℤ).eval 2).natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hneg : (2 : ZMod p) ^ b = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h
    linear_combination h
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hb.ne'] at hneg
    simp at hneg
  let d := orderOf (2 : ZMod p)
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  have hdp0 : 0 < d := Nat.pos_of_dvd_of_pos hdp (by have := hp.two_le; omega)
  have hroot := (IsPrimitiveRoot.orderOf (2 : ZMod p)).isRoot_cyclotomic hdp0
  have hcast := cyclotomic.eval_apply (2 : ℤ) d (Int.castRingHom (ZMod p))
  have hz : (((cyclotomic d ℤ).eval 2 : ℤ) : ZMod p) = 0 := by
    simpa using hcast.symm.trans (show (cyclotomic d (ZMod p)).eval _ = 0 by simpa using hroot)
  refine ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ?_, by positivity⟩, ?_, hdp,
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)⟩
  · rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  · intro h
    have hone := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg] at hone
    apply htwo
    linear_combination -hone

lemma collision_bound {d q v p r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hv : 0 < v) (hpr : p < r) (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2)
    (hpv : p ∣ v) (hrv : r ∣ v) (hdp : d ∣ p - 1) (hdr : d ∣ r - 1)
    (hqp : q ∣ 1 + p) (hqr : q ∣ 1 + r) :
    let L := max (d + 1) (2 * q - 1)
    L * (L + d * q) ≤ v := by
  have hpge := hp.two_le
  have hdle := Nat.le_of_dvd (by omega : 0 < p - 1) hdp
  have hqle := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.two_mul_le_of_odd_prime_dvd_one_add_odd
    hq hq2 (hp.odd_of_ne_two hp2) hqp
  have hl : max (d + 1) (2 * q - 1) ≤ p := max_le (by omega) (by omega)
  have hcop : d.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hh := Nat.dvd_sub hqp (h.trans hdp)
    have h2 : q ∣ 2 := by convert hh using 1; omega
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have hdgap : d ∣ r - p := by convert Nat.dvd_sub hdr hdp using 1; omega
  have hqgap : q ∣ r - p := by convert Nat.dvd_sub hqr hqp using 1; omega
  have hgap := Nat.le_of_dvd (by omega : 0 < r - p) (hcop.mul_dvd_of_dvd_of_dvd hdgap hqgap)
  exact (Nat.mul_le_mul hl (by omega : max (d + 1) (2 * q - 1) + d * q ≤ r)).trans
    (Nat.le_of_dvd hv ((hp.coprime_iff_not_dvd.mpr fun h =>
      hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)).mul_dvd_of_dvd_of_dvd hpv hrv))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨K, hK⟩
  refine ⟨max 1 K * D, ?_⟩
  intro n q hn ha hq hq2
  dsimp only
  intro hval hsize
  let b := ordCompl[q] (n.factorization 2)
  let S := (1 + 2 ^ b).primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have hb : 0 < b := Nat.ordCompl_pos q (by omega)
  have spec (p) (hp : p ∈ S) := order_at_seed
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hb
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have hindices : (S.image f).card ≤ D := by
    apply le_trans (Finset.card_le_card _) (hD n q hn ha hq hq2 hval hsize)
    rintro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hd, hnd, hdp, hv⟩ := spec p hp
    obtain ⟨_, he, hqp⟩ := Finset.mem_filter.mp hp
    have hpn : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      decide
    exact Finset.mem_filter.mpr ⟨hd, hnd, p, hpn, he, hqp, hdp, hv⟩
  have hfiber (d) (hd : d ∈ S.image f) : (S.filter (fun p => f p = d)).card ≤ max 1 K := by
    let T := S.filter (fun p => f p = d)
    let v := ((cyclotomic d ℤ).eval 2).natAbs
    have hv : 0 < v := Int.natAbs_pos.mpr (cyclotomic_pos' d (by decide : (1 : ℤ) < 2)).ne'
    have props (p) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ∣ v ∧ n.factorization p = 1 ∧
        q ∣ 1 + p ∧ d ∣ p - 1 := by
      obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, he, hqp⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, _, hdp, hpv⟩ := spec p hs
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h := Nat.dvd_of_mem_primeFactors hm
        have heven : 2 ∣ 2 ^ b := dvd_pow_self 2 hb.ne'
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left heven).mp h)
      change f p = d at heq
      change f p ∣ p - 1 at hdp
      change p ∣ ((cyclotomic (f p) ℤ).eval 2).natAbs at hpv
      rw [heq] at hdp hpv
      exact ⟨Nat.prime_of_mem_primeFactors hm, hp2, hpv, he, hqp, hdp⟩
    by_cases hsmall : T.card ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    obtain ⟨p, hp, r, hr, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have pair (x y) (hx : x ∈ T) (hy : y ∈ T) (hlt : x < y) :
        max (d + 1) (2 * q - 1) * (max (d + 1) (2 * q - 1) + d * q) ≤ v := by
      obtain ⟨hxp, hx2, hxv, _, hxq, hxd⟩ := props x hx
      obtain ⟨hyp, _, hyv, _, hyq, hyd⟩ := props y hy
      exact collision_bound hq hq2 hv hlt hxp hyp hx2 hxv hyv hxd hyd hxq hyq
    have hlarge : max (d + 1) (2 * q - 1) * (max (d + 1) (2 * q - 1) + d * q) ≤ v := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact pair p r hp hr h
      · exact pair r p hr hp h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hzdiv, hznd, _, _⟩ := spec z hz
    refine le_trans (Finset.card_le_card ?_) ((hK n q hn ha hq hq2 hval hsize _ hzdiv hznd hlarge).trans
      (le_max_right _ _))
    intro x hx
    obtain ⟨hprime, _, hdiv, he, hshift, horder⟩ := props x hx
    exact Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hdiv hv.ne', he, hshift, horder⟩
  exact (Finset.card_le_mul_card_image S (max 1 K) hfiber).trans (Nat.mul_le_mul_left _ hindices)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1
