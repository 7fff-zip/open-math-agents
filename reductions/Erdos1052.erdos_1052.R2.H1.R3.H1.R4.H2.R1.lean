import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

/-!
For an odd prime occurring at least twice in a unitary perfect number, the
product formula supplies its entire multiplicity through shifted components.
If just one component supplies it, its square divides that shift. At full
multiplicative order this implies the Wieferich congruence modulo its square.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R1

open Finset
open scoped Classical

-- Count primitive recipients satisfying the base-p Wieferich congruence.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ ∃ p ∈ R,
      orderOf (p : ZMod r) = 2 * n.factorization p ∧
      p ^ (r - 1) ≡ 1 [MOD r ^ 2])).card ≤ A

-- Count primitive recipients in the gcd of shifts from two different components.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.filter (fun r => r ≠ 2 ∧ ∃ p ∈ R, ∃ q ∈ n.primeFactors,
      q ≠ p ∧ r ∣ Nat.gcd (p ^ n.factorization p + 1) (q ^ n.factorization q + 1) ∧
      orderOf (p : ZMod r) = 2 * n.factorization p)).card ≤ C

lemma square_dvd_of_unique_source {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hre : 2 ≤ n.factorization r)
    (hunique : ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1) :
    r ^ 2 ∣ p ^ n.factorization p + 1 := by
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hval := congrArg (fun x : ℕ => x.factorization r) hprod
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization r =
    (2 * n).factorization r at hval
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Finset.sum_eq_single_of_mem p hp, Nat.factorization_mul (by decide) hnpos.ne',
    Finsupp.add_apply, add_comm 1] at hval
  · apply (hr.pow_dvd_iff_le_factorization (by positivity)).mpr
    omega
  · intro q hq hqp
    exact Nat.factorization_eq_zero_of_not_dvd (by simpa [add_comm] using hunique q hq hqp)

lemma wieferich_of_square_shift {p r e : ℕ} (hr : r.Prime) (he : 0 < e)
    (hsq : r ^ 2 ∣ p ^ e + 1) (hord : orderOf (p : ZMod r) = 2 * e) :
    p ^ (r - 1) ≡ 1 [MOD r ^ 2] := by
  let : Fact r.Prime := ⟨hr⟩
  have hmod := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  push_cast at hmod
  have hneg : (p : ZMod (r ^ 2)) ^ e = -1 := eq_neg_of_add_eq_zero_left hmod
  have hnz : (p : ZMod r) ≠ 0 := by
    intro hz
    have hd : r ∣ p ^ e + 1 := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hsq
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp [hz, zero_pow he.ne'] at h
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [hord] at hd
  obtain ⟨k, hk⟩ := hd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [hk, mul_comm 2 e, pow_mul, pow_mul, hneg]
  simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A + C, ?_⟩
  intro n hn S R hfour
  let W := n.primeFactors.filter (fun r => r ≠ 2 ∧ ∃ p ∈ R,
    orderOf (p : ZMod r) = 2 * n.factorization p ∧ p ^ (r - 1) ≡ 1 [MOD r ^ 2])
  let G := n.primeFactors.filter (fun r => r ≠ 2 ∧ ∃ p ∈ R, ∃ q ∈ n.primeFactors,
    q ≠ p ∧ r ∣ Nat.gcd (p ^ n.factorization p + 1) (q ^ n.factorization q + 1) ∧
    orderOf (p : ZMod r) = 2 * n.factorization p)
  apply le_trans (Finset.card_le_card (t := W ∪ G) ?_)
    ((Finset.card_union_le W G).trans (Nat.add_le_add (hA n hn hfour) (hC n hn hfour)))
  intro r hr
  obtain ⟨hrR, p, hpR, hd, hord⟩ := mem_filter.mp hr
  obtain ⟨hrn, hr2, hre⟩ := mem_filter.mp hrR
  have hprime := Nat.prime_of_mem_primeFactors hrn
  have hpn := (mem_filter.mp hpR).1
  by_cases hother : ∃ q ∈ n.primeFactors, q ≠ p ∧ r ∣ q ^ n.factorization q + 1
  · obtain ⟨q, hq, hqp, hdq⟩ := hother
    exact mem_union_right _ (mem_filter.mpr
      ⟨hrn, hr2, p, hpR, q, hq, hqp, Nat.dvd_gcd hd hdq, hord⟩)
  · have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hrn)
    have hsq := square_dvd_of_unique_source hn hpn hprime (by omega) (fun q hq hqp hdq =>
      hother ⟨q, hq, hqp, hdq⟩)
    have he := (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hpn)
    exact mem_union_left _ (mem_filter.mpr
      ⟨hrn, hr2, p, hpR, hord, wieferich_of_square_shift hprime he hsq hord⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R1
