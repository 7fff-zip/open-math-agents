import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R3

-- A counted prime is 7 modulo 8. Then 2 is a square modulo that prime,
-- and every nonzero square raised to the odd half of q - 1 is 1.
lemma seven_mod_eight_not_dvd_one_add_pow {q : ℕ} (hq : q.Prime)
    (h8 : q % 8 = 7) (a : ℕ) : ¬ q ∣ 1 + 2 ^ a := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  have hs0 : s ≠ 0 := by
    intro h
    exact htwo (by simpa [h] using hs)
  have half : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hodd : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hpower : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hs, ← pow_two, ← pow_mul, half]
    exact ZMod.pow_card_sub_one_eq_one hs0
  intro hd
  have hz : (1 : ZMod q) + (2 : ZMod q) ^ a = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) q).2 hd
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_right hz
  have heq := congrArg (fun z : ZMod q => z ^ ((q - 1) / 2)) hneg
  change ((2 : ZMod q) ^ a) ^ ((q - 1) / 2) = (-1 : ZMod q) ^ ((q - 1) / 2) at heq
  rw [← pow_mul, Nat.mul_comm a, pow_mul, hpower, one_pow, hodd.neg_one_pow] at heq
  exact htwo (by calc
    (2 : ZMod q) = 1 + 1 := by norm_num
    _ = -1 + 1 := congrArg (fun z : ZMod q => z + 1) heq
    _ = 0 := neg_add_cancel 1)

-- For a counted prime above c + 1 the balance must supply its divisor
-- through 1 + p for some p in S. The factors from b cannot supply it.
lemma predecessor_of_large_prime {c a q : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q.Prime) (h8 : q % 8 = 7)
    (hlarge : c + 1 < q) (hqS : q ∈ S)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors,
      (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ p ∈ S, q ∣ 1 + p := by
  have hodd := Nat.odd_iff.mp hc
  have hc0 : c ≠ 0 := by omega
  have hc2 : ¬ 2 ∣ c := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hfac := Nat.factorization_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hc0
  have hq' := Nat.prime_iff.mp hq
  have hfixed : ¬ q ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    apply hq'.not_dvd_finsetProd
    intro p hp hd
    by_cases hp2 : p = 2
    · subst p
      have h2 : (2 ^ a * c).factorization 2 = a := by
        rw [hfac, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd hc2, add_zero]
      rw [h2] at hd
      exact seven_mod_eight_not_dvd_one_add_pow hq h8 a hd
    · have hpPrime := Nat.prime_of_mem_primeFactors hp
      have hpNoPow : ¬ p ∣ 2 ^ a := fun hd =>
        hp2 ((Nat.dvd_prime_two_le Nat.prime_two hpPrime.two_le).mp
          ((Nat.prime_iff.mp hpPrime).dvd_of_dvd_pow hd))
      have hoddFac : (2 ^ a * c).factorization p = c.factorization p := by
        rw [hfac, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpNoPow, zero_add]
      rw [hoddFac] at hd
      have hpc : p ^ c.factorization p ≤ c :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c p)
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + p ^ c.factorization p) hd
      omega
  have hprod : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem (fun p => p) hqS
  have hd := dvd_mul_of_dvd_right hprod (2 * (2 ^ a * c))
  rw [← hbal] at hd
  exact (hq'.dvd_finsetProd_iff (fun p => 1 + p)).mp ((hq'.dvd_mul.mp hd).resolve_left hfixed)

/-- Large counted primes that occur as the odd part of another counted prime plus one. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1)
      let L := T.filter (fun q => c + 1 < q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (L ∩ T.image (fun p => ordCompl[2] (1 + p))).card ≤ K

/-- Large counted primes supplied by one plus a prime outside the counted set. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1)
      let L := T.filter (fun q => c + 1 < q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ((S \ T).biUnion (fun p => L.filter (fun q => q ∣ 1 + p))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨c + 2 + (K1 + K2), fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1)
  let L := T.filter (fun q => c + 1 < q)
  let U := L ∩ T.image (fun p => ordCompl[2] (1 + p))
  let V := (S \ T).biUnion (fun p => L.filter (fun q => q ∣ 1 + p))
  have hcover : T ⊆ Finset.range (c + 2) ∪ (U ∪ V) := by
    intro q hqT
    by_cases hlarge : c + 1 < q
    · apply Finset.mem_union.mpr
      right
      have hqL : q ∈ L := Finset.mem_filter.mpr ⟨hqT, hlarge⟩
      obtain ⟨hqS, _, h32, _⟩ := Finset.mem_filter.mp hqT
      have h8 : q % 8 = 7 := by
        have h32mod := Nat.dvd_iff_mod_eq_zero.mp h32
        omega
      have hq := (hpS q hqS).1
      obtain ⟨p, hp, hqp⟩ := predecessor_of_large_prime hc hq h8 hlarge hqS hbal
      by_cases hpT : p ∈ T
      · apply Finset.mem_union.mpr
        left
        refine Finset.mem_inter.mpr ⟨hqL, Finset.mem_image.mpr ⟨p, hpT, ?_⟩⟩
        obtain ⟨_, hrS, _⟩ := Finset.mem_filter.mp hpT
        have hprod := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
        have hoddDvd : q ∣ ordCompl[2] (1 + p) := by
          rw [← hprod] at hqp
          refine ((Nat.prime_iff.mp hq).dvd_mul.mp hqp).resolve_left ?_
          intro hd
          have hq2 := (Nat.prime_iff.mp hq).dvd_of_dvd_pow hd
          have hqeq := (Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hq2
          omega
        exact ((Nat.dvd_prime_two_le (hpS _ hrS).1 hq.two_le).mp hoddDvd).symm
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpT⟩,
          Finset.mem_filter.mpr ⟨hqL, hqp⟩⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr (by omega)))
  have hU : U.card ≤ K1 := hK1 a S ha hS4 hSsub hpS hbal
  have hV : V.card ≤ K2 := hK2 a S ha hS4 hSsub hpS hbal
  change T.card ≤ _
  calc
    T.card ≤ (Finset.range (c + 2) ∪ (U ∪ V)).card := Finset.card_le_card hcover
    _ ≤ c + 2 + (U ∪ V).card := by
      simpa only [Finset.card_range] using Finset.card_union_le (Finset.range (c + 2)) (U ∪ V)
    _ ≤ c + 2 + (K1 + K2) :=
      Nat.add_le_add_left ((Finset.card_union_le U V).trans (Nat.add_le_add hU hV)) _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R3_H2_R3
