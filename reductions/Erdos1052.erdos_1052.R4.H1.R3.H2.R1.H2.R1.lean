import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-!
A prime in the support of a unitary perfect number divides some component sum
q^e + 1. Strip odd factors from e as long as this divisibility persists.
The remaining exponent is either the exact power of two in e, or removing
an odd prime r produces a residue of order r modulo p. For p congruent to
two modulo three, this order cannot be three.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1

/-- For primes sufficiently close to -1 modulo powers of three, a divisor of a
generalized Fermat factor of a component occurs to even multiplicity in n. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, ∀ j m : ℕ, Odd m → n.factorization q = 2 ^ j * m →
      ∀ p : ℕ, p.Prime → 3 ^ K ∣ p + 1 → p ∣ q ^ (2 ^ j) + 1 →
        Even (n.factorization p)

/-- The corresponding parity obstruction for prime-order cyclotomic factors.
Here -q^t has prime order r modulo p, forcing r to divide p - 1. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, ∀ r t m : ℕ, r.Prime → 5 ≤ r → Odd m →
      n.factorization q = t * r * m →
      ∀ p : ℕ, p.Prime → 3 ^ K ∣ p + 1 → r ∣ p - 1 →
        orderOf (-(q : ZMod p) ^ t) = r → Even (n.factorization p)

lemma classify_factor {p q e : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (he : 0 < e) (hd : p ∣ q ^ e + 1) :
    (∃ j m : ℕ, Odd m ∧ e = 2 ^ j * m ∧ p ∣ q ^ (2 ^ j) + 1) ∨
    ∃ r t m : ℕ, r.Prime ∧ 5 ≤ r ∧ Odd m ∧ e = t * r * m ∧ r ∣ p - 1 ∧
      orderOf (-(q : ZMod p) ^ t) = r := by
  classical
  let P := fun d : ℕ => 0 < d ∧ (∃ m, Odd m ∧ e = d * m) ∧ p ∣ q ^ d + 1
  have hex : ∃ d, P d := ⟨e, he, ⟨1, odd_one, (Nat.mul_one e).symm⟩, hd⟩
  let d := Nat.find hex
  have hspec : P d := Nat.find_spec hex
  obtain ⟨hdpos, ⟨m, hm, hem⟩, hpd⟩ := hspec
  rcases d.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨j, hj⟩ | ⟨r, hr, hrd, hodd⟩
  · exact Or.inl ⟨j, m, hm, hj ▸ hem, hj ▸ hpd⟩
  obtain ⟨t, ht⟩ := hrd
  have hdt : d = t * r := ht.trans (Nat.mul_comm _ _)
  have htpos : 0 < t := by
    by_contra! h
    simp [show t = 0 by omega] at hdt
    omega
  have hlt : t < d := hdt ▸ (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt htpos)
  have hmin : ¬ p ∣ q ^ t + 1 := fun h =>
    (Nat.find_min hex hlt) ⟨htpos, ⟨r * m, hodd.mul hm, by rw [hem, hdt, Nat.mul_assoc]⟩, h⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let x := -(q : ZMod p) ^ t
  have hx : x ^ r = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hpd
    push_cast at hz
    dsimp [x]
    rw [hodd.neg_pow, ← pow_mul, ← hdt]
    linear_combination -hz
  have hx1 : x ≠ 1 := by
    intro h
    apply hmin
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    dsimp [x] at h
    linear_combination -h
  have hord : orderOf x = r := orderOf_eq_prime hx hx1
  have hx0 : x ≠ 0 := by
    intro h
    simp [h, zero_pow hr.ne_zero] at hx
  have hrp : r ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hr5 : 5 ≤ r := by
    have := hr.two_le
    obtain ⟨a, ha⟩ := hodd
    have := hp.two_le
    by_contra! h
    have h3 : r = 3 := by omega
    rw [h3] at hrp
    omega
  exact Or.inr ⟨r, t, m, hr, hr5, hm, hdt ▸ hem, hrp, hord⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn p hpn hp3 hodd => ?_⟩
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hprod : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) 2
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
  have he : 0 < n.factorization q := Nat.pos_of_ne_zero <|
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq)
  by_contra! h
  have hpow : 3 ^ padicValNat 3 (p + 1) ∣ p + 1 := pow_padicValNat_dvd
  apply (Nat.not_even_iff_odd.mpr hodd)
  rcases classify_factor hp hp3 he (by simpa only [Nat.add_comm 1] using hd) with
    ⟨j, m, hm, hj, hdiv⟩ | ⟨r, t, m, hr, hr5, hm, hdiv, hrp, hord⟩
  · exact hA n hn q hq j m hm hj p hp ((pow_dvd_pow 3 (by omega : A ≤ padicValNat 3 (p + 1))).trans hpow) hdiv
  · exact hB n hn q hq r t m hr hr5 hm hdiv p hp
      ((pow_dvd_pow 3 (by omega : B ≤ padicValNat 3 (p + 1))).trans hpow) hrp hord

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1
