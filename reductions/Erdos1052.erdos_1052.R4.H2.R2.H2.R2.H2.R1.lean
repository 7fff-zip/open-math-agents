import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

/-!
Assign each counted prime to one witnessing component. The fibers are controlled by the
prime divisors of a single gcd. Representatives of distinct fibers give a matching in
which each label divides both factors of an odd-power factorization of the shift.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R1

open Finset

/-- Bound the odd prime divisors shared by one exponent and its shifted prime power. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    (((Nat.gcd e (q ^ e + 1)).primeFactors).erase 2).card ≤ L

/-- Bound families of components with distinct odd primes shared between the
two factors of an odd-power factorization of each shifted component. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ T : Finset ℕ,
    T ⊆ n.primeFactors → ∀ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) →
    (∀ q ∈ T, (f q).Prime ∧ f q ≠ 2 ∧ ∃ d k : ℕ, Odd k ∧
      n.factorization q = d * k ∧
      f q ∣ Nat.gcd (q ^ d + 1) ((q ^ n.factorization q + 1) / (q ^ d + 1))) →
    T.card ≤ M

/-- The cofactor of x + 1 in x^k + 1 reduces to k modulo every prime of x + 1. -/
lemma cofactor_mod {p x k : ℕ} (hk : Odd k) (hx : p ∣ x + 1) :
    (((x ^ k + 1) / (x + 1) : ℕ) : ZMod p) = (k : ZMod p) := by
  have hd : x + 1 ∣ x ^ k + 1 := by
    simpa using (hk.nat_add_dvd_pow_add_pow (x := x) (y := 1))
  have hmul := Nat.div_mul_cancel hd
  have hint : (((x ^ k + 1) / (x + 1) : ℕ) : ℤ) * ((x : ℤ) + 1) = (x : ℤ) ^ k + 1 := by
    exact_mod_cast hmul
  have hsum := geom_sum_mul_neg (-(x : ℤ)) k
  rw [hk.neg_pow] at hsum
  have hpoly : (((x ^ k + 1) / (x + 1) : ℕ) : ℤ) =
      ∑ i ∈ range k, (-(x : ℤ)) ^ i := by
    apply mul_right_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    linear_combination hint - hsum
  have hz : -(x : ZMod p) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    push_cast at h
    linear_combination -h
  have hmod := congrArg (fun a : ℤ => (a : ZMod p)) hpoly
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_neg, hz, one_pow,
    sum_const, card_range, nsmul_one] using hmod

/-- Removing one copy of p from the exponent preserves the shifted congruence
by Fermat, and the cofactor still contains p by the geometric sum. -/
lemma ramified_split {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : p ∣ q ^ e + 1) (he : p ∣ e) :
    ∃ d k : ℕ, Odd k ∧ e = d * k ∧
      p ∣ Nat.gcd (q ^ d + 1) ((q ^ e + 1) / (q ^ d + 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd⟩ := he
  rw [Nat.mul_comm] at hd
  refine ⟨d, p, hp.odd_of_ne_two hp2, hd, ?_⟩
  rw [hd, pow_mul] at hs ⊢
  have hsmall : p ∣ q ^ d + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at h ⊢
    rwa [ZMod.pow_card] at h
  apply Nat.dvd_gcd hsmall
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [cofactor_mod (hp.odd_of_ne_two hp2) hsmall, ZMod.natCast_self]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H2 := by
  classical
  rintro ⟨L, hL⟩ ⟨M, hM⟩
  refine ⟨L * M, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧
    ∃ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 ∧ p ∣ n.factorization q)
  change S.card ≤ L * M
  let witness (p : ℕ) := if h : p ∈ S then (mem_filter.mp h).2.2.choose else 0
  have hw (p : ℕ) (hp : p ∈ S) : witness p ∈ n.primeFactors ∧
      p ∣ witness p ^ n.factorization (witness p) + 1 ∧ p ∣ n.factorization (witness p) := by
    simpa only [witness, dif_pos hp] using (mem_filter.mp hp).2.2.choose_spec
  let T := S.image witness
  have hT (q : ℕ) (hq : q ∈ T) : ∃ p ∈ S, witness p = q := mem_image.mp hq
  let label (q : ℕ) := if h : q ∈ T then (hT q h).choose else 0
  have hlabel (q : ℕ) (hq : q ∈ T) : label q ∈ S ∧ witness (label q) = q := by
    simpa only [label, dif_pos hq] using (hT q hq).choose_spec
  have hsub : T ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hT q hq
    exact (hw p hp).1
  have hmatch : T.card ≤ M := by
    apply hM n hn T hsub label
    · intro a ha b hb hab
      rw [← (hlabel a ha).2, ← (hlabel b hb).2, hab]
    · intro q hq
      obtain ⟨hp, heq⟩ := hlabel q hq
      obtain ⟨hmem, hodd, _⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hmem
      have hdiv := (hw (label q) hp).2
      rw [heq] at hdiv
      exact ⟨hprime, hodd, ramified_split hprime hodd hdiv.1 hdiv.2⟩
  apply le_trans (card_le_mul_card_image S L ?_) (Nat.mul_le_mul_left L hmatch)
  intro q hq
  apply le_trans (card_le_card ?_) (hL n hn q (hsub hq))
  intro p hp
  obtain ⟨hpS, hqeq⟩ := mem_filter.mp hp
  obtain ⟨hpMem, hp2, _⟩ := mem_filter.mp hpS
  have hh := (hw p hpS).2
  rw [hqeq] at hh
  apply mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ?_⟩
  exact ⟨Nat.prime_of_mem_primeFactors hpMem, Nat.dvd_gcd hh.2 hh.1,
    fun h => Nat.succ_ne_zero _ (Nat.gcd_eq_zero_iff.mp h).2⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R1
