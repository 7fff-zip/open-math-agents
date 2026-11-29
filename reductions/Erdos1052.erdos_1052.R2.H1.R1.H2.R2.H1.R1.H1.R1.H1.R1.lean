import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-!
# External suppliers for repeated primes of unitary perfect numbers

Separate the supplier from the power of two and split the odd suppliers by exponent parity.
For odd exponents, distinguish the linear factor from factors requiring nontrivial order.
-/

-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-- Suppliers from the power of two. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ∣ p + 1)
    4 ≤ S.card → (T.filter (fun q => q ∣ 2 ^ n.factorization 2 + 1)).card ≤ K

/-- Even exponents force the supported prime to be 1 modulo 4. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ∣ p + 1)
    4 ≤ S.card → (T.filter (fun q => q % 4 = 1 ∧ ∃ r ∈ R, Even (n.factorization r) ∧
      q ∣ 1 + r ^ n.factorization r)).card ≤ K

/-- Linear factors from odd exponents give strictly descending prime pairs. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ∣ p + 1)
    4 ≤ S.card → (T.filter (fun q => ∃ r ∈ R, Odd (n.factorization r) ∧ q < r ∧ q ∣ r + 1)).card ≤ K

/-- The nonlinear odd-exponent factors require a common divisor of the exponent and q - 1. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ∣ p + 1)
    4 ≤ S.card → (T.filter (fun q => ∃ r ∈ R, Odd (n.factorization r) ∧ q ∣ 1 + r ^ n.factorization r ∧
      ¬ q ∣ r + 1 ∧ ¬ Nat.Coprime (n.factorization r) (q - 1))).card ≤ K

lemma pow_eq_neg_one_of_dvd {q r e : ℕ} (h : q ∣ 1 + r ^ e) :
    (r : ZMod q) ^ e = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff (1 + r ^ e) q).2 h
  push_cast at hz
  exact eq_neg_of_add_eq_zero_right hz

lemma mod_four_of_even_supplier {q r e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : Even e) (hd : q ∣ 1 + r ^ e) : q % 4 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := he
  have hs := pow_eq_neg_one_of_dvd hd
  rw [hk, ← two_mul, mul_comm 2 k, pow_mul] at hs
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have hodd := hq.eq_two_or_odd.resolve_left hq2
  omega

lemma lt_of_linear_supplier {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : q ∣ r + 1) : q < r := by
  have hodd := hr.eq_two_or_odd.resolve_left hr2
  have htwo : 2 ∣ r + 1 := by omega
  have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hq2 (((Nat.dvd_prime hq).mp h).resolve_left (by decide)).symm
  have hle := Nat.le_of_dvd (Nat.succ_pos r) (hc.mul_dvd_of_dvd_of_dvd htwo hd)
  have hqpos := hq.one_lt
  omega

lemma not_coprime_of_nonlinear_supplier {q r e : ℕ} (hq : q.Prime)
    (he : Odd e) (hd : q ∣ 1 + r ^ e) (hl : ¬ q ∣ r + 1) :
    ¬ Nat.Coprime e (q - 1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hp : (-(r : ZMod q)) ^ e = 1 := by
    rw [he.neg_pow, pow_eq_neg_one_of_dvd hd, neg_neg]
  have hn : -(r : ZMod q) ≠ 0 := by
    intro hn
    have he0 : e ≠ 0 := by
      obtain ⟨k, hk⟩ := he
      omega
    rw [hn, zero_pow he0] at hp
    exact zero_ne_one hp
  intro hc
  have ho := Nat.eq_one_of_dvd_coprimes hc
    (orderOf_dvd_of_pow_eq_one hp) (ZMod.orderOf_dvd_card_sub_one hn)
  have hr := orderOf_eq_one_iff.mp ho
  apply hl
  apply (ZMod.natCast_eq_zero_iff (r + 1) q).1
  push_cast
  rw [← hr, add_neg_cancel]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩ ⟨K4, hK4⟩
  refine ⟨K1 + K2 + K3 + K4, fun n hn => ?_⟩
  dsimp only
  intro hS
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧ ∃ p ∈ S, 2 * q ∣ p + 1)
  let T1 := T.filter (fun q => q ∣ 2 ^ n.factorization 2 + 1)
  let T2 := T.filter (fun q => q % 4 = 1 ∧ ∃ r ∈ R, Even (n.factorization r) ∧
      q ∣ 1 + r ^ n.factorization r)
  let T3 := T.filter (fun q => ∃ r ∈ R, Odd (n.factorization r) ∧ q < r ∧ q ∣ r + 1)
  let T4 := T.filter (fun q => ∃ r ∈ R, Odd (n.factorization r) ∧ q ∣ 1 + r ^ n.factorization r ∧
      ¬ q ∣ r + 1 ∧ ¬ Nat.Coprime (n.factorization r) (q - 1))
  have cover :
      (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
        (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
        (∃ p ∈ S, 2 * q ∣ p + 1) ∧
        (q ∣ 2 ^ n.factorization 2 + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ n.factorization r))) ⊆
        T1 ∪ T2 ∪ T3 ∪ T4 := by
    intro q hq
    obtain ⟨hqR, hq5, hqe, hunique, hp, hseed⟩ := Finset.mem_filter.mp hq
    have hqT : q ∈ T := Finset.mem_filter.mpr ⟨hqR, hq5, hqe, hunique, hp⟩
    rcases hseed with htwo | ⟨r, hrR, hrd⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, htwo⟩)))
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
    have hq2 := (Finset.mem_filter.mp hqR).2.1
    rcases Nat.even_or_odd (n.factorization r) with he | ho
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hqT, mod_four_of_even_supplier hqprime hq2 he hrd, r, hrR, he, hrd⟩)))
    by_cases hl : q ∣ r + 1
    · have hrprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrR).1
      have hr2 := (Finset.mem_filter.mp hrR).2.1
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqT, r, hrR, ho,
          lt_of_linear_supplier hqprime hq2 hrprime hr2 hl, hl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqT, r, hrR, ho, hrd, hl, not_coprime_of_nonlinear_supplier hqprime ho hrd hl⟩)
  apply (Finset.card_le_card cover).trans
  calc
    (T1 ∪ T2 ∪ T3 ∪ T4).card ≤ (T1 ∪ T2 ∪ T3).card + T4.card :=
      Finset.card_union_le _ _
    _ ≤ (T1 ∪ T2).card + T3.card + T4.card :=
      add_le_add (Finset.card_union_le _ _) le_rfl
    _ ≤ T1.card + T2.card + T3.card + T4.card :=
      add_le_add (add_le_add (Finset.card_union_le _ _) le_rfl) le_rfl
    _ ≤ K1 + K2 + K3 + K4 := add_le_add
      (add_le_add (add_le_add (hK1 n hn hS) (hK2 n hn hS)) (hK3 n hn hS)) (hK4 n hn hS)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
