import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3
-- Credit: @jannces

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R2

/-- Supplier lemma (a consequence of sigma*(n) = 2n = prod (1 + p^e)): an odd prime `q`
with `q^2 ∣ n` gets its copies either from `2^a + 1` (with multiplicity at least 2)
or from some factor `1 + p^e` with `p` an odd prime of `n` different from `q`. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime → q ≠ 2 →
    2 ≤ n.factorization q →
    q ^ 2 ∣ 2 ^ n.factorization 2 + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ q ∣ 1 + p ^ n.factorization p

/-- Case where the repeated Fermat-factor prime `q` divides `2^a + 1` at least twice. -/
def H2 : Prop := ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ a.factorization 2 →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ (2 ^ a.factorization 2) + 1 → 2 ≤ n.factorization q →
    q ^ 2 ∣ 2 ^ a + 1 → q ≤ Q

/-- Case where the repeated Fermat-factor prime `q` is supplied by an odd prime `p ≠ q` of `n`. -/
def H3 : Prop := ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ a.factorization 2 →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ (2 ^ a.factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ (2 ^ a.factorization 2) + 1 → 2 ≤ n.factorization q →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧ q ∣ 1 + p ^ n.factorization p) → q ≤ Q

lemma ord_lemma (q v : ℕ) (hq : q.Prime) (hd : q ∣ 2 ^ (2 ^ v) + 1) : 2 ^ (v + 1) ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ (2 ∣ 2 ^ (2 ^ v) + 1) := by
      rw [Nat.dvd_add_right (dvd_pow_self 2 (by positivity))]; norm_num
    exact this hd
  have h2 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have : Fact (2 < q) := ⟨h2⟩
  have hm : ((2 : ZMod q)) ^ (2 ^ v) = -1 := by
    have : ((2 ^ (2 ^ v) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hm
    exact one_ne_zero (neg_eq_zero.1 hm.symm)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf (2 : ZMod q) = 2 ^ (v + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hm]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hm]; norm_num
  rw [← ho]; exact ZMod.orderOf_dvd_card_sub_one hne

lemma v_lt_of_dvd (q v : ℕ) (hq : q.Prime) (hd : q ∣ 2 ^ (2 ^ v) + 1) : v < q := by
  have h := ord_lemma q v hq hd
  have hpos : 0 < q - 1 := by have := hq.two_le; omega
  have h1 := Nat.le_of_dvd hpos h
  have h2 : v < 2 ^ (v + 1) := lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨Q, hQ⟩ := h2
  obtain ⟨Q', hQ'⟩ := h3
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2.H3
  refine ⟨2 ^ (2 ^ (Q + Q')) + 1, fun n hn => ?_⟩
  intro S R c a hS hR ha hv hsum hsub h5
  have hF : 0 < 2 ^ (2 ^ a.factorization 2) + 1 := by positivity
  by_cases hg : Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1) = 1
  · rw [hg]; exact Nat.le_add_left 1 _
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
  have hqc : q ∣ c := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  have hqF : q ∣ 2 ^ (2 ^ a.factorization 2) + 1 := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  have hqR : q ∈ R := by
    obtain ⟨p, hpR, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 hqc
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hpR).1
    have := (Nat.prime_dvd_prime_iff_eq hq hpP).1 (hq.dvd_of_dvd_pow hqp)
    rw [this]; exact hpR
  have hqR' := Finset.mem_filter.1 hqR
  have hq2 : q ≠ 2 := hqR'.2.1
  have hpos : 0 < n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by
      rw [Nat.support_factorization]; exact hqR'.1))
  have he : 2 ≤ n.factorization q := by have := hqR'.2.2; omega
  have hqle : q ≤ Q + Q' := by
    rcases h1 n hn q hq hq2 he with hA | hB
    · have := hQ n hn hS hR ha hv hsum hsub q hq hqF he hA; omega
    · have := hQ' n hn hS hR ha hv hsum hsub q hq hqF he hB; omega
  have hvq := v_lt_of_dvd q _ hq hqF
  calc Nat.gcd c (2 ^ (2 ^ a.factorization 2) + 1) ≤ 2 ^ (2 ^ a.factorization 2) + 1 :=
        Nat.le_of_dvd hF (Nat.gcd_dvd_right _ _)
    _ ≤ 2 ^ (2 ^ (Q + Q')) + 1 := by
        gcongr
        · norm_num
        · norm_num
        · omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R2
