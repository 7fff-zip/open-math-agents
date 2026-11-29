import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1

/-!
# Reduction of Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H2

For `b = 2 ^ a * c` (`Odd c`, `5 ≤ a`), `2 ^ a + 1` divides `u = ∏ p ∈ b.primeFactors, (1 + p ^ v_p(b))`,
and hence divides `(2 * b) * (∏ q ∈ S, q) = 2 ^ (a + 1) * c * (∏ q ∈ S, q)`.
Consequently, every prime `p ∈ (2 ^ a + 1).primeFactors` exceeding `c` satisfies:
1. `p ∈ S` (since `p` is odd and `¬ p ∣ c`),
2. `¬ p ^ 2 ∣ 2 ^ a + 1` (since `p` appears to the first power on the right-hand side), and
3. `∀ q ∈ S, ¬ p ∣ 1 + q` (since `p` already divides `2 ^ a + 1 ∣ u`, consuming its single
   copy on the right-hand side).

We split `a` by parity:
- `H1` (`Odd a`): `3 ∣ 2 ^ a + 1`, carrying the `p ∈ S`, `¬ p ^ 2 ∣ 2 ^ a + 1`, and
  `∀ q ∈ S, ¬ p ∣ 1 + q` properties for all `p ∈ (2 ^ a + 1).primeFactors` with `c < p`.
- `H2` (`Even a`): `¬ 3 ∣ 2 ^ a + 1`, and every `p ∈ (2 ^ a + 1).primeFactors` satisfies `p % 4 = 1`,
  carrying the same properties for `c < p`.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1

open scoped BigOperators Classical

private lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])

private lemma not_three_dvd_two_pow_even_add_one {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  intro h
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, hmod] at h0
  omega

private lemma prime_mod_four_eq_one_of_dvd_two_pow_even_add_one {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : Even a) (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  obtain ⟨m, rfl⟩ := ha
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := (2 ^ m : ℕ)
  have hsq : x ^ 2 = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (m + m) + 1) p).mpr hd
    rw [show m + m = 2 * m by omega, mul_comm, pow_mul] at h0
    have h0' : x ^ 2 + 1 = 0 := by
      dsimp only [x]
      push_cast at h0 ⊢
      exact h0
    exact eq_neg_iff_add_eq_zero.mpr h0'
  have h4 : x ^ 4 = 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hsq]
      _ = 1 := by ring
  have hne1 : x ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) hd2
    have hge := hp.two_le
    exact hp2 (le_antisymm hle hge)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
    have h10 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg hsq
      simpa using this.symm
    exact one_ne_zero h10
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hndvd2 : ¬ orderOf x ∣ 2 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord : orderOf x = 4 := by
    have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases h : orderOf x
    · exact absurd (by decide : 1 ∣ 2) hndvd2
    · exact absurd (dvd_refl 2) hndvd2
    · exact absurd hdvd4 (by decide)
    · rfl
  have h4dvd : 4 ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  omega

private lemma large_fermat_prime_props {c a p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a) (hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hp_pf : p ∈ (2 ^ a + 1).primeFactors) (hpc : c < p) :
    p ∈ S ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hpdvd : p ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp_pf
  have hp2 : p ≠ 2 := by
    intro h; subst h
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2).mp hpdvd)
  have hcpos : 0 < c := hc.pos
  have hndvd_c : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hcpos hpc
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hcpos.ne'
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hbfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hcpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hnot2c : ¬ 2 ∣ c := by obtain ⟨k, rfl⟩ := hc; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot2c, add_zero]
  have h2a_dvd_u : 2 ^ a + 1 ∣ ∏ r ∈ (2 ^ a * c).primeFactors, (1 + r ^ (2 ^ a * c).factorization r) := by
    have h := Finset.dvd_prod_of_mem (fun r => 1 + r ^ (2 ^ a * c).factorization r) h2mem
    simpa [hbfac2, add_comm] using h
  have hSprod0 : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hSp q hq).1.ne_zero)
  have hrhs0 : (2 * (2 ^ a * c)) * (∏ q ∈ S, q) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hb0) hSprod0
  have hrhs_fac : ((2 * (2 ^ a * c)) * (∏ q ∈ S, q)).factorization p = if p ∈ S then 1 else 0 := by
    rw [Nat.factorization_mul (mul_ne_zero (by decide) hb0) hSprod0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) hb0, Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hcpos.ne', Finsupp.add_apply]
    have h2f : (2 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two]
      exact Finsupp.single_eq_of_ne hp2
    have h2af : (2 ^ a).factorization p = 0 := by
      rw [Nat.prime_two.factorization_pow]
      exact Finsupp.single_eq_of_ne hp2
    have hcf : c.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_c
    have hSf : (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
      rw [Nat.factorization_prod (fun q hq => (hSp q hq).1.ne_zero), Finsupp.finsetSum_apply]
      split_ifs with hpS
      · rw [Finset.sum_eq_single p]
        · exact (hSp p hpS).1.factorization_self
        · intro q hq hqp
          rw [(hSp q hq).1.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
        · intro h; exact absurd hpS h
      · apply Finset.sum_eq_zero
        intro q hq
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        rw [(hSp q hq).1.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    omega
  have hp_dvd_rhs : p ∣ (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
    rw [← hbal]
    exact (hpdvd.trans h2a_dvd_u).trans (dvd_mul_right _ _)
  have hp_fac_ge1 : 1 ≤ ((2 * (2 ^ a * c)) * (∏ q ∈ S, q)).factorization p :=
    hpp.factorization_pos_of_dvd hrhs0 hp_dvd_rhs
  have hpS : p ∈ S := by
    by_contra hnot
    rw [hrhs_fac, if_neg hnot] at hp_fac_ge1
    omega
  have hrhs_fac1 : ((2 * (2 ^ a * c)) * (∏ q ∈ S, q)).factorization p = 1 := by
    rw [hrhs_fac, if_pos hpS]
  have hnot_sq : ¬ p ^ 2 ∣ 2 ^ a + 1 := by
    intro hsq
    have hsq_rhs : p ^ 2 ∣ (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
      rw [← hbal]
      exact (hsq.trans h2a_dvd_u).trans (dvd_mul_right _ _)
    have hge2 := (hpp.pow_dvd_iff_le_factorization hrhs0).mp hsq_rhs
    omega
  have hnot_shift : ∀ q ∈ S, ¬ p ∣ 1 + q := by
    intro q hq hpq
    have hsq_rhs : p ^ 2 ∣ (2 * (2 ^ a * c)) * (∏ r ∈ S, r) := by
      rw [← hbal, sq]
      exact Nat.mul_dvd_mul (hpdvd.trans h2a_dvd_u) (hpq.trans (Finset.dvd_prod_of_mem _ hq))
    have hge2 := (hpp.pow_dvd_iff_le_factorization hrhs0).mp hsq_rhs
    omega
  exact ⟨hpS, hnot_sq, hnot_shift⟩

/-- Odd-exponent case (`Odd a`): `3 ∣ 2 ^ a + 1`, and every `p ∈ (2 ^ a + 1).primeFactors`
with `c < p` lies in `S`, satisfies `¬ p ^ 2 ∣ 2 ^ a + 1`, and divides no shift `1 + q` (`q ∈ S`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Odd a → 5 ≤ a → 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
        p ∈ S ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q) →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

/-- Even-exponent case (`Even a`): `¬ 3 ∣ 2 ^ a + 1`, every `p ∈ (2 ^ a + 1).primeFactors`
satisfies `p % 4 = 1`, and every `p > c` lies in `S`, satisfies `¬ p ^ 2 ∣ 2 ^ a + 1`,
and divides no shift `1 + q` (`q ∈ S`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Even a → 5 ≤ a → ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q)) ≤ Nat.sqrt c →
      (∀ p ∈ (2 ^ a + 1).primeFactors, p % 4 = 1) →
      (∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
        p ∈ S ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q) →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 c hc hcsq
  obtain ⟨B₁, hB₁⟩ := h1 c hc hcsq
  obtain ⟨B₂, hB₂⟩ := h2 c hc hcsq
  refine ⟨max B₁ B₂, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSI hSp hbal hgcd
  have hlarge : ∀ p ∈ (2 ^ a + 1).primeFactors, c < p →
      p ∈ S ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ ∀ q ∈ S, ¬ p ∣ 1 + q :=
    fun p hp hpc => large_fermat_prime_props hc ha5 hSp hbal hp hpc
  rcases Nat.even_or_odd a with heven | hodd
  · have hmod4 : ∀ p ∈ (2 ^ a + 1).primeFactors, p % 4 = 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        intro h; subst h
        have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2).mp hpd)
      exact prime_mod_four_eq_one_of_dvd_two_pow_even_add_one hpp hp2 heven hpd
    have hle := hB₂ a S heven ha5 (not_three_dvd_two_pow_even_add_one heven) hS4 hSI hSp hbal hgcd
      hmod4 hlarge
    have hsub : (2 ^ a + 1).primeFactors.filter (fun p => max B₁ B₂ < p) ⊆
        (2 ^ a + 1).primeFactors.filter (fun p => B₂ < p) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpf, lt_of_le_of_lt (le_max_right B₁ B₂) hlt⟩
    exact (Finset.card_le_card hsub).trans hle
  · have hle := hB₁ a S hodd ha5 (three_dvd_two_pow_odd_add_one hodd) hS4 hSI hSp hbal hgcd hlarge
    have hsub : (2 ^ a + 1).primeFactors.filter (fun p => max B₁ B₂ < p) ⊆
        (2 ^ a + 1).primeFactors.filter (fun p => B₁ < p) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpf, lt_of_le_of_lt (le_max_left B₁ B₂) hlt⟩
    exact (Finset.card_le_card hsub).trans hle

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R1_H2_R1
