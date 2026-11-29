import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

/-!
Classify Mersenne primes `q ∈ S` (`ordCompl[2] (1 + q) = 1`) in
`Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H1`:

1. For every `q ∈ S` with `ordCompl[2] (1 + q) = 1` and `q ≠ 3`:
   - `1 + q = 2 ^ m` with `m = (1 + q).factorization 2` odd and `3 ≤ m` (if `2 ∣ m` and `4 ≤ m`,
     then `3 ∣ 2 ^ m - 1 = q`, contradicting `q.Prime` and `q ≠ 3`), hence `7 ≤ q`, `q % 8 = 7`,
     and `q % 3 = 1`.
   - `¬ q ∣ 2 ^ a + 1`: in `ZMod q`, `2 ^ m = 1` forces `Odd (orderOf (2 : ZMod q))`, whereas
     `2 ^ a = -1 ≠ 1` and `2 ^ (2 * a) = 1` forces `Even (orderOf (2 : ZMod q))`, contradiction.
   - From the balance equation `(2 ^ a + 1) * u_c * ∏ p ∈ S, (1 + p) = 2 * b * ∏ p ∈ S, p`,
     either `q ∣ u_c` (at most `u_c.primeFactors.card` primes) or `∃ p ∈ S, q ∣ ordCompl[2] (1 + p)`.
2. For any `q` with a unary supplier `p ∈ S` (`ordCompl[2] (1 + p) = q`), `q % 3 = 1` and `7 ≤ q`
   force `Odd ((1 + p).factorization 2)` and `p % 3 = 1` (even exponent makes `3 ∣ p` with `p ≥ 27`).
3. Splitting the remaining Mersenne primes into unary-supplied (`H1`) and proper-divisor-supplied
   (`H2`) gives `M.card ≤ 1 + u_c.primeFactors.card + M_unary.card + M_comp.card`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H1_R1

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private lemma mersenne_props {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (hord : ordCompl[2] (1 + q) = 1) :
    let m := (1 + q).factorization 2
    1 + q = 2 ^ m ∧ 3 ≤ m ∧ Odd m ∧ 7 ≤ q ∧ q % 8 = 7 ∧ q % 3 = 1 := by
  intro m
  have hpow : 1 + q = 2 ^ m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hord, mul_one] at h
    exact h.symm
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have h2m : 2 ^ m ≤ 2 := by
      calc 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hm1
        _ = 2 := by decide
    have hq2 := hq.two_le
    omega
  have hm_odd : Odd m := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have : m ≤ 2 := by omega
      have hm2 : m = 2 := by omega
      rw [hm2] at hpow
      omega
    have h3dvd : 3 ∣ q := by
      have hmod : 2 ^ m % 3 = 1 := by
        rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod]
        norm_num
      omega
    have hqeq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3dvd).symm
    exact hq3 hqeq
  have hm3 : 3 ≤ m := by obtain ⟨k, hk⟩ := hm_odd; omega
  have hq7 : 7 ≤ q := by
    have : 8 ≤ 2 ^ m := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm3)
    omega
  have h8 : 8 ∣ 1 + q := by
    rw [hpow]
    exact Nat.pow_dvd_pow 2 hm3
  have hq8 : q % 8 = 7 := by omega
  have hq3mod : q % 3 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hmod : 2 ^ m % 3 = 2 := by
      rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  exact ⟨hpow, hm3, hm_odd, hq7, hq8, hq3mod⟩

private lemma mersenne_not_dvd_two_pow_add_one {q a : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hord : ordCompl[2] (1 + q) = 1) : ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨hpow, _, hm_odd, hq7, _, _⟩ := mersenne_props hq hq3 hord
  set m := (1 + q).factorization 2
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have h2m : (2 : ZMod q) ^ m = 1 := by
    have h0 : ((1 + q : ℕ) : ZMod q) = ((2 ^ m : ℕ) : ZMod q) := congrArg Nat.cast hpow
    push_cast at h0
    rw [ZMod.natCast_self, add_zero] at h0
    exact h0.symm
  have hord_dvd_m : orderOf (2 : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one h2m
  have hord_odd : Odd (orderOf (2 : ZMod q)) := hm_odd.of_dvd_nat hord_dvd_m
  have h2a_neg : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_2a : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h2a_neg]
    norm_num
  have hord_dvd_2a : orderOf (2 : ZMod q) ∣ 2 * a := orderOf_dvd_of_pow_eq_one h2_2a
  have hord_dvd_a : orderOf (2 : ZMod q) ∣ a := by
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        obtain ⟨k, hk⟩ := hord_odd; obtain ⟨j, hj⟩ := h; omega)
    exact hcop.dvd_of_dvd_mul_left hord_dvd_2a
  have h2a_one : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_a
  have hneg1 : (-1 : ZMod q) = 1 := h2a_neg.symm.trans h2a_one
  have h2zero : (2 : ZMod q) = 0 := by
    have : (1 : ZMod q) + 1 = 0 := by
      calc (1 : ZMod q) + 1 = (-1 : ZMod q) + 1 := by rw [hneg1]
        _ = 0 := by ring
    simpa [one_add_one_eq_two] using this
  have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2zero)
  have := Nat.le_of_dvd (by decide) hq2
  omega

private lemma unary_supplier_odd_exp {p q : ℕ} (hp : p.Prime) (hq7 : 7 ≤ q) (hq3 : q % 3 = 1)
    (hord : ordCompl[2] (1 + p) = q) :
    Odd ((1 + p).factorization 2) ∧ p % 3 = 1 := by
  set k := (1 + p).factorization 2
  have hmul : 2 ^ k * q = 1 + p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hord] at h
    exact h
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hmul
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := by
      have h2 : ¬ 2 ∣ q := hord ▸ Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨a, ha⟩ := hp_odd
    obtain ⟨b, hb⟩ := hq_odd
    omega
  have hk_odd : Odd k := by
    by_contra hnot
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
    have hj1 : 1 ≤ j := by omega
    have h2k : 2 ^ k % 3 = 1 := by
      rw [hj, show j + j = 2 * j by omega, pow_mul, Nat.pow_mod]
      norm_num
    have h3p : 3 ∣ p := by
      have hmod : (2 ^ k * q) % 3 = 1 := by rw [Nat.mul_mod, h2k, hq3]
      omega
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
    have h2k4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  have hp3mod : p % 3 = 1 := by
    obtain ⟨j, hj⟩ := hk_odd
    have h2k : 2 ^ k % 3 = 2 := by
      rw [hj, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hmod : (2 ^ k * q) % 3 = 2 := by rw [Nat.mul_mod, h2k, hq3]
    omega
  exact ⟨hk_odd, hp3mod⟩

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ 7 ≤ q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧
        ∃ p ∈ S, ordCompl[2] (1 + p) = q ∧ Odd ((1 + p).factorization 2) ∧ p % 3 = 1)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ 7 ≤ q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧
        ∃ p ∈ S, q ∣ ordCompl[2] (1 + p) ∧ ordCompl[2] (1 + p) ≠ q)).card ≤ K

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc hcsq
  obtain ⟨K1, hK1⟩ := h1 c hc hcsq
  obtain ⟨K2, hK2⟩ := h2 c hc hcsq
  let uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨1 + uc.primeFactors.card + K1 + K2, ?_⟩
  intro a S b u ha hScard hSIcc hSp hbal
  let M := S.filter (fun q => ordCompl[2] (1 + q) = 1)
  let M1 := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ 7 ≤ q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧
    ∃ p ∈ S, ordCompl[2] (1 + p) = q ∧ Odd ((1 + p).factorization 2) ∧ p % 3 = 1)
  let M2 := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ 7 ≤ q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧
    ∃ p ∈ S, q ∣ ordCompl[2] (1 + p) ∧ ordCompl[2] (1 + p) ≠ q)
  have huc_pos : 0 < uc := Finset.prod_pos (fun _ _ => by omega)
  have hu_eq : u = (2 ^ a + 1) * uc := sigma_power_two_times (by omega) hc hc.pos.ne'
  have hsub : M ⊆ ({3} ∪ uc.primeFactors) ∪ (M1 ∪ M2) := by
    intro q hq
    obtain ⟨hqS, hqord⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := (hSp q hqS).1
    by_cases hq3 : q = 3
    · subst hq3; simp
    · obtain ⟨_, _, _, hq7, hq8, hq3m⟩ := mersenne_props hqp hq3 hqord
      by_cases hquc : q ∣ uc
      · have hmem : q ∈ uc.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hquc, huc_pos.ne'⟩
        simp [hmem]
      · have hnot2a : ¬ q ∣ 2 ^ a + 1 := mersenne_not_dvd_two_pow_add_one hqp hq3 hqord
        have hqdvd_rhs : q ∣ (2 * b) * (∏ p ∈ S, p) :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) _
        rw [← hbal, hu_eq, mul_assoc] at hqdvd_rhs
        have hqdvd_rest : q ∣ uc * (∏ p ∈ S, (1 + p)) :=
          (hqp.dvd_mul.mp hqdvd_rhs).resolve_left hnot2a
        have hqdvd_prod : q ∣ ∏ p ∈ S, (1 + p) :=
          (hqp.dvd_mul.mp hqdvd_rest).resolve_left hquc
        obtain ⟨p, hpS, hqp_dvd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqdvd_prod
        have hq_not2 : ¬ 2 ∣ q := by
          have := hqp.odd_of_ne_two (by omega)
          obtain ⟨j, hj⟩ := this; omega
        have hqdvd_ord : q ∣ ordCompl[2] (1 + p) :=
          Nat.dvd_ordCompl_of_dvd_not_dvd hqp_dvd hq_not2
        by_cases heq : ordCompl[2] (1 + p) = q
        · have ⟨hodd, hp3⟩ := unary_supplier_odd_exp (hSp p hpS).1 hq7 hq3m heq
          apply Finset.mem_union_right
          apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hqS, hqord, hq7, hq8, hq3m, p, hpS, heq, hodd, hp3⟩
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨hqS, hqord, hq7, hq8, hq3m, p, hpS, hqdvd_ord, heq⟩
  have hM1 : M1.card ≤ K1 := hK1 a S ha hScard hSIcc hSp hbal
  have hM2 : M2.card ≤ K2 := hK2 a S ha hScard hSIcc hSp hbal
  calc M.card
      ≤ (({3} ∪ uc.primeFactors) ∪ (M1 ∪ M2)).card := Finset.card_le_card hsub
    _ ≤ ({3} ∪ uc.primeFactors).card + (M1 ∪ M2).card := Finset.card_union_le _ _
    _ ≤ (({3} : Finset ℕ).card + uc.primeFactors.card) + (M1.card + M2.card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ 1 + uc.primeFactors.card + K1 + K2 := by simp only [Finset.card_singleton]; omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H1_R1
