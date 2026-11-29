import OMAReductions.R_Erdos1052_erdos_1052_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R15 of step Erdos1052.erdos_1052.R3.H2

/-!
# Mod-6 Ternary Reciprocity Obstruction and `v_2(n) ≥ 8` Floor for `3`-Free Unitary Perfect Numbers (`R3.H2.R15`)

Target `OMA.R_Erdos1052_erdos_1052_R3.H2` asks for a uniform bound `A` on `a = padicValNat 2 n`
across all unitary perfect numbers `n`.

We prove unconditionally:
1. **Unitary Euler product, evenness, and `2`-adic balance (`unitary_perfect_balance`, `two_adic_balance`)**:
   every unitary perfect number `n` has `1 ≤ a = padicValNat 2 n`,
   `∏_{p ∈ n.primeFactors} (1 + p ^ n.factorization p) = 2 * n`, and
   `a + 1 = ∑_{p ∈ n.primeFactors.erase 2} (1 + p ^ n.factorization p).factorization 2`.
2. **Mod-6 ternary reciprocity on `3`-free unitary perfect numbers (`three_free_mod6_obstruction`)**:
   whenever `¬ 3 ∣ n`:
   - `a % 2 = 0` (`a` is even, since odd `a` forces `3 ∣ 1 + 2 ^ a ∣ 2 * n`);
   - every simple odd prime `p ∈ S₁(n)` (`n.factorization p = 1`) satisfies `p % 6 = 1` and `7 ≤ p`
     (since `p % 3 = 2` forces `3 ∣ 1 + p ∣ 2 * n`);
   - every repeated prime `q ∈ R₂(n)` satisfies `5 ≤ q`, and `q % 3 = 2 → n.factorization q % 2 = 0`.
3. **Eight-prime / `v_2(n) ≥ 8` floor for `3`-free unitary perfect numbers (`H1`)**:
   once `3 ≤ a` (hence `4 ≤ a` and `1 + 1 / 2 ^ a ≤ 17 / 16`), the `3`-free repeated Euler ceiling
   `≤ 520 / 441` (`H1.1`) forces `1764 / 1105 ≤ ∏_{p ∈ S₁(n)} (1 + 1 / p)`, which on `1 (mod 6)`
   primes forces `8 ≤ S₁(n).card` (`H1.2`) and hence `8 ≤ a` (eliminating `a ∈ {4, 6}` unconditionally).

This splits `R3.H2` into:
- `H1`: sharp `≤ 520 / 441` `3`-free repeated Euler-product ceiling and `8 ≤ S.card` for `1 (mod 6)`
  integer sets `≥ 7` whose Euler product reaches `1764 / 1105`.
- `H2`: boundedness of `padicValNat 2 n` in the `3 ∣ n` branch, equipped with `1 + 3 ^ v_3(n) ∣ 2 n`.
- `H3`: boundedness of `padicValNat 2 n` in the `¬ 3 ∣ n` branch, equipped with `a % 2 = 0`,
  `8 ≤ a`, `8 ≤ |S₁(n)|`, `p % 6 = 1` (`7 ≤ p`) on `S₁(n)`, and even exponents on `2 (mod 3)`
  repeated primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R15

open Finset

/-- Quantitative `3`-free repeated Euler ceiling (`≤ 520 / 441`) and eight-factor lower bound for
`1 (mod 6)` simple factors reaching `1764 / 1105`. -/
def H1 : Prop :=
  (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441) ∧
  ∀ S : Finset ℕ,
    (∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) →
    (1764 / 1105 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) →
    8 ≤ S.card

/-- Ternary-divisible branch (`3 ∣ n`): uniform bound on `padicValNat 2 n` equipped with the
unitary Euler product, exact `2`-adic balance, and `1 + 3 ^ v_3(n) ∣ 2 * n`. -/
def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ∣ n →
    1 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    padicValNat 2 n ≤ A₃

/-- Ternary-free branch (`¬ 3 ∣ n`): uniform bound on `padicValNat 2 n` equipped with even `2`-adic
valuation `8 ≤ a`, at least `8` simple primes `p ≡ 1 (mod 6)` (`p ≥ 7`), and even exponents on all
`2 (mod 3)` repeated primes. -/
def H3 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    padicValNat 2 n % 2 = 0 →
    8 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    8 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
    padicValNat 2 n ≤ A₀

lemma unitary_sum_mul_of_coprime {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v) :
    ∑ d ∈ (Finset.Icc 1 (u * v)).filter (fun d => d ∣ u * v ∧ d.Coprime (u * v / d)), d =
      (∑ a ∈ (Finset.Icc 1 u).filter (fun a => a ∣ u ∧ a.Coprime (u / a)), a) *
      (∑ b ∈ (Finset.Icc 1 v).filter (fun b => b ∣ v ∧ b.Coprime (v / b)), b) := by
  let Su := (Finset.Icc 1 u).filter (fun a => a ∣ u ∧ a.Coprime (u / a))
  let Sv := (Finset.Icc 1 v).filter (fun b => b ∣ v ∧ b.Coprime (v / b))
  let Suv := (Finset.Icc 1 (u * v)).filter (fun d => d ∣ u * v ∧ d.Coprime (u * v / d))
  change ∑ d ∈ Suv, d = (∑ a ∈ Su, a) * (∑ b ∈ Sv, b)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨haI, ha_dvd, ha_cop⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hb_dvd, hb_cop⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, hau⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb1, hbv⟩ := Finset.mem_Icc.mp hbI
    have hab_dvd : a * b ∣ u * v := mul_dvd_mul ha_dvd hb_dvd
    have hdiv_eq : u * v / (a * b) = (u / a) * (v / b) := by
      have ha' : a * (u / a) = u := Nat.mul_div_cancel' ha_dvd
      have hb' : b * (v / b) = v := Nat.mul_div_cancel' hb_dvd
      have hmul : (a * b) * ((u / a) * (v / b)) = u * v := by
        calc
          (a * b) * ((u / a) * (v / b)) = (a * (u / a)) * (b * (v / b)) := by ring
          _ = u * v := by rw [ha', hb']
      rw [← hmul, Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (by omega))]
    have hcop_ab : (a * b).Coprime ((u / a) * (v / b)) := by
      have hcop_avb : a.Coprime (v / b) :=
        (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
      have hcop_bua : b.Coprime (u / a) :=
        (hcop.symm.coprime_dvd_left hb_dvd).coprime_dvd_right (Nat.div_dvd_of_dvd ha_dvd)
      exact (ha_cop.mul_right hcop_avb).mul_left (hcop_bua.mul_right hb_cop)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega),
      Nat.mul_le_mul hau hbv⟩, hab_dvd, hdiv_eq ▸ hcop_ab⟩
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp h1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp h2
    have hd1 : a1 ∣ u := (Finset.mem_filter.mp ha1).2.1
    have hd2 : a2 ∣ u := (Finset.mem_filter.mp ha2).2.1
    have hdb1 : b1 ∣ v := (Finset.mem_filter.mp hb1).2.1
    have hdb2 : b2 ∣ v := (Finset.mem_filter.mp hb2).2.1
    have h12 : a1 ∣ a2 := ((hcop.coprime_dvd_left hd1).coprime_dvd_right hdb2).dvd_of_dvd_mul_right
      ⟨b1, by linarith⟩
    have h21 : a2 ∣ a1 := ((hcop.coprime_dvd_left hd2).coprime_dvd_right hdb1).dvd_of_dvd_mul_right
      ⟨b2, by linarith⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm h12 h21
    have ha1_pos : 0 < a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).1
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [← ha_eq] at heq; exact heq)
    exact Prod.ext ha_eq hb_eq
  · intro d hd
    obtain ⟨hdI, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hdI
    let a := Nat.gcd d u
    let b := Nat.gcd d v
    have hab_eq : a * b = d := by
      have h1 : Nat.gcd d (u * v) = a * b := Nat.Coprime.gcd_mul d hcop
      rw [Nat.gcd_eq_left hd_dvd] at h1
      exact h1.symm
    have ha_dvd : a ∣ u := Nat.gcd_dvd_right d u
    have hb_dvd : b ∣ v := Nat.gcd_dvd_right d v
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d u) (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d v) (by omega)
    have hdiv_eq : u * v / d = (u / a) * (v / b) := by
      have ha' : a * (u / a) = u := Nat.mul_div_cancel' ha_dvd
      have hb' : b * (v / b) = v := Nat.mul_div_cancel' hb_dvd
      have hmul : d * ((u / a) * (v / b)) = u * v := by
        calc
          d * ((u / a) * (v / b)) = (a * b) * ((u / a) * (v / b)) := by rw [hab_eq]
          _ = (a * (u / a)) * (b * (v / b)) := by ring
          _ = u * v := by rw [ha', hb']
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv_eq, ← hab_eq] at hd_cop
    have ha_cop : a.Coprime (u / a) :=
      (hd_cop.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right
        (dvd_mul_right (u / a) (v / b))
    have hb_cop : b.Coprime (v / b) :=
      (hd_cop.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right
        (dvd_mul_left (v / b) (u / a))
    refine ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, hab_eq⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_of_dvd hu ha_dvd⟩, ha_dvd, ha_cop⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb_pos, Nat.le_of_dvd hv hb_dvd⟩, hb_dvd, hb_cop⟩

lemma unitary_sum_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ∑ d ∈ (Finset.Icc 1 (p ^ e)).filter (fun d => d ∣ p ^ e ∧ d.Coprime (p ^ e / d)), d =
      1 + p ^ e := by
  have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
  have hset : (Finset.Icc 1 (p ^ e)).filter (fun d => d ∣ p ^ e ∧ d.Coprime (p ^ e / d)) =
      {1, p ^ e} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _⟩, hdvd, hcop⟩
      obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hk0 : k = 0
      · left; simp [hk0]
      · by_cases hke : k = e
        · right; simp [hke]
        · exfalso
          have hdiv : p ^ e / p ^ k = p ^ (e - k) := Nat.pow_div hk_le hp.pos
          rw [hdiv] at hcop
          have hp1 : p ∣ p ^ k := dvd_pow_self p hk0
          have hp2 : p ∣ p ^ (e - k) := dvd_pow_self p (by omega)
          have h1 : p ∣ 1 := by
            have := Nat.dvd_gcd hp1 hp2
            rwa [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one h1
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hpe_gt1.le⟩, one_dvd _, Nat.coprime_one_left _⟩
      · refine ⟨⟨hpe_gt1.le, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self (pow_pos hp.pos e)]
        exact Nat.coprime_one_right _
  rw [hset, Finset.sum_pair (ne_of_lt hpe_gt1)]

lemma unitary_euler_product : ∀ n : ℕ, 0 < n →
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have hset : (Finset.Icc 1 1).filter (fun d => d ∣ 1 ∧ d.Coprime (1 / d)) = {1} := by decide
      rw [hset]; simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      let e := n.factorization p
      have he : 1 ≤ e := hp.factorization_pos_of_dvd hn.ne' hpn
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hm_pos : 0 < m := by
        refine Nat.pos_of_ne_zero fun hm0 => ?_
        rw [hm0, mul_zero] at hn_eq
        exact hn.ne hn_eq
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [← hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
        dsimp only [e] at hle; omega
      have hcop : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left e
      have hm_lt : m < n := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_pos
          _ = n := hn_eq
      rw [← hn_eq, unitary_sum_mul_of_coprime hpe_pos hm_pos hcop,
        unitary_sum_prime_pow hp he, ih m hm_lt hm_pos]
      have hpf : (p ^ e * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hpe_pos.ne' hm_pos.ne', Nat.primeFactors_pow p (by omega),
          hp.primeFactors, Finset.singleton_union]
      have hp_not_m : p ∉ m.primeFactors := fun h =>
        hp_not_dvd_m (Nat.mem_primeFactors.mp h).2.1
      rw [hpf, Finset.prod_insert hp_not_m]
      have hfac_p : (p ^ e * m).factorization p = e := by rw [hn_eq]
      rw [hfac_p]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hp_not_m (h ▸ hq)
      have hqP : q.Prime := (Nat.mem_primeFactors.mp hq).1
      have hq_not_p : ¬ q ∣ p := fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq hqP hp).mp hdvd)
      rw [Nat.factorization_mul hpe_pos.ne' hm_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hq_not_p, mul_zero, zero_add]

lemma unitary_perfect_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hunion :
      (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, by omega⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · subst hdn
        refine ⟨⟨hpos, le_rfl⟩, dvd_refl _, ?_⟩
        rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [← unitary_euler_product n hpos, hunion, Finset.sum_insert hnot, hn.1]
  ring

lemma prod_ppow_eq {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hn.ne'

lemma unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal := unitary_perfect_balance hn
  by_contra! h0
  have hv0 : n.factorization 2 = 0 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2ndvd : ¬ 2 ∣ n := fun h2 =>
    absurd (Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2) (by omega)
  have hall_even : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ (Nat.mem_primeFactors.mp hp).2.1)
    obtain ⟨t, ht⟩ := (hpP.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact ⟨t + 1, by omega⟩
  have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal]
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.prod_dvd_prod_of_dvd _ _ hall_even
  rcases lt_trichotomy n.primeFactors.card 1 with hc0 | hc1 | hc2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hprod_n := prod_ppow_eq hpos
    rw [hp_eq, Finset.prod_singleton] at hbal hprod_n
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have he1 : 1 ≤ n.factorization p :=
      hpP.factorization_pos_of_dvd hpos.ne' (Nat.mem_primeFactors.mp hp_mem).2.1
    have hgt1 : 1 < p ^ n.factorization p := one_lt_pow₀ hpP.one_lt (by omega)
    omega
  · have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 (show 2 ≤ n.primeFactors.card by omega)).trans h2pow
    obtain ⟨k, hk⟩ := h4
    exact h2ndvd ⟨2 * k, by omega⟩

lemma two_adic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := unitary_perfect_even hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2_dvd : 2 ∣ n := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpos.ne'⟩
  have hbal := unitary_perfect_balance hn
  rw [← Finset.insert_erase h2_mem, Finset.prod_insert (Finset.notMem_erase 2 _)] at hbal
  have h1_odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hpow_even : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left hpow_even).mpr hd
    omega
  have h1_fac0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h1_odd
  have hprod_nz : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac_lhs :
      ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hprod_nz, Finsupp.add_apply, h1_fac0, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity)]
    simp
  have hfac_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
    omega
  rw [← hfac_rhs, ← hbal, hfac_lhs]

lemma mod3_pow_odd {x : ℕ} (hx : x % 3 = 2) : ∀ k : ℕ, x ^ (2 * k + 1) % 3 = 2
  | 0 => by simpa using hx
  | k + 1 => by
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two, Nat.mul_mod, mod3_pow_odd hx k, Nat.mul_mod x x, hx]

lemma rational_unitary_euler {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast unitary_perfect_balance hn
  have hppow : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
    exact_mod_cast prod_ppow_eq hpos
  have hn_q_nz : (n : ℚ) ≠ 0 := by positivity
  have hrew : ∀ p ∈ n.primeFactors,
      (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hq_nz : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (pow_pos hpP.pos (n.factorization p)).ne'
    push_cast
    field_simp [hq_nz]
    ring
  rw [Finset.prod_congr rfl hrew, Finset.prod_div_distrib, hbal, hppow]
  field_simp [hn_q_nz]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  rintro ⟨h1_rep, h1_mod6⟩ ⟨A₃, h2⟩ ⟨A₀, h3⟩
  refine ⟨max 2 (max A₃ A₀), fun n hn => ?_⟩
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := unitary_perfect_even hn
  have hbal := unitary_perfect_balance hn
  have h2bal := two_adic_balance hn
  by_cases h3dvd : 3 ∣ n
  · have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hpos.ne'⟩
    have h1_3dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
      rw [← hbal]
      exact Finset.dvd_prod_of_mem _ h3mem
    exact (h2 n hn h3dvd ha1 hbal h2bal h1_3dvd).trans ((le_max_left A₃ A₀).trans (le_max_right _ _))
  · -- Ternary-free branch ¬ 3 ∣ n
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2mem : 2 ∈ n.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hpos.ne'⟩
      by_contra hnd
      have := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    -- Step 1: padicValNat 2 n is even
    have ha_even : padicValNat 2 n % 2 = 0 := by
      by_contra hodd
      have hk_ex : ∃ k, padicValNat 2 n = 2 * k + 1 := ⟨padicValNat 2 n / 2, by omega⟩
      obtain ⟨k, hk⟩ := hk_ex
      have hmod2 : 2 ^ padicValNat 2 n % 3 = 2 := by
        rw [hk]; exact mod3_pow_odd (by decide : 2 % 3 = 2) k
      have h3_f : 3 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hfac2]; exact Nat.dvd_of_mod_eq_zero (by omega)
      have h3_2n : 3 ∣ 2 * n := by
        rw [← hbal]
        exact h3_f.trans (Finset.dvd_prod_of_mem _ h2mem)
      exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
    by_cases ha_le2 : padicValNat 2 n ≤ 2
    · exact ha_le2.trans (le_max_left _ _)
    · have ha4 : 4 ≤ padicValNat 2 n := by omega
      let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
      have hS₁_props : ∀ p ∈ S₁, 7 ≤ p ∧ p % 6 = 1 := by
        intro p hp
        obtain ⟨hp_pf, hp2, hp_e1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hp_pf
        have hp3 : p ≠ 3 := fun h => h3dvd (h ▸ hpn)
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp2)
        have hp_not0 : p % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpP).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        have hp_not2 : p % 3 ≠ 2 := by
          intro hm2
          have h3_1p : 3 ∣ 1 + p ^ n.factorization p := by
            rw [hp_e1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)
          have h3_2n : 3 ∣ 2 * n := by
            rw [← hbal]; exact h3_1p.trans (Finset.dvd_prod_of_mem _ hp_pf)
          exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
        have hp_mod6 : p % 6 = 1 := by omega
        have hp_ge7 : 7 ≤ p := by
          have := hpP.two_le; omega
        exact ⟨hp_ge7, hp_mod6⟩
      have hR₂_props : ∀ q ∈ R₂, 5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0) := by
        intro q hq
        obtain ⟨hq_pf, hq2, hq_e2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqP, hqn, _⟩ := Nat.mem_primeFactors.mp hq_pf
        have hq3 : q ≠ 3 := fun h => h3dvd (h ▸ hqn)
        have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
        have hq5 : 5 ≤ q := by have := hqP.two_le; omega
        refine ⟨hq5, fun hqm2 => ?_⟩
        by_contra he_odd
        obtain ⟨k, hk⟩ : ∃ k, n.factorization q = 2 * k + 1 := ⟨n.factorization q / 2, by omega⟩
        have hmod : q ^ n.factorization q % 3 = 2 := by
          rw [hk]; exact mod3_pow_odd hqm2 k
        have h3_1q : 3 ∣ 1 + q ^ n.factorization q := Nat.dvd_of_mod_eq_zero (by omega)
        have h3_2n : 3 ∣ 2 * n := by
          rw [← hbal]; exact h3_1q.trans (Finset.dvd_prod_of_mem _ hq_pf)
        exact h3dvd (((by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h3_2n)
      -- Partition n.primeFactors.erase 2 = S₁ ∪ R₂
      have hdisj_SR : Disjoint S₁ R₂ := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.2
        have e2 := (Finset.mem_filter.mp h2).2.2
        omega
      have hunion_SR : S₁ ∪ R₂ = n.primeFactors.erase 2 := by
        ext p
        simp only [S₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hpf, hp2, _⟩ | ⟨hpf, hp2, _⟩) <;> exact ⟨hp2, hpf⟩
        · rintro ⟨hp2, hpf⟩
          obtain ⟨hpP, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
          have he1 : 1 ≤ n.factorization p := hpP.factorization_pos_of_dvd hpos.ne' hpn
          by_cases he_eq1 : n.factorization p = 1
          · exact Or.inl ⟨hpf, hp2, he_eq1⟩
          · exact Or.inr ⟨hpf, hp2, by omega⟩
      -- Apply rational Euler product to force 1764 / 1105 ≤ ∏_{p ∈ S₁} (1 + 1 / p)
      have heul := rational_unitary_euler hn
      rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
        ← hunion_SR, Finset.prod_union hdisj_SR] at heul
      have hS₁_pow1 :
          ∏ p ∈ S₁, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
            ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [hS₁_pow1, hfac2] at heul
      have h2_term_le : (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) ≤ 17 / 16 := by
        have h16 : (16 : ℕ) ≤ 2 ^ padicValNat 2 n :=
          (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) ha4
        have h16_q : (16 : ℚ) ≤ ((2 ^ padicValNat 2 n : ℕ) : ℚ) := by exact_mod_cast h16
        have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) h16_q
        linarith
      have hR₂_le : ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) ≤ 520 / 441 :=
        h1_rep R₂ (fun q => n.factorization q) fun q hq =>
          ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1,
           (hR₂_props q hq).1, (Finset.mem_filter.mp hq).2.2⟩
      have hS₁_pos : 0 < ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) :=
        Finset.prod_pos fun p _ => by positivity
      have hR₂_nn : 0 ≤ ∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)) :=
        Finset.prod_nonneg fun q _ => by positivity
      have hS₁_prod_ge : (1764 / 1105 : ℚ) ≤ ∏ p ∈ S₁, (1 + 1 / (p : ℚ)) := by
        have hmul1 :
            (1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
              (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ))) ≤
            (17 / 16 : ℚ) * (520 / 441) :=
          mul_le_mul h2_term_le hR₂_le hR₂_nn (by norm_num)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hS₁_pos.le
        have hrew :
            ((1 + 1 / ((2 ^ padicValNat 2 n : ℕ) : ℚ)) *
              (∏ q ∈ R₂, (1 + 1 / ((q ^ n.factorization q : ℕ) : ℚ)))) *
              (∏ p ∈ S₁, (1 + 1 / (p : ℚ))) = 2 := by linarith [heul]
        linarith
      have hS₁_card8 : 8 ≤ S₁.card := h1_mod6 S₁ hS₁_props hS₁_prod_ge
      have ha8 : 8 ≤ padicValNat 2 n := by
        have hS₁_sub : S₁ ⊆ n.primeFactors.erase 2 := by
          rw [← hunion_SR]; exact Finset.subset_union_left
        have hone_le_each : ∀ p ∈ n.primeFactors.erase 2,
            1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
          intro p hp
          obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
          have hpP : p.Prime := (Nat.mem_primeFactors.mp hpf).1
          obtain ⟨t, ht⟩ := (hpP.odd_of_ne_two hp2).pow (n := n.factorization p)
          exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨t + 1, by omega⟩
        have hcard_le_sum : (n.primeFactors.erase 2).card ≤
            ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
          calc
            (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
            _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
              Finset.sum_le_sum hone_le_each
        have hS₁_le_er : S₁.card ≤ (n.primeFactors.erase 2).card := Finset.card_le_card hS₁_sub
        omega
      exact (h3 n hn h3dvd ha_even ha8 hbal h2bal hS₁_card8 hS₁_props hR₂_props).trans
        ((le_max_right A₃ A₀).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R15
