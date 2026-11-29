import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1

/-!
# Telescoped Balance, Dyadic Sandwich, Mod-3 Parity, and Head-Supplier Split

For any high-jump chain `f 0 > f 1 > ... > f L` in `S` with `32 ∣ 1 + f i` and
`ordCompl[2] (1 + f i) = f (i + 1)` (`i < L`), cancelling the intermediate chain primes
`f 1, ..., f (L - 1)` from the unitary-perfect balance equation yields the exact
telescoped balance on `T = S \ {f 0, ..., f L}`:
  `u * 2 ^ E * (1 + f L) * ∏ p ∈ T, (1 + p) = (2 * b) * f 0 * ∏ p ∈ T, p`,
where `E = ∑ i ∈ range L, padicValNat 2 (1 + f i)`.

Along the chain we also establish:
1. Tight dyadic sandwich: `2 ^ E * (31 * f L - 1) + 1 ≤ 31 * f 0` and `f 0 ≤ 2 ^ E * f L`.
2. Mod-3 and valuation parity: `f i % 3 = 1` for `i + 1 < L`, and
   `Odd (padicValNat 2 (1 + f i))` for `i + 2 < L`.
3. Head-supplier dichotomy: for sufficiently large `L` (exceeding the odd squarefull
   cofactor `U_c = ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)`), the prime head
   `f 0` exceeds both `1 + f L` and `U_c`, forcing either
   - `H1`: `f 0 ∣ 1 + 2 ^ a` (binary-seed head branch), or
   - `H2`: `∃ p ∈ T, f 0 ∣ 1 + p` (external non-chain supplier branch).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2

open scoped BigOperators

/-- Binary-seed head branch: no arbitrarily long high-jump chain whose head divides `1 + 2 ^ a`,
equipped with the exact telescoped balance, dyadic sandwich, and mod-3 parity invariants. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      4 * L + S.card + c.primeFactors.card ≤ a + 1 →
      let E := ∑ i ∈ Finset.range L, padicValNat 2 (1 + f i)
      let T := S \ (Finset.range (L + 1)).image f
      u * 2 ^ E * (1 + f L) * (∏ p ∈ T, (1 + p)) = (2 * b) * f 0 * (∏ p ∈ T, p) →
      2 ^ E * (31 * f L - 1) + 1 ≤ 31 * f 0 → f 0 ≤ 2 ^ E * f L →
      (∀ i, i + 1 < L → f i % 3 = 1) →
      (∀ i, i + 2 < L → Odd (padicValNat 2 (1 + f i))) →
      f 0 ∣ 1 + 2 ^ a → False

/-- External-supplier head branch: no arbitrarily long high-jump chain whose head divides `1 + p`
for some non-chain prime `p ∈ T`, equipped with the same telescoped balance and invariants. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      4 * L + S.card + c.primeFactors.card ≤ a + 1 →
      let E := ∑ i ∈ Finset.range L, padicValNat 2 (1 + f i)
      let T := S \ (Finset.range (L + 1)).image f
      u * 2 ^ E * (1 + f L) * (∏ p ∈ T, (1 + p)) = (2 * b) * f 0 * (∏ p ∈ T, p) →
      2 ^ E * (31 * f L - 1) + 1 ≤ 31 * f 0 → f 0 ≤ 2 ^ E * f L →
      (∀ i, i + 1 < L → f i % 3 = 1) →
      (∀ i, i + 2 < L → Odd (padicValNat 2 (1 + f i))) →
      (∃ p ∈ T, f 0 ∣ 1 + p) → False

lemma step_eq {n m : ℕ} (h32 : 32 ∣ 1 + n) (hord : ordCompl[2] (1 + n) = m) :
    2 ^ padicValNat 2 (1 + n) * m = 1 + n ∧ 5 ≤ padicValNat 2 (1 + n) := by
  have hne : 1 + n ≠ 0 := by omega
  have hfac : (1 + n).factorization 2 = padicValNat 2 (1 + n) :=
    Nat.factorization_def (1 + n) Nat.prime_two
  have hmul : 2 ^ padicValNat 2 (1 + n) * m = 1 + n := by
    rw [← hfac, ← hord]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + n) 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 : 5 ≤ padicValNat 2 (1 + n) := by
    have hpow : 2 ^ 5 ∣ 1 + n := by simpa using h32
    exact (padicValNat_dvd_iff_le hne).mp hpow
  exact ⟨hmul, h5⟩

lemma strict_antitone_on {f : ℕ → ℕ} {k : ℕ} (hmono : ∀ i < k, f (i + 1) < f i) :
    ∀ ⦃i j : ℕ⦄, i < j → j ≤ k → f j < f i := by
  intro i j hij hjk
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact hmono i (by omega)
    · exact lt_trans (hmono j (by omega)) (ih (by omega) (by omega))

lemma injOn_range_succ {f : ℕ → ℕ} {k : ℕ} (hmono : ∀ i < k, f (i + 1) < f i) :
    Set.InjOn f (Finset.range (k + 1) : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (ne_of_gt (strict_antitone_on hmono hlt hj'))
  · exact heq
  · exact absurd hij (ne_of_lt (strict_antitone_on hmono hgt hi'))

lemma decay_prefix {f : ℕ → ℕ} {k : ℕ}
    (hstep : ∀ i < k, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hpos : ∀ i ≤ k, 1 ≤ f i) :
    31 ^ k * f k ≤ f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hpos i (Nat.le_succ_of_le hi))
    obtain ⟨hmul, h5⟩ := step_eq (hstep k (Nat.lt_succ_self k)).1 (hstep k (Nat.lt_succ_self k)).2
    have hpow : 32 ≤ 2 ^ padicValNat 2 (1 + f k) := by
      have : 2 ^ 5 ≤ 2 ^ padicValNat 2 (1 + f k) := Nat.pow_le_pow_right (by omega) h5
      omega
    have hfk1 : 1 ≤ f (k + 1) := hpos (k + 1) le_rfl
    have h31 : 31 * f (k + 1) ≤ f k := by
      have : 32 * f (k + 1) ≤ 1 + f k := by
        rw [← hmul]
        exact Nat.mul_le_mul_right _ hpow
      omega
    calc
      31 ^ (k + 1) * f (k + 1) = 31 ^ k * (31 * f (k + 1)) := by ring
      _ ≤ 31 ^ k * f k := Nat.mul_le_mul_left _ h31
      _ ≤ f 0 := hih

lemma sandwich_prefix {f : ℕ → ℕ} {k : ℕ}
    (hstep : ∀ i < k, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hpos : ∀ i ≤ k, 1 ≤ f i) :
    2 ^ (∑ i ∈ Finset.range k, padicValNat 2 (1 + f i)) * (31 * f k - 1) + 1 ≤ 31 * f 0 ∧
    f 0 ≤ 2 ^ (∑ i ∈ Finset.range k, padicValNat 2 (1 + f i)) * f k := by
  induction k with
  | zero =>
    have hf0 : 1 ≤ f 0 := hpos 0 le_rfl
    simp
    omega
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hpos i (Nat.le_succ_of_le hi))
    obtain ⟨hmul, h5⟩ := step_eq (hstep k (Nat.lt_succ_self k)).1 (hstep k (Nat.lt_succ_self k)).2
    set e := padicValNat 2 (1 + f k)
    set E := ∑ i ∈ Finset.range k, padicValNat 2 (1 + f i)
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat 2 (1 + f i) = E + e :=
      Finset.sum_range_succ _ k
    rw [hsum, pow_add]
    have h32 : 32 ≤ 2 ^ e := by
      have : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) h5
      omega
    have hfk1 : 1 ≤ f (k + 1) := hpos (k + 1) le_rfl
    have hstep_lo : 2 ^ e * (31 * f (k + 1) - 1) ≤ 31 * f k - 1 := by
      have h1 : 31 * f k + 31 = 31 * (2 ^ e * f (k + 1)) := by omega
      have h2 : 2 ^ e * (31 * f (k + 1) - 1) + 2 ^ e = 31 * (2 ^ e * f (k + 1)) := by
        have h3 : 31 * f (k + 1) - 1 + 1 = 31 * f (k + 1) := by omega
        calc
          2 ^ e * (31 * f (k + 1) - 1) + 2 ^ e = 2 ^ e * (31 * f (k + 1) - 1 + 1) := by ring
          _ = 2 ^ e * (31 * f (k + 1)) := by rw [h3]
          _ = 31 * (2 ^ e * f (k + 1)) := by ring
      omega
    have hlo' : 2 ^ E * 2 ^ e * (31 * f (k + 1) - 1) + 1 ≤ 31 * f 0 := by
      calc
        2 ^ E * 2 ^ e * (31 * f (k + 1) - 1) + 1
            = 2 ^ E * (2 ^ e * (31 * f (k + 1) - 1)) + 1 := by ring
        _ ≤ 2 ^ E * (31 * f k - 1) + 1 := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hstep_lo) 1
        _ ≤ 31 * f 0 := hlo
    have hhi' : f 0 ≤ 2 ^ E * 2 ^ e * f (k + 1) := by
      have hfk : f k ≤ 2 ^ e * f (k + 1) := by omega
      calc
        f 0 ≤ 2 ^ E * f k := hhi
        _ ≤ 2 ^ E * (2 ^ e * f (k + 1)) := Nat.mul_le_mul_left _ hfk
        _ = 2 ^ E * 2 ^ e * f (k + 1) := by ring
    exact ⟨hlo', hhi'⟩

lemma mod_three_one {f : ℕ → ℕ} {k : ℕ}
    (hprime : ∀ i ≤ k, (f i).Prime ∧ 3 ≤ f i)
    (hstep : ∀ i < k, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hmono : ∀ i < k, f (i + 1) < f i) :
    ∀ i, i + 1 < k → f i % 3 = 1 := by
  intro i hi
  have hpi : (f i).Prime := (hprime i (by omega)).1
  have hpi1 : (f (i + 1)).Prime := (hprime (i + 1) (by omega)).1
  have hgt3 : 3 < f (i + 1) := lt_of_le_of_lt (hprime k le_rfl).2
    (strict_antitone_on hmono (show i + 1 < k by omega) le_rfl)
  have hfi_gt3 : 3 < f i := lt_trans hgt3 (hmono i (by omega))
  have hne0 : f i % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ f i := Nat.dvd_of_mod_eq_zero h0
    rcases hpi.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · omega
  have hne2 : f i % 3 ≠ 2 := by
    intro h2
    obtain ⟨hmul, _⟩ := step_eq (hstep i (by omega)).1 (hstep i (by omega)).2
    have h3dvd : 3 ∣ 1 + f i := by omega
    rw [← hmul] at h3dvd
    rcases Nat.prime_three.dvd_mul.mp h3dvd with hpow | hf1
    · have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hpow
      omega
    · rcases hpi1.eq_one_or_self_of_dvd 3 hf1 with h1 | h3
      · omega
      · omega
  omega

lemma odd_val_prefix {f : ℕ → ℕ} {k : ℕ}
    (hprime : ∀ i ≤ k, (f i).Prime ∧ 3 ≤ f i)
    (hstep : ∀ i < k, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hmono : ∀ i < k, f (i + 1) < f i) :
    ∀ i, i + 2 < k → Odd (padicValNat 2 (1 + f i)) := by
  intro i hi
  have hm0 : f i % 3 = 1 := mod_three_one hprime hstep hmono i (by omega)
  have hm1 : f (i + 1) % 3 = 1 := mod_three_one hprime hstep hmono (i + 1) (by omega)
  obtain ⟨hmul, _⟩ := step_eq (hstep i (by omega)).1 (hstep i (by omega)).2
  set e := padicValNat 2 (1 + f i)
  rcases Nat.even_or_odd e with ⟨m, hm⟩ | hodd
  · exfalso
    have hpowmod : (2 ^ e) % 3 = 1 := by
      have : e = 2 * m := by omega
      rw [this, pow_mul]
      norm_num [Nat.pow_mod]
    have hlhs : (2 ^ e * f (i + 1)) % 3 = 1 := by
      rw [Nat.mul_mod, hpowmod, hm1]
    have hrhs : (1 + f i) % 3 = 2 := by omega
    rw [hmul] at hlhs
    omega
  · exact hodd

lemma telescoped_balance {b u : ℕ} {S : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p))
    (hfS : ∀ i ≤ k, f i ∈ S)
    (hpos : ∀ i ≤ k, 1 ≤ f i)
    (hstep : ∀ i < k, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hmono : ∀ i < k, f (i + 1) < f i) :
    let E := ∑ i ∈ Finset.range k, padicValNat 2 (1 + f i)
    let T := S \ (Finset.range (k + 1)).image f
    u * 2 ^ E * (1 + f k) * (∏ p ∈ T, (1 + p)) = (2 * b) * f 0 * (∏ p ∈ T, p) := by
  intro E T
  set C := (Finset.range (k + 1)).image f
  have hCS : C ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hfS i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hinj : Set.InjOn f (Finset.range (k + 1) : Set ℕ) := injOn_range_succ hmono
  have hsplit1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ C, (1 + p)) * (∏ p ∈ T, (1 + p)) := by
    rw [← Finset.prod_sdiff hCS, mul_comm]
  have hsplit2 : ∏ p ∈ S, p = (∏ p ∈ C, p) * (∏ p ∈ T, p) := by
    rw [← Finset.prod_sdiff hCS, mul_comm]
  have hC1 : ∏ p ∈ C, (1 + p) =
      2 ^ E * (∏ i ∈ Finset.range k, f (i + 1)) * (1 + f k) := by
    rw [Finset.prod_image hinj, Finset.prod_range_succ]
    have hprod : ∏ i ∈ Finset.range k, (1 + f i) =
        2 ^ E * (∏ i ∈ Finset.range k, f (i + 1)) := by
      have hcongr : ∏ i ∈ Finset.range k, (1 + f i) =
          ∏ i ∈ Finset.range k, (2 ^ padicValNat 2 (1 + f i) * f (i + 1)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' : i < k := Finset.mem_range.mp hi
        exact (step_eq (hstep i hi').1 (hstep i hi').2).1.symm
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
  have hC2 : ∏ p ∈ C, p = f 0 * (∏ i ∈ Finset.range k, f (i + 1)) := by
    rw [Finset.prod_image hinj, Finset.prod_range_succ']
    ring
  set P := ∏ i ∈ Finset.range k, f (i + 1)
  have hPpos : 0 < P := by
    refine Finset.prod_pos fun i hi => ?_
    have hi' : i < k := Finset.mem_range.mp hi
    exact hpos (i + 1) (by omega)
  have hEq : (u * 2 ^ E * (1 + f k) * (∏ p ∈ T, (1 + p))) * P =
      ((2 * b) * f 0 * (∏ p ∈ T, p)) * P := by
    calc
      (u * 2 ^ E * (1 + f k) * (∏ p ∈ T, (1 + p))) * P
          = u * ((2 ^ E * P * (1 + f k)) * (∏ p ∈ T, (1 + p))) := by ring
      _ = u * ((∏ p ∈ C, (1 + p)) * (∏ p ∈ T, (1 + p))) := by rw [← hC1]
      _ = u * (∏ p ∈ S, (1 + p)) := by rw [← hsplit1]
      _ = (2 * b) * (∏ p ∈ S, p) := hbal
      _ = (2 * b) * ((∏ p ∈ C, p) * (∏ p ∈ T, p)) := by rw [hsplit2]
      _ = (2 * b) * ((f 0 * P) * (∏ p ∈ T, p)) := by rw [hC2]
      _ = ((2 * b) * f 0 * (∏ p ∈ T, p)) * P := by ring
  exact Nat.eq_of_mul_eq_mul_right hPpos hEq

lemma u_factor_split {a c : ℕ} (hc : Odd c) (ha : 5 ≤ a) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero) hc
  have hnot2 : ¬ 2 ∣ c := by
    intro h2
    obtain ⟨m, rfl⟩ := hc
    omega
  have h2notmem : 2 ∉ c.primeFactors := by
    intro hmem
    exact hnot2 (Nat.dvd_of_mem_primeFactors hmem)
  have hcop : Nat.Coprime (2 ^ a) c :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left a
  have hpf2 : (2 ^ a).primeFactors = {2} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
    · rintro rfl
      exact ⟨Nat.prime_two, dvd_pow_self 2 (by omega), pow_ne_zero a two_ne_zero⟩
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero a two_ne_zero) hc0, hpf2]
    ext p
    simp
  rw [hpf, Finset.prod_insert h2notmem]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  rw [hfac2]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqne2 : q ≠ 2 := fun h => h2notmem (h ▸ hq)
  have hfacq : (2 ^ a * c).factorization q = c.factorization q := by
    rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hqne2, zero_add]
  rw [hfacq]

lemma head_dichotomy {a c L : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hc : Odd c) (ha : 5 ≤ a) (hL1 : 1 ≤ L)
    (hU : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) < f 0)
    (hSsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hpS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ (2 ^ a * c))
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hfS : ∀ i ≤ L, f i ∈ S)
    (hstep : ∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1))
    (hdec : 31 ^ L * f L ≤ f 0)
    (hmono : ∀ i < L, f (i + 1) < f i) :
    f 0 ∣ 1 + 2 ^ a ∨ ∃ p ∈ S \ (Finset.range (L + 1)).image f, f 0 ∣ 1 + p := by
  set b := 2 ^ a * c
  set u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  set E := ∑ i ∈ Finset.range L, padicValNat 2 (1 + f i)
  set T := S \ (Finset.range (L + 1)).image f
  have hpos : ∀ i ≤ L, 1 ≤ f i := fun i hi => by
    have := (Finset.mem_Icc.mp (hSsub (hfS i hi))).1
    omega
  have htele : u * 2 ^ E * (1 + f L) * (∏ p ∈ T, (1 + p)) =
      (2 * b) * f 0 * (∏ p ∈ T, p) :=
    telescoped_balance hbal hfS hpos hstep hmono
  have hf0_prime : (f 0).Prime := (hpS (f 0) (hfS 0 (Nat.zero_le L))).1
  have hf0_ge3 : 3 ≤ f 0 := (Finset.mem_Icc.mp (hSsub (hfS 0 (Nat.zero_le L)))).1
  have hfL_ge3 : 3 ≤ f L := (Finset.mem_Icc.mp (hSsub (hfS L le_rfl))).1
  have hdvd_all : f 0 ∣ u * 2 ^ E * (1 + f L) * (∏ p ∈ T, (1 + p)) := by
    rw [htele]
    exact ⟨(2 * b) * (∏ p ∈ T, p), by ring⟩
  rcases hf0_prime.dvd_mul.mp hdvd_all with hleft | hprod
  · rcases hf0_prime.dvd_mul.mp hleft with hleft2 | hfl
    · rcases hf0_prime.dvd_mul.mp hleft2 with hu | h2E
      · rw [show u = (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) from
            u_factor_split hc ha] at hu
        rcases hf0_prime.dvd_mul.mp hu with h2a | hUc
        · exact Or.inl h2a
        · exfalso
          have hUc_pos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
            Finset.prod_pos fun q _ => by omega
          have hle := Nat.le_of_dvd hUc_pos hUc
          omega
      · exfalso
        have h2 : f 0 ∣ 2 := hf0_prime.dvd_of_dvd_pow h2E
        have hle := Nat.le_of_dvd (by omega) h2
        omega
    · exfalso
      have h31L : 31 ≤ 31 ^ L := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 31) hL1
      have hlt : 1 + f L < f 0 := by
        have : 31 * f L ≤ 31 ^ L * f L := Nat.mul_le_mul_right _ h31L
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + f L) hfl
      omega
  · obtain ⟨p, hpT, hp⟩ := (Prime.dvd_finsetProd_iff hf0_prime.prime _).mp hprod
    exact Or.inr ⟨p, hpT, hp⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L1, hL1⟩ := h1 c hc hpow
  obtain ⟨L2, hL2⟩ := h2 c hc hpow
  set Uc := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  set L := max (max L1 L2) (max 1 Uc)
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hfS hstep hdec hmono hbud => ?_⟩
  have hL1_le : L1 ≤ L := le_trans (le_max_left L1 L2) (le_max_left _ _)
  have hL2_le : L2 ≤ L := le_trans (le_max_right L1 L2) (le_max_left _ _)
  have h1_le : 1 ≤ L := le_trans (le_max_left 1 Uc) (le_max_right _ _)
  have hUc_le : Uc ≤ L := le_trans (le_max_right 1 Uc) (le_max_right _ _)
  have hposL : ∀ i ≤ L, 1 ≤ f i := fun i hi => by
    have := (Finset.mem_Icc.mp (hSsub (hfS i hi))).1
    omega
  have hprimeL : ∀ i ≤ L, (f i).Prime ∧ 3 ≤ f i := fun i hi =>
    ⟨(hpS (f i) (hfS i hi)).1, (Finset.mem_Icc.mp (hSsub (hfS i hi))).1⟩
  have hUc_lt : Uc < f 0 := by
    have hfL3 : 3 ≤ f L := (hprimeL L le_rfl).2
    have hpow2 : Uc < 2 ^ Uc := Nat.lt_two_pow_self
    have h2_31 : 2 ^ Uc ≤ 31 ^ L :=
      le_trans (Nat.pow_le_pow_left (by omega) Uc) (Nat.pow_le_pow_right (by omega) hUc_le)
    have : 31 ^ L ≤ 31 ^ L * f L := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rcases head_dichotomy hc ha h1_le hUc_lt hSsub hpS hbal hfS hstep hdec hmono with hseed | ⟨p, hpT, hpdvd⟩
  · have hf1 : ∀ i ≤ L1, f i ∈ S := fun i hi => hfS i (hi.trans hL1_le)
    have hstep1 : ∀ i < L1, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1) :=
      fun i hi => hstep i (lt_of_lt_of_le hi hL1_le)
    have hmono1 : ∀ i < L1, f (i + 1) < f i :=
      fun i hi => hmono i (lt_of_lt_of_le hi hL1_le)
    have hpos1 : ∀ i ≤ L1, 1 ≤ f i := fun i hi => hposL i (hi.trans hL1_le)
    have hprime1 : ∀ i ≤ L1, (f i).Prime ∧ 3 ≤ f i := fun i hi => hprimeL i (hi.trans hL1_le)
    have hdec1 : 31 ^ L1 * f L1 ≤ f 0 := decay_prefix hstep1 hpos1
    have hbud1 : 4 * L1 + S.card + c.primeFactors.card ≤ a + 1 := by omega
    have htele1 := telescoped_balance hbal hf1 hpos1 hstep1 hmono1
    obtain ⟨hlo1, hhi1⟩ := sandwich_prefix hstep1 hpos1
    have hmod1 := mod_three_one hprime1 hstep1 hmono1
    have hodd1 := odd_val_prefix hprime1 hstep1 hmono1
    exact hL1 a S ha hS4 hSsub hpS hbal f hf1 hstep1 hdec1 hmono1 hbud1
      htele1 hlo1 hhi1 hmod1 hodd1 hseed
  · have hf2 : ∀ i ≤ L2, f i ∈ S := fun i hi => hfS i (hi.trans hL2_le)
    have hstep2 : ∀ i < L2, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1) :=
      fun i hi => hstep i (lt_of_lt_of_le hi hL2_le)
    have hmono2 : ∀ i < L2, f (i + 1) < f i :=
      fun i hi => hmono i (lt_of_lt_of_le hi hL2_le)
    have hpos2 : ∀ i ≤ L2, 1 ≤ f i := fun i hi => hposL i (hi.trans hL2_le)
    have hprime2 : ∀ i ≤ L2, (f i).Prime ∧ 3 ≤ f i := fun i hi => hprimeL i (hi.trans hL2_le)
    have hdec2 : 31 ^ L2 * f L2 ≤ f 0 := decay_prefix hstep2 hpos2
    have hbud2 : 4 * L2 + S.card + c.primeFactors.card ≤ a + 1 := by omega
    have htele2 := telescoped_balance hbal hf2 hpos2 hstep2 hmono2
    obtain ⟨hlo2, hhi2⟩ := sandwich_prefix hstep2 hpos2
    have hmod2 := mod_three_one hprime2 hstep2 hmono2
    have hodd2 := odd_val_prefix hprime2 hstep2 hmono2
    have hpT2 : p ∈ S \ (Finset.range (L2 + 1)).image f := by
      rw [Finset.mem_sdiff] at hpT ⊢
      refine ⟨hpT.1, fun hmem => hpT.2 ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩
    exact hL2 a S ha hS4 hSsub hpS hbal f hf2 hstep2 hdec2 hmono2 hbud2
      htele2 hlo2 hhi2 hmod2 hodd2 ⟨p, hpT2, hpdvd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2
