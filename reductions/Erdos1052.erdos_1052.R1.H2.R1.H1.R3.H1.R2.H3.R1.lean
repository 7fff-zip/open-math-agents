import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3
-- Credit: @tsik2011-dev

/-!
# Kobayashi-Wall Small-Prime Extraction and Weighted 2-Adic Deficit Reduction

For `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H3`, we prove unconditionally inside this
reduction (`kobayashi_wall_small_witness`) that whenever `S.card ≤ K` and `S` violates the
Kobayashi-Wall admissibility condition
`(∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, ((z + 1) / (z - 2 - S.card)) ≤ 2101 / 2097`,
`S` must contain an explicit bounded prime witness `w ∈ S` with
`w ≤ 128 + (K + 3) + 2100 * (K + 3) * 2 ^ K`.

We combine this unconditional small-prime extraction with:
1. `H1`: Subbarao-Wall `mod 4` weighted 2-adic count over `n.primeFactors.erase 2` and the
   Fermat seed 2-part ceiling `2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z`.
2. `H2`: Uniform cardinality bound `S.card ≤ K` on repeated odd primes under these invariants.
3. `H3`: Uniform bound `padicValNat 2 n ≤ A₁` once both `S.card ≤ K` and `∃ w ∈ S, w ≤ M` hold.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1

open scoped BigOperators

/-- Weighted 2-adic count over odd prime factors of `n` and Fermat seed 2-part ceiling. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1 ∧
    ∀ z d : ℕ, z.Prime → z ≠ 2 → 2 * d + 1 ≤ z →
      d.factorization 2 = (padicValNat 2 n).factorization 2 →
      2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z

/-- Uniform bound `S.card ≤ K` on repeated odd primes in the seed-coupled branch equipped with
weighted 2-adic deficit and seed 2-part bounds. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    S.card ≤ K

/-- Uniform bound `padicValNat 2 n ≤ A₁` given explicit bounds `S.card ≤ K` and `∃ w ∈ S, w ≤ M`. -/
def H3 : Prop :=
  ∀ K M : ℕ, ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    S.card ≤ K →
    (∃ w ∈ S, w ≤ M) →
    padicValNat 2 n ≤ A₁

theorem pow_le_linear_rat {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (0 : ℚ) ≤ (2 : ℚ) ^ j - 1 := by
      have := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := j)
      linarith
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (j + 1) = (1 + x) ^ j * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 : ℚ) ^ j * x + ((2 : ℚ) ^ j - 1) * (x * x) := by ring
      _ ≤ 1 + (2 : ℚ) ^ j * x + ((2 : ℚ) ^ j - 1) * x := by
          have := mul_le_mul_of_nonneg_left hxx hc
          linarith
      _ = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x := by ring

theorem shifted_factor_bounds {K c z : ℕ} (hc : c ≤ K)
    (hz : 128 + (K + 3) + 2100 * (K + 3) * 2 ^ K < z) :
    (128 ≤ z ∧ c + 3 ≤ z) ∧
      0 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - (c : ℚ))) ∧
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (c : ℚ))) ≤ 1 + 1 / (2100 * (2 : ℚ) ^ K) := by
  generalize hT : 2100 * (K + 3) * 2 ^ K = T at hz
  have h128 : 128 ≤ z := by omega
  have hc3 : c + 3 ≤ z := by omega
  have hnat : c + 2 + T ≤ z := by omega
  subst hT
  have hq_le : (c : ℚ) + 2 + 2100 * ((K : ℚ) + 3) * (2 : ℚ) ^ K ≤ (z : ℚ) := by
    have hcast : ((c + 2 + 2100 * (K + 3) * 2 ^ K : ℕ) : ℚ) ≤ (z : ℚ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have hden_pos : (0 : ℚ) < 2100 * (2 : ℚ) ^ K := by positivity
  have hterm_pos : (0 : ℚ) < 2100 * ((K : ℚ) + 3) * (2 : ℚ) ^ K := by positivity
  have hdz_pos : 0 < (z : ℚ) - 2 - (c : ℚ) := by linarith
  have hcK : (c : ℚ) ≤ (K : ℚ) := by exact_mod_cast hc
  have hmul_le : ((c : ℚ) + 3) * (2100 * (2 : ℚ) ^ K) ≤ (z : ℚ) - 2 - (c : ℚ) := by
    have h1 : ((c : ℚ) + 3) * (2100 * (2 : ℚ) ^ K) ≤ ((K : ℚ) + 3) * (2100 * (2 : ℚ) ^ K) :=
      mul_le_mul_of_nonneg_right (by linarith) hden_pos.le
    linarith
  have hdiv1 : (c : ℚ) + 3 ≤ ((z : ℚ) - 2 - (c : ℚ)) / (2100 * (2 : ℚ) ^ K) :=
    (le_div_iff₀ hden_pos).mpr hmul_le
  have hlin : (z : ℚ) + 1 ≤ (1 + 1 / (2100 * (2 : ℚ) ^ K)) * ((z : ℚ) - 2 - (c : ℚ)) := by
    have heq : (1 + 1 / (2100 * (2 : ℚ) ^ K)) * ((z : ℚ) - 2 - (c : ℚ)) =
        ((z : ℚ) - 2 - (c : ℚ)) + ((z : ℚ) - 2 - (c : ℚ)) / (2100 * (2 : ℚ) ^ K) := by ring
    linarith
  exact ⟨⟨h128, hc3⟩, div_nonneg (by positivity) hdz_pos.le, (div_le_iff₀ hdz_pos).mpr hlin⟩

theorem kobayashi_wall_small_witness (K : ℕ) (S : Finset ℕ)
    (hcard : S.card ≤ K)
    (hnot : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ w ∈ S, w ≤ 128 + (K + 3) + 2100 * (K + 3) * 2 ^ K := by
  by_contra hnone
  have hgt : ∀ z ∈ S, 128 + (K + 3) + 2100 * (K + 3) * 2 ^ K < z :=
    fun z hz => Nat.lt_of_not_ge (fun hle => hnone ⟨z, hz, hle⟩)
  have hge : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => (shifted_factor_bounds hcard (hgt z hz)).1
  let x : ℚ := 1 / (2100 * (2 : ℚ) ^ K)
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have hpow_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ K := one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := K)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    linarith
  have hprod1 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ (1 + x) ^ S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun z hz => (shifted_factor_bounds hcard (hgt z hz)).2.1)
      (fun z hz => (shifted_factor_bounds hcard (hgt z hz)).2.2)
  have hprod2 : (1 + x) ^ S.card ≤ (1 + x) ^ K :=
    pow_le_pow_right₀ (by linarith) hcard
  have hprod3 : (1 + x) ^ K ≤ 1 + ((2 : ℚ) ^ K - 1) * x :=
    pow_le_linear_rat hx0 hx1 K
  have hprod4 : 1 + ((2 : ℚ) ^ K - 1) * x ≤ 2101 / 2097 := by
    have hmul : ((2 : ℚ) ^ K - 1) * x ≤ (2 : ℚ) ^ K * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx0
    have heq : (2 : ℚ) ^ K * x = 1 / 2100 := by
      dsimp [x]
      field_simp
    linarith
  exact hnot ⟨hge, hprod1.trans (hprod2.trans (hprod3.trans hprod4))⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h2
  let M := 128 + (K + 3) + 2100 * (K + 3) * 2 ^ K
  obtain ⟨A₁, hA₁⟩ := h3 K M
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 hsum2 hdiv => ?_⟩
  obtain ⟨hw2, hceil⟩ := h1 n hn.2 hsum2
  obtain ⟨z, hzS, hzdvd, h2ddvd, h2dle, hv2eq⟩ := hdiv
  obtain ⟨hzpr, hz2, _⟩ := (hS z).mp hzS
  have hzceil := hceil z (orderOf (2 : ZMod z) / 2) hzpr hz2 h2dle hv2eq
  have hdiv' : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z :=
    ⟨z, hzS, hzdvd, h2ddvd, h2dle, hv2eq, hzceil⟩
  have hcard : S.card ≤ K := hK n hn hnsq S hS hnot hseed ha1 hsum2 hw2 hdiv'
  have hmin : ∃ w ∈ S, w ≤ M := kobayashi_wall_small_witness K S hcard hnot
  exact hA₁ n hn hnsq S hS hnot hseed ha1 hsum2 hw2 hdiv' hcard hmin

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1
