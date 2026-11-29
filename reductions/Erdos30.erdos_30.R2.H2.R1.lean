import OMAReductions.R_Erdos30_erdos_30_R2

-- Reduction Erdos30.erdos_30.R2.H2.R1 of step Erdos30.erdos_30.R2.H2
-- Credit: @Narden91

/-!
# Comparable-length Sidon splitting via Ruzsa prime gaps and Sidon diameter bounds

The target step `OMA.R_Erdos30_erdos_30_R2.H2` asserts that for every `δ > 0`, eventually for all
comparable lengths `a ≤ b ≤ 2a`,
  `h((a + b)^2) ≤ h(a^2) + h(b^2) + a^δ`.

Inside `main`, we prove unconditionally:
1. The entire regime `1 < δ` via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
   Ruzsa's prime Sidon construction (`OMA.R_Erdos30_erdos_30_R2.prime_lower`), and Lindström's
   upper bound (`OMA.R_Erdos30_erdos_30_R2.square_upper`).
2. Attainment of `Erdos30.h N` by a finite Sidon set `A ⊆ {1, ..., N}` and exact completion of
   squares converting a subpolynomial Sidon diameter lower bound (`diam(A) ≥ |A|^2 - |A|^{1 + η}`)
   plus Lindström's bound into `h((a + b)^2) ≤ a + b + a^δ / 2`.

For `0 < δ ≤ 1`, this reduces the target cleanly to two independent conjectures:
- `H1`: Subpolynomial prime gaps (`∃ p` prime in `[n - n^δ / 8, n]`), feeding into Ruzsa's
  prime construction `prime_lower` at `a` and `b` to supply `a + b - a^δ / 2 ≤ h(a^2) + h(b^2)`.
- `H2`: Carter–Hunter–O'Bryant subpolynomial Sidon diameter lower bound (`|A|^2 - |A|^{1 + η} ≤ y - x`
  for `0 < η ≤ 1/2`), which is equivalent to the upper half of Erdős Problem 30.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1

open Filter

/-- Subpolynomial prime gaps for exponents `0 < δ ≤ 1`: every sufficiently large `n`
admits a prime `p ∈ [n - n^δ / 8, n]`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ)

/-- Subpolynomial Sidon diameter lower bound for `0 < η ≤ 1/2`: every sufficiently large finite
Sidon set `A ⊆ ℕ` has two elements at distance at least `|A|^2 - |A|^{1 + η}`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 2 → ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∃ x ∈ A, ∃ y ∈ A, (A.card : ℝ) ^ 2 - (A.card : ℝ) ^ (1 + η) ≤ (y : ℝ) - (x : ℝ)

section Helpers

private lemma exists_sidon_card_eq_h (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  set S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i₁ hi₁
    simp at hi₁
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

private lemma card_le_of_diameter_sq {k : ℕ} {M η : ℝ} (hM : 0 ≤ M) (hη0 : 0 < η)
    (hη1 : η ≤ (1 : ℝ) / 2) (hsq : (k : ℝ) ^ 2 - (k : ℝ) ^ (1 + η) ≤ M ^ 2) :
    (k : ℝ) ≤ M + (k : ℝ) ^ η := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero]
    have : (0 : ℝ) ≤ (0 : ℝ) ^ η := Real.rpow_nonneg le_rfl η
    linarith
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hrpow_le : (k : ℝ) ^ (2 * η) ≤ (k : ℝ) ^ (1 + η) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have hmul : (k : ℝ) * (k : ℝ) ^ η = (k : ℝ) ^ (1 + η) := by
      rw [Real.rpow_add hkpos, Real.rpow_one]
    have hsq_pow : ((k : ℝ) ^ η) ^ 2 = (k : ℝ) ^ (2 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      ring_nf
    have hcomp : ((k : ℝ) - (k : ℝ) ^ η) ^ 2 ≤ M ^ 2 := by
      have hexp : ((k : ℝ) - (k : ℝ) ^ η) ^ 2 =
          (k : ℝ) ^ 2 - 2 * ((k : ℝ) * (k : ℝ) ^ η) + ((k : ℝ) ^ η) ^ 2 := by ring
      rw [hexp, hmul, hsq_pow]
      linarith
    nlinarith

private lemma prime_bertrand_lower {n : ℕ} (hn4 : 4 ≤ n) :
    (n : ℝ) / 2 - 1 ≤ (Erdos30.h (n ^ 2) : ℝ) := by
  have hhalf_ne : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hhalf_ne
  have hpn : p ≤ n := hle.trans (by omega)
  have hlow := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (Erdos30.h (p ^ 2) : ℝ) ≤ (Erdos30.h (n ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hpn 2)
  have h2p : n ≤ 2 * p := by omega
  have h2pR : (n : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h2p
  linarith

private lemma target_of_delta_gt_one {δ : ℝ} (hδ1 : 1 < δ) :
    ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
      (Erdos30.h ((a + b) ^ 2) : ℝ) ≤
        Erdos30.h (a ^ 2) + (Erdos30.h (b ^ 2) : ℝ) + (a : ℝ) ^ δ := by
  have hlim : Tendsto (fun a : ℕ => (a : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (6 : ℝ))
  refine ⟨max L 4, fun a b haK hab hb2a => ?_⟩
  have haL : L ≤ a := (le_max_left L 4).trans haK
  have ha4 : 4 ≤ a := (le_max_right L 4).trans haK
  have hb4 : 4 ≤ b := ha4.trans hab
  have hlow_a := prime_bertrand_lower ha4
  have hlow_b := prime_bertrand_lower hb4
  have hup := OMA.R_Erdos30_erdos_30_R2.square_upper (a + b)
  push_cast at hup
  have hb2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
  have haR4 : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
  have hsqrt_le : Real.sqrt ((a : ℝ) + (b : ℝ)) ≤ 3 * (a : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hpow6 : (6 : ℝ) ≤ (a : ℝ) ^ (δ - 1) := hL a haL
  have h6a : 6 * (a : ℝ) ≤ (a : ℝ) ^ δ := by
    have hapos : (0 : ℝ) < (a : ℝ) := by linarith
    calc
      6 * (a : ℝ) ≤ (a : ℝ) ^ (δ - 1) * (a : ℝ) := mul_le_mul_of_nonneg_right hpow6 hapos.le
      _ = (a : ℝ) ^ (δ - 1) * (a : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (a : ℝ) ^ ((δ - 1) + 1) := (Real.rpow_add hapos (δ - 1) 1).symm
      _ = (a : ℝ) ^ δ := by ring_nf
  linarith

private lemma lower_from_H1 (h1 : H1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
      (a : ℝ) + (b : ℝ) - (a : ℝ) ^ δ / 2 ≤
        (Erdos30.h (a ^ 2) : ℝ) + (Erdos30.h (b ^ 2) : ℝ) := by
  obtain ⟨K1, hK1⟩ := h1 δ hδ hδ1
  have hlim : Tendsto (fun a : ℕ => (a : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (16 : ℝ))
  refine ⟨max K1 K2, fun a b haK hab hb2a => ?_⟩
  have ha1 : K1 ≤ a := (le_max_left K1 K2).trans haK
  have hb1 : K1 ≤ b := ha1.trans hab
  have ha2 : K2 ≤ a := (le_max_right K1 K2).trans haK
  obtain ⟨p, hp, hpa, hplo⟩ := hK1 a ha1
  obtain ⟨q, hq, hqb, hqlo⟩ := hK1 b hb1
  have hpa_h : (Erdos30.h (p ^ 2) : ℝ) ≤ (Erdos30.h (a ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hpa 2)
  have hqb_h : (Erdos30.h (q ^ 2) : ℝ) ≤ (Erdos30.h (b ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hqb 2)
  have hp_low := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hq_low := OMA.R_Erdos30_erdos_30_R2.prime_lower q hq
  have hb2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
  have h2pow : (2 : ℝ) ^ δ ≤ 2 := by
    calc
      (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have hb_pow : (b : ℝ) ^ δ ≤ 2 * (a : ℝ) ^ δ := by
    calc
      (b : ℝ) ^ δ ≤ (2 * (a : ℝ)) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg b) hb2R hδ.le
      _ = (2 : ℝ) ^ δ * (a : ℝ) ^ δ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg a)
      _ ≤ 2 * (a : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (Nat.cast_nonneg a) δ)
  have h16 : (16 : ℝ) ≤ (a : ℝ) ^ δ := hK2 a ha2
  linarith

private lemma upper_from_H2 (h2 : H2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
      (Erdos30.h ((a + b) ^ 2) : ℝ) ≤ (a : ℝ) + (b : ℝ) + (a : ℝ) ^ δ / 2 := by
  have hη0 : 0 < δ / 2 := by linarith
  have hη1 : δ / 2 ≤ (1 : ℝ) / 2 := by linarith
  obtain ⟨K1, hK1⟩ := h2 (δ / 2) hη0 hη1
  have hlim : Tendsto (fun a : ℕ => (a : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη0).comp tendsto_natCast_atTop_atTop
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (6 : ℝ))
  refine ⟨max (max K1 K2) 1, fun a b haK hab hb2a => ?_⟩
  have ha1 : 1 ≤ a := (le_max_right _ _).trans haK
  have haK1 : K1 ≤ a := (le_max_left K1 K2).trans ((le_max_left _ _).trans haK)
  have haK2 : K2 ≤ a := (le_max_right K1 K2).trans ((le_max_left _ _).trans haK)
  by_cases hsmall : Erdos30.h ((a + b) ^ 2) < K1
  · have hK1R : (Erdos30.h ((a + b) ^ 2) : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hsmall.le
    have haK1R : (K1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haK1
    have hbnn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hpownn : (0 : ℝ) ≤ (a : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg a) δ
    linarith
  · push Not at hsmall
    obtain ⟨A, hA_sub, hA_sidon, hA_card⟩ := exists_sidon_card_eq_h ((a + b) ^ 2)
    have hKA : K1 ≤ A.card := by rwa [hA_card]
    obtain ⟨x, hx, y, hy, hdiam⟩ := hK1 A hA_sidon hKA
    have hx_mem := Finset.mem_Icc.mp (hA_sub hx)
    have hy_mem := Finset.mem_Icc.mp (hA_sub hy)
    have hyx_le : (y : ℝ) - (x : ℝ) ≤ ((a : ℝ) + (b : ℝ)) ^ 2 := by
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_mem.1
      have hyN : (y : ℝ) ≤ (((a + b) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hy_mem.2
      push_cast at hyN
      linarith
    have hcard_le : (A.card : ℝ) ≤ ((a : ℝ) + (b : ℝ)) + (A.card : ℝ) ^ (δ / 2) :=
      card_le_of_diameter_sq (by positivity) hη0 hη1 (hdiam.trans hyx_le)
    rw [hA_card] at hcard_le
    have hlind := OMA.R_Erdos30_erdos_30_R2.square_upper (a + b)
    push_cast at hlind
    have hb2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hsqrt_le : Real.sqrt ((a : ℝ) + (b : ℝ)) ≤ (a : ℝ) + (b : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    have h9a : (Erdos30.h ((a + b) ^ 2) : ℝ) ≤ 9 * (a : ℝ) := by linarith
    have h9pow : (9 : ℝ) ^ (δ / 2) ≤ 3 := by
      calc
        (9 : ℝ) ^ (δ / 2) ≤ (9 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ = Real.sqrt 9 := (Real.sqrt_eq_rpow 9).symm
        _ = 3 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hh_pow : (Erdos30.h ((a + b) ^ 2) : ℝ) ^ (δ / 2) ≤ 3 * (a : ℝ) ^ (δ / 2) := by
      calc
        (Erdos30.h ((a + b) ^ 2) : ℝ) ^ (δ / 2) ≤ (9 * (a : ℝ)) ^ (δ / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h9a hη0.le
        _ = (9 : ℝ) ^ (δ / 2) * (a : ℝ) ^ (δ / 2) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg a)
        _ ≤ 3 * (a : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right h9pow (Real.rpow_nonneg (Nat.cast_nonneg a) _)
    have h6 : (6 : ℝ) ≤ (a : ℝ) ^ (δ / 2) := hK2 a haK2
    have h3_le : 3 * (a : ℝ) ^ (δ / 2) ≤ (a : ℝ) ^ δ / 2 := by
      have hapos : (0 : ℝ) < (a : ℝ) := by linarith
      have hmul : (a : ℝ) ^ (δ / 2) * (a : ℝ) ^ (δ / 2) = (a : ℝ) ^ δ := by
        rw [← Real.rpow_add hapos]
        ring_nf
      have hnn : (0 : ℝ) ≤ (a : ℝ) ^ (δ / 2) := Real.rpow_nonneg hapos.le _
      nlinarith
    linarith

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2.H2 := by
  intro h1 h2 δ hδ
  by_cases hδ1 : 1 < δ
  · exact target_of_delta_gt_one hδ1
  · push Not at hδ1
    obtain ⟨K1, hK1⟩ := lower_from_H1 h1 hδ hδ1
    obtain ⟨K2, hK2⟩ := upper_from_H2 h2 hδ hδ1
    refine ⟨max K1 K2, fun a b haK hab hb2a => ?_⟩
    have hlo := hK1 a b ((le_max_left K1 K2).trans haK) hab hb2a
    have hhi := hK2 a b ((le_max_right K1 K2).trans haK) hab hb2a
    linarith

end OMA.R_Erdos30_erdos_30_R2_H2_R1
