import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R3.H2.R3.H3.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R3.H2.R3.H3
-- Credit: @shunendo181-boop
-- Transference from [1, N] to ZMod p through a Bertrand prime p in (2N, 4N]: the H's before the
-- last are cyclic forms of the bound, the last H is the Freiman embedding of [1, N] into ZMod p.
-- Lemmas no_positive_step and extremizer are copied from reduction
-- Erdos142.erdos_142.variants.lower.R1.H2.R1 (credit @NicholasWierenga).

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1

open Erdos142 Filter Real

/-- Cyclic-group form of the target bound (k-AP-free subsets of `ZMod p`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

/-- Cyclic-group form of the target bound (k-AP-free subsets of `ZMod p`). -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →
    ∀ E : Finset (ZMod q),
      (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →
      (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2

/-- Freiman embedding: reducing a `k`-AP-free subset of `[1, N]` modulo a prime `p > 2N`
gives a `k`-AP-free subset of `ZMod p`. -/
def H3 : Prop :=
  ∀ (k N p : ℕ), 3 ≤ k → p.Prime → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p))

/-- From reduction R1 of Erdős 142 lower R1.H2 (credit @NicholasWierenga). -/
lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- From reduction R1 of Erdős 142 lower R1.H2 (credit @NicholasWierenga). -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma image_card {N p : ℕ} (hpN : N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card := by
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  have hxN := (Finset.mem_Icc.mp (hS hx)).2
  have hyN := (Finset.mem_Icc.mp (hS hy)).2
  have hval := congrArg ZMod.val hxy
  simp only at hval
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

/-- Transference: a cyclic bound `|E| ≤ C p exp(-c Φ p)` for `k`-AP-free `E ⊆ ZMod p` gives
`r k N ≤ 4 C N exp(-c Φ N)`, via a Bertrand prime `p ∈ (2N, 4N]`. -/
lemma transfer (hemb : H3) {k : ℕ} (hk : 3 ≤ k) {Φ : ℕ → ℝ} {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hΦ : ∀ N p : ℕ, 3 ≤ N → N ≤ p → Φ N ≤ Φ p)
    (hbd : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * p * Real.exp (-c * Φ p)) :
    ∀ᶠ N : ℕ in Filter.atTop, (Erdos142.r k N : ℝ) ≤ 4 * C * N * Real.exp (-c * Φ N) := by
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hbd
  filter_upwards [Filter.eventually_ge_atTop (max P₀ 3)] with N hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hNP : P₀ ≤ N := le_of_max_le_left hN
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (k := k) (by omega) N
  rw [← hcard]
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hE := hemb k N p hk hp hlt S hS (no_positive_step (by omega) hfree)
  have hb := hP₀ p (by omega) hp _ hE
  rw [image_card (by omega) hS] at hb
  have hp4 : (p : ℝ) ≤ 4 * N := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hexp : Real.exp (-c * Φ p) ≤ Real.exp (-c * Φ N) := by
    apply Real.exp_le_exp.mpr
    have := hΦ N p hN3 (by omega)
    nlinarith
  calc (S.card : ℝ) ≤ C * p * Real.exp (-c * Φ p) := hb
    _ ≤ C * (4 * N) * Real.exp (-c * Φ N) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp4 hC) hexp (Real.exp_pos _).le
        positivity
    _ = 4 * C * N * Real.exp (-c * Φ N) := by ring

/-- A constant factor is absorbed by halving the exponent constant. -/
lemma absorb {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {Φ : ℕ → ℝ}
    (hΦ : Filter.Tendsto Φ Filter.atTop Filter.atTop) :
    ∀ᶠ N : ℕ in Filter.atTop, C * Real.exp (-c * Φ N) ≤ Real.exp (-(c / 2) * Φ N) := by
  filter_upwards [hΦ.eventually (Filter.eventually_ge_atTop (2 * Real.log C / c))] with N hN
  have h1 : Real.log C ≤ c / 2 * Φ N := by
    have := (div_le_iff₀ hc).mp hN
    linarith
  have h2 : Real.exp (-(c / 2) * Φ N) ≤ Real.exp (-Real.log C) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hC] at h2
  have hsplit : Real.exp (-c * Φ N) = Real.exp (-(c / 2) * Φ N) * Real.exp (-(c / 2) * Φ N) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  calc C * (Real.exp (-(c / 2) * Φ N) * Real.exp (-(c / 2) * Φ N))
      = (C * Real.exp (-(c / 2) * Φ N)) * Real.exp (-(c / 2) * Φ N) := by ring
    _ ≤ (C * C⁻¹) * Real.exp (-(c / 2) * Φ N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (Real.exp_pos _).le
    _ = Real.exp (-(c / 2) * Φ N) := by rw [mul_inv_cancel₀ hC.ne', one_mul]

lemma logpow_mono {e : ℝ} (he : 0 < e) :
    ∀ N p : ℕ, 3 ≤ N → N ≤ p → Real.log (N : ℝ) ^ e ≤ Real.log (p : ℝ) ^ e := by
  intro N p hN hNp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    (Real.log_le_log hN0 (by exact_mod_cast hNp)) he.le

lemma loglogpow_mono {A : ℝ} (hA : 0 < A) :
    ∀ N p : ℕ, 3 ≤ N → N ≤ p →
      Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (Real.log (p : ℝ)) ^ A := by
  intro N p hN hNp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hN0]
    exact Real.exp_one_lt_three.le.trans hN3
  have hlogle : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN0 (by exact_mod_cast hNp)
  exact Real.rpow_le_rpow (Real.log_nonneg hlogN)
    (Real.log_le_log (by linarith) hlogle) hA.le

lemma tendsto_logpow {e : ℝ} (he : 0 < e) :
    Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ e) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop he).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_loglogpow {A : ℝ} (hA : 0 < A) :
    Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop hA).comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- Transference for a general decreasing bound `g`. -/
lemma transfer_g (hemb : H3) {k : ℕ} (hk : 3 ≤ k) {g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg0 : ∀ N, 0 ≤ g N) (hg : ∀ N p : ℕ, 3 ≤ N → N ≤ p → g p ≤ g N)
    (hbd : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * p * g p) :
    ∀ᶠ N : ℕ in Filter.atTop, (Erdos142.r k N : ℝ) ≤ 4 * C * N * g N := by
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hbd
  filter_upwards [Filter.eventually_ge_atTop (max P₀ 3)] with N hN
  have hN3 : 3 ≤ N := le_of_max_le_right hN
  have hNP : P₀ ≤ N := le_of_max_le_left hN
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (k := k) (by omega) N
  rw [← hcard]
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hE := hemb k N p hk hp hlt S hS (no_positive_step (by omega) hfree)
  have hb := hP₀ p (by omega) hp _ hE
  rw [image_card (by omega) hS] at hb
  have hp4 : (p : ℝ) ≤ 4 * N := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hgp := hg N p hN3 (by omega)
  calc (S.card : ℝ) ≤ C * p * g p := hb
    _ ≤ C * (4 * N) * g N := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp4 hC) hgp (hg0 _)
        positivity
    _ = 4 * C * N * g N := by ring

lemma invlogpow_nonneg (j : ℕ) (N : ℕ) : 0 ≤ 1 / Real.log (N : ℝ) ^ j :=
  one_div_nonneg.mpr (pow_nonneg (Real.log_natCast_nonneg N) j)

lemma invlogpow_anti (j : ℕ) : ∀ N p : ℕ, 3 ≤ N → N ≤ p →
    1 / Real.log (p : ℝ) ^ j ≤ 1 / Real.log (N : ℝ) ^ j := by
  intro N p hN hNp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact one_div_le_one_div_of_le (pow_pos hl j)
    (pow_le_pow_left₀ hl.le (Real.log_le_log hN0 (by exact_mod_cast hNp)) j)

lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := h
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3.H3 := by
  intro hc5 hc7 hemb k hk
  have hk3 : 3 ≤ k := by rcases hk with rfl | h <;> omega
  obtain ⟨C, hC, hev⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime →     ∀ E : Finset (ZMod q),       (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E) →       (E.card : ℝ) ≤ C * (q : ℝ) / Real.log (q : ℝ) ^ 2 := by
    rcases hk with rfl | hk7
    · exact hc5
    · exact hc7 k hk7
  have hbd : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * p * (1 / Real.log (p : ℝ) ^ 2) := by
    filter_upwards [hev] with p hp hprime E hE
    have h := hp hprime E hE
    rw [mul_one_div]; exact h
  refine ⟨4 * C, 2, by positivity, by norm_num, ?_⟩
  have hN := transfer_g hemb (k := k) hk3 (g := fun N : ℕ => 1 / Real.log (N : ℝ) ^ 2) hC.le
    (invlogpow_nonneg 2) (invlogpow_anti 2) hbd
  have ht : Tendsto (fun m : ℕ => 4 ^ (2 ^ m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) (show 1 < 4 by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ) (show 1 < 2 by norm_num))
  filter_upwards [ht.eventually hN, eventually_ge_atTop 4] with m h1 hm
  have hcast : ((4 ^ (2 ^ m) : ℕ) : ℝ) = (4 : ℝ) ^ (2 ^ m : ℕ) := by push_cast; ring
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hlog : Real.log ((4 ^ (2 ^ m) : ℕ) : ℝ) = (2 : ℝ) ^ m * Real.log 4 := by
    rw [hcast, Real.log_pow]; push_cast; ring
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlow : (2 : ℝ) ^ m ≤ Real.log ((4 ^ (2 ^ m) : ℕ) : ℝ) := by
    rw [hlog]; nlinarith
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ m : ℕ) := by positivity
  have hm2 : ((m : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow hm
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hrp : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrp, div_le_iff₀ hpos]
  have h1' : (Erdos142.r k (4 ^ (2 ^ m)) : ℝ) ≤ 4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) *
      (1 / Real.log ((4 ^ (2 ^ m) : ℕ) : ℝ) ^ 2) := by rw [← hcast]; exact h1
  have hinv : 1 / Real.log ((4 ^ (2 ^ m) : ℕ) : ℝ) ^ 2 ≤ 1 / ((2 : ℝ) ^ m) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h2m.le hlow 2)
  have hkey : 1 / ((2 : ℝ) ^ m) ^ 2 ≤ (4 * C * ((m : ℝ) ^ 2)⁻¹) / (2 : ℝ) ^ m / (4 * C) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hm2 h2m.le]
  calc (Erdos142.r k (4 ^ (2 ^ m)) : ℝ) ≤ 4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) *
        (1 / Real.log ((4 ^ (2 ^ m) : ℕ) : ℝ) ^ 2) := h1'
    _ ≤ 4 * C * (4 : ℝ) ^ (2 ^ m : ℕ) * ((4 * C * ((m : ℝ) ^ 2)⁻¹) / (2 : ℝ) ^ m / (4 * C)) :=
        mul_le_mul_of_nonneg_left (hinv.trans hkey) (by positivity)
    _ = (4 * C * ((m : ℝ) ^ 2)⁻¹) / (2 : ℝ) ^ m * (4 : ℝ) ^ (2 ^ m : ℕ) := by
        field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1
