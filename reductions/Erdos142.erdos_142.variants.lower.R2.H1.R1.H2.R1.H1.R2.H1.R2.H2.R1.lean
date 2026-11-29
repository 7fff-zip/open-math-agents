import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H1.R2.H2
-- Credit: @shunendo181-boop
-- Transference from [1, N] to ZMod p through a Bertrand prime p in (2N, 4N], specialised to
-- N = B ^ m: H1 is the cyclic form of the bound, H2 the Freiman embedding of [1, N] into ZMod p.
-- Lemmas no_positive_step and extremizer are copied from reduction
-- Erdos142.erdos_142.variants.lower.R1.H2.R1 (credit @NicholasWierenga).

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1

open Erdos142 Filter Real

/-- Cyclic-group form of the target bound (k-AP-free subsets of `ZMod p`). -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))

/-- Freiman embedding: reducing a `k`-AP-free subset of `[1, N]` modulo a prime `p > 2N`
gives a `k`-AP-free subset of `ZMod p`. -/
def H2 : Prop :=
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
lemma transfer (hemb : H2) {k : ℕ} (hk : 3 ≤ k) {Φ : ℕ → ℝ} {C c : ℝ} (hC : 0 ≤ C)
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

lemma r_le (k N : ℕ) (hk : 1 < k) : (Erdos142.r k N : ℝ) ≤ N := by
  obtain ⟨S, hS, -, hc⟩ := extremizer hk N
  rw [← hc]
  have := (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  exact_mod_cast (show S.card ≤ N by omega)

/-- An eventual bound holds for all `N ≥ n₀` after enlarging the constant. -/
lemma all_of_eventually {k : ℕ} (hk : 1 < k) {Φ : ℕ → ℝ} (n₀ : ℕ)
    (hΦ : ∀ N M : ℕ, n₀ ≤ N → N ≤ M → Φ N ≤ Φ M) {C c : ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (hev : ∀ᶠ N : ℕ in Filter.atTop, (Erdos142.r k N : ℝ) ≤ C * N * Real.exp (-c * Φ N)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, n₀ ≤ N →
      (Erdos142.r k N : ℝ) ≤ C' * N * Real.exp (-c * Φ N) := by
  obtain ⟨N₁, h₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max C (Real.exp (c * Φ (max N₁ n₀))), lt_max_of_lt_left hC, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have he := (Real.exp_pos (-c * Φ N)).le
  rcases le_or_gt (max N₁ n₀) N with hMN | hNM
  · have hm := le_max_left C (Real.exp (c * Φ (max N₁ n₀)))
    calc (Erdos142.r k N : ℝ) ≤ C * N * Real.exp (-c * Φ N) :=
          h₁ N (le_trans (le_max_left _ _) hMN)
      _ ≤ max C (Real.exp (c * Φ (max N₁ n₀))) * N * Real.exp (-c * Φ N) := by
          nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hN0 he)]
  · have hΦN : Φ N ≤ Φ (max N₁ n₀) := hΦ N _ hN hNM.le
    have h1 : (1 : ℝ) ≤ Real.exp (c * Φ (max N₁ n₀)) * Real.exp (-c * Φ N) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have hm := le_max_right C (Real.exp (c * Φ (max N₁ n₀)))
    calc (Erdos142.r k N : ℝ) ≤ N := r_le k N hk
      _ ≤ N * (Real.exp (c * Φ (max N₁ n₀)) * Real.exp (-c * Φ N)) :=
          le_mul_of_one_le_right hN0 h1
      _ ≤ max C (Real.exp (c * Φ (max N₁ n₀))) * N * Real.exp (-c * Φ N) := by
          nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hN0 he)]

lemma logpow_mono2 {e : ℝ} (he : 0 < e) :
    ∀ N p : ℕ, 2 ≤ N → N ≤ p → Real.log (N : ℝ) ^ e ≤ Real.log (p : ℝ) ^ e := by
  intro N p hN hNp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    (Real.log_le_log hN0 (by exact_mod_cast hNp)) he.le

lemma loglog_pow_lower {B : ℕ} (hB : 2 ≤ B) {A : ℝ} (hA : 0 < A) {m : ℕ} (hm : 3 ≤ m) :
    Real.log (m : ℝ) ^ A / 2 ^ A ≤ Real.log (Real.log ((B ^ m : ℕ) : ℝ)) ^ A := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm : 1 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le hm0]
    exact Real.exp_one_lt_three.le.trans hm3
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlogB : Real.log 2 ≤ Real.log (B : ℝ) := Real.log_le_log (by norm_num) hB2
  have hl2 : Real.exp (-(1 / 2)) ≤ Real.log 2 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have h2 : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have := Real.log_two_gt_d9
    linarith
  have hlogBpos : 0 < Real.log (B : ℝ) := by linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hll : -(1 / 2) ≤ Real.log (Real.log (B : ℝ)) := by
    rw [Real.le_log_iff_exp_le hlogBpos]; linarith
  have heq : Real.log (Real.log ((B ^ m : ℕ) : ℝ)) = Real.log (m : ℝ) + Real.log (Real.log (B : ℝ)) := by
    push_cast
    rw [Real.log_pow, Real.log_mul (by positivity) hlogBpos.ne']
  have hlow : Real.log (m : ℝ) / 2 ≤ Real.log (Real.log ((B ^ m : ℕ) : ℝ)) := by
    rw [heq]; linarith
  calc Real.log (m : ℝ) ^ A / 2 ^ A = (Real.log (m : ℝ) / 2) ^ A := by
        rw [Real.div_rpow (by linarith) (by norm_num)]
    _ ≤ Real.log (Real.log ((B ^ m : ℕ) : ℝ)) ^ A :=
        Real.rpow_le_rpow (by linarith) hlow hA.le

lemma logpow_pow {B : ℕ} (hB : 2 ≤ B) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    Real.log 2 ^ ε * (m : ℝ) ^ ε ≤ Real.log ((B ^ m : ℕ) : ℝ) ^ ε := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlogB : Real.log 2 ≤ Real.log (B : ℝ) := Real.log_le_log (by norm_num) hB2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.log ((B ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (B : ℝ) := by
    push_cast; rw [Real.log_pow]
  rw [heq, ← Real.mul_rpow hl2.le (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hlogB (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro hcyc hemb k hk
  obtain ⟨C, c, η, hC, hc, hη, hev⟩ := hcyc k hk
  have hA0 : (0 : ℝ) < 1 + η := by linarith
  have hbd : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * p * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
    filter_upwards [hev] with p hp hprime E hE
    have h := hp hprime E hE
    linarith
  obtain ⟨C', hC', hall⟩ := all_of_eventually (k := k) (by omega)
    (Φ := fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (1 + η)) 3 (loglogpow_mono hA0) (C := 4 * C)
    (by positivity) hc.le
    (transfer hemb (k := k) (by omega) (Φ := fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (1 + η))
      hC.le hc.le (loglogpow_mono hA0) hbd)
  refine ⟨C', c / 2 ^ (1 + η), η, hC', by positivity, hη, fun m hm => ?_⟩
  have h := hall (3 ^ m) (by
    calc 3 ≤ 3 ^ 3 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm)
  have hlow := loglog_pow_lower (B := 3) (by norm_num) hA0 hm
  have hexp : Real.exp (-c * Real.log (Real.log ((3 ^ m : ℕ) : ℝ)) ^ (1 + η)) ≤
      Real.exp (-(c / 2 ^ (1 + η)) * Real.log (m : ℝ) ^ (1 + η)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hlow hc.le
    have e : c / 2 ^ (1 + η) * Real.log (m : ℝ) ^ (1 + η) =
        c * (Real.log (m : ℝ) ^ (1 + η) / 2 ^ (1 + η)) := by ring
    linarith
  have hcast : ((3 ^ m : ℕ) : ℝ) = (3 : ℝ) ^ m := by push_cast; ring
  calc (r k (3 ^ m) : ℝ) ≤ C' * ((3 ^ m : ℕ) : ℝ) *
        Real.exp (-c * Real.log (Real.log ((3 ^ m : ℕ) : ℝ)) ^ (1 + η)) := h
    _ ≤ C' * ((3 ^ m : ℕ) : ℝ) * Real.exp (-(c / 2 ^ (1 + η)) * Real.log (m : ℝ) ^ (1 + η)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C' * (3 : ℝ) ^ m * Real.exp (-(c / 2 ^ (1 + η)) * Real.log (m : ℝ) ^ (1 + η)) := by rw [hcast]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1
