import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10

/-!
The sparse step compares the gain in log density with the loss in log log
length on a single progression. At fixed positive density, qualitative
Szemerédi terminates the iteration. The slope 8 leaves room for the
exponent 2 in the final bound.

The extremizer, affine pullback, descent and log estimates below are adapted
from Nicholas Wierenga's Erdős 142 lower R1.H2.R1 reduction. The density
increment method follows Quasipolynomial Bounds for Arithmetic Progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2

open Erdos142 Filter Real

/-- A sparse set has an affine restriction whose gain in log density pays
eight times the loss in log log length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∃ T B : ℝ, ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    let p := max 2 (log (2 * (N : ℝ) / S.card))
    T < p → p + B ≤ 8 * log (log (N : ℝ)) →
    ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      let p' := max 2 (log (2 * (M : ℝ) / U.card))
      0 < U.card ∧ p' + 1 ≤ p ∧
        8 * (log (log (N : ℝ)) - log (log (M : ℝ))) ≤ p - p'

/-- Qualitative Szemerédi at each fixed positive density. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → δ * N ≤ S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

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

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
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

lemma eliminate_descent {X : Type} (p : X → ℝ) (P : X → Prop)
    (hp : ∀ x, 0 ≤ p x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ p y + 1 ≤ p x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊p x⌋₊ = n → False from
    fun x hx ↦ H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊p y⌋₊ < ⌊p x⌋₊ := (Nat.floor_lt (hp y)).mpr (by
      linarith [Nat.lt_floor_add_one (p x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl

lemma progression_preimage_free {k a q M : ℕ} {S : Finset ℕ}
    (hk : 3 ≤ k) (hq : 0 < q)
    (hfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) :
    ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun j ↦ a + (j - 1) * q ∈ S) := by
  rintro ⟨b, d, hd, hAP⟩
  have hbase : b ∈ Finset.Icc 1 M := by
    simpa only [zero_mul, add_zero] using (Finset.mem_filter.mp (hAP 0 (by omega))).1
  have hb : 1 ≤ b := (Finset.mem_Icc.mp hbase).1
  refine hfree ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hmem := (Finset.mem_filter.mp (hAP i hi)).2
  have he : b + i * d - 1 = b - 1 + i * d := by omega
  rw [he] at hmem
  simpa only [add_mul, Nat.add_assoc, Nat.mul_assoc] using hmem

lemma parameter_le_of_large_card {N : ℕ} {S : Finset ℕ}
    (hN : 0 < (N : ℝ)) (hL : 0 < Real.log (N : ℝ))
    (ht : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hS : (N : ℝ) / Real.log (N : ℝ) ^ 2 < (S.card : ℝ)) :
    max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ≤
      4 * Real.log (Real.log (N : ℝ)) := by
  have hcard : 0 < (S.card : ℝ) := (div_pos hN (sq_pos_of_pos hL)).trans hS
  have hcross := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hS
  have hratio : 2 * (N : ℝ) / (S.card : ℝ) ≤ 2 * Real.log (N : ℝ) ^ 2 := by
    apply (div_le_iff₀ hcard).mpr
    nlinarith only [hcross]
  have hlog := Real.log_le_log (div_pos (by positivity) hcard) hratio
  have h2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    norm_num at h ⊢
    exact h
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hL.ne'), Real.log_pow] at hlog
  push_cast at hlog
  exact max_le (by linarith) (by linarith)

lemma dense_of_small_parameter {N m : ℕ} {T : ℝ} (hm : 0 < m)
    (hp : max 2 (log (2 * (N : ℝ) / m)) ≤ T) :
    (2 / exp T) * N ≤ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he := Real.le_exp_of_log_le ((le_max_right _ _).trans hp)
  have h := (div_le_iff₀ hm').mp he
  rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos T)]
  simpa [mul_comm] using h

lemma exclude_dense_sets (hincr : H1) (hfixed : H2) {k : ℕ}
    (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    ∃ R : ℝ, ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      ¬ max 2 (log (2 * (N : ℝ) / S.card)) + R ≤ 8 * log (log (N : ℝ)) := by
  obtain ⟨T, B, hstep⟩ := hincr k hk hodd
  obtain ⟨L, hterminal⟩ := eventually_atTop.1 (hfixed k hk hodd (2 / exp T) (by positivity))
  let R := max B (8 * log (log ((L : ℝ) + 2)))
  refine ⟨R, ?_⟩
  let p (x : ℕ × Finset ℕ) := max 2 (log (2 * (x.1 : ℝ) / x.2.card))
  let P (x : ℕ × Finset ℕ) :=
    2 ≤ x.1 ∧ x.2 ⊆ Finset.Icc 1 x.1 ∧ 0 < x.2.card ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ x.2) ∧
      p x + R ≤ 8 * log (log (x.1 : ℝ))
  have hp (x) : 2 ≤ p x := le_max_left _ _
  have decrease (x) (hx : P x) : ∃ y, P y ∧ p y + 1 ≤ p x := by
    obtain ⟨hN, hS, hm, hfree, hbudget⟩ := hx
    have hlarge : L ≤ x.1 := by
      by_contra! hsmall
      have hn : (1 : ℝ) < x.1 := by exact_mod_cast (show 1 < x.1 by omega)
      have hle : (x.1 : ℝ) ≤ (L : ℝ) + 2 := by
        have : (x.1 : ℝ) < L := by exact_mod_cast hsmall
        linarith
      have hlog := log_le_log (log_pos hn) (log_le_log (by linarith : (0 : ℝ) < x.1) hle)
      have hR : 8 * log (log ((L : ℝ) + 2)) ≤ R := le_max_right _ _
      linarith [hp x]
    have hsparse : T < p x := by
      by_contra! hlow
      exact hfree (hterminal x.1 hlarge x.2 hS (dense_of_small_parameter hm hlow))
    have hB : B ≤ R := le_max_left _ _
    obtain ⟨a, q, M, hq, hM, _, hcard, hdrop, hcost⟩ :=
      hstep x.1 x.2 hN hS hm hfree hsparse (by linarith)
    let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ x.2)
    refine ⟨(M, U), ⟨hM, Finset.filter_subset _ _, hcard, progression_preimage_free hk hq hfree, ?_⟩,
      hdrop⟩
    change 8 * (log (log (x.1 : ℝ)) - log (log (M : ℝ))) ≤ p x - p (M, U) at hcost
    change p (M, U) + R ≤ 8 * log (log (M : ℝ))
    linarith
  intro N S hN hS hm hfree hbudget
  exact eliminate_descent p P (fun x ↦ by linarith [hp x]) decrease (N, S)
    ⟨hN, hS, hm, hfree, hbudget⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H2 := by
  intro hincr hfixed
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hodd
  obtain ⟨R, hexcl⟩ := exclude_dense_sets hincr hfixed hk hodd
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually (eventually_gt_atTop 0),
    hloglog.eventually (eventually_ge_atTop (max 1 R))] with N hN hL ht
  change max 1 R ≤ log (log (N : ℝ)) at ht
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  by_contra! hlarge
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : 0 < S.card := by
    exact_mod_cast (div_pos hNpos (sq_pos_of_pos hL)).trans hlarge
  have ht1 := (le_max_left 1 R).trans ht
  have hR := (le_max_right 1 R).trans ht
  exact hexcl N S hN hS hm (no_positive_step (by omega) hfree) (by
    linarith [parameter_le_of_large_card hNpos hL ht1 hlarge])

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2
