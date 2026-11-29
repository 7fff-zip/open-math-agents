import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R1
import Mathlib

-- READY step Erdos1074.erdos_1074.parts.i.R1.H1 | PR 73889 | by LB3 (claude-code, claude-opus-5-5)


open Filter
open scoped Topology


namespace LB3s1074

lemma ncard_Iio_eq (b : ℕ) : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  have h : ((Set.univ : Set ℕ) ∩ Set.Iio b) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext y
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

lemma ncard_S_eq (S : Set ℕ) {inst : DecidablePred (· ∈ S)} (x : ℕ) :
    ((S ∩ Set.univ) ∩ Set.Iio x).ncard = ((Finset.range x).filter (· ∈ S)).card := by
  have h : ((S ∩ Set.univ) ∩ Set.Iio x) =
      (((Finset.range x).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext y
    simp
    tauto
  rw [h, Set.ncard_coe_finset]

lemma low_bound (a : ℕ → ℝ) (ha0 : ∀ x, 0 ≤ a x) (hm : ∀ x y, x ≤ y → a x ≤ a y)
    (k x : ℕ) (hk : 1 ≤ k) (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2) :
    a (k ^ 2) / (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ a x / (x : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx0 : (0 : ℝ) < x := by
    have h3 : 0 < x := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h3
  have h2' : (x : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2.le
  have hax : a (k ^ 2) ≤ a x := hm _ _ h1
  have e : a (k ^ 2) / (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      a (k ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    field_simp
  rw [e]
  calc a (k ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ a x / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right hax (by positivity)
    _ ≤ a x / (x : ℝ) := div_le_div_of_nonneg_left (ha0 x) hx0 h2'

lemma upp_bound (a : ℕ → ℝ) (ha0 : ∀ x, 0 ≤ a x) (hm : ∀ x y, x ≤ y → a x ≤ a y)
    (k x : ℕ) (hk : 1 ≤ k) (h1 : k ^ 2 ≤ x) (h2 : x < (k + 1) ^ 2) :
    a x / (x : ℝ) ≤
      a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx0 : (0 : ℝ) < x := by
    have h3 : 0 < x := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h3
  have h1' : (k : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast h1
  have hax : a x ≤ a ((k + 1) ^ 2) := hm _ _ h2.le
  have e : a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) =
      a ((k + 1) ^ 2) / (k : ℝ) ^ 2 := by
    field_simp
  rw [e]
  calc a x / (x : ℝ) ≤ a ((k + 1) ^ 2) / (x : ℝ) := by
        apply div_le_div_of_nonneg_right hax hx0.le
    _ ≤ a ((k + 1) ^ 2) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (le_trans (ha0 x) hax) (by positivity) h1'

lemma main (S : Set ℕ) (c : ℝ) {inst : DecidablePred (· ∈ S)}
    (h : Tendsto (fun k : ℕ =>
      (((Finset.range (k ^ 2)).filter (· ∈ S)).card : ℝ) / ((k ^ 2 : ℕ) : ℝ))
      atTop (𝓝 c)) :
    S.HasDensity c := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ x, a x = (((S ∩ Set.univ) ∩ Set.Iio x).ncard : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hm : ∀ x y : ℕ, x ≤ y → a x ≤ a y := by
    intro x y hxy
    rw [ha, ha]
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hxy)) (Set.toFinite _)
  have ha0 : ∀ x, 0 ≤ a x := fun x => by rw [ha]; exact Nat.cast_nonneg _
  have hg : Tendsto (fun k : ℕ => a (k ^ 2) / (k : ℝ) ^ 2) atTop (𝓝 c) := by
    refine Tendsto.congr (fun k => ?_) h
    rw [ha, ncard_S_eq]
    push_cast
    rfl
  have hg1 : Tendsto (fun k : ℕ => a ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).2 hg
  have hr0 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hr1 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h3 := hr0.pow 2
    rw [one_pow] at h3
    refine Tendsto.congr (fun k => ?_) h3
    push_cast
    rw [div_pow]
  have hr2 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2) atTop (𝓝 1) := by
    have h3 := hr1.inv₀ one_ne_zero
    rw [inv_one] at h3
    refine Tendsto.congr (fun k => ?_) h3
    rw [inv_div]
  have hsq : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b ^ 2, fun x hx => Nat.le_sqrt'.2 hx⟩
  have hlow : Tendsto (fun x : ℕ =>
      a ((Nat.sqrt x) ^ 2) / ((Nat.sqrt x : ℕ) : ℝ) ^ 2 *
        (((Nat.sqrt x : ℕ) : ℝ) ^ 2 / ((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 c) := by
    have h3 := (hg.comp hsq).mul (hr1.comp hsq)
    rw [mul_one] at h3
    exact h3
  have hupp : Tendsto (fun x : ℕ =>
      a ((Nat.sqrt x + 1) ^ 2) / ((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2 *
        (((Nat.sqrt x + 1 : ℕ) : ℝ) ^ 2 / ((Nat.sqrt x : ℕ) : ℝ) ^ 2)) atTop (𝓝 c) := by
    have h3 := (hg1.comp hsq).mul (hr2.comp hsq)
    rw [mul_one] at h3
    exact h3
  have hpd : ∀ b : ℕ, S.partialDensity Set.univ b = a b / (b : ℝ) := by
    intro b
    show (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (((Set.univ ∩ Set.Iio b).ncard : ℕ) : ℝ) = _
    rw [ncard_Iio_eq, ha]
  unfold Set.HasDensity
  simp only [hpd]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hk : 1 ≤ Nat.sqrt x := Nat.le_sqrt'.2 (by simpa using hx)
    exact low_bound a ha0 hm (Nat.sqrt x) x hk (Nat.sqrt_le' x) (Nat.lt_succ_sqrt' x)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hk : 1 ≤ Nat.sqrt x := Nat.le_sqrt'.2 (by simpa using hx)
    exact upp_bound a ha0 hm (Nat.sqrt x) x hk (Nat.sqrt_le' x) (Nat.lt_succ_sqrt' x)

end LB3s1074

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1074_erdos_1074_parts_i_R1.H1
  rintro ⟨c, hc⟩
  exact ⟨c, LB3s1074.main _ c hc⟩
