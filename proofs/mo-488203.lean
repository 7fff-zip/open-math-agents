import OMAStatements.S_mo_488203
import Mathlib

namespace MO488203

open Filter Topology

noncomputable def s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

open Classical in
noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ (Finset.range (n + 1)).image s then 1 else 0

open Classical in
noncomputable def g (x : ℝ) : ℝ := if x ∈ Set.range s then 1 else 0

lemma s_pos (n : ℕ) : 0 < s n := by unfold s; positivity

lemma s_tendsto : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma pointwise (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  classical
  by_cases hx : x ∈ Set.range s
  · obtain ⟨k, rfl⟩ := hx
    have hg : g (s k) = 1 := by simp [g]
    rw [hg]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have : s k ∈ (Finset.range (n + 1)).image s :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    simp [f, this]
  · have hg : g x = 0 := by simp [g, hx]
    rw [hg]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have : x ∉ (Finset.range (n + 1)).image s := by
      intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      exact hx ⟨k, hk⟩
    simp [f, this]

lemma f_eq_zero_off (n : ℕ) (x : ℝ) (hx : x ∉ Set.range s) : f n x = 0 := by
  classical
  have : x ∉ (Finset.range (n + 1)).image s := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact hx ⟨k, hk⟩
  simp [f, this]

lemma g_eq_zero_off (x : ℝ) (hx : x ∉ Set.range s) : g x = 0 := by
  classical
  simp [g, hx]

lemma unif : TendstoUniformlyOn f g atTop ({0} ∪ Set.range s)ᶜ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun n x hx => ?_
  have hx' : x ∉ Set.range s := fun h => hx (Or.inr h)
  rw [f_eq_zero_off n x hx', g_eq_zero_off x hx', dist_self]
  exact hε

lemma local_lim (n : ℕ) : Tendsto (f n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  classical
  refine tendsto_const_nhds.congr' ?_
  have hfin : ((((Finset.range (n + 1)).image s : Finset ℝ) : Set ℝ))ᶜ ∈ 𝓝 (0 : ℝ) := by
    refine (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds ?_
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact (s_pos k).ne' hk
  filter_upwards [nhdsWithin_le_nhds hfin] with x hx
  have : x ∉ (Finset.range (n + 1)).image s := by simpa using hx
  simp [f, this]

lemma no_lim (M : ℝ) (h : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 M)) : False := by
  classical
  have h1 : Tendsto s atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ s_tendsto
      (Eventually.of_forall fun n => (s_pos n).ne')
  have h2 : Tendsto (fun n => -s n) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using s_tendsto.neg)
      (Eventually.of_forall fun n => by simpa using (s_pos n).ne')
  have e1 : Tendsto (g ∘ s) atTop (𝓝 M) := h.comp h1
  have e2 : Tendsto (g ∘ fun n => -s n) atTop (𝓝 M) := h.comp h2
  have c1 : (g ∘ s) = fun _ => (1 : ℝ) := by
    funext n
    simp [g]
  have c2 : (g ∘ fun n => -s n) = fun _ => (0 : ℝ) := by
    funext n
    apply g_eq_zero_off
    rintro ⟨k, hk⟩
    have := s_pos k
    have := s_pos n
    linarith
  rw [c1] at e1
  rw [c2] at e2
  have := tendsto_nhds_unique e1 tendsto_const_nhds
  have := tendsto_nhds_unique e2 tendsto_const_nhds
  linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_488203.main) := by
  intro h
  obtain ⟨M, hM, -⟩ := h 0 s f g (fun _ => 0) s_tendsto (fun n => (s_pos n).ne')
    (fun x _ => pointwise x) unif local_lim
  exact no_lim M hM

end MO488203

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488203.main) := MO488203.disproof
