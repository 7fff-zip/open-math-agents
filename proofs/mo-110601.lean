import OMAStatements.S_mo_110601
import Mathlib

namespace OMA.P_mo_110601
open Filter Topology OMA.S_mo_110601

lemma lt_imp {A : Type} [Preorder A] (f : A → ℂ) (r : ℝ) (h : lsn f < ENNReal.ofReal r) :
    ∃ α, ∀ β, α ≤ β → ‖f β‖ < r := by
  unfold lsn at h
  obtain ⟨α, hα⟩ := iInf_lt_iff.mp h
  refine ⟨α, fun β hβ => ?_⟩
  have h1 : ENNReal.ofReal ‖f β‖ ≤ ⨆ β : A, ⨆ (_ : α ≤ β), ENNReal.ofReal ‖f β‖ :=
    le_iSup₂ (f := fun β (_ : α ≤ β) => ENNReal.ofReal ‖f β‖) β hβ
  exact ((ENNReal.ofReal_lt_ofReal_iff').mp (lt_of_le_of_lt h1 hα)).1

lemma le_of {A : Type} [Preorder A] (f : A → ℂ) (r : ℝ) (α : A)
    (h : ∀ β, α ≤ β → ‖f β‖ ≤ r) : lsn f ≤ ENNReal.ofReal r := by
  unfold lsn
  exact iInf_le_of_le α (iSup₂_le fun β hβ => ENNReal.ofReal_le_ofReal (h β hβ))

lemma upper {A : Type} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (a : ℕ → A) (J : ℕ) :
    ∃ g : A, ∀ i < J, a i ≤ g := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_le ((Finset.range J).image a)
  exact ⟨g, fun i hi => hg _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))⟩

theorem part2 (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ)
    (v : A → ℂ) (hu : ∀ k, EvBounded (u k) ∧ ∃ L : ℂ, Tendsto (u k) atTop (𝓝 L))
    (_hv : EvBounded v) (hlim : Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0)) :
    ∃ L : ℂ, Tendsto v atTop (𝓝 L) := by
  have hc : Cauchy (map v atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hε3 : (0 : ENNReal) < ENNReal.ofReal (ε / 5) := by
      simp only [ENNReal.ofReal_pos]; linarith
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) _ hε3
    replace hk := hk k le_rfl
    have hk' : lsn (u k - v) < ENNReal.ofReal (ε / 4) := by
      refine lt_of_le_of_lt hk ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    obtain ⟨α1, h1⟩ := lt_imp _ _ hk'
    obtain ⟨L, hL⟩ := (hu k).2
    have hL' : ∀ᶠ β in atTop, dist (u k β) L < ε / 4 :=
      (Metric.tendsto_nhds.mp hL) _ (by linarith)
    rw [Filter.eventually_atTop] at hL'
    obtain ⟨α2, h2⟩ := hL'
    obtain ⟨α, hα1, hα2⟩ := directed_of (· ≤ ·) α1 α2
    refine ⟨v '' Set.Ici α, ?_, ?_⟩
    · rw [Filter.mem_map]
      exact Filter.mem_of_superset (Filter.mem_atTop α) (fun β hβ => ⟨β, hβ, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have ex := h1 x (le_trans hα1 hx)
      have ey := h1 y (le_trans hα1 hy)
      have fx := h2 x (le_trans hα2 hx)
      have fy := h2 y (le_trans hα2 hy)
      simp only [Pi.sub_apply] at ex ey
      rw [dist_eq_norm] at fx fy ⊢
      calc ‖v x - v y‖ = ‖(u k y - v y) - (u k x - v x) + (u k x - L) - (u k y - L)‖ := by
              congr 1; ring
        _ ≤ ‖u k y - v y‖ + ‖u k x - v x‖ + ‖u k x - L‖ + ‖u k y - L‖ := by
              refine (norm_sub_le _ _).trans ?_
              gcongr
              refine (norm_add_le _ _).trans ?_
              gcongr
              exact norm_sub_le _ _
        _ < ε := by linarith
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.mp hc
  exact ⟨L, hL⟩

theorem part1 (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ)
    (hb : ∀ k, EvBounded (u k))
    (hC : ∀ ε : ENNReal, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, lsn (u k - u l) < ε) :
    ∃ v : A → ℂ, EvBounded v ∧ Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0) := by
  classical
  have hpos : ∀ j : ℕ, (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j => by
    rw [ENNReal.ofReal_pos]; positivity
  choose N hN using fun j => hC _ (hpos j)
  let n : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), N i
  have hnN : ∀ j, N j ≤ n j := fun j =>
    Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  have hnmono : ∀ j, n j ≤ n (j + 1) := fun j =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ _))
  let w : ℕ → A → ℂ := fun j => u (n j)
  have hw : ∀ j, lsn (w (j + 1) - w j) < ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := fun j =>
    hN j _ ((hnN j).trans (hnmono j)) _ (hnN j)
  choose α hα using fun j => lt_imp _ _ (hw j)
  let d : ℕ → A → ℂ := fun j β => if (∀ i ≤ j, α i ≤ β) then w (j + 1) β - w j β else 0
  have hd : ∀ j β, ‖d j β‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j β
    simp only [d]
    split_ifs with h
    · have := hα j β (h j le_rfl)
      simp only [Pi.sub_apply] at this
      exact this.le
    · simp only [norm_zero]; positivity
  have hsum : ∀ β, Summable (fun j => d j β) := fun β =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun j => hd j β)
  let v : A → ℂ := fun β => w 0 β + ∑' j, d j β
  have tail : ∀ J β, (∀ i < J, α i ≤ β) → ‖v β - w J β‖ ≤ 2 * (1 / 2 : ℝ) ^ J := by
    intro J β hβ
    have hsplit := (hsum β).sum_add_tsum_nat_add J
    have htel : ∑ i ∈ Finset.range J, d i β = w J β - w 0 β := by
      have : ∀ i ∈ Finset.range J, d i β = w (i + 1) β - w i β := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [d]
        rw [if_pos]
        intro i' hi''
        exact hβ i' (by omega)
      rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i => w i β)]
    have e : v β - w J β = ∑' i, d (i + J) β := by
      simp only [v]
      rw [← hsplit, htel]
      ring
    rw [e]
    have hg : HasSum (fun i => (1 / 2 : ℝ) ^ J * (1 / 2 : ℝ) ^ i) ((1 / 2 : ℝ) ^ J * 2) :=
      hasSum_geometric_two.mul_left _
    have := tsum_of_norm_bounded hg (fun i => by
      have := hd (i + J) β
      rwa [pow_add, mul_comm] at this)
    linarith
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨α0, M, hM⟩ := hb (n 0)
    refine ⟨α0, M + 2, fun β hβ => ?_⟩
    have h1 := tail 0 β (fun i hi => absurd hi (Nat.not_lt_zero _))
    have h2 := hM β hβ
    simp only [pow_zero, mul_one] at h1
    calc ‖v β‖ = ‖(v β - w 0 β) + w 0 β‖ := by ring_nf
      _ ≤ ‖v β - w 0 β‖ + ‖w 0 β‖ := norm_add_le _ _
      _ ≤ M + 2 := by simp only [w] at h1 ⊢; linarith
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨0, fun _ _ => htop ▸ le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε.toReal / 3)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n J, fun k hk => ?_⟩
    have h1 := hN J k ((hnN J).trans hk) (n J) (hnN J)
    obtain ⟨α', hα'⟩ := lt_imp _ _ h1
    obtain ⟨g, hg⟩ := upper α J
    obtain ⟨γ, hγ1, hγ2⟩ := directed_of (· ≤ ·) α' g
    refine le_trans (le_of (u k - v) (3 * (1 / 2 : ℝ) ^ J) γ (fun β hβ => ?_))
      (ENNReal.ofReal_le_of_le_toReal (by linarith))
    have e1 := hα' β (le_trans hγ1 hβ)
    have e2 := tail J β (fun i hi => le_trans (hg i hi) (le_trans hγ2 hβ))
    simp only [Pi.sub_apply] at e1 ⊢
    calc ‖u k β - v β‖ = ‖(u k β - u (n J) β) - (v β - w J β)‖ := by simp only [w]; ring_nf
      _ ≤ ‖u k β - u (n J) β‖ + ‖v β - w J β‖ := norm_sub_le _ _
      _ ≤ 3 * (1 / 2 : ℝ) ^ J := by linarith

end OMA.P_mo_110601

open OMA.S_mo_110601 in
theorem OMA.solution : type_of% @OMA.S_mo_110601.main :=
  ⟨fun A _ _ _ u hb hC => OMA.P_mo_110601.part1 A u hb hC,
   fun A _ _ _ u v hu hv hlim => OMA.P_mo_110601.part2 A u v hu hv hlim⟩
