import OMAStatements.S_mo_481912
import Mathlib

namespace OMA.P481912

open Filter Topology Finset

lemma step (φ Φ : ℝ → ℝ) (a h L : ℝ) (hh : 0 ≤ h)
    (hd : ∀ t ∈ Set.Icc a (a + h), HasDerivAt Φ (φ t) t)
    (hL : ∀ t ∈ Set.Icc a (a + h), |φ t - φ (a + h)| ≤ L * h) :
    |Φ (a + h) - Φ a - h * φ (a + h)| ≤ L * h * h := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => Φ s - s * φ (a + h)) (f' := fun s => φ s - φ (a + h)) (a := a) (b := a + h)
    (C := L * h) ?_ ?_ (a + h) ⟨by linarith, le_rfl⟩
  · simp only [Real.norm_eq_abs] at key
    have e : Φ (a + h) - Φ a - h * φ (a + h) =
        Φ (a + h) - (a + h) * φ (a + h) - (Φ a - a * φ (a + h)) := by ring
    rw [e]; calc _ ≤ L * h * (a + h - a) := key
      _ = L * h * h := by ring
  · intro x hx
    convert ((hd x hx).sub ((hasDerivAt_id x).mul_const (φ (a + h)))).hasDerivWithinAt using 1
    · rfl
    · ring
  · intro x hx
    simpa [Real.norm_eq_abs] using hL x (Set.Ico_subset_Icc_self hx)

lemma tele (φ Φ : ℝ → ℝ) (δ L : ℝ) (n : ℕ) (hn : 0 < n) (hL0 : 0 ≤ L)
    (hd : ∀ t ∈ Set.Icc δ (1 / 2), HasDerivAt Φ (φ t) t)
    (hL : ∀ s ∈ Set.Icc δ (1 / 2), ∀ t ∈ Set.Icc δ (1 / 2), |φ s - φ t| ≤ L * |s - t|)
    (p : ℕ) (hp : δ ≤ (p : ℝ) / n) : ∀ q, p ≤ q → (q : ℝ) / n ≤ 1 / 2 →
    |(∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n))|
      ≤ ((q : ℝ) - p) * (L / (n : ℝ) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    intro hq1
    have hqn : (q : ℝ) / n ≤ 1 / 2 := by
      have : (q : ℝ) / n ≤ ((q + 1 : ℕ) : ℝ) / n := by
        gcongr; omega
      linarith
    have ih := ih hqn
    have hpq' : (p : ℝ) / n ≤ (q : ℝ) / n := by gcongr
    have e1 : ((q + 1 : ℕ) : ℝ) / n = (q : ℝ) / n + 1 / n := by rw [Nat.cast_succ, add_div]
    have hq1' : (q : ℝ) / n + 1 / n ≤ 1 / 2 := by rw [← e1]; exact hq1
    have h1n : (0 : ℝ) ≤ 1 / n := by positivity
    have hst := step φ Φ ((q : ℝ) / n) (1 / n) L h1n (fun t ht => hd t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => by
        have h1 := hL t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ((q : ℝ) / n + 1 / n) ⟨by linarith, hq1'⟩
        have h2 : |t - ((q : ℝ) / n + 1 / n)| ≤ 1 / n := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        calc _ ≤ L * |t - ((q : ℝ) / n + 1 / n)| := h1
          _ ≤ L * (1 / n) := by gcongr)
    rw [sum_Ioc_succ_top hpq, e1]
    have e2 : (∑ k ∈ Ioc p q, φ ((k : ℝ) / n) + φ ((q : ℝ) / n + 1 / n)) / n -
        (Φ ((q : ℝ) / n + 1 / n) - Φ ((p : ℝ) / n)) =
        ((∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n))) -
        (Φ ((q : ℝ) / n + 1 / n) - Φ ((q : ℝ) / n) - 1 / n * φ ((q : ℝ) / n + 1 / n)) := by
      field_simp; ring
    rw [e2]
    calc _ ≤ |(∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n))| +
          |Φ ((q : ℝ) / n + 1 / n) - Φ ((q : ℝ) / n) - 1 / n * φ ((q : ℝ) / n + 1 / n)| :=
          abs_sub _ _
      _ ≤ ((q : ℝ) - p) * (L / (n : ℝ) ^ 2) + L * (1 / n) * (1 / n) := add_le_add ih hst
      _ = (((q + 1 : ℕ) : ℝ) - p) * (L / (n : ℝ) ^ 2) := by push_cast; field_simp; ring

/-- MVT bound for Φ with |Φ'| ≤ B on [a, b]. -/
lemma mvt (φ Φ : ℝ → ℝ) (a b B : ℝ) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt Φ (φ t) t) (hB : ∀ t ∈ Set.Icc a b, |φ t| ≤ B) :
    |Φ b - Φ a| ≤ B * (b - a) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := Φ) (f' := φ) (C := B)
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by simpa [Real.norm_eq_abs] using hB x (Set.Ico_subset_Icc_self hx)) b
    ⟨hab, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

lemma riemann (φ Φ : ℝ → ℝ) (δ L B α β : ℝ) (n : ℕ) (hn : 0 < n) (hδ : 0 < δ) (hL0 : 0 ≤ L)
    (hd : ∀ t ∈ Set.Icc δ (1 / 2), HasDerivAt Φ (φ t) t)
    (hL : ∀ s ∈ Set.Icc δ (1 / 2), ∀ t ∈ Set.Icc δ (1 / 2), |φ s - φ t| ≤ L * |s - t|)
    (hB : ∀ t ∈ Set.Icc δ (1 / 2), |φ t| ≤ B)
    (hα : δ + 1 / n ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1 / 2) :
    |(∑ k ∈ (range (n + 1)).filter (fun k : ℕ => α < (k : ℝ) / n ∧ (k : ℝ) / n ≤ β),
        φ ((k : ℝ) / n)) / n - (Φ β - Φ α)| ≤ (L + 2 * B) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (0 : ℝ) < 1 / n := by positivity
  have hα0 : 0 ≤ α * n := by have : 0 ≤ α := by linarith
                             positivity
  have hβ0 : 0 ≤ β * n := by have : 0 ≤ β := by linarith
                             positivity
  set p := ⌊α * n⌋₊ with hp
  set q := ⌊β * n⌋₊ with hq
  have hset : (range (n + 1)).filter (fun k : ℕ => α < (k : ℝ) / n ∧ (k : ℝ) / n ≤ β) =
      Ioc p q := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    rw [lt_div_iff₀ hn', div_le_iff₀ hn', Nat.floor_lt hα0, Nat.le_floor_iff hβ0]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      have : (k : ℝ) ≤ n := by nlinarith
      have : k ≤ n := by exact_mod_cast this
      omega
  rw [hset]
  -- position of p / n and q / n
  have hp1 : (p : ℝ) ≤ α * n := Nat.floor_le hα0
  have hp2 : α * n < p + 1 := Nat.lt_floor_add_one _
  have hq1 : (q : ℝ) ≤ β * n := Nat.floor_le hβ0
  have hq2 : β * n < q + 1 := Nat.lt_floor_add_one _
  have hpn1 : (p : ℝ) / n ≤ α := by rw [div_le_iff₀ hn']; exact hp1
  have hpn2 : α - 1 / n < (p : ℝ) / n := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn']; exact hp2
  have hqn1 : (q : ℝ) / n ≤ β := by rw [div_le_iff₀ hn']; exact hq1
  have hqn2 : β - 1 / n < (q : ℝ) / n := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn']; exact hq2
  have hpq : p ≤ q := Nat.floor_le_floor (by gcongr)
  have hT := tele φ Φ δ L n hn hL0 hd hL p (by linarith) q hpq (by linarith)
  have hA := mvt φ Φ ((q : ℝ) / n) β B hqn1
    (fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hB t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hA' := mvt φ Φ ((p : ℝ) / n) α B hpn1
    (fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hB t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB δ ⟨le_rfl, by linarith⟩)
  have hqp : ((q : ℝ) - p) ≤ n := by
    have : (q : ℝ) ≤ n := by
      have : (q : ℝ) / n ≤ 1 := by linarith
      rwa [div_le_one hn'] at this
    have : (0 : ℝ) ≤ p := by positivity
    linarith
  have e : (∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ β - Φ α) =
      ((∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n))) -
      (Φ β - Φ ((q : ℝ) / n)) + (Φ α - Φ ((p : ℝ) / n)) := by ring
  rw [e]
  have b1 : ((q : ℝ) - p) * (L / (n : ℝ) ^ 2) ≤ L / n := by
    calc _ ≤ (n : ℝ) * (L / (n : ℝ) ^ 2) := by gcongr
      _ = L / n := by field_simp
  have b2 : B * (β - (q : ℝ) / n) ≤ B / n := by
    calc _ ≤ B * (1 / n) := by gcongr; linarith
      _ = B / n := by ring
  have b3 : B * (α - (p : ℝ) / n) ≤ B / n := by
    calc _ ≤ B * (1 / n) := by gcongr; linarith
      _ = B / n := by ring
  calc _ ≤ |(∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n)) -
        (Φ β - Φ ((q : ℝ) / n))| + |Φ α - Φ ((p : ℝ) / n)| := abs_add_le _ _
    _ ≤ |(∑ k ∈ Ioc p q, φ ((k : ℝ) / n)) / n - (Φ ((q : ℝ) / n) - Φ ((p : ℝ) / n))| +
        |Φ β - Φ ((q : ℝ) / n)| + |Φ α - Φ ((p : ℝ) / n)| := by
          gcongr; exact abs_sub _ _
    _ ≤ L / n + B / n + B / n := by gcongr <;> linarith
    _ = (L + 2 * B) / n := by ring


noncomputable def u (t : ℝ) : ℝ := 1 / (t * (1 - t) ^ 3)
noncomputable def v (t : ℝ) : ℝ := 1 / (1 - t) ^ 3
noncomputable def Φu (t : ℝ) : ℝ :=
  Real.log t - Real.log (1 - t) + 1 / (1 - t) + 1 / (2 * (1 - t) ^ 2)
noncomputable def Φv (t : ℝ) : ℝ := 1 / (2 * (1 - t) ^ 2)

lemma hasDerivAt_Φv (t : ℝ) (ht : t < 1) : HasDerivAt Φv (v t) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have := (((hasDerivAt_id t).const_sub 1).pow 2).const_mul 2 |>.inv (by simpa using h1)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [id, v, Pi.pow_apply]; field_simp; ring
  · simp [Φv, one_div]

lemma hasDerivAt_Φu (t : ℝ) (ht0 : 0 < t) (ht : t < 1) : HasDerivAt Φu (u t) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have ht0' : t ≠ 0 := ht0.ne'
  have d1 := Real.hasDerivAt_log ht0'
  have d2 := ((hasDerivAt_id t).const_sub 1).log h1
  have d3 := ((hasDerivAt_id t).const_sub 1).inv h1
  have d4 := hasDerivAt_Φv t ht
  have := ((d1.sub d2).add d3).add d4
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp only [id, v, u]; field_simp; ring
  · simp [Φv, Φu, one_div]

lemma contDiffOn_u (δ : ℝ) (hδ : 0 < δ) : ContDiffOn ℝ 1 u (Set.Icc δ (1 / 2)) := by
  unfold u
  apply ContDiffOn.div contDiffOn_const (by fun_prop)
  intro t ht
  have : 0 < 1 - t := by linarith [ht.2]
  have : 0 < t := by linarith [ht.1]
  positivity

lemma contDiffOn_v (δ : ℝ) : ContDiffOn ℝ 1 v (Set.Icc δ (1 / 2)) := by
  unfold v
  apply ContDiffOn.div contDiffOn_const (by fun_prop)
  intro t ht
  have : 0 < 1 - t := by linarith [ht.2]
  positivity

lemma lip_bound (φ : ℝ → ℝ) (δ : ℝ) (h : ContDiffOn ℝ 1 φ (Set.Icc δ (1 / 2))) :
    ∃ L B : ℝ, 0 ≤ L ∧ (∀ s ∈ Set.Icc δ (1 / 2), ∀ t ∈ Set.Icc δ (1 / 2),
      |φ s - φ t| ≤ L * |s - t|) ∧ ∀ t ∈ Set.Icc δ (1 / 2), |φ t| ≤ B := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  refine ⟨K, B, K.2, fun s hs t ht => ?_, fun t ht => by simpa [Real.norm_eq_abs] using hB t ht⟩
  have := hK.dist_le_mul s hs t ht
  simpa [Real.dist_eq] using this


noncomputable def w (n k : ℕ) : ℝ := ((1 - (k : ℝ) / n) ^ 3)⁻¹ * Int.fract ((n : ℝ) / k)

lemma w_big (n k M : ℕ) (hn : 0 < n) (hk : 1 / ((M : ℝ) + 1) < (k : ℝ) / n)
    (hk2 : (k : ℝ) / n ≤ 1 / 2) :
    w n k = u ((k : ℝ) / n) -
      ∑ m ∈ Icc 1 M, if (k : ℝ) / n ≤ 1 / (m : ℝ) then v ((k : ℝ) / n) else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (k : ℝ) / n := lt_trans (by positivity) hk
  have hk0 : (0 : ℝ) < k := by
    rcases (div_pos_iff.mp ht) with h | h
    · exact h.1
    · linarith [h.2]
  have h0 : 0 ≤ (n : ℝ) / k := by positivity
  have hnk : (n : ℝ) / k = 1 / ((k : ℝ) / n) := by field_simp
  set t := (k : ℝ) / n with ht_def
  set N := ⌊(n : ℝ) / k⌋₊ with hN
  have hfr : Int.fract ((n : ℝ) / k) = (n : ℝ) / k - N := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor h0]; push_cast; rfl
  have hNM : N ≤ M := by
    have h3 : (n : ℝ) / k < ((M + 1 : ℕ) : ℝ) := by
      rw [hnk, div_lt_iff₀ ht]; rw [div_lt_iff₀ (by positivity)] at hk; push_cast; linarith
    have := (Nat.floor_lt h0).mpr h3
    omega
  have hfilt : (Icc 1 M).filter (fun m : ℕ => t ≤ 1 / (m : ℝ)) = Icc 1 N := by
    ext m; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨h1, ?_⟩
      apply Nat.le_floor
      have hm : (0 : ℝ) < m := by exact_mod_cast h1
      rw [hnk, le_div_iff₀ ht]; rw [le_div_iff₀ hm] at h2; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, h2.trans hNM⟩, ?_⟩
      have hm : (0 : ℝ) < m := by exact_mod_cast h1
      have := (Nat.le_floor_iff h0).mp h2
      rw [hnk, le_div_iff₀ ht] at this; rw [le_div_iff₀ hm]; linarith
  rw [← sum_filter, hfilt, sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  have h1t : 1 - t ≠ 0 := by linarith
  unfold w u v
  rw [hfr, hnk]
  simp only [← ht_def]
  clear_value t
  field_simp

lemma w_nonneg_le (n k : ℕ) (hn : 0 < n) (hk : 2 * k ≤ n) : 0 ≤ w n k ∧ w n k ≤ 8 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : (k : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']; have : (2 * k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have h1 : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / n := by linarith
  have h2 : (1 / 8 : ℝ) ≤ (1 - (k : ℝ) / n) ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  have h3 : ((1 - (k : ℝ) / n) ^ 3)⁻¹ ≤ 8 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : 0 ≤ ((1 - (k : ℝ) / n) ^ 3)⁻¹ := by
    apply inv_nonneg.mpr; linarith
  unfold w
  refine ⟨mul_nonneg h4 (Int.fract_nonneg _), ?_⟩
  calc _ ≤ ((1 - (k : ℝ) / n) ^ 3)⁻¹ * 1 := by
        gcongr; exact (Int.fract_lt_one _).le
    _ ≤ 8 := by linarith


noncomputable def Lpart (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k ≤ n), w n k

noncomputable def Q (M : ℕ) : ℝ := Φu (1 / 2) - Φu (1 / ((M : ℝ) + 1)) -
  ∑ m ∈ Icc 1 M, (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv (1 / ((M : ℝ) + 1)))

lemma lower_approx (M : ℕ) (hM : 1 ≤ M) : ∃ C : ℝ, ∀ n : ℕ, 2 * (M + 1) ≤ n →
    |Lpart n - Q M| ≤ C / n + 8 / ((M : ℝ) + 1) := by
  set x : ℝ := 1 / ((M : ℝ) + 1) with hx
  have hx0 : 0 < x := by positivity
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx2 : x ≤ 1 / 2 := by
    rw [hx]; apply one_div_le_one_div_of_le (by norm_num); linarith
  set δ := x / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Lu, Bu, hLu0, hLu, hBu⟩ := lip_bound u δ (contDiffOn_u δ hδ0)
  obtain ⟨Lv, Bv, hLv0, hLv, hBv⟩ := lip_bound v δ (contDiffOn_v δ)
  refine ⟨(Lu + 2 * Bu) + M * (Lv + 2 * Bv), fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxn : δ + 1 / n ≤ x := by
    have h1 : (2 * ((M : ℝ) + 1)) ≤ n := by exact_mod_cast hn
    have h2 : 1 / (n : ℝ) ≤ 1 / (2 * ((M : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) h1
    have h3 : x / 2 = 1 / (2 * ((M : ℝ) + 1)) := by rw [hx]; field_simp
    linarith
  have hdu : ∀ t ∈ Set.Icc δ (1 / 2), HasDerivAt Φu (u t) t := fun t ht =>
    hasDerivAt_Φu t (by linarith [ht.1]) (by linarith [ht.2])
  have hdv : ∀ t ∈ Set.Icc δ (1 / 2), HasDerivAt Φv (v t) t := fun t ht =>
    hasDerivAt_Φv t (by linarith [ht.2])
  set S := (Ico 1 n).filter (fun k => 2 * k ≤ n) with hS
  set B := (range (n + 1)).filter (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 / 2) with hB
  have hS1 : S.filter (fun k : ℕ => x < (k : ℝ) / n) = B := by
    ext k; simp only [hS, hB, mem_filter, mem_Ico, mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨by omega, h4, ?_⟩
      rw [div_le_iff₀ hn']
      have : (2 * k : ℝ) ≤ n := by exact_mod_cast h3
      linarith
    · rintro ⟨h1, h2, h3⟩
      have hk2 : 2 * k ≤ n := by
        rw [div_le_iff₀ hn'] at h3
        have : (2 * k : ℝ) ≤ n := by linarith
        exact_mod_cast this
      have hk1 : 1 ≤ k := by
        by_contra hk
        have : k = 0 := by omega
        subst this; simp at h2; linarith
      exact ⟨⟨⟨hk1, by omega⟩, hk2⟩, h2⟩
  -- the big part
  have hbig : ∑ k ∈ B, w n k = ∑ k ∈ B, u ((k : ℝ) / n) -
      ∑ m ∈ Icc 1 M, ∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n) := by
    rw [sum_congr rfl (fun k hk => w_big n k M hn0 (mem_filter.mp hk).2.1
      (mem_filter.mp hk).2.2), sum_sub_distrib, sum_comm]
    congr 1
    refine sum_congr rfl (fun m _ => ?_)
    rw [← sum_filter, hB, filter_filter]
    congr 1
    apply filter_congr
    intro k _
    rw [le_min_iff, and_assoc]
  -- the small part
  have hsmall : 0 ≤ (1 / (n : ℝ)) * ∑ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), w n k ∧
      (1 / (n : ℝ)) * ∑ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), w n k ≤ 8 * x := by
    have hw : ∀ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), 0 ≤ w n k ∧ w n k ≤ 8 :=
      fun k hk => w_nonneg_le n k hn0 (mem_filter.mp (mem_filter.mp hk).1).2
    have hsub : S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n) ⊆ Icc 1 ⌊x * n⌋₊ := by
      intro k hk
      simp only [hS, mem_filter, mem_Ico, not_lt] at hk
      simp only [mem_Icc]
      refine ⟨hk.1.1.1, Nat.le_floor ?_⟩
      rw [div_le_iff₀ hn'] at hk; exact hk.2
    have hcard : ((S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n)).card : ℝ) ≤ x * n := by
      calc _ ≤ ((Icc 1 ⌊x * n⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ = (⌊x * n⌋₊ : ℝ) := by simp
        _ ≤ x * n := Nat.floor_le (by positivity)
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg fun k hk => (hw k hk).1)
    · calc _ ≤ (1 / (n : ℝ)) * ∑ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), (8 : ℝ) := by
            gcongr with k hk; exact (hw k hk).2
        _ = (1 / (n : ℝ)) * (8 * (S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n)).card) := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 / (n : ℝ)) * (8 * (x * n)) := by gcongr
        _ = 8 * x := by field_simp
  -- Riemann estimates
  have hRu := riemann u Φu δ Lu Bu x (1 / 2) n hn0 hδ0 hLu0 hdu hLu hBu hxn hx2 le_rfl
  have hRv : ∀ m ∈ Icc 1 M, |(∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n - (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x)|
          ≤ (Lv + 2 * Bv) / n := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hm).2
    have hxm : x ≤ 1 / (m : ℝ) := by
      rw [hx]; apply one_div_le_one_div_of_le (by linarith); linarith
    exact riemann v Φv δ Lv Bv x _ n hn0 hδ0 hLv0 hdv hLv hBv hxn (le_min hx2 hxm)
      (min_le_left _ _)
  have hRvsum : |(∑ m ∈ Icc 1 M, (∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n) - ∑ m ∈ Icc 1 M, (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x)|
          ≤ M * ((Lv + 2 * Bv) / n) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ m ∈ Icc 1 M, |(∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n - (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Icc 1 M, (Lv + 2 * Bv) / n := sum_le_sum hRv
      _ = M * ((Lv + 2 * Bv) / n) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  -- assemble
  have hL : Lpart n = (∑ k ∈ B, u ((k : ℝ) / n)) / n -
      ∑ m ∈ Icc 1 M, (∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n +
      (1 / (n : ℝ)) * ∑ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), w n k := by
    unfold Lpart
    rw [← hS, ← sum_filter_add_sum_filter_not S (fun k : ℕ => x < (k : ℝ) / n), hS1, hbig,
      ← sum_div]
    ring
  have hQ : Q M = (Φu (1 / 2) - Φu x) - ∑ m ∈ Icc 1 M, (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x) := by
    rfl
  rw [hL, hQ]
  have e8 : 8 / ((M : ℝ) + 1) = 8 * x := by rw [hx]; ring
  rw [e8]
  have hC : ((Lu + 2 * Bu) + M * (Lv + 2 * Bv)) / n = (Lu + 2 * Bu) / n + M * ((Lv + 2 * Bv) / n) := by
    ring
  rw [hC]
  set A1 := (∑ k ∈ B, u ((k : ℝ) / n)) / n - (Φu (1 / 2) - Φu x)
  set A2 := (∑ m ∈ Icc 1 M, (∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n) - ∑ m ∈ Icc 1 M, (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x)
  set A3 := (1 / (n : ℝ)) * ∑ k ∈ S.filter (fun k : ℕ => ¬ x < (k : ℝ) / n), w n k
  have e : (∑ k ∈ B, u ((k : ℝ) / n)) / n -
      ∑ m ∈ Icc 1 M, (∑ k ∈ (range (n + 1)).filter
        (fun k : ℕ => x < (k : ℝ) / n ∧ (k : ℝ) / n ≤ min (1 / 2) (1 / (m : ℝ))),
          v ((k : ℝ) / n)) / n + A3 -
      ((Φu (1 / 2) - Φu x) - ∑ m ∈ Icc 1 M, (Φv (min (1 / 2) (1 / (m : ℝ))) - Φv x)) =
      A1 - A2 + A3 := by simp only [A1, A2]; ring
  rw [e]
  have h3 : |A3| ≤ 8 * x := by rw [abs_le]; constructor <;> linarith [hsmall.1, hsmall.2]
  calc |A1 - A2 + A3| ≤ |A1| + |A2| + |A3| := by
        calc _ ≤ |A1 - A2| + |A3| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_sub _ _
    _ ≤ _ := by gcongr


/-- The sums of 1/j^2 over j = 1, ..., N. -/
noncomputable def S2 (N : ℕ) : ℝ := ∑ j ∈ range N, 1 / ((j : ℝ) + 1) ^ 2

lemma T_eq (N : ℕ) : ∑ m ∈ Icc 1 (N + 1), Φv (min (1 / 2) (1 / (m : ℝ))) =
    2 + N / 2 + (harmonic N : ℝ) + (1 / 2) * S2 N := by
  induction N with
  | zero => simp [Φv, S2]; norm_num
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmin : min (1 / 2 : ℝ) (1 / ((N + 1 + 1 : ℕ) : ℝ)) = 1 / ((N : ℝ) + 2) := by
      push_cast
      rw [min_eq_right]
      · ring
      · apply one_div_le_one_div_of_le (by norm_num); linarith
    rw [hmin, harmonic_succ]
    simp only [S2, sum_range_succ, Φv]
    push_cast
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 1 - 1 / ((N : ℝ) + 2) = ((N : ℝ) + 1) / ((N : ℝ) + 2) := by field_simp; ring
    rw [h3]
    field_simp
    ring

noncomputable def gq (y : ℝ) : ℝ := 2 - (1 + y) - (1 + y) ^ 2 / 2 + (3 + y) / 2

lemma Q_eq (N : ℕ) : Q (N + 1) = (Real.log ((N : ℝ) + 1) - harmonic N) +
    gq (1 / ((N : ℝ) + 1)) - (1 / 2) * S2 N := by
  unfold Q
  rw [sum_sub_distrib, T_eq, sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hc : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
  simp only [Nat.add_sub_cancel, hc]
  have h1 : Φu (1 / 2) = 4 := by
    unfold Φu; norm_num
  have h3 : 1 - 1 / ((N : ℝ) + 2) = ((N : ℝ) + 1) / ((N : ℝ) + 2) := by field_simp; ring
  have hlog : Real.log (1 / ((N : ℝ) + 2)) - Real.log (((N : ℝ) + 1) / ((N : ℝ) + 2)) =
      - Real.log ((N : ℝ) + 1) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_one]; ring
  rw [h1]
  unfold Φu Φv gq
  rw [h3]
  have e : Real.log (1 / ((N : ℝ) + 2)) = Real.log (((N : ℝ) + 1) / ((N : ℝ) + 2))
      - Real.log ((N : ℝ) + 1) := by linarith
  rw [e]
  push_cast
  field_simp
  ring

lemma hasSum_z : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simpa using this

lemma tendsto_S2 : Tendsto S2 atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_z.tendsto_sum_nat

lemma tendsto_Q : Tendsto (fun N : ℕ => Q (N + 1)) atTop
    (𝓝 (-Real.eulerMascheroniConstant + 2 - (1 / 2) * (Real.pi ^ 2 / 6))) := by
  simp only [Q_eq]
  have h1 : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) - harmonic N) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have := Real.tendsto_harmonic_sub_log_add_one.neg
    refine this.congr (fun N => ?_)
    ring
  have h2 : Tendsto (fun N : ℕ => gq (1 / ((N : ℝ) + 1))) atTop (𝓝 2) := by
    have hc : Continuous gq := by unfold gq; fun_prop
    have := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hg : gq 0 = 2 := by unfold gq; norm_num
    rw [hg] at this
    exact this
  exact (h1.add h2).sub (tendsto_S2.const_mul _)


lemma tendsto_Lpart : Tendsto Lpart atTop
    (𝓝 (-Real.eulerMascheroniConstant + 2 - (1 / 2) * (Real.pi ^ 2 / 6))) := by
  set J := -Real.eulerMascheroniConstant + 2 - (1 / 2) * (Real.pi ^ 2 / 6)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp tendsto_Q) (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (24 / ε)
  set N := max N1 N2
  obtain ⟨C, hC⟩ := lower_approx (N + 1) (by omega)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (3 * |C| / ε)
  refine ⟨max n0 (2 * (N + 1 + 1)) + 1, fun n hn => ?_⟩
  have hn1 : 2 * (N + 1 + 1) ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnn0 : (n0 : ℝ) < n := by
    have : n0 < n := by omega
    exact_mod_cast this
  have h1 := hC n hn1
  have h2 := hN1 N (le_max_left _ _)
  rw [Real.dist_eq] at h2 ⊢
  have h3 : 8 / (((N + 1 : ℕ) : ℝ) + 1) < ε / 3 := by
    have hN2' : (N2 : ℝ) ≤ N := by exact_mod_cast le_max_right N1 N2
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN2
    push_cast
    nlinarith
  have h4 : C / n < ε / 3 := by
    have : 3 * |C| / ε < n := lt_trans hn0 hnn0
    rw [div_lt_iff₀ hε] at this
    rw [div_lt_iff₀ hnpos]
    nlinarith [le_abs_self C]
  calc |Lpart n - J| ≤ |Lpart n - Q (N + 1)| + |Q (N + 1) - J| := abs_sub_le _ _ _
    _ < ε := by linarith

lemma tail_bounds (N : ℕ) (hN : 1 ≤ N) :
    1 / ((N : ℝ) + 1) ≤ Real.pi ^ 2 / 6 - S2 N ∧ Real.pi ^ 2 / 6 - S2 N ≤ 1 / (N : ℝ) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hup : ∀ K : ℕ, S2 (N + K) - S2 N ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : S2 (N + (K + 1)) = S2 (N + K) + 1 / (((N + K : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← add_assoc, S2, sum_range_succ]; rfl
      rw [e]
      push_cast at ih ⊢
      have hp : (0 : ℝ) < N + K := by positivity
      have : 1 / ((N : ℝ) + K + 1) ^ 2 ≤ 1 / ((N : ℝ) + K) - 1 / ((N : ℝ) + (K + 1)) := by
        rw [div_sub_div _ _ hp.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hlo : ∀ K : ℕ, 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + K + 1) ≤ S2 (N + K) - S2 N := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : S2 (N + (K + 1)) = S2 (N + K) + 1 / (((N + K : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← add_assoc, S2, sum_range_succ]; rfl
      rw [e]
      push_cast at ih ⊢
      have hp : (0 : ℝ) < N + K + 1 := by positivity
      have : 1 / ((N : ℝ) + K + 1) - 1 / ((N : ℝ) + (K + 1) + 1) ≤ 1 / ((N : ℝ) + K + 1) ^ 2 := by
        rw [div_sub_div _ _ hp.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hT : Tendsto (fun K : ℕ => S2 (N + K) - S2 N) atTop (𝓝 (Real.pi ^ 2 / 6 - S2 N)) := by
    refine (tendsto_S2.comp ?_).sub_const _
    exact tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩)
  constructor
  · have hl : Tendsto (fun K : ℕ => 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + K + 1)) atTop
        (𝓝 (1 / ((N : ℝ) + 1) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp
        (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩) :
          Tendsto (fun K : ℕ => N + K) atTop atTop)
      refine this.congr (fun K => ?_)
      simp
    rw [sub_zero] at hl
    exact le_of_tendsto_of_tendsto hl hT (Eventually.of_forall hlo)
  · refine le_of_tendsto hT (Eventually.of_forall fun K => ?_)
    have := hup K
    have : 0 ≤ 1 / ((N : ℝ) + K) := by positivity
    linarith


lemma up_term (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (h2 : n < 2 * k) :
    (1 / (n : ℝ)) * w n k =
      (n : ℝ) / ((n - k : ℕ) : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) + 1 / (k : ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have h2' : (n : ℝ) < 2 * k := by exact_mod_cast h2
  have hfr : Int.fract ((n : ℝ) / k) = (n : ℝ) / k - 1 := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, 1, by push_cast; ring⟩
    · rw [sub_nonneg, le_div_iff₀ hk]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hk]; linarith
  rw [Nat.cast_sub hkn.le]
  have hnk : (n : ℝ) - k ≠ 0 := by linarith
  unfold w
  rw [hfr]
  field_simp
  ring

lemma upper (n : ℕ) (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * ∑ k ∈ (Ico 1 n).filter (fun k => ¬ 2 * k ≤ n), w n k =
      n * S2 ((n - 1) / 2) + (harmonic (n - 1) : ℝ) -
        ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k = n), 1 / (k : ℝ) := by
  set U := (Ico 1 n).filter (fun k => ¬ 2 * k ≤ n) with hU
  set D := (Ico 1 n).filter (fun k => 2 * k < n) with hD
  set E := (Ico 1 n).filter (fun k => 2 * k = n) with hE
  rw [mul_sum]
  rw [sum_congr rfl (fun k hk => by
    simp only [hU, mem_filter, mem_Ico] at hk
    exact up_term n k hk.1.1 hk.1.2 (by omega))]
  rw [sum_add_distrib]
  have hre : ∑ k ∈ U, ((n : ℝ) / ((n - k : ℕ) : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ)) =
      ∑ j ∈ D, ((n : ℝ) / (j : ℝ) ^ 2 + 1 / (j : ℝ)) := by
    apply sum_nbij' (fun k => n - k) (fun j => n - j)
    · intro k hk; simp only [hU, hD, mem_filter, mem_Ico] at hk ⊢
      omega
    · intro k hk; simp only [hU, hD, mem_filter, mem_Ico] at hk ⊢
      omega
    · intro k hk; simp only [hU, mem_filter, mem_Ico] at hk
      omega
    · intro k hk; simp only [hD, mem_filter, mem_Ico] at hk
      omega
    · intro k hk; rfl
  rw [hre, sum_add_distrib]
  have hH : (harmonic (n - 1) : ℝ) = ∑ k ∈ Ico 1 n, 1 / (k : ℝ) := by
    rw [sum_Ico_eq_sum_range, harmonic]
    push_cast
    refine sum_congr rfl (fun i _ => ?_)
    rw [one_div]; ring_nf
  have hsplit : ∑ k ∈ Ico 1 n, 1 / (k : ℝ) =
      ∑ k ∈ D, 1 / (k : ℝ) + ∑ k ∈ E, 1 / (k : ℝ) + ∑ k ∈ U, 1 / (k : ℝ) := by
    rw [← sum_filter_add_sum_filter_not (Ico 1 n) (fun k => 2 * k < n)]
    rw [← sum_filter_add_sum_filter_not ((Ico 1 n).filter (fun k => ¬ 2 * k < n))
      (fun k => 2 * k = n)]
    rw [filter_filter, filter_filter]
    have e1 : (Ico 1 n).filter (fun k => ¬ 2 * k < n ∧ 2 * k = n) = E := by
      rw [hE]; apply filter_congr; intro k _; omega
    have e2 : (Ico 1 n).filter (fun k => ¬ 2 * k < n ∧ ¬ 2 * k = n) = U := by
      rw [hU]; apply filter_congr; intro k _; omega
    rw [e1, e2]; ring
  have hS : S2 ((n - 1) / 2) = ∑ j ∈ D, 1 / (j : ℝ) ^ 2 := by
    have hDI : D = Ico 1 ((n - 1) / 2 + 1) := by
      rw [hD]; ext k; simp only [mem_filter, mem_Ico]; omega
    rw [hDI, sum_Ico_eq_sum_range, S2]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast; ring_nf
  rw [hH, hsplit, hS, mul_sum]
  have : ∑ j ∈ D, (n : ℝ) / (j : ℝ) ^ 2 = ∑ j ∈ D, (n : ℝ) * (1 / (j : ℝ) ^ 2) := by
    refine sum_congr rfl (fun j _ => ?_); ring
  rw [this]
  ring


lemma tendsto_tail : Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi ^ 2 / 6 - S2 ((n - 1) / 2)))
    atTop (𝓝 2) := by
  have hlo : Tendsto (fun n : ℕ => 2 - 2 / (n : ℝ)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)
  have hhi : Tendsto (fun n : ℕ => 2 + 12 / (n : ℝ)) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 12)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  all_goals
    rw [eventually_atTop]
    refine ⟨3, fun n hn => ?_⟩
    set N := (n - 1) / 2 with hNdef
    have hN1 : 1 ≤ N := by omega
    have hb := tail_bounds N hN1
    have h1 : (2 : ℝ) * N + 1 ≤ n := by
      have : 2 * N + 1 ≤ n := by omega
      exact_mod_cast this
    have h2 : (n : ℝ) ≤ 2 * N + 2 := by
      have : n ≤ 2 * N + 2 := by omega
      exact_mod_cast this
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  · -- lower
    have : (n : ℝ) * (1 / ((N : ℝ) + 1)) ≤ (n : ℝ) * (Real.pi ^ 2 / 6 - S2 N) := by
      gcongr; exact hb.1
    have h3 : 2 - 2 / (n : ℝ) ≤ (n : ℝ) * (1 / ((N : ℝ) + 1)) := by
      rw [mul_one_div, sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity),
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- upper
    have : (n : ℝ) * (Real.pi ^ 2 / 6 - S2 N) ≤ (n : ℝ) * (1 / (N : ℝ)) := by
      gcongr; exact hb.2
    have h3 : (n : ℝ) * (1 / (N : ℝ)) ≤ 2 + 12 / (n : ℝ) := by
      rw [mul_one_div, div_le_iff₀ (by positivity), add_mul, div_mul_eq_mul_div,
        ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith
    linarith

lemma tendsto_logH : Tendsto (fun n : ℕ => Real.log n - (harmonic (n - 1) : ℝ)) atTop
    (𝓝 (-Real.eulerMascheroniConstant)) := by
  have := (Real.tendsto_harmonic_sub_log_add_one.neg).comp (tendsto_sub_atTop_nat 1)
  refine this.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  simp only [Function.comp]
  have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; ring
  rw [this]; ring

lemma tendsto_E : Tendsto (fun n : ℕ => ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k = n), 1 / (k : ℝ))
    atTop (𝓝 0) := by
  refine squeeze_zero (fun n => sum_nonneg fun k _ => by positivity) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat 2)
  have hsub : (Ico 1 n).filter (fun k => 2 * k = n) ⊆ {n / 2} := by
    intro k hk; simp only [mem_filter] at hk; simp only [mem_singleton]; omega
  calc _ ≤ ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k = n), 2 / (n : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        simp only [mem_filter, mem_Ico] at hk
        have : (n : ℝ) = 2 * k := by exact_mod_cast hk.2.symm
        rw [this]
        have : (0 : ℝ) < k := by exact_mod_cast hk.1.1
        field_simp; rfl
    _ = ((Ico 1 n).filter (fun k => 2 * k = n)).card * (2 / (n : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 1 * (2 / (n : ℝ)) := by
        gcongr
        have := card_le_card hsub
        rw [card_singleton] at this
        exact_mod_cast this
    _ = 2 / (n : ℝ) := one_mul _

end OMA.P481912

open Filter Topology Finset OMA.P481912 in
theorem OMA.solution : type_of% @OMA.S_mo_481912.main := by
  have hz : OMA.S_mo_481912.zeta2 = Real.pi ^ 2 / 6 := hasSum_z.tsum_eq
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi ^ 2 / 6 - S2 ((n - 1) / 2)) +
      (Real.log n - (harmonic (n - 1) : ℝ)) +
      ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k = n), 1 / (k : ℝ) - Lpart n) atTop
      (𝓝 (2 + -Real.eulerMascheroniConstant + 0 -
        (-Real.eulerMascheroniConstant + 2 - (1 / 2) * (Real.pi ^ 2 / 6)))) :=
    ((tendsto_tail.add tendsto_logH).add tendsto_E).sub tendsto_Lpart
  have e : (2 + -Real.eulerMascheroniConstant + 0 -
      (-Real.eulerMascheroniConstant + 2 - (1 / 2) * (Real.pi ^ 2 / 6))) =
      OMA.S_mo_481912.zeta2 / 2 := by rw [hz]; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  unfold OMA.S_mo_481912.a
  have hsum : ∑ k ∈ Ico 1 n, ((1 - (k : ℝ) / n) ^ 3)⁻¹ * Int.fract ((n : ℝ) / k) =
      ∑ k ∈ (Ico 1 n).filter (fun k => 2 * k ≤ n), w n k +
        ∑ k ∈ (Ico 1 n).filter (fun k => ¬ 2 * k ≤ n), w n k :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsum, mul_add, upper n hn, hz]
  unfold Lpart
  ring
