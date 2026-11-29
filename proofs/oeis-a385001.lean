import OMAStatements.S_oeis_a385001

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Finset Filter Topology

namespace A385001Proof

/-! ### Part 1: Combinatorial reformulation and recursion -/

/-- Weighted multiplicity sum for a fixed set `D` of positive part sizes and bound `n`. -/
private def W (D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ (Fintype.piFinset fun _ : D => Finset.Icc 1 n).filter
    (fun m => ∑ d : D, (d : ℕ) * m d ≤ n),
    ∏ d : D, m d

private lemma W_empty (n : ℕ) : W ∅ n = 1 := by
  simp [W]

private lemma sum_coe_insert {D : Finset ℕ} {a : ℕ} (ha : a ∉ D) (g : ↥(insert a D) → ℕ) :
    ∑ d : ↥(insert a D), g d =
      g ⟨a, Finset.mem_insert_self a D⟩ + ∑ d : D, g ⟨d.1, Finset.mem_insert_of_mem d.2⟩ := by
  have h1 : ∑ d : ↥(insert a D), g d =
      ∑ d ∈ insert a D, if h : d ∈ insert a D then g ⟨d, h⟩ else 0 := by
    rw [← Finset.sum_coe_sort (insert a D)]
    refine Finset.sum_congr rfl fun d _ => by simp [d.2]
  rw [h1, Finset.sum_insert ha, dif_pos (Finset.mem_insert_self a D)]
  congr 1
  rw [← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun d _ => by simp [Finset.mem_insert_of_mem d.2]

private lemma prod_coe_insert {D : Finset ℕ} {a : ℕ} (ha : a ∉ D) (g : ↥(insert a D) → ℕ) :
    ∏ d : ↥(insert a D), g d =
      g ⟨a, Finset.mem_insert_self a D⟩ * ∏ d : D, g ⟨d.1, Finset.mem_insert_of_mem d.2⟩ := by
  have h1 : ∏ d : ↥(insert a D), g d =
      ∏ d ∈ insert a D, if h : d ∈ insert a D then g ⟨d, h⟩ else 1 := by
    rw [← Finset.prod_coe_sort (insert a D)]
    refine Finset.prod_congr rfl fun d _ => by simp [d.2]
  rw [h1, Finset.prod_insert ha, dif_pos (Finset.mem_insert_self a D)]
  congr 1
  rw [← Finset.prod_coe_sort D]
  refine Finset.prod_congr rfl fun d _ => by simp [Finset.mem_insert_of_mem d.2]

private lemma sigma_fun_eq {D₁ D₂ : Finset ℕ} {f₁ : D₁ → ℕ} {f₂ : D₂ → ℕ}
    (h : (⟨D₁, f₁⟩ : Σ D : Finset ℕ, D → ℕ) = ⟨D₂, f₂⟩) {a : ℕ} (ha₁ : a ∈ D₁) (ha₂ : a ∈ D₂) :
    f₁ ⟨a, ha₁⟩ = f₂ ⟨a, ha₂⟩ := by
  cases h; rfl

private lemma sigma_fun_ext {D₁ D₂ : Finset ℕ} {f₁ : D₁ → ℕ} {f₂ : D₂ → ℕ}
    (hD : D₁ = D₂) (hf : ∀ (a : ℕ) (h₁ : a ∈ D₁) (h₂ : a ∈ D₂), f₁ ⟨a, h₁⟩ = f₂ ⟨a, h₂⟩) :
    (⟨D₁, f₁⟩ : Σ D : Finset ℕ, D → ℕ) = ⟨D₂, f₂⟩ := by
  subst hD
  congr 1
  funext ⟨a, ha⟩
  exact hf a ha ha

private lemma sum_T_eq_sum_W {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, OMA.S_oeis_a385001.T j k =
      ∑ D ∈ (Finset.Icc 1 n).powersetCard k, W D n := by
  unfold OMA.S_oeis_a385001.T W
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ => ⟨x.2.parts.toFinset, fun d => x.2.parts.count d.1⟩)
    ?_ ?_ ?_ ?_
  · intro ⟨j, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_powersetCard, Fintype.mem_piFinset] at hx ⊢
    rcases hx with ⟨⟨hj1, hjn⟩, hcard⟩
    have hsum : ∑ d : p.parts.toFinset, (d : ℕ) * p.parts.count d.1 = j := by
      have h1 : ∑ d : p.parts.toFinset, (d : ℕ) * p.parts.count d.1 =
          ∑ d ∈ p.parts.toFinset, p.parts.count d • d := by
        rw [Finset.sum_coe_sort p.parts.toFinset (fun d => d * p.parts.count d)]
        refine Finset.sum_congr rfl fun d _ => by rw [smul_eq_mul, mul_comm]
      rw [h1, ← Finset.sum_multiset_count, p.parts_sum]
    refine ⟨⟨?_, hcard⟩, ?_, ?_⟩
    · intro d hd
      rw [Multiset.mem_toFinset] at hd
      rw [Finset.mem_Icc]
      refine ⟨p.parts_pos hd, ?_⟩
      exact le_trans (Multiset.le_sum_of_mem hd) (by rw [p.parts_sum]; exact hjn)
    · intro d
      have hd_mem : d.1 ∈ p.parts := Multiset.mem_toFinset.mp d.2
      have hd_pos : 1 ≤ d.1 := p.parts_pos hd_mem
      have hc_pos : 1 ≤ p.parts.count d.1 := Multiset.count_pos.mpr hd_mem
      have hc_le : p.parts.count d.1 ≤ j := by
        calc p.parts.count d.1 ≤ d.1 * p.parts.count d.1 := Nat.le_mul_of_pos_left _ hd_pos
          _ ≤ ∑ d' : p.parts.toFinset, (d' : ℕ) * p.parts.count d'.1 :=
              Finset.single_le_sum
                (f := fun d' : p.parts.toFinset => (d' : ℕ) * p.parts.count d'.1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
          _ = j := hsum
      exact ⟨hc_pos, le_trans hc_le hjn⟩
    · exact hsum.le.trans hjn
  · intro ⟨j₁, p₁⟩ hx₁ ⟨j₂, p₂⟩ hx₂ hEq
    have hD : p₁.parts.toFinset = p₂.parts.toFinset := congrArg Sigma.fst hEq
    have hparts : p₁.parts = p₂.parts := by
      ext a
      by_cases ha : a ∈ p₁.parts.toFinset
      · have ha₂ : a ∈ p₂.parts.toFinset := hD ▸ ha
        exact sigma_fun_eq hEq ha ha₂
      · have ha₂ : a ∉ p₂.parts.toFinset := hD ▸ ha
        rw [Multiset.mem_toFinset] at ha ha₂
        rw [Multiset.count_eq_zero.mpr ha, Multiset.count_eq_zero.mpr ha₂]
    have hj : j₁ = j₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
    subst hj
    congr 1
    exact Nat.Partition.ext hparts
  · intro ⟨D, m⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Icc] at hy
    rcases hy with ⟨⟨hDsub, hDcard⟩, hm_bounds, hmsum⟩
    let s : Multiset ℕ := ∑ d : D, Multiset.replicate (m d) d.1
    have hcount : ∀ a : ℕ, s.count a = if h : a ∈ D then m ⟨a, h⟩ else 0 := by
      intro a
      simp only [s, Multiset.count_sum', Multiset.count_replicate]
      by_cases ha : a ∈ D
      · simp only [dif_pos ha]
        rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ a := fun h => hb (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [dif_neg ha]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : b.1 ≠ a := fun h => ha (h ▸ b.2)
        simp [hne]
    have htoFinset : s.toFinset = D := by
      ext a
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount]
      by_cases ha : a ∈ D
      · simp [ha, Nat.lt_of_lt_of_le Nat.zero_lt_one (hm_bounds ⟨a, ha⟩).1]
      · simp [ha]
    have hssum : s.sum = ∑ d : D, (d : ℕ) * m d := by
      simp only [s, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
      refine Finset.sum_congr rfl fun d _ => mul_comm _ _
    have hspos : ∀ a ∈ s, 0 < a := by
      intro a ha
      have haD : a ∈ D := htoFinset ▸ Multiset.mem_toFinset.mpr ha
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (hDsub haD)).1
    let p : Nat.Partition s.sum :=
      { parts := s
        parts_pos := fun ha => hspos _ ha
        parts_sum := rfl }
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    rcases hDne with ⟨d₀, hd₀⟩
    have hsum_pos : 1 ≤ s.sum := by
      rw [hssum]
      have hd₀_pos : 1 ≤ d₀ := (Finset.mem_Icc.mp (hDsub hd₀)).1
      have hm₀_pos : 1 ≤ m ⟨d₀, hd₀⟩ := (hm_bounds ⟨d₀, hd₀⟩).1
      calc 1 = 1 * 1 := rfl
        _ ≤ d₀ * m ⟨d₀, hd₀⟩ := Nat.mul_le_mul hd₀_pos hm₀_pos
        _ ≤ ∑ d : D, (d : ℕ) * m d :=
            Finset.single_le_sum (f := fun d : D => (d : ℕ) * m d)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨d₀, hd₀⟩)
    refine ⟨⟨s.sum, p⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hsum_pos, hssum ▸ hmsum⟩, by simp [p, htoFinset, hDcard]⟩
    · exact sigma_fun_ext htoFinset fun a _ ha₂ => by simp [p, hcount, ha₂]
  · intro ⟨j, p⟩ _
    exact (Finset.prod_coe_sort p.parts.toFinset (fun d => p.parts.count d)).symm

private lemma W_insert {D : Finset ℕ} {a : ℕ} (ha : a ∉ D) (hpos : ∀ d ∈ insert a D, 1 ≤ d)
    (n : ℕ) :
    W (insert a D) n = ∑ m ∈ Finset.Icc 1 (n / a), m * W D (n - a * m) := by
  unfold W
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  have ha_pos : 1 ≤ a := hpos a (Finset.mem_insert_self a D)
  refine Finset.sum_bij
    (fun f _ => ⟨f ⟨a, Finset.mem_insert_self a D⟩, fun d => f ⟨d.1, Finset.mem_insert_of_mem d.2⟩⟩)
    ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_sigma] at hf ⊢
    rcases hf with ⟨hf_bounds, hf_sum⟩
    have hsplit : ∑ d : ↥(insert a D), (d : ℕ) * f d =
        a * f ⟨a, Finset.mem_insert_self a D⟩ +
        ∑ d : D, (d : ℕ) * f ⟨d.1, Finset.mem_insert_of_mem d.2⟩ :=
      sum_coe_insert ha (fun d => (d : ℕ) * f d)
    rw [hsplit] at hf_sum
    have ham_le : a * f ⟨a, Finset.mem_insert_self a D⟩ ≤ n := le_trans (Nat.le_add_right _ _) hf_sum
    have hrest_le : ∑ d : D, (d : ℕ) * f ⟨d.1, Finset.mem_insert_of_mem d.2⟩ ≤
        n - a * f ⟨a, Finset.mem_insert_self a D⟩ := Nat.le_sub_of_add_le' hf_sum
    refine ⟨⟨(hf_bounds ⟨a, Finset.mem_insert_self a D⟩).1,
      (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact ham_le)⟩, ?_, hrest_le⟩
    intro d
    refine ⟨(hf_bounds ⟨d.1, Finset.mem_insert_of_mem d.2⟩).1, ?_⟩
    have hd_pos : 1 ≤ d.1 := hpos d.1 (Finset.mem_insert_of_mem d.2)
    calc f ⟨d.1, Finset.mem_insert_of_mem d.2⟩
        ≤ d.1 * f ⟨d.1, Finset.mem_insert_of_mem d.2⟩ := Nat.le_mul_of_pos_left _ hd_pos
      _ ≤ ∑ d' : D, (d' : ℕ) * f ⟨d'.1, Finset.mem_insert_of_mem d'.2⟩ :=
          Finset.single_le_sum
            (f := fun d' : D => (d' : ℕ) * f ⟨d'.1, Finset.mem_insert_of_mem d'.2⟩)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
      _ ≤ n - a * f ⟨a, Finset.mem_insert_self a D⟩ := hrest_le
  · intro f₁ _ f₂ _ hEq
    have h1 : f₁ ⟨a, Finset.mem_insert_self a D⟩ = f₂ ⟨a, Finset.mem_insert_self a D⟩ :=
      congrArg Sigma.fst hEq
    have h2 : (fun d : D => f₁ ⟨d.1, Finset.mem_insert_of_mem d.2⟩) =
        (fun d : D => f₂ ⟨d.1, Finset.mem_insert_of_mem d.2⟩) := by
      simpa using congrArg Sigma.snd hEq
    funext ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxD
    · exact h1
    · exact congrFun h2 ⟨x, hxD⟩
  · intro ⟨m₀, g⟩ hg
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Fintype.mem_piFinset] at hg
    rcases hg with ⟨⟨hm₀_pos, hm₀_le⟩, hg_bounds, hg_sum⟩
    have ham₀ : a * m₀ ≤ n := by
      have := (Nat.le_div_iff_mul_le ha_pos).mp hm₀_le
      rwa [mul_comm] at this
    let f : ↥(insert a D) → ℕ := fun x =>
      if hx : x.1 = a then m₀ else g ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · intro ⟨x, hx⟩
        by_cases hxa : x = a
        · simp only [f, dif_pos hxa]
          exact ⟨hm₀_pos, le_trans (Nat.le_mul_of_pos_left _ ha_pos) ham₀⟩
        · simp only [f, dif_neg hxa]
          have hxD : x ∈ D := (Finset.mem_insert.mp hx).resolve_left hxa
          exact ⟨(hg_bounds ⟨x, hxD⟩).1, le_trans (hg_bounds ⟨x, hxD⟩).2 (Nat.sub_le _ _)⟩
      · rw [sum_coe_insert ha (fun d => (d : ℕ) * f d)]
        have hfa : f ⟨a, Finset.mem_insert_self a D⟩ = m₀ := by simp [f]
        have hfd : ∀ d : D, f ⟨d.1, Finset.mem_insert_of_mem d.2⟩ = g d := by
          intro d
          have hne : d.1 ≠ a := fun h => ha (h ▸ d.2)
          simp [f, hne]
        simp only [hfa, hfd]
        omega
    · refine Sigma.ext (by simp [f]) ?_
      simp only [heq_eq_eq]
      funext d
      have hne : d.1 ≠ a := fun h => ha (h ▸ d.2)
      simp [f, hne]
  · intro f _
    exact prod_coe_insert ha f

/-! ### Part 2: Uniform sandwich bounds for `W D n` via MVT on polynomials -/

noncomputable section

private def Fpoly (B : ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  -(B - u) ^ (r + 1) * (B + ((r : ℝ) + 1) * u) / (((r : ℝ) + 1) * ((r : ℝ) + 2))

private lemma hasDerivAt_Fpoly (B : ℝ) (r : ℕ) (u : ℝ) :
    HasDerivAt (Fpoly B r) (u * (B - u) ^ r) u := by
  have h1 : HasDerivAt (fun x => B - x) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub B
  have h2 : HasDerivAt (fun x => (B - x) ^ (r + 1))
      (((r : ℝ) + 1) * (B - u) ^ r * (-1)) u := by
    have hcomp := (hasDerivAt_pow (r + 1) (B - u)).comp u h1
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have h3 : HasDerivAt (fun x => B + ((r : ℝ) + 1) * x) ((r : ℝ) + 1) u := by
    simpa using ((hasDerivAt_id' u).const_mul ((r : ℝ) + 1)).const_add B
  have h4 := (h2.neg.mul h3).div_const (((r : ℝ) + 1) * ((r : ℝ) + 2))
  simp only [Pi.mul_apply, Pi.neg_apply] at h4
  have hfun : (fun x => -((B - x) ^ (r + 1)) * (B + ((r : ℝ) + 1) * x) /
      (((r : ℝ) + 1) * ((r : ℝ) + 2))) = Fpoly B r := by
    funext x; simp [Fpoly]
  rw [hfun] at h4
  have hd1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : ((r : ℝ) + 2) ≠ 0 := by positivity
  have hderiv_eq :
      (-(((r : ℝ) + 1) * (B - u) ^ r * -1) * (B + ((r : ℝ) + 1) * u) +
        -(B - u) ^ (r + 1) * ((r : ℝ) + 1)) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) =
      u * (B - u) ^ r := by
    rw [div_eq_iff (mul_ne_zero hd1 hd2)]
    ring
  rwa [hderiv_eq] at h4

private lemma Fpoly_sub_zero (B : ℝ) (r : ℕ) :
    Fpoly B r B - Fpoly B r 0 = B ^ (r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  simp only [Fpoly, sub_self, zero_pow (Nat.succ_ne_zero r), neg_zero, zero_mul, zero_div,
    sub_zero, mul_zero, add_zero]
  ring

private lemma Fpoly_sub_ge (B : ℝ) (r : ℕ) {x y c : ℝ} (hxy : x ≤ y)
    (hc : ∀ u ∈ Set.Icc x y, c ≤ u * (B - u) ^ r) :
    c * (y - x) ≤ Fpoly B r y - Fpoly B r x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (Fpoly B r) (Set.Icc x y) :=
      (Differentiable.continuous fun u => (hasDerivAt_Fpoly B r u).differentiableAt).continuousOn
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (Fpoly B r) (fun u => u * (B - u) ^ r)
      hlt hcont (fun u _ => hasDerivAt_Fpoly B r u)
    have hcz : c ≤ z * (B - z) ^ r := hc z ⟨hz.1.le, hz.2.le⟩
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hcz
    exact hcz

private lemma Fpoly_sub_le (B : ℝ) (r : ℕ) {x y c : ℝ} (hxy : x ≤ y)
    (hc : ∀ u ∈ Set.Icc x y, u * (B - u) ^ r ≤ c) :
    Fpoly B r y - Fpoly B r x ≤ c * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (Fpoly B r) (Set.Icc x y) :=
      (Differentiable.continuous fun u => (hasDerivAt_Fpoly B r u).differentiableAt).continuousOn
    obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (Fpoly B r) (fun u => u * (B - u) ^ r)
      hlt hcont (fun u _ => hasDerivAt_Fpoly B r u)
    have hcz : z * (B - z) ^ r ≤ c := hc z ⟨hz.1.le, hz.2.le⟩
    rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hcz
    exact hcz

private lemma Fpoly_mono (B : ℝ) (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ B) :
    Fpoly B r x ≤ Fpoly B r y := by
  have h := Fpoly_sub_ge B r hxy (c := 0) (fun u hu => mul_nonneg (hx.trans hu.1)
    (pow_nonneg (sub_nonneg.mpr (hu.2.trans hy)) r))
  linarith

private lemma sum_mul_pow_le {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) {q : ℕ}
    (haq : a * (q : ℝ) ≤ A) (r : ℕ) :
    a ^ 2 * ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * (A - a * (m : ℝ)) ^ r ≤
      (A + a) ^ (r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
  by_cases hq : q = 0
  · subst hq
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero]
    positivity
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have hterm : ∀ m ∈ Finset.Icc 1 q,
        a ^ 2 * ((m : ℝ) * (A - a * (m : ℝ)) ^ r) ≤
          Fpoly (A + a) r (a * ((m : ℝ) + 1)) - Fpoly (A + a) r (a * (m : ℝ)) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
      have hAm : 0 ≤ A - a * (m : ℝ) := by nlinarith
      have hstep := Fpoly_sub_ge (A + a) r (x := a * (m : ℝ)) (y := a * ((m : ℝ) + 1))
        (c := (a * (m : ℝ)) * (A - a * (m : ℝ)) ^ r) (by linarith) (by
          intro u hu
          have hu1 : a * (m : ℝ) ≤ u := hu.1
          have hu2 : A - a * (m : ℝ) ≤ A + a - u := by linarith [hu.2]
          exact mul_le_mul hu1 (pow_le_pow_left₀ hAm hu2 r)
            (pow_nonneg hAm r) (le_trans (by positivity) hu1))
      linarith
    have hsum : a ^ 2 * ∑ m ∈ Finset.Icc 1 q, (m : ℝ) * (A - a * (m : ℝ)) ^ r ≤
        ∑ m ∈ Finset.Icc 1 q,
          (Fpoly (A + a) r (a * ((m : ℝ) + 1)) - Fpoly (A + a) r (a * (m : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have htele : ∑ m ∈ Finset.Icc 1 q,
        (Fpoly (A + a) r (a * ((m : ℝ) + 1)) - Fpoly (A + a) r (a * (m : ℝ))) =
        Fpoly (A + a) r (a * ((q : ℝ) + 1)) - Fpoly (A + a) r a := by
      have hIcc : Finset.Icc 1 q = (Finset.range q).image (· + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      have hshift : ∀ j : ℕ,
          Fpoly (A + a) r (a * (((j + 1 : ℕ) : ℝ) + 1)) - Fpoly (A + a) r (a * ((j + 1 : ℕ) : ℝ)) =
          Fpoly (A + a) r (a * ((j + 1 : ℕ) + 1 : ℝ)) - Fpoly (A + a) r (a * ((j : ℝ) + 1)) := by
        intro j; simp [Nat.cast_add]
      have htel2 := Finset.sum_range_sub (fun j : ℕ => Fpoly (A + a) r (a * ((j : ℝ) + 1))) q
      have hcongr : ∑ j ∈ Finset.range q,
          (Fpoly (A + a) r (a * (((j + 1 : ℕ) : ℝ) + 1)) - Fpoly (A + a) r (a * ((j + 1 : ℕ) : ℝ))) =
          ∑ j ∈ Finset.range q,
          (Fpoly (A + a) r (a * (((j + 1 : ℕ) : ℝ) + 1)) - Fpoly (A + a) r (a * ((j : ℝ) + 1))) := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      rw [hcongr]
      have hcongr2 : ∑ j ∈ Finset.range q,
          (Fpoly (A + a) r (a * (((j + 1 : ℕ) : ℝ) + 1)) - Fpoly (A + a) r (a * ((j : ℝ) + 1))) =
          Fpoly (A + a) r (a * ((q : ℝ) + 1)) - Fpoly (A + a) r (a * ((0 : ℝ) + 1)) := by
        simpa [Nat.cast_add] using htel2
      rw [hcongr2]
      ring_nf
    have hlow : Fpoly (A + a) r 0 ≤ Fpoly (A + a) r a :=
      Fpoly_mono (A + a) r le_rfl ha.le (by linarith)
    have hhigh : Fpoly (A + a) r (a * ((q : ℝ) + 1)) ≤ Fpoly (A + a) r (A + a) :=
      Fpoly_mono (A + a) r (by positivity) (by nlinarith) le_rfl
    rw [← Fpoly_sub_zero (A + a) r]
    linarith

private lemma le_sum_mul_max_pow {n a : ℕ} (ha : 1 ≤ a) {S : ℝ} (hS : 0 ≤ S) (r : ℕ) :
    (max ((n : ℝ) - S - (a : ℝ)) 0) ^ (r + 2) / (((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤
      (a : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (n / a),
        (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r := by
  set B : ℝ := (n : ℝ) - S - (a : ℝ)
  by_cases hB : B ≤ 0
  · rw [max_eq_right hB, zero_pow (Nat.succ_ne_zero _), zero_div]
    positivity
  · push Not at hB
    rw [max_eq_left hB.le]
    have haR : (0 : ℝ) < (a : ℝ) := by positivity
    set q' : ℕ := Nat.floor (B / (a : ℝ))
    have hq'_le : (a : ℝ) * (q' : ℝ) ≤ B := by
      have h1 : (q' : ℝ) ≤ B / (a : ℝ) := Nat.floor_le (div_nonneg hB.le haR.le)
      have h2 := (le_div_iff₀ haR).mp h1
      linarith
    have hB_lt : B < (a : ℝ) * ((q' : ℝ) + 1) := by
      have h1 : B / (a : ℝ) < (q' : ℝ) + 1 := Nat.lt_floor_add_one (B / (a : ℝ))
      have := (div_lt_iff₀ haR).mp h1
      linarith
    have hq'_succ_le : q' + 1 ≤ n / a := by
      rw [Nat.le_div_iff_mul_le ha]
      have hreal : ((q' + 1) * a : ℝ) ≤ (n : ℝ) := by
        linarith
      exact_mod_cast hreal
    have hpiece : ∀ m ∈ Finset.Icc 1 q',
        Fpoly B r ((a : ℝ) * (m : ℝ)) - Fpoly B r ((a : ℝ) * ((m : ℝ) - 1)) ≤
          (a : ℝ) ^ 2 * ((m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (q' : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
      have h1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hstep := Fpoly_sub_le B r (x := (a : ℝ) * ((m : ℝ) - 1)) (y := (a : ℝ) * (m : ℝ))
        (c := ((a : ℝ) * (m : ℝ)) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r)
        (by nlinarith) (by
          intro u hu
          have hu_nonneg : 0 ≤ u := by nlinarith [hu.1]
          have hBu_nonneg : 0 ≤ B - u := by nlinarith [hu.2, hq'_le]
          have hBu_le : B - u ≤ max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0 := by
            have : B - u ≤ (n : ℝ) - (a : ℝ) * (m : ℝ) - S := by
              simp only [B]; nlinarith [hu.1]
            exact le_trans this (le_max_left _ _)
          exact mul_le_mul hu.2 (pow_le_pow_left₀ hBu_nonneg hBu_le r)
            (pow_nonneg hBu_nonneg r) (by positivity))
      linarith
    have hlast : Fpoly B r B - Fpoly B r ((a : ℝ) * (q' : ℝ)) ≤
        (a : ℝ) ^ 2 * (((q' + 1 : ℕ) : ℝ) * (max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0) ^ r) := by
      have hlen : B - (a : ℝ) * (q' : ℝ) ≤ (a : ℝ) := by linarith
      have hc_nonneg : 0 ≤ ((a : ℝ) * ((q' + 1 : ℕ) : ℝ)) *
          (max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0) ^ r := by positivity
      have hstep := Fpoly_sub_le B r (x := (a : ℝ) * (q' : ℝ)) (y := B)
        (c := ((a : ℝ) * ((q' + 1 : ℕ) : ℝ)) *
          (max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0) ^ r)
        hq'_le (by
          intro u hu
          have hu_le : u ≤ (a : ℝ) * ((q' + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hu.2, hB_lt]
          have hBu_nonneg : 0 ≤ B - u := sub_nonneg.mpr hu.2
          have hBu_le : B - u ≤ max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0 := by
            have : B - u ≤ (n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S := by
              simp only [B]; push_cast; linarith [hu.1]
            exact le_trans this (le_max_left _ _)
          exact mul_le_mul hu_le (pow_le_pow_left₀ hBu_nonneg hBu_le r)
            (pow_nonneg hBu_nonneg r) (by positivity))
      have hmul : (((a : ℝ) * ((q' + 1 : ℕ) : ℝ)) *
          (max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0) ^ r) * (B - (a : ℝ) * (q' : ℝ)) ≤
          (((a : ℝ) * ((q' + 1 : ℕ) : ℝ)) *
          (max ((n : ℝ) - (a : ℝ) * ((q' + 1 : ℕ) : ℝ) - S) 0) ^ r) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left hlen hc_nonneg
      linarith
    have htele : ∑ m ∈ Finset.Icc 1 q',
        (Fpoly B r ((a : ℝ) * (m : ℝ)) - Fpoly B r ((a : ℝ) * ((m : ℝ) - 1))) =
        Fpoly B r ((a : ℝ) * (q' : ℝ)) - Fpoly B r 0 := by
      have hIcc : Finset.Icc 1 q' = (Finset.range q').image (· + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      have hcongr : ∑ j ∈ Finset.range q',
          (Fpoly B r ((a : ℝ) * ((j + 1 : ℕ) : ℝ)) - Fpoly B r ((a : ℝ) * (((j + 1 : ℕ) : ℝ) - 1))) =
          ∑ j ∈ Finset.range q',
          (Fpoly B r ((a : ℝ) * ((j + 1 : ℕ) : ℝ)) - Fpoly B r ((a : ℝ) * (j : ℝ))) := by
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring_nf
      rw [hcongr, Finset.sum_range_sub (fun j : ℕ => Fpoly B r ((a : ℝ) * (j : ℝ))) q']
      simp
    have hsum_q' : Fpoly B r B - Fpoly B r 0 ≤
        (a : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (q' + 1),
          (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r := by
      have hIcc_succ : Finset.Icc 1 (q' + 1) = insert (q' + 1) (Finset.Icc 1 q') := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : q' + 1 ∉ Finset.Icc 1 q' := by simp
      rw [hIcc_succ, Finset.sum_insert hnotmem, mul_add, Finset.mul_sum]
      have h1 := Finset.sum_le_sum hpiece
      linarith
    have hsub : Finset.Icc 1 (q' + 1) ⊆ Finset.Icc 1 (n / a) :=
      Finset.Icc_subset_Icc_right hq'_succ_le
    have hmono : ∑ m ∈ Finset.Icc 1 (q' + 1),
        (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r ≤
        ∑ m ∈ Finset.Icc 1 (n / a),
        (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - S) 0) ^ r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [← Fpoly_sub_zero B r]
    exact le_trans hsum_q' (mul_le_mul_of_nonneg_left hmono (by positivity))

private lemma W_le_upper : ∀ D : Finset ℕ, (∀ d ∈ D, 1 ≤ d) → ∀ n : ℕ,
    (W D n : ℝ) ≤
      ((n : ℝ) + ∑ d ∈ D, (d : ℝ)) ^ (2 * D.card) /
        (((2 * D.card).factorial : ℝ) * ∏ d ∈ D, (d : ℝ) ^ 2) := by
  intro D
  induction D using Finset.induction with
  | empty =>
    intro _ n
    simp [W_empty]
  | @insert a D ha ih =>
    intro hpos n
    have hposD : ∀ d ∈ D, 1 ≤ d := fun d hd => hpos d (Finset.mem_insert_of_mem hd)
    have ha1 : 1 ≤ a := hpos a (Finset.mem_insert_self a D)
    have haR : (0 : ℝ) < (a : ℝ) := by positivity
    rw [W_insert ha hpos n]
    push_cast
    set C : ℝ := ((2 * D.card).factorial : ℝ) * ∏ d ∈ D, (d : ℝ) ^ 2
    have hC_pos : 0 < C := by
      have hprod : 0 < ∏ d ∈ D, (d : ℝ) ^ 2 :=
        Finset.prod_pos fun d hd => by have := hposD d hd; positivity
      positivity
    have hstep1 : ∑ m ∈ Finset.Icc 1 (n / a), (m : ℝ) * (W D (n - a * m) : ℝ) ≤
        (∑ m ∈ Finset.Icc 1 (n / a),
          (m : ℝ) * (((n : ℝ) + ∑ d ∈ D, (d : ℝ)) - (a : ℝ) * (m : ℝ)) ^ (2 * D.card)) / C := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      have ham_le : a * m ≤ n := by
        have := (Nat.le_div_iff_mul_le ha1).mp (Finset.mem_Icc.mp hm).2
        rwa [mul_comm] at this
      have hcast : ((n - a * m : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) * (m : ℝ) := by
        rw [Nat.cast_sub ham_le, Nat.cast_mul]
      have hih := ih hposD (n - a * m)
      rw [hcast] at hih
      have hring : (n : ℝ) - (a : ℝ) * (m : ℝ) + ∑ d ∈ D, (d : ℝ) =
          (n : ℝ) + ∑ d ∈ D, (d : ℝ) - (a : ℝ) * (m : ℝ) := by ring
      rw [hring] at hih
      calc (m : ℝ) * (W D (n - a * m) : ℝ)
          ≤ (m : ℝ) * ((((n : ℝ) + ∑ d ∈ D, (d : ℝ)) - (a : ℝ) * (m : ℝ)) ^ (2 * D.card) / C) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (m : ℝ) * (((n : ℝ) + ∑ d ∈ D, (d : ℝ)) - (a : ℝ) * (m : ℝ)) ^ (2 * D.card) / C := by ring
    have haq : (a : ℝ) * ((n / a : ℕ) : ℝ) ≤ (n : ℝ) + ∑ d ∈ D, (d : ℝ) := by
      have h1 : a * (n / a) ≤ n := Nat.mul_div_le n a
      have h1R : (a : ℝ) * ((n / a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have hS : 0 ≤ ∑ d ∈ D, (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hint := sum_mul_pow_le (A := (n : ℝ) + ∑ d ∈ D, (d : ℝ)) (a := (a : ℝ))
      (by positivity) haR haq (2 * D.card)
    have hfac : ((2 * (insert a D).card).factorial : ℝ) =
        ((2 * D.card).factorial : ℝ) * (((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2) := by
      rw [Finset.card_insert_of_notMem ha]
      have h2 : 2 * (D.card + 1) = (2 * D.card + 1) + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hgoal_eq :
        ((n : ℝ) + ((a : ℝ) + ∑ d ∈ D, (d : ℝ))) ^ (2 * (D.card + 1)) /
          (((2 * (D.card + 1)).factorial : ℝ) * ((a : ℝ) ^ 2 * ∏ d ∈ D, (d : ℝ) ^ 2)) =
        (((n : ℝ) + ∑ d ∈ D, (d : ℝ) + (a : ℝ)) ^ (2 * D.card + 2) /
          ((((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2))) /
          ((a : ℝ) ^ 2 * C) := by
      have hfac' : ((2 * (D.card + 1)).factorial : ℝ) =
          ((2 * D.card).factorial : ℝ) * (((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2) := by
        simpa [Finset.card_insert_of_notMem ha] using hfac
      rw [hfac']
      have hexp : 2 * (D.card + 1) = 2 * D.card + 2 := by omega
      rw [hexp]
      have hsum_eq : (n : ℝ) + ((a : ℝ) + ∑ d ∈ D, (d : ℝ)) = (n : ℝ) + ∑ d ∈ D, (d : ℝ) + (a : ℝ) := by ring
      rw [hsum_eq, div_div]
      simp only [C]
      ring
    rw [hgoal_eq]
    calc ∑ m ∈ Finset.Icc 1 (n / a), (m : ℝ) * (W D (n - a * m) : ℝ)
        ≤ (∑ m ∈ Finset.Icc 1 (n / a),
            (m : ℝ) * (((n : ℝ) + ∑ d ∈ D, (d : ℝ)) - (a : ℝ) * (m : ℝ)) ^ (2 * D.card)) / C := hstep1
      _ = ((a : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (n / a),
            (m : ℝ) * (((n : ℝ) + ∑ d ∈ D, (d : ℝ)) - (a : ℝ) * (m : ℝ)) ^ (2 * D.card)) /
            ((a : ℝ) ^ 2 * C) := by
          have ha2 : (a : ℝ) ^ 2 ≠ 0 := by positivity
          rw [mul_div_mul_left _ _ ha2]
      _ ≤ _ := div_le_div_of_nonneg_right hint (by positivity)

private lemma lower_le_W : ∀ D : Finset ℕ, (∀ d ∈ D, 1 ≤ d) → ∀ n : ℕ,
    (max ((n : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card) /
      (((2 * D.card).factorial : ℝ) * ∏ d ∈ D, (d : ℝ) ^ 2) ≤ (W D n : ℝ) := by
  intro D
  induction D using Finset.induction with
  | empty =>
    intro _ n
    simp [W_empty]
  | @insert a D ha ih =>
    intro hpos n
    have hposD : ∀ d ∈ D, 1 ≤ d := fun d hd => hpos d (Finset.mem_insert_of_mem hd)
    have ha1 : 1 ≤ a := hpos a (Finset.mem_insert_self a D)
    have haR : (0 : ℝ) < (a : ℝ) := by positivity
    rw [W_insert ha hpos n]
    push_cast
    set C : ℝ := ((2 * D.card).factorial : ℝ) * ∏ d ∈ D, (d : ℝ) ^ 2
    have hC_pos : 0 < C := by
      have hprod : 0 < ∏ d ∈ D, (d : ℝ) ^ 2 :=
        Finset.prod_pos fun d hd => by have := hposD d hd; positivity
      positivity
    have hstep1 :
        (∑ m ∈ Finset.Icc 1 (n / a),
          (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card)) / C ≤
        ∑ m ∈ Finset.Icc 1 (n / a), (m : ℝ) * (W D (n - a * m) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun m hm => ?_
      have ham_le : a * m ≤ n := by
        have := (Nat.le_div_iff_mul_le ha1).mp (Finset.mem_Icc.mp hm).2
        rwa [mul_comm] at this
      have hcast : ((n - a * m : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) * (m : ℝ) := by
        rw [Nat.cast_sub ham_le, Nat.cast_mul]
      have hih := ih hposD (n - a * m)
      rw [hcast] at hih
      calc (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card) / C
          = (m : ℝ) * ((max ((n : ℝ) - (a : ℝ) * (m : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card) / C) := by ring
        _ ≤ (m : ℝ) * (W D (n - a * m) : ℝ) := mul_le_mul_of_nonneg_left hih (by positivity)
    have hS : 0 ≤ ∑ d ∈ D, (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hint := le_sum_mul_max_pow (n := n) ha1 hS (2 * D.card)
    have hfac' : ((2 * (D.card + 1)).factorial : ℝ) =
        ((2 * D.card).factorial : ℝ) * (((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2) := by
      have h2 : 2 * (D.card + 1) = (2 * D.card + 1) + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hgoal_eq :
        (max ((n : ℝ) - ((a : ℝ) + ∑ d ∈ D, (d : ℝ))) 0) ^ (2 * (D.card + 1)) /
          (((2 * (D.card + 1)).factorial : ℝ) * ((a : ℝ) ^ 2 * ∏ d ∈ D, (d : ℝ) ^ 2)) =
        ((max ((n : ℝ) - ∑ d ∈ D, (d : ℝ) - (a : ℝ)) 0) ^ (2 * D.card + 2) /
          ((((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2))) /
          ((a : ℝ) ^ 2 * C) := by
      rw [hfac']
      have hexp : 2 * (D.card + 1) = 2 * D.card + 2 := by omega
      rw [hexp]
      have hsub_eq : (n : ℝ) - ((a : ℝ) + ∑ d ∈ D, (d : ℝ)) = (n : ℝ) - ∑ d ∈ D, (d : ℝ) - (a : ℝ) := by ring
      rw [hsub_eq, div_div]
      simp only [C]
      ring
    rw [hgoal_eq]
    calc ((max ((n : ℝ) - ∑ d ∈ D, (d : ℝ) - (a : ℝ)) 0) ^ (2 * D.card + 2) /
          ((((2 * D.card : ℕ) : ℝ) + 1) * (((2 * D.card : ℕ) : ℝ) + 2))) /
          ((a : ℝ) ^ 2 * C)
        ≤ ((a : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 (n / a),
            (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card)) /
            ((a : ℝ) ^ 2 * C) := div_le_div_of_nonneg_right hint (by positivity)
      _ = (∑ m ∈ Finset.Icc 1 (n / a),
            (m : ℝ) * (max ((n : ℝ) - (a : ℝ) * (m : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * D.card)) / C := by
          have ha2 : (a : ℝ) ^ 2 ≠ 0 := by positivity
          rw [mul_div_mul_left _ _ ha2]
      _ ≤ _ := hstep1

/-! ### Part 3: Exact elementary symmetric sum `e_k(1/1^2, 1/2^2, ...) = π^(2k) / (2k+1)!` -/

private def elemSymm (S : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ D ∈ S.powersetCard k, ∏ d ∈ D, a d

private def powSum (S : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ S, (a d) ^ m

private lemma newton_identity (S : Finset ℕ) (a : ℕ → ℝ) {k : ℕ} (_hk : 1 ≤ k) :
    (k : ℝ) * elemSymm S a k =
      ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m - 1) * powSum S a m * elemSymm S a (k - m) := by
  let B : ℕ → ℝ := fun r =>
    ∑ E ∈ S.powersetCard (k - r), ∑ d ∈ E, (a d) ^ r * ∏ x ∈ E, a x
  have hsplit : ∀ m ∈ Finset.Icc 1 k, powSum S a m * elemSymm S a (k - m) = B (m - 1) + B m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    unfold powSum elemSymm
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hpart : ∀ d ∈ S,
        ∑ D ∈ S.powersetCard (k - m), a d ^ m * ∏ x ∈ D, a x =
        (∑ D ∈ (S.powersetCard (k - m)).filter (fun D => d ∉ D), a d ^ m * ∏ x ∈ D, a x) +
        (∑ D ∈ (S.powersetCard (k - m)).filter (fun D => d ∈ D), a d ^ m * ∏ x ∈ D, a x) := by
      intro d _
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    congr 1
    · -- First part: `d ∉ D`, map `(d, D) ↦ (insert d D, d)` to give `B (m - 1)`
      dsimp only [B]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, D⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx ⊢
        rcases hx with ⟨hdS, ⟨hDsub, hDcard⟩, hdnot⟩
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hdS, hDsub⟩, ?_⟩, Finset.mem_insert_self d D⟩
        rw [Finset.card_insert_of_notMem hdnot, hDcard]
        omega
      · intro ⟨d₁, D₁⟩ hx₁ ⟨d₂, D₂⟩ hx₂ hEq
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
        have hd : d₁ = d₂ := congrArg Sigma.snd hEq
        subst hd
        have hE : insert d₁ D₁ = insert d₁ D₂ := congrArg Sigma.fst hEq
        have hD : D₁ = D₂ := by
          have := congrArg (fun E => E.erase d₁) hE
          simpa [Finset.erase_insert hx₁.2.2, Finset.erase_insert hx₂.2.2] using this
        subst hD; rfl
      · intro ⟨E, d⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
        rcases hy with ⟨⟨hEsub, hEcard⟩, hdE⟩
        refine ⟨⟨d, E.erase d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨hEsub hdE, ⟨(Finset.erase_subset d E).trans hEsub, ?_⟩, Finset.notMem_erase d E⟩
          rw [Finset.card_erase_of_mem hdE, hEcard]
          omega
        · simp [Finset.insert_erase hdE]
      · intro ⟨d, D⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter] at hx
        rw [Finset.prod_insert hx.2.2]
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ]
        ring
    · -- Second part: `d ∈ D`, swap sums to give `B m`
      dsimp only [B]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, D⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx ⊢
        exact ⟨hx.2.1, hx.2.2⟩
      · intro ⟨d₁, D₁⟩ _ ⟨d₂, D₂⟩ _ hEq
        have h1 : D₁ = D₂ := congrArg Sigma.fst hEq
        have h2 : d₁ = d₂ := congrArg Sigma.snd hEq
        subst h1; subst h2; rfl
      · intro ⟨E, d⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
        exact ⟨⟨d, E⟩, by simp [hy.1.1 hy.2, hy.1.1, hy.1.2, hy.2], rfl⟩
      · intro _ _; rfl
  have hsum_eq :
      ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m - 1) * powSum S a m * elemSymm S a (k - m) =
      ∑ m ∈ Finset.Icc 1 k, ((-1 : ℝ) ^ (m - 1) * B (m - 1) - (-1 : ℝ) ^ m * B m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mul_assoc, hsplit m hm]
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hpow]
    ring
  rw [hsum_eq]
  have hIcc : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  have htele := Finset.sum_range_sub' (fun j : ℕ => (-1 : ℝ) ^ j * B j) k
  have hcongr : ∑ j ∈ Finset.range k,
      ((-1 : ℝ) ^ (j + 1 - 1) * B (j + 1 - 1) - (-1 : ℝ) ^ (j + 1) * B (j + 1)) =
      ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ j * B j - (-1 : ℝ) ^ (j + 1) * B (j + 1)) :=
    Finset.sum_congr rfl fun j _ => by simp
  rw [hcongr, htele]
  have hB0 : B 0 = (k : ℝ) * elemSymm S a k := by
    simp only [B, Nat.sub_zero, pow_zero, one_mul, Finset.sum_const, nsmul_eq_mul, elemSymm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [(Finset.mem_powersetCard.mp hE).2]
  have hBk : B k = 0 := by
    simp only [B, Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_empty]
  simp [hB0, hBk]

private lemma bernoulli_odd_identity {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k,
      (2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
        (1 / ((2 * (k - m) + 1).factorial : ℝ)) =
      (k : ℝ) / ((2 * k + 1).factorial : ℝ) := by
  have heval : Polynomial.eval (1 / 2 : ℚ) (Polynomial.bernoulli (2 * k + 1)) = 0 := by
    have h := Polynomial.bernoulli_eval_one_sub (2 * k + 1) (1 / 2 : ℚ)
    have hhalf : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hhalf, hpow] at h
    linarith
  have hsumQ : ∑ j ∈ Finset.range (2 * k + 2),
      (2 : ℚ) ^ j * ((2 * k + 1).choose j : ℚ) * bernoulli j = 0 := by
    have hdef : Polynomial.eval (1 / 2 : ℚ) (Polynomial.bernoulli (2 * k + 1)) =
        ∑ i ∈ Finset.range (2 * k + 2),
          bernoulli (2 * k + 1 - i) * ((2 * k + 1).choose i : ℚ) * (1 / 2 : ℚ) ^ i := by
      rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.eval_monomial]
    have hrefl := Finset.sum_range_reflect
      (fun j : ℕ => bernoulli (2 * k + 1 - j) * ((2 * k + 1).choose j : ℚ) * (1 / 2 : ℚ) ^ j)
      (2 * k + 2)
    have hterm : ∀ j ∈ Finset.range (2 * k + 2),
        (2 : ℚ) ^ (2 * k + 1) *
          (bernoulli (2 * k + 1 - (2 * k + 2 - 1 - j)) *
            ((2 * k + 1).choose (2 * k + 2 - 1 - j) : ℚ) *
            (1 / 2 : ℚ) ^ (2 * k + 2 - 1 - j)) =
        (2 : ℚ) ^ j * ((2 * k + 1).choose j : ℚ) * bernoulli j := by
      intro j hj
      have hjle : j ≤ 2 * k + 1 := by
        have := Finset.mem_range.mp hj; omega
      have h1 : 2 * k + 2 - 1 - j = 2 * k + 1 - j := by omega
      have h2 : 2 * k + 1 - (2 * k + 1 - j) = j := by omega
      rw [h1, h2, Nat.choose_symm hjle]
      have hpow : (2 : ℚ) ^ (2 * k + 1) * (1 / 2 : ℚ) ^ (2 * k + 1 - j) = (2 : ℚ) ^ j := by
        have hsplit : (2 : ℚ) ^ (2 * k + 1) = (2 : ℚ) ^ j * (2 : ℚ) ^ (2 * k + 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjle]
        rw [hsplit, mul_assoc, ← mul_pow]
        norm_num
      calc (2 : ℚ) ^ (2 * k + 1) * (bernoulli j * ((2 * k + 1).choose j : ℚ) * (1 / 2 : ℚ) ^ (2 * k + 1 - j))
          = ((2 : ℚ) ^ (2 * k + 1) * (1 / 2 : ℚ) ^ (2 * k + 1 - j)) * ((2 * k + 1).choose j : ℚ) * bernoulli j := by ring
        _ = (2 : ℚ) ^ j * ((2 * k + 1).choose j : ℚ) * bernoulli j := by rw [hpow]
    have hzero : (2 : ℚ) ^ (2 * k + 1) *
        Polynomial.eval (1 / 2 : ℚ) (Polynomial.bernoulli (2 * k + 1)) = 0 := by
      rw [heval, mul_zero]
    rw [hdef, ← hrefl, Finset.mul_sum] at hzero
    rw [← hzero]
    exact (Finset.sum_congr rfl hterm).symm
  have hQ : ∑ m ∈ Finset.Icc 1 k,
      (2 : ℚ) ^ (2 * m) * ((2 * k + 1).choose (2 * m) : ℚ) * bernoulli (2 * m) = 2 * (k : ℚ) := by
    have hsplit_range : Finset.range (2 * k + 2) =
        insert 0 (insert 1 (((Finset.Icc 1 k).image (2 * ·)) ∪
          ((Finset.Icc 1 k).image (fun m => 2 * m + 1)))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · intro hj
        by_cases h0 : j = 0
        · left; exact h0
        · by_cases h1 : j = 1
          · right; left; exact h1
          · right; right
            rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
            · left; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
            · right; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | rfl | ⟨m, ⟨_, hm2⟩, rfl⟩ | ⟨m, ⟨_, hm2⟩, rfl⟩) <;> omega
    have hodd_zero : ∑ j ∈ (Finset.Icc 1 k).image (fun m => 2 * m + 1),
        (2 : ℚ) ^ j * ((2 * k + 1).choose j : ℚ) * bernoulli j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), mul_zero]
    have hdisj_eo : Disjoint ((Finset.Icc 1 k).image (2 * ·))
        ((Finset.Icc 1 k).image (fun m => 2 * m + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨m₂, _, h⟩
      omega
    have h1_not : 1 ∉ ((Finset.Icc 1 k).image (2 * ·)) ∪
        ((Finset.Icc 1 k).image (fun m => 2 * m + 1)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      exact ⟨fun m hm h => by omega, fun m hm h => by omega⟩
    have h0_not : 0 ∉ insert 1 (((Finset.Icc 1 k).image (2 * ·)) ∪
        ((Finset.Icc 1 k).image (fun m => 2 * m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        not_or, not_exists, not_and]
      exact ⟨by omega, fun m hm h => by omega, fun m hm h => by omega⟩
    rw [hsplit_range, Finset.sum_insert h0_not, Finset.sum_insert h1_not,
      Finset.sum_union hdisj_eo, hodd_zero, add_zero,
      Finset.sum_image (fun _ _ _ _ h => by omega)] at hsumQ
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one,
      pow_one, Nat.choose_one_right, bernoulli_one] at hsumQ
    push_cast at hsumQ
    linarith
  have hR : ∑ m ∈ Finset.Icc 1 k,
      (2 : ℝ) ^ (2 * m) * ((2 * k + 1).choose (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) =
      2 * (k : ℝ) := by
    exact_mod_cast hQ
  have hfac_pos : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hdiv := congrArg (fun x : ℝ => x / (2 * ((2 * k + 1).factorial : ℝ))) hR
  rw [Finset.sum_div] at hdiv
  calc ∑ m ∈ Finset.Icc 1 k,
        (2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
          (1 / ((2 * (k - m) + 1).factorial : ℝ))
      = ∑ m ∈ Finset.Icc 1 k,
        (2 : ℝ) ^ (2 * m) * ((2 * k + 1).choose (2 * m) : ℝ) * (bernoulli (2 * m) : ℝ) /
          (2 * ((2 * k + 1).factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have h2m_le : 2 * m ≤ 2 * k + 1 := by omega
        have hsub : 2 * k + 1 - 2 * m = 2 * (k - m) + 1 := by omega
        have hch := Nat.choose_mul_factorial_mul_factorial h2m_le
        rw [hsub] at hch
        have hchR : ((2 * k + 1).choose (2 * m) : ℝ) * ((2 * m).factorial : ℝ) *
            ((2 * (k - m) + 1).factorial : ℝ) = ((2 * k + 1).factorial : ℝ) := by
          exact_mod_cast hch
        have hpow2 : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
          have : 2 * m = (2 * m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hf1 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
        have hf2 : ((2 * (k - m) + 1).factorial : ℝ) ≠ 0 := by positivity
        have hch_ne : ((2 * k + 1).choose (2 * m) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos h2m_le).ne'
        rw [hpow2, ← hchR]
        field_simp [hf1, hf2, hch_ne]
    _ = 2 * (k : ℝ) / (2 * ((2 * k + 1).factorial : ℝ)) := hdiv
    _ = (k : ℝ) / ((2 * k + 1).factorial : ℝ) := by field_simp [hfac_pos]

private lemma tendsto_powSum_inv_sq {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun M : ℕ => powSum (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) m)
      atTop
      (nhds ((-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))) := by
  have hzeta := (hasSum_zeta_nat (by omega : m ≠ 0)).tendsto_sum_nat
  have hshift := hzeta.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun M => ?_
  simp only [Function.comp_apply, powSum]
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * m) = 0 := by
    simp [zero_pow (by omega : 2 * m ≠ 0)]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [div_pow, one_pow, ← pow_mul]

private lemma tendsto_elemSymm : ∀ k : ℕ,
    Tendsto (fun M : ℕ => elemSymm (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) k)
      atTop
      (nhds (Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [elemSymm, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
        mul_zero, pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one]
      exact tendsto_const_nhds
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hterm : ∀ m ∈ Finset.Icc 1 k,
          Tendsto
            (fun M : ℕ =>
              (-1 : ℝ) ^ (m - 1) *
                powSum (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) m *
                elemSymm (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) (k - m))
            atTop
            (nhds (Real.pi ^ (2 * k) *
              ((2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
                (1 / ((2 * (k - m) + 1).factorial : ℝ))))) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hp := tendsto_powSum_inv_sq hm1
        have he := ih (k - m) (by omega)
        have hmul := ((tendsto_const_nhds (x := (-1 : ℝ) ^ (m - 1))).mul hp).mul he
        have hsign : (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← pow_add]
          have heven : (m - 1) + (m + 1) = 2 * m := by omega
          rw [heven, pow_mul]
          norm_num
        have hpi : Real.pi ^ (2 * m) * Real.pi ^ (2 * (k - m)) = Real.pi ^ (2 * k) := by
          rw [← pow_add]
          congr 1
          omega
        have hlim :
            (-1 : ℝ) ^ (m - 1) *
              ((-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
                (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) *
              (Real.pi ^ (2 * (k - m)) / ((2 * (k - m) + 1).factorial : ℝ)) =
            Real.pi ^ (2 * k) *
              ((2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
                (1 / ((2 * (k - m) + 1).factorial : ℝ))) := by
          calc (-1 : ℝ) ^ (m - 1) *
                ((-1 : ℝ) ^ (m + 1) * 2 ^ (2 * m - 1) * Real.pi ^ (2 * m) *
                  (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) *
                (Real.pi ^ (2 * (k - m)) / ((2 * (k - m) + 1).factorial : ℝ))
              = ((-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m + 1)) *
                (Real.pi ^ (2 * m) * Real.pi ^ (2 * (k - m))) *
                ((2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
                  (1 / ((2 * (k - m) + 1).factorial : ℝ))) := by ring
            _ = Real.pi ^ (2 * k) *
                ((2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
                  (1 / ((2 * (k - m) + 1).factorial : ℝ))) := by rw [hsign, hpi, one_mul]
        rwa [hlim] at hmul
      have hsum := tendsto_finsetSum (Finset.Icc 1 k) hterm
      have hsum_val :
          ∑ m ∈ Finset.Icc 1 k,
            Real.pi ^ (2 * k) *
              ((2 : ℝ) ^ (2 * m - 1) * (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) *
                (1 / ((2 * (k - m) + 1).factorial : ℝ))) =
          (k : ℝ) * (Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) := by
        rw [← Finset.mul_sum, bernoulli_odd_identity hk1]
        ring
      rw [hsum_val] at hsum
      have hdiv := hsum.div_const (k : ℝ)
      have hkR : (k : ℝ) ≠ 0 := by positivity
      have hgoal : (k : ℝ) * (Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) / (k : ℝ) =
          Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
        field_simp [hkR]
      rw [hgoal] at hdiv
      refine hdiv.congr fun M => ?_
      rw [← newton_identity (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) hk1]
      field_simp [hkR]

/-! ### Part 4: Final asymptotic equivalence -/

private lemma elemSymm_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    elemSymm (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) k ≤
      elemSymm (Finset.Icc 1 N) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) k := by
  unfold elemSymm
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono (Finset.Icc_subset_Icc_right hMN)) ?_
  intro D _ _
  exact Finset.prod_nonneg fun d _ => by positivity

private lemma tendsto_scaled_sum {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ =>
        ((∑ j ∈ Finset.Icc 1 n, OMA.S_oeis_a385001.T j k : ℕ) : ℝ) *
          ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k))
      atTop
      (nhds (Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ))) := by
  set L : ℝ := Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ)
  set e : ℕ → ℝ := fun M => elemSymm (Finset.Icc 1 M) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) k
  have he_tendsto : Tendsto e atTop (nhds L) := tendsto_elemSymm k
  have he_le_L : ∀ M : ℕ, e M ≤ L := fun M =>
    ge_of_tendsto he_tendsto (Filter.eventually_atTop.mpr ⟨M, fun N hMN => elemSymm_mono k hMN⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := ((k : ℝ) + 1) ^ (2 * k)
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)
  have hKpos : 0 < K := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp he_tendsto) (ε / (2 * K)) (by positivity)
  have hM_dist : L - e M < ε / (2 * K) := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (he_le_L M))] at h1
    exact h1
  have hM_half : L - e M < ε / 2 := by
    calc L - e M < ε / (2 * K) := hM_dist
      _ ≤ ε / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have htail_eps : K * (L - e M) < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hM_dist
    linarith
  -- Limit of `(1 - k*M/n)^(2k) * e M` and `(1 + k*M/n)^(2k) * e M`
  have hinv : Tendsto (fun n : ℕ => ((k * M : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto
      (fun n : ℕ => (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M)
      atTop (nhds (e M)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow (2 * k)).mul
      (tendsto_const_nhds (x := e M))
    simpa using h
  have hhigh_lim : Tendsto
      (fun n : ℕ => (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M)
      atTop (nhds (e M)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow (2 * k)).mul
      (tendsto_const_nhds (x := e M))
    simpa using h
  have hev_low : ∀ᶠ n : ℕ in atTop, L - ε < (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M :=
    hlow_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_high : ∀ᶠ n : ℕ in atTop,
      (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M < L + ε / 2 :=
    hhigh_lim.eventually (Iio_mem_nhds (by linarith [he_le_L M]))
  have hev_all := (hev_low.and hev_high).and (Filter.eventually_ge_atTop (max M (k * M + 1)))
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨⟨hlow_n, hhigh_n⟩, hn_ge⟩
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn_ge
  have hnkM : k * M + 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * k) := pow_pos hn_pos _
  -- Rewrite the scaled sum using Part 1
  have hrew : ((∑ j ∈ Finset.Icc 1 n, OMA.S_oeis_a385001.T j k : ℕ) : ℝ) *
      ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) =
      ∑ D ∈ (Finset.Icc 1 n).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) := by
    rw [sum_T_eq_sum_W hk n, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  rw [hrew]
  -- Split `(Icc 1 n).powersetCard k` into Head `(Icc 1 M).powersetCard k` and Tail
  have hsub_head : (Finset.Icc 1 M).powersetCard k ⊆ (Finset.Icc 1 n).powersetCard k :=
    Finset.powersetCard_mono (Finset.Icc_subset_Icc_right hnM)
  have hsplit : ∑ D ∈ (Finset.Icc 1 n).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) =
      (∑ D ∈ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k)) +
      (∑ D ∈ (Finset.Icc 1 n).powersetCard k \ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k)) :=
    (Finset.sum_sdiff hsub_head).symm.trans (add_comm _ _)
  -- Head lower bound
  have hhead_low : (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M ≤
      ∑ D ∈ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) := by
    simp only [e, elemSymm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    rcases Finset.mem_powersetCard.mp hD with ⟨hDsub, hDcard⟩
    have hDpos : ∀ d ∈ D, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp (hDsub hd)).1
    have hDsum_le : ∑ d ∈ D, (d : ℝ) ≤ ((k * M : ℕ) : ℝ) := by
      calc ∑ d ∈ D, (d : ℝ) ≤ ∑ _d ∈ D, (M : ℝ) :=
            Finset.sum_le_sum fun d hd => Nat.cast_le.mpr (Finset.mem_Icc.mp (hDsub hd)).2
        _ = (D.card : ℝ) * (M : ℝ) := by simp
        _ = ((k * M : ℕ) : ℝ) := by rw [hDcard]; push_cast; rfl
    have hlow := lower_le_W D hDpos n
    rw [hDcard] at hlow
    have h1 : 0 ≤ 1 - ((k * M : ℕ) : ℝ) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast (by omega : k * M ≤ n)
    have h2 : (n : ℝ) * (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ≤
        max ((n : ℝ) - ∑ d ∈ D, (d : ℝ)) 0 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have : (n : ℝ) * (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) - ((k * M : ℕ) : ℝ) := by
        field_simp [hn_ne]
      rw [this]
      exact le_trans (by linarith) (le_max_left _ _)
    have hpow : (n : ℝ) ^ (2 * k) * (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) ≤
        (max ((n : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * k) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 (2 * k)
    have hprod_pos : 0 < ∏ d ∈ D, (d : ℝ) ^ 2 :=
      Finset.prod_pos fun d hd => by have := hDpos d hd; positivity
    have hprod_inv : ∏ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 = (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ := by
      simp only [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlow hfac_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hn_pow_pos.le
    refine le_trans ?_ hdiv
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := hfac_pos.ne'
    have hprod_ne : ∏ d ∈ D, (d : ℝ) ^ 2 ≠ 0 := hprod_pos.ne'
    have hnp_ne : (n : ℝ) ^ (2 * k) ≠ 0 := hn_pow_pos.ne'
    rw [div_mul_eq_mul_div, div_div]
    rw [le_div_iff₀ (by positivity)]
    calc (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ *
          (((2 * k).factorial : ℝ) * (∏ d ∈ D, (d : ℝ) ^ 2) * (n : ℝ) ^ (2 * k))
        = (n : ℝ) ^ (2 * k) * (1 - ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) *
          ((2 * k).factorial : ℝ) := by field_simp [hprod_ne]
      _ ≤ (max ((n : ℝ) - ∑ d ∈ D, (d : ℝ)) 0) ^ (2 * k) * ((2 * k).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hfac_pos.le
  -- Head upper bound
  have hhead_high :
      ∑ D ∈ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) ≤
      (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * e M := by
    simp only [e, elemSymm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    rcases Finset.mem_powersetCard.mp hD with ⟨hDsub, hDcard⟩
    have hDpos : ∀ d ∈ D, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp (hDsub hd)).1
    have hDsum_le : ∑ d ∈ D, (d : ℝ) ≤ ((k * M : ℕ) : ℝ) := by
      calc ∑ d ∈ D, (d : ℝ) ≤ ∑ _d ∈ D, (M : ℝ) :=
            Finset.sum_le_sum fun d hd => Nat.cast_le.mpr (Finset.mem_Icc.mp (hDsub hd)).2
        _ = (D.card : ℝ) * (M : ℝ) := by simp
        _ = ((k * M : ℕ) : ℝ) := by rw [hDcard]; push_cast; rfl
    have hup := W_le_upper D hDpos n
    rw [hDcard] at hup
    have h2 : (n : ℝ) + ∑ d ∈ D, (d : ℝ) ≤ (n : ℝ) * (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have : (n : ℝ) * (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) + ((k * M : ℕ) : ℝ) := by
        field_simp [hn_ne]
      linarith
    have hpow : ((n : ℝ) + ∑ d ∈ D, (d : ℝ)) ^ (2 * k) ≤
        (n : ℝ) ^ (2 * k) * (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 (2 * k)
    have hprod_pos : 0 < ∏ d ∈ D, (d : ℝ) ^ 2 :=
      Finset.prod_pos fun d hd => by have := hDpos d hd; positivity
    have hprod_inv : ∏ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 = (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ := by
      simp only [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    have hprod_ne : ∏ d ∈ D, (d : ℝ) ^ 2 ≠ 0 := hprod_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right hup hfac_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hn_pow_pos.le
    refine le_trans hdiv ?_
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    calc ((n : ℝ) + ∑ d ∈ D, (d : ℝ)) ^ (2 * k) * ((2 * k).factorial : ℝ)
        ≤ (n : ℝ) ^ (2 * k) * (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) *
          ((2 * k).factorial : ℝ) := mul_le_mul_of_nonneg_right hpow hfac_pos.le
      _ = (1 + ((k * M : ℕ) : ℝ) / (n : ℝ)) ^ (2 * k) * (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ *
          (((2 * k).factorial : ℝ) * (∏ d ∈ D, (d : ℝ) ^ 2) * (n : ℝ) ^ (2 * k)) := by
          field_simp [hprod_ne]
  -- Tail bounds
  have htail_nonneg : 0 ≤ ∑ D ∈ (Finset.Icc 1 n).powersetCard k \ (Finset.Icc 1 M).powersetCard k,
      (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have htail_high :
      ∑ D ∈ (Finset.Icc 1 n).powersetCard k \ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) ≤
      K * (e n - e M) := by
    have hdiff : e n - e M =
        ∑ D ∈ (Finset.Icc 1 n).powersetCard k \ (Finset.Icc 1 M).powersetCard k,
          ∏ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 := by
      simp only [e, elemSymm]
      rw [← Finset.sum_sdiff hsub_head]
      ring
    rw [hdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    rcases Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hD).1 with ⟨hDsub, hDcard⟩
    have hDpos : ∀ d ∈ D, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp (hDsub hd)).1
    have hDsum_le : ∑ d ∈ D, (d : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      calc ∑ d ∈ D, (d : ℝ) ≤ ∑ _d ∈ D, (n : ℝ) :=
            Finset.sum_le_sum fun d hd => Nat.cast_le.mpr (Finset.mem_Icc.mp (hDsub hd)).2
        _ = (D.card : ℝ) * (n : ℝ) := by simp
        _ = (k : ℝ) * (n : ℝ) := by rw [hDcard]
    have hup := W_le_upper D hDpos n
    rw [hDcard] at hup
    have hpow : ((n : ℝ) + ∑ d ∈ D, (d : ℝ)) ^ (2 * k) ≤ (n : ℝ) ^ (2 * k) * K := by
      simp only [K]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * k)
    have hprod_pos : 0 < ∏ d ∈ D, (d : ℝ) ^ 2 :=
      Finset.prod_pos fun d hd => by have := hDpos d hd; positivity
    have hprod_inv : ∏ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 = (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ := by
      simp only [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv]
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
    have hprod_ne : ∏ d ∈ D, (d : ℝ) ^ 2 ≠ 0 := hprod_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right hup hfac_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hn_pow_pos.le
    refine le_trans hdiv ?_
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    calc ((n : ℝ) + ∑ d ∈ D, (d : ℝ)) ^ (2 * k) * ((2 * k).factorial : ℝ)
        ≤ (n : ℝ) ^ (2 * k) * K * ((2 * k).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hfac_pos.le
      _ = K * (∏ d ∈ D, (d : ℝ) ^ 2)⁻¹ *
          (((2 * k).factorial : ℝ) * (∏ d ∈ D, (d : ℝ) ^ 2) * (n : ℝ) ^ (2 * k)) := by
          field_simp [hprod_ne]
  have htail_lt :
      ∑ D ∈ (Finset.Icc 1 n).powersetCard k \ (Finset.Icc 1 M).powersetCard k,
        (W D n : ℝ) * ((2 * k).factorial : ℝ) / (n : ℝ) ^ (2 * k) < ε / 2 := by
    calc _ ≤ K * (e n - e M) := htail_high
      _ ≤ K * (L - e M) := mul_le_mul_of_nonneg_left (sub_le_sub_right (he_le_L n) _) hKpos.le
      _ < ε / 2 := htail_eps
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end A385001Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a385001.main := by
  intro k hk
  have hv_ne : ∀ᶠ n : ℕ in Filter.atTop,
      Real.pi ^ (2 * k) * (n : ℝ) ^ (2 * k) /
        (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv_ne]
  have hL_pos : 0 < Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hL_ne : Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ) ≠ 0 := hL_pos.ne'
  have hdiv := (A385001Proof.tendsto_scaled_sum hk).div_const
    (Real.pi ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
  rw [div_self hL_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Pi.div_apply]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hf1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hnR, hpi, hf1, hf2]
