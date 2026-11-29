import OMAStatements.S_mo_279531

open MeasureTheory ProbabilityTheory OMA.S_mo_279531

private theorem coordinate_mgf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {c : NNReal} {X : Ω → Fin n → ℝ}
    (hX : DirectionalMGF μ c X) (i : Fin n) :
    HasSubgaussianMGF (fun ω => X ω i) c μ := by
  have norm_single : (∑ j : Fin n, ‖(Pi.single i 1 : Fin n → ℝ) j‖₊ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  simpa only [single_dotProduct, one_mul, norm_single, mul_one] using hX (Pi.single i 1)

private theorem absolute_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} {c : NNReal} (hZ : HasSubgaussianMGF Z c μ)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s < |Z ω|} ≤ 2 * Real.exp (-s ^ 2 / (2 * (c : ℝ))) := by
  calc
    _ ≤ μ.real ({ω | s ≤ Z ω} ∪ {ω | s ≤ -Z ω}) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro ω hω
      have h : ¬ |Z ω| ≤ s := not_le.mpr hω
      rw [abs_le, not_and_or] at h
      rcases h with h | h
      · exact Or.inr (show s ≤ -Z ω by linarith only [lt_of_not_ge h])
      · exact Or.inl (le_of_lt (lt_of_not_ge h))
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by
      simpa only [Pi.neg_apply, two_mul] using
        add_le_add (hZ.measure_ge_le hs) (hZ.neg.measure_ge_le hs)

theorem OMA.solution : type_of% @OMA.S_mo_279531.main := by
  intro Ω _ μ _ n c X Y hX hY t ht
  apply le_min measureReal_le_one
  by_cases hn : n = 0
  · subst n
    simp [dotProduct, not_lt.mpr ht]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let s := Real.sqrt (t / n)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = t / n := Real.sq_sqrt (by positivity)
  let bad (Z : Ω → Fin n → ℝ) (i : Fin n) := {ω | s < |Z ω i|}
  have union_bound (Z : Ω → Fin n → ℝ) (hZ : DirectionalMGF μ c Z) :
      μ.real (⋃ i, bad Z i) ≤ n * (2 * Real.exp (-s ^ 2 / (2 * (c : ℝ)))) := by
    calc
      _ ≤ ∑ i, μ.real (bad Z i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, 2 * Real.exp (-s ^ 2 / (2 * (c : ℝ))) :=
        Finset.sum_le_sum fun i _ => absolute_tail (coordinate_mgf hZ i) hs
      _ = _ := by simp
  have contain : {ω | t < |X ω ⬝ᵥ Y ω|} ⊆ (⋃ i, bad X i) ∪ (⋃ i, bad Y i) := by
    intro ω htω
    by_contra ht_union
    have hux : ∀ i, |X ω i| ≤ s := by simpa [bad, not_lt] using (not_or.mp ht_union).1
    have huy : ∀ i, |Y ω i| ≤ s := by simpa [bad, not_lt] using (not_or.mp ht_union).2
    have hb : |X ω ⬝ᵥ Y ω| ≤ t := by
      unfold dotProduct
      calc
        _ ≤ ∑ i, |X ω i * Y ω i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, s ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, pow_two]
          exact mul_le_mul (hux i) (huy i) (abs_nonneg _) hs
        _ = t := by simp [Finset.sum_const, hs2, mul_div_cancel₀, hn']
    exact (not_lt.mpr hb) htω
  calc
    _ ≤ μ.real ((⋃ i, bad X i) ∪ (⋃ i, bad Y i)) := measureReal_mono contain
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (union_bound X hX) (union_bound Y hY)
    _ = _ := by
      have he : -(t / n) / (2 * (c : ℝ)) = -t / (2 * n * (c : ℝ)) := by
        rw [neg_div, div_div]
        ring
      rw [hs2, he]
      ring
