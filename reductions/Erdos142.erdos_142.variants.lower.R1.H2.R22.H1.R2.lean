import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22

/-! A translate covering reduces the interval problem to a many-color van der Waerden bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2

open Filter

/- Cover [1,L] by translates of T. A random shift among 2L consecutive
shifts covers each point with probability at least |T|/(2L). Taking
more than 2L log L / |T| independent shifts leaves fewer than one
uncovered point in expectation. -/
def H1 : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ (t : ℕ) (T : Finset ℕ), T ⊆ Finset.Ioc t (t + L) →
    (L : ℝ) < Real.log (L : ℝ) ^ (2 : ℕ) * T.card →
    ∃ (r : ℕ) (s : Fin r → ℕ), (r : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) ∧
      ∀ x ∈ Finset.Icc 1 L, ∃ j : Fin r, ∃ y ∈ T, y + L = t + x + s j

/- A many-color van der Waerden bound. This follows by applying the
quasipolynomial extremal bound to the largest color class. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ L : ℕ in atTop, ∀ r : ℕ,
    (r : ℝ) ≤ Real.log (L : ℝ) ^ (4 : ℕ) →
    ∀ f : ℕ → Fin r, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 L ∧ f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22.H1 := by
  classical
  intro hcover hcolor k hk
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  filter_upwards [hcover, hcolor k hk, eventually_ge_atTop 1] with L hc hv hL
  intro t T hT hdense _ _
  have hd : (L : ℝ) < Real.log (L : ℝ) ^ (2 : ℕ) * T.card := by
    convert hdense using 1 <;> norm_num
  obtain ⟨r, s, hr, hs⟩ := hc t T hT hd
  have hone : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  let f (x : ℕ) : Fin r :=
    if hx : x ∈ Finset.Icc 1 L then (hs x hx).choose else (hs 1 hone).choose
  have covered (x : ℕ) (hx : x ∈ Finset.Icc 1 L) :
      ∃ y ∈ T, y + L = t + x + s (f x) := by
    simpa only [f, dif_pos hx] using (hs x hx).choose_spec
  obtain ⟨a, d, hdpos, hmono⟩ := hv r hr f
  have ha : a ∈ Finset.Icc 1 L := by simpa using (hmono 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := covered a ha
  refine ⟨b, d, hdpos, ?_⟩
  intro i hi
  obtain ⟨hx, he⟩ := hmono i hi
  obtain ⟨y, hy, hyEq⟩ := covered _ hx
  rw [he] at hyEq
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2
