import OMAReductions.R_Green21_green_21_R1

-- Step Green21.green_21.R1.H1: hypothesis H1 of reduction Green21.green_21.R1
-- Credit: @dogaozden

open Green21

/-- A colouring with no monochromatic solution bounds `minColours`. -/
lemma OMA.G21H1.minColours_le {k : ℕ} (a : Fin k → ℤ) (r : ℕ) (col : ℕ → Fin r)
    (h : ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) →
      ∑ i, a i * x i ≠ 0) :
    minColours a ≤ r := by
  unfold minColours
  exact Nat.sInf_le ⟨col, h⟩

/-- Two variables with coefficients of different absolute values: colour `n` by the parity of
`v_ℓ(n) / e`, where `e > 0` is the difference of the `ℓ`-adic exponents of the coefficients. -/
lemma OMA.G21H1.two_var (a : Fin 2 → ℤ) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (hne : (a 0).natAbs ≠ (a 1).natAbs) : minColours a ≤ 2 := by
  set A := (a 0).natAbs with hA
  set B := (a 1).natAbs with hB
  have hA0 : A ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have hB0 : B ≠ 0 := Int.natAbs_ne_zero.mpr h1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, A.factorization ℓ ≠ B.factorization ℓ := by
    by_contra hcon
    push_neg at hcon
    exact hne (Nat.eq_of_factorization_eq hA0 hB0 hcon)
  set e := max (A.factorization ℓ) (B.factorization ℓ) - min (A.factorization ℓ) (B.factorization ℓ)
    with he
  have hepos : 0 < e := by
    rcases lt_or_gt_of_ne hℓ with h | h
    · simp only [he, max_eq_right h.le, min_eq_left h.le]; omega
    · simp only [he, max_eq_left h.le, min_eq_right h.le]; omega
  refine OMA.G21H1.minColours_le a 2
    (fun n => (⟨(n.factorization ℓ / e) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) ?_
  intro x hx hc hsum
  have hcol := congrArg Fin.val (hc 0 1)
  simp only at hcol
  rw [Fin.sum_univ_two] at hsum
  have hx0 : x 0 ≠ 0 := (hx 0).ne'
  have hx1 : x 1 ≠ 0 := (hx 1).ne'
  have heq : A * x 0 = B * x 1 := by
    have h' : a 0 * (x 0 : ℤ) = -(a 1 * (x 1 : ℤ)) := by linarith
    have h'' := congrArg Int.natAbs h'
    simpa [Int.natAbs_mul, Int.natAbs_neg, hA, hB] using h''
  have hv := congrArg (fun m => m.factorization ℓ) heq
  simp only [Nat.factorization_mul hA0 hx0, Nat.factorization_mul hB0 hx1,
    Finsupp.add_apply] at hv
  rcases lt_or_gt_of_ne hℓ with h | h
  · have he' : e = B.factorization ℓ - A.factorization ℓ := by
      simp only [he, max_eq_right h.le, min_eq_left h.le]
    have hx0v : (x 0).factorization ℓ = (x 1).factorization ℓ + e := by omega
    rw [hx0v, Nat.add_div_right _ hepos] at hcol
    omega
  · have he' : e = A.factorization ℓ - B.factorization ℓ := by
      simp only [he, max_eq_left h.le, min_eq_right h.le]
    have hx1v : (x 1).factorization ℓ = (x 0).factorization ℓ + e := by omega
    rw [hx1v, Nat.add_div_right _ hepos] at hcol
    omega

theorem OMA.solution : OMA.R_Green21_green_21_R1.H1 := by
  intro k a hk ha
  have hnz : ∀ i, a i ≠ 0 := fun i hi => ha ⟨{i}, Finset.singleton_nonempty i, by simpa using hi⟩
  obtain _ | _ | _ | k := k
  · -- no variables: `minColours` takes its junk value 0
    rw [Green21.minColours_eq_zero a]
    norm_num
  · -- one variable: `a x = 0` has no positive solution
    refine (OMA.G21H1.minColours_le a 1 (fun _ => 0) ?_).trans (by norm_num)
    intro x hx _ hsum
    rw [Fin.sum_univ_one] at hsum
    rcases mul_eq_zero.mp hsum with h | h
    · exact hnz 0 h
    · have := hx 0
      omega
  · -- two variables
    have hsum2 : a 0 + a 1 ≠ 0 := by
      intro h
      exact ha ⟨Finset.univ, Finset.univ_nonempty, by rw [Fin.sum_univ_two]; exact h⟩
    by_cases habs : (a 0).natAbs = (a 1).natAbs
    · -- equal absolute values force equal coefficients, so there is no positive solution
      have hsame : a 0 = a 1 := by
        rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
        · exact h
        · exact absurd (by rw [h]; ring) hsum2
      refine (OMA.G21H1.minColours_le a 1 (fun _ => 0) ?_).trans (by norm_num)
      intro x hx _ hsum
      rw [Fin.sum_univ_two, ← hsame] at hsum
      have h0 := hx 0
      have h1 := hx 1
      have hpos : (0 : ℤ) < (x 0 : ℤ) + (x 1 : ℤ) := by positivity
      have : a 0 * ((x 0 : ℤ) + (x 1 : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hnz 0 h
      · linarith
    · exact OMA.G21H1.two_var a (hnz 0) (hnz 1) habs
  · omega
