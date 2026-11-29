import OMAStatements.S_mo_432151
import Mathlib

open OMA.S_mo_432151
open MvPolynomial

private noncomputable def quo : MvPolynomial ℕ ℝ →+* Coefficients :=
  Ideal.Quotient.mk squaredVariables

private noncomputable def augmentation : Coefficients →+* ℝ :=
  Ideal.Quotient.lift squaredVariables constantCoeff (by
    intro p hp
    have h : squaredVariables ≤ RingHom.ker constantCoeff := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change constantCoeff ((X i : MvPolynomial ℕ ℝ) ^ 2) = 0
      simp
    exact h hp)

private theorem variable_nilpotent (i : ℕ) : IsNilpotent (quo (X i)) := by
  refine ⟨2, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

private theorem scalar_and_nilpotent (p : MvPolynomial ℕ ℝ) :
    ∃ (c : ℝ) (x : Coefficients), IsNilpotent x ∧ quo p = quo (C c) + x := by
  refine MvPolynomial.induction_on
    (motive := fun q => ∃ (c : ℝ) (x : Coefficients),
      IsNilpotent x ∧ quo q = quo (C c) + x) p ?_ ?_ ?_
  · intro c
    exact ⟨c, 0, ⟨1, by simp⟩, by simp⟩
  · rintro p q ⟨c, x, hx, hpx⟩ ⟨d, y, hy, hqy⟩
    refine ⟨c + d, x + y, (Commute.all _ _).isNilpotent_add hx hy, ?_⟩
    simp only [map_add, hpx, hqy]
    abel
  · intro p i _
    refine ⟨0, quo p * quo (X i),
      (Commute.all _ _).isNilpotent_mul_left (variable_nilpotent i), ?_⟩
    simp

private theorem sq_add_one_unit (x : Coefficients) : IsUnit (x ^ 2 + 1) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := squaredVariables) x
  obtain ⟨c, d, hd, hx⟩ := scalar_and_nilpotent p
  change IsUnit (quo p ^ 2 + 1)
  have hu0 : IsUnit (c ^ 2 + 1) := isUnit_iff_ne_zero.mpr (by positivity)
  have hu : IsUnit (quo (C (c ^ 2 + 1))) := hu0.map (quo.comp C)
  have hn : IsNilpotent (d * (2 * quo (C c) + d)) :=
    (Commute.all _ _).isNilpotent_mul_right hd
  convert hn.isUnit_add_left_of_commute hu (Commute.all _ _) using 1
  simp only [hx, map_add, map_pow, map_one]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432151.main) := by
  intro h
  let x : MvPolynomial (Fin 1) Coefficients := X 0
  let p : MvPolynomial (Fin 1) Coefficients := x * (x ^ 2 + 1)
  have hmem := h 1 1 (fun _ => p) x (fun _ => by simp [p, x]) (by
    intro s hz
    have he : eval s x * ((eval s x) ^ 2 + 1) = 0 := by simpa [p] using hz 0
    have hu := sq_add_one_unit (eval s x)
    calc
      eval s x = eval s x * (((eval s x) ^ 2 + 1) * ↑hu.unit⁻¹) := by
        rw [hu.mul_val_inv, mul_one]
      _ = 0 := by rw [← mul_assoc, he, zero_mul])
  let atI : MvPolynomial (Fin 1) Coefficients →+* ℂ :=
    eval₂Hom (Complex.ofRealHom.comp augmentation) (fun _ => Complex.I)
  have hz : Ideal.span (Set.range (fun _ : Fin 1 => p)) ≤ RingHom.ker atI := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change atI p = 0
    simp [atI, p, x, Complex.I_sq]
  have he : atI x = 0 := hz hmem
  exact Complex.I_ne_zero (by simpa [atI, x] using he)
