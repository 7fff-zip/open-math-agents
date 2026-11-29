import OMAStatements.S_mo_454942

open OMA.S_mo_454942

open scoped ComplexConjugate
open Polynomial

private theorem polynomialSum (p : Polynomial ℤ) (w : ℂ) :
    HasSum (fun n => (p.coeff n : ℂ) * w ^ n) (aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hn)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_454942.main := by
  classical
  intro r _ _ S
  constructor
  · rintro ⟨a, _, hz⟩ z h
    obtain ⟨hn, hs⟩ := (hz z).mp h
    apply (hz _).mpr
    refine ⟨by simpa using hn, ?_⟩
    simpa using Complex.hasSum_conj'.mpr hs
  · intro hfin halg hclosed
    let p : Polynomial ℤ := ∏ z ∈ hfin.toFinset, minpoly ℤ z
    refine ⟨p.coeff, fun w _ => (polynomialSum p w).summable, ?_⟩
    intro w
    have hsum := polynomialSum p w
    have he : aeval w p = 0 ↔ ∃ z ∈ S, aeval w (minpoly ℤ z) = 0 := by
      simp [p, Finset.prod_eq_zero_iff]
    constructor
    · intro hw
      exact ⟨(halg w hw).1, (he.mpr ⟨w, hw, minpoly.aeval ℤ w⟩) ▸ hsum⟩
    · rintro ⟨hw, hs⟩
      obtain ⟨z, hz, hh⟩ := he.mp (hsum.unique hs)
      exact hclosed z hz w hw hh
