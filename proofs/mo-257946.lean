import OMAStatements.S_mo_257946
import Mathlib

open scoped BigOperators
open OMA.S_mo_257946

theorem OMA.solution : type_of% @OMA.S_mo_257946.main := by
  intro m g s modulus hs hOdd
  let bound := 6 * (m.natAbs + 1) * 2 ^ g * s + 1
  let modulus' := max modulus bound
  have hboundOdd : Odd bound := by
    refine ⟨3 * (m.natAbs + 1) * 2 ^ g * s, ?_⟩
    dsimp [bound]
    ring
  have hOdd' : Odd modulus' := by
    rcases le_total modulus bound with h | h
    · simpa [modulus', max_eq_right h] using hboundOdd
    · simpa [modulus', max_eq_left h] using hOdd
  refine ⟨modulus', hOdd', le_max_left _ _, le_rfl, ?_⟩
  have hmod : 0 < (modulus' : ℝ) := by
    exact_mod_cast hOdd'.pos
  have hm : |(m : ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hlarge : 6 * (|(m : ℝ)| + 1) * (2 : ℝ) ^ g * s < modulus' := by
    rw [hm]
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self (6 * (m.natAbs + 1) * 2 ^ g * s))
      (le_max_right modulus bound)
  have hcos (k : ℕ) (hk : k ∈ Finset.Icc 1 s) :
      (1 : ℝ) / 2 < Real.cos (2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / modulus')) := by
    let x : ℝ := 2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / modulus')
    have hks : (k : ℝ) ≤ s := by
      exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hbnd : 6 * |(m : ℝ)| * (2 : ℝ) ^ g * k < modulus' := by
      calc
        _ ≤ 6 * (|(m : ℝ)| + 1) * (2 : ℝ) ^ g * s := by gcongr; linarith
        _ < _ := hlarge
    have hx : |x| < Real.pi / 3 := by
      have hd : |(m : ℝ)| * (2 : ℝ) ^ g * k / modulus' < 1 / 6 := by
        apply (div_lt_iff₀ hmod).2
        linarith
      dsimp [x]
      simp only [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
        abs_of_pos Real.pi_pos, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ g),
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)), abs_of_pos hmod]
      linarith [mul_lt_mul_of_pos_left hd Real.pi_pos]
    have hπ : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hax : |x| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨abs_nonneg _, hx.le.trans hπ.2⟩
    have h := Real.strictAntiOn_cos hax hπ hx
    rwa [Real.cos_pi_div_three, Real.cos_abs] at h
  have hsum :
      (∑ _k ∈ Finset.Icc 1 s, (1 : ℝ) / 2) <
        ∑ k ∈ Finset.Icc 1 s,
          Real.cos (2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / modulus')) :=
    Finset.sum_lt_sum_of_nonempty
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs⟩⟩ hcos
  have hre :
      (coefficient m g s modulus').re =
        ∑ k ∈ Finset.Icc 1 s,
          Real.cos (2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / modulus')) := by
    rw [coefficient, ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  calc
    (s : ℝ) / 2 = ∑ _k ∈ Finset.Icc 1 s, (1 : ℝ) / 2 := by
      simp [Nat.card_Icc, div_eq_mul_inv]
    _ < (coefficient m g s modulus').re := by simpa only [hre] using hsum
    _ ≤ ‖coefficient m g s modulus'‖ := Complex.re_le_norm _
