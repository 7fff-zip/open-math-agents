import OMAReductions.R_Erdos1139_erdos_1139_R1
import Mathlib

-- READY step Erdos1139.erdos_1139.R1.H1 | PR 77353 | by LD (claude-code, claude-opus-5-5)

open Nat Filter
open scoped ArithmeticFunction.Omega
open scoped Topology

namespace LD1139

open Filter
open scoped ArithmeticFunction.Omega

theorem log_le_natlog (x : ℕ) (hk : 3 ≤ Nat.log 2 x) :
    Real.log ((x : ℝ) + 1) ≤ (Nat.log 2 x : ℝ) := by
  have hx0 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have h1 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have h1' : x + 1 ≤ 2 ^ (Nat.log 2 x + 1) := h1
  have h2 : (x : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast h1'
  have h3 := Real.log_le_log hx0 h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_lt_d9
  have h5 : (3 : ℝ) ≤ (Nat.log 2 x : ℝ) := by exact_mod_cast hk
  push_cast at h3
  nlinarith

theorem solution : OMA.R_Erdos1139_erdos_1139_R1.H1 := by
  intro hyp
  set u : ℕ → ℕ := Nat.nth (fun n ↦ 0 < n ∧ Ω n ≤ 2) with hu
  have hinf : (Set.ofPred (fun n : ℕ ↦ 0 < n ∧ Ω n ≤ 2)).Infinite := by
    apply Set.Infinite.mono _ Nat.infinite_setOf_prime
    intro p hp
    have hp' : p.Prime := hp
    show 0 < p ∧ Ω p ≤ 2
    exact ⟨hp'.pos, by rw [ArithmeticFunction.cardFactors_apply_prime hp']; norm_num⟩
  have hmono : StrictMono u := by rw [hu]; exact Nat.nth_strictMono hinf
  have hmem : ∀ k, 0 < u k ∧ Ω (u k) ≤ 2 := by
    intro k; rw [hu]; exact Nat.nth_mem_of_infinite hinf k
  have key : ∀ B : ℝ, ∃ᶠ k in atTop,
      B ≤ ((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log ((k : ℝ) + 1) := by
    intro B
    rw [Filter.frequently_atTop]
    intro K0
    obtain ⟨M, hM⟩ := exists_nat_ge B
    set K1 := max K0 1 with hK1
    obtain ⟨a, L, hNa, hML, hrun⟩ := hyp M (max (u K1) (2 ^ 3))
    have ha8 : 2 ^ 3 ≤ a := le_trans (le_max_right _ _) hNa
    have huK1 : u K1 ≤ a := le_trans (le_max_left _ _) hNa
    have hlog3 : 3 ≤ Nat.log 2 a := by
      have h1 : Nat.log 2 (2 ^ 3) ≤ Nat.log 2 a := Nat.log_mono_right ha8
      rwa [Nat.log_pow (by norm_num)] at h1
    set c := Nat.count (fun n ↦ 0 < n ∧ Ω n ≤ 2) (a + 1) with hc
    have hK1c : K1 < c := by
      rw [hc, Nat.lt_nth_iff_count_lt hinf]
      rw [← hu]
      omega
    have hk1 : 1 ≤ c - 1 := by
      have : 1 ≤ K1 := le_max_right _ _
      omega
    have hkK0 : K0 ≤ c - 1 := by
      have : K0 ≤ K1 := le_max_left _ _
      omega
    refine ⟨c - 1, hkK0, ?_⟩
    have hlow : u (c - 1) < a + 1 := by
      have h := (Nat.lt_nth_iff_count_lt hinf (a := c - 1) (b := a + 1)).1 (by omega)
      rw [← hu] at h
      exact h
    have hc1 : c - 1 + 1 = c := by omega
    have hhigh : a + 1 ≤ u (c - 1 + 1) := by
      rw [hc1]
      have h := (Nat.count_le_iff_le_nth hinf (a := a + 1) (b := c)).1 (le_refl _)
      rw [← hu] at h
      exact h
    have hbig : a + L < u (c - 1 + 1) := by
      by_contra hcon
      push_neg at hcon
      have hj := hrun (u (c - 1 + 1) - a) (by omega) (by omega)
      have e : a + (u (c - 1 + 1) - a) = u (c - 1 + 1) := by omega
      rw [e] at hj
      have := (hmem (c - 1 + 1)).2
      omega
    have hkle : c - 1 ≤ a :=
      Nat.le_of_lt_succ (lt_of_le_of_lt (hmono.id_le (c - 1)) hlow)
    have hgap : ((L : ℝ) + 1) ≤ (u (c - 1 + 1) : ℝ) - (u (c - 1) : ℝ) := by
      have h1 : a + L + 1 ≤ u (c - 1 + 1) := hbig
      have h2 : u (c - 1) ≤ a := by omega
      have h1' : ((a : ℝ) + L + 1) ≤ (u (c - 1 + 1) : ℝ) := by exact_mod_cast h1
      have h2' : (u (c - 1) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
      linarith
    have hlogpos : 0 < Real.log (((c - 1 : ℕ) : ℝ) + 1) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      linarith
    have hlogle : Real.log (((c - 1 : ℕ) : ℝ) + 1) ≤ Real.log ((a : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      have : ((c - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hkle
      linarith
    have hla := log_le_natlog a hlog3
    have hMR : (M : ℝ) * (Nat.log 2 a : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rw [le_div_iff₀ hlogpos]
    have hstep : (M : ℝ) * Real.log (((c - 1 : ℕ) : ℝ) + 1) ≤ (L : ℝ) := by
      calc (M : ℝ) * Real.log (((c - 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) * Real.log ((a : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlogle hM0
        _ ≤ (M : ℝ) * (Nat.log 2 a : ℝ) := mul_le_mul_of_nonneg_left hla hM0
        _ ≤ (L : ℝ) := hMR
    nlinarith
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hfreq : ∃ᶠ k in atTop, (((y + 1 : ℝ)) : EReal) ≤
      ((((u (k + 1) : ℝ) : EReal) - ((u k : ℝ) : EReal)) / ((Real.log ((k : ℝ) + 1) : ℝ) : EReal)) := by
    apply (key (y + 1)).mono
    intro k hk
    rw [← EReal.coe_sub, ← EReal.coe_div]
    exact_mod_cast hk
  calc (y : EReal) < ((y + 1 : ℝ) : EReal) := by exact_mod_cast (by linarith : y < y + 1)
    _ ≤ _ := Filter.le_limsup_of_frequently_le' hfreq

end LD1139

theorem OMA.solution : OMA.R_Erdos1139_erdos_1139_R1.H1 := LD1139.solution
