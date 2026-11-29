import OMAReductions.R_Erdos208_erdos_208_parts_ii_R1
import Mathlib

-- READY step Erdos208.erdos_208.parts.ii.R1.H1 | PR 74700 | by LB1 (claude-code, claude-opus-5-5)

open Filter Real

namespace LB1e208

theorem sqf_inf : {n : ℕ | Squarefree n}.Infinite := by
  refine Set.Infinite.mono (fun p hp => ?_) Nat.infinite_setOf_prime
  exact (Nat.prime_iff.mp hp).squarefree

theorem next_le (n y : ℕ) (hy : Squarefree y) (hlt : Erdos208.erdos208.s n < y) :
    Erdos208.erdos208.s (n + 1) ≤ y := by
  have hinf := sqf_inf
  unfold Erdos208.erdos208.s at *
  have h1 : Nat.count Squarefree (Nat.nth Squarefree n) = n := Nat.count_nth_of_infinite hinf n
  have h2 : Nat.count Squarefree (Nat.nth Squarefree n) < Nat.count Squarefree y :=
    Nat.count_strict_mono (Nat.nth_mem_of_infinite hinf n) hlt
  have h3 : Nat.nth Squarefree (Nat.count Squarefree y) = y := Nat.nth_count hy
  calc Nat.nth Squarefree (n + 1) ≤ Nat.nth Squarefree (Nat.count Squarefree y) :=
        Nat.nth_monotone hinf (by omega)
    _ = y := h3

theorem id_le (n : ℕ) : n ≤ Erdos208.erdos208.s n := by
  unfold Erdos208.erdos208.s
  exact (Nat.nth_strictMono sqf_inf).id_le n

end LB1e208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R1.H1 := by
  intro h
  have hN : ∀ k : ℕ, ∀ hk : 1 ≤ k, ∀ x : ℕ, (if h1 : 1 ≤ k then Classical.choose (h k h1) else 0) ≤ x →
      ∃ y : ℕ, x < y ∧ Squarefree y ∧
      ((y - x : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (x : ℝ) / log (log (x : ℝ)) := by
    intro k hk x hx
    rw [dif_pos hk] at hx
    exact Classical.choose_spec (h k hk) x hx
  obtain ⟨M, hNM, hMdef⟩ : ∃ M : ℕ → ℕ,
      (∀ k, (if h1 : 1 ≤ k then Classical.choose (h k h1) else 0) ≤ M k) ∧
      M = fun k => ∑ j ∈ Finset.range (k + 1), (if h1 : 1 ≤ j then Classical.choose (h j h1) else 0) :=
    ⟨fun k => ∑ j ∈ Finset.range (k + 1), (if h1 : 1 ≤ j then Classical.choose (h j h1) else 0),
      fun k => Finset.single_le_sum (f := fun j => if h1 : 1 ≤ j then Classical.choose (h j h1) else 0)
        (fun j _ => Nat.zero_le _) (Finset.self_mem_range_succ k), rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ → ℕ,
      kk = fun n => Nat.findGreatest (fun k => M k ≤ Erdos208.erdos208.s n) n := ⟨_, rfl⟩
  refine ⟨fun n => 1 / (kk n : ℝ), ?_, ?_⟩
  · have ht : Tendsto (fun n => 1 / (kk n : ℝ)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
      refine ⟨max K (M K), fun n hn => ?_⟩
      have hsn := LB1e208.id_le n
      have hKn : K ≤ kk n := by
        rw [hkk]
        exact Nat.le_findGreatest (le_of_max_le_left hn) (by have := le_of_max_le_right hn; omega)
      have hKn' : (K : ℝ) ≤ kk n := by exact_mod_cast hKn
      have hkpos : (0 : ℝ) < kk n := lt_of_lt_of_le hKpos hKn'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc 1 / (kk n : ℝ) ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hKpos hKn'
        _ < ε := by
          rw [div_lt_iff₀ hKpos]
          rw [div_lt_iff₀ hε] at hK
          linarith
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr ht
  · rw [Filter.eventually_atTop]
    refine ⟨max 1 (M 1), fun n hn => ?_⟩
    have hsn := LB1e208.id_le n
    have hP1 : M 1 ≤ Erdos208.erdos208.s n := by
      have := le_of_max_le_right hn
      omega
    have hk1 : 1 ≤ kk n := by
      rw [hkk]
      exact Nat.le_findGreatest (le_of_max_le_left hn) hP1
    have hspec : M (kk n) ≤ Erdos208.erdos208.s n := by
      rw [hkk]
      exact Nat.findGreatest_spec (P := fun k => M k ≤ Erdos208.erdos208.s n)
        (le_of_max_le_left hn) hP1
    obtain ⟨y, hxy, hy, hb⟩ :=
      hN (kk n) hk1 (Erdos208.erdos208.s n) (le_trans (hNM _) hspec)
    have hle := LB1e208.next_le n y hy hxy
    have hcast : ((y - Erdos208.erdos208.s n : ℕ) : ℝ) = (y : ℝ) - Erdos208.erdos208.s n := by
      rw [Nat.cast_sub hxy.le]
    have hle' : (Erdos208.erdos208.s (n + 1) : ℝ) ≤ y := by exact_mod_cast hle
    calc (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n
        ≤ (y : ℝ) - Erdos208.erdos208.s n := by linarith
      _ = ((y - Erdos208.erdos208.s n : ℕ) : ℝ) := hcast.symm
      _ ≤ _ := hb
