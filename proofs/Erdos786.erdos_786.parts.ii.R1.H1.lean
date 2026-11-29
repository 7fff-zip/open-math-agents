import OMAReductions.R_Erdos786_erdos_786_parts_ii_R1
import Mathlib

-- READY step Erdos786.erdos_786.parts.ii.R1.H1 | PR 77526 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e786
open Filter Asymptotics Erdos786

theorem mulcard_of_disjoint (A : Finset ℕ) (hpos : ∀ x ∈ A, 1 ≤ x)
    (hd : ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id →
      a.card = b.card) :
    Erdos786.Set.IsMulCardSet (A : Set ℕ) := by
  intro a b ha hb hab
  have ha' : a ⊆ A := Finset.coe_subset.1 ha
  have hb' : b ⊆ A := Finset.coe_subset.1 hb
  have hdisj : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx2).1
  have hpa : (a ∩ b).prod id * (a \ b).prod id = a.prod id :=
    Finset.prod_inter_mul_prod_sdiff a b id
  have hpb : (a ∩ b).prod id * (b \ a).prod id = b.prod id := by
    rw [Finset.inter_comm]
    exact Finset.prod_inter_mul_prod_sdiff b a id
  have hP : 0 < (a ∩ b).prod id := by
    apply Finset.prod_pos
    intro x hx
    exact hpos x (ha' (Finset.mem_inter.1 hx).1)
  have heq : (a \ b).prod id = (b \ a).prod id := by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [hpa, hpb]
    exact hab
  have hcd := hd (a \ b) (b \ a) (fun x hx => ha' (Finset.mem_sdiff.1 hx).1)
    (fun x hx => hb' (Finset.mem_sdiff.1 hx).1) hdisj heq
  have h1 := Finset.card_sdiff_add_card_inter a b
  have h2 := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm] at h2
  omega

theorem bridge : (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧ (k - 1) * N ≤ k * A.card ∧ ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card) → ∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)), ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧ (A N).IsMulCardSet := by
  intro H
  choose! N₀ hN₀ using H
  choose! Af hAf using hN₀
  classical
  obtain ⟨kk, hkk0, hkkle⟩ : ∃ kk : ℕ → ℕ, (∀ N, kk N ≠ 0 → N₀ (kk N) ≤ N) ∧
      (∀ N K, K ≤ N → N₀ K ≤ N → K ≤ kk N) :=
    ⟨fun N => Nat.findGreatest (fun k => N₀ k ≤ N) N,
      fun N h => Nat.findGreatest_of_ne_zero (P := fun k => N₀ k ≤ N) (n := N) rfl h,
      fun N K hKN hK => Nat.le_findGreatest hKN hK⟩
  refine ⟨fun N => if kk N = 0 then ∅ else ((Af (kk N) N : Finset ℕ) : Set ℕ),
    fun N => if kk N = 0 then 1 else 1 / (kk N : ℝ), ?_, ?_⟩
  · apply (Asymptotics.isLittleO_one_iff ℝ).mpr
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
    have hK1 : 1 ≤ K := by exact_mod_cast hKpos
    have hKε : 1 / (K : ℝ) < ε := by
      rw [div_lt_iff₀ hKpos]
      have := (div_lt_iff₀ hε).1 hK
      linarith
    refine ⟨max K (N₀ K), fun N hN => ?_⟩
    have hKk : K ≤ kk N := hkkle N K (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_right _ _) hN)
    have hk0 : kk N ≠ 0 := by omega
    show dist (if kk N = 0 then (1 : ℝ) else 1 / (kk N : ℝ)) 0 < ε
    rw [if_neg hk0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle : 1 / ((kk N : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
      one_div_le_one_div_of_le hKpos (by exact_mod_cast hKk)
    exact lt_of_le_of_lt hle hKε
  · intro N
    by_cases h0 : kk N = 0
    · simp only [if_pos h0]
      refine ⟨Set.empty_subset _, ?_, ?_⟩
      · simp
      · intro a b ha hb _
        have ha0 : a = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 ha)
        have hb0 : b = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hb)
        rw [ha0, hb0]
    · simp only [if_neg h0]
      have hk1 : 1 ≤ kk N := Nat.one_le_iff_ne_zero.2 h0
      obtain ⟨hr, hc, hd⟩ := hAf (kk N) hk1 N (hkk0 N h0)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact Set.mem_Icc.2 (hr x (Finset.mem_coe.1 hx))
      · rw [Set.ncard_coe_finset]
        have hkpos : (0 : ℝ) < (kk N : ℝ) := by exact_mod_cast hk1
        have hc' : (((kk N - 1 : ℕ) : ℝ)) * (N : ℝ) ≤ (kk N : ℝ) * ((Af (kk N) N).card : ℝ) := by
          exact_mod_cast hc
        rw [Nat.cast_sub hk1, Nat.cast_one] at hc'
        have hrew : (1 - 1 / (kk N : ℝ)) * (N : ℝ) = ((kk N : ℝ) - 1) * N / (kk N : ℝ) := by
          field_simp
        rw [hrew, div_le_iff₀ hkpos]
        linarith
      · exact mulcard_of_disjoint _ (fun x hx => (hr x hx).1) hd

end LB1e786

theorem OMA.solution : OMA.R_Erdos786_erdos_786_parts_ii_R1.H1 := LB1e786.bridge
