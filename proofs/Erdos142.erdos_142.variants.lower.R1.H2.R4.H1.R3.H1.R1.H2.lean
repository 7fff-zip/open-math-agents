import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1
import Mathlib

/-!
# Shifting an interval into a dense set

Step H2 of reduction R1.H2.R4.H1.R3.H1.R1 of Erdős 142 (reduction by @bennybuoy): if
B ⊆ (t, t + N] with N ≤ t, N ≤ 4^s and 4 (s + 1) N ≤ m |B|, then there are m shifts and an
assignment of a shift to every x < N that moves x into B. The standard greedy covering lemma.

Proof. Put A = B - t ⊆ [1, N]. Each x in a set U ⊆ [1, N] and a in A determine one shift
a + N - x < 2N, so some shift moves at least |U| |A| / (2N) points of U into A + N (`avg`),
and m greedy shifts leave at most N (1 - |A|/(2N))^m ≤ N exp(-2 (s + 1)) ≤ exp(-2) < 1 points
(`greedy`, `ncover`). So every point of [1, N] is moved into A + N, which after translating
back says that every x < N is moved into B.
-/

namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.subset_empty.mp
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ Finset.range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := Finset.mem_Icc.mp (hU hxU)
        rw [← Finset.card_filter]
        apply Finset.card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := Finset.mem_Icc.mp (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [Finset.sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ Finset.range (2 * N), U.card * A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact Finset.filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [Finset.mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := Finset.card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- If B lies in (t, t + N], N ≤ 4^s and m |B| ≥ 4 (s + 1) N, then m shifts move every x < N
into B. -/
theorem ncover (N t s m : ℕ) (hN : 0 < N) (hNt : N ≤ t) (hNs : N ≤ 4 ^ s) (B : Set ℕ)
    (hB : B ⊆ Set.Ioc t (t + N)) (hm : 4 * (s + 1) * N ≤ m * B.ncard) :
    ∃ (shift : Fin m → ℕ) (color : ℕ → Fin m), ∀ x < N, x + shift (color x) ∈ B := by
  classical
  have hfin : B.Finite := (Set.finite_Ioc t (t + N)).subset hB
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Finset ℕ, Bf = hfin.toFinset := ⟨_, rfl⟩
  have memBf : ∀ b, b ∈ Bf ↔ b ∈ B := by
    intro b
    rw [hBf]
    exact Set.Finite.mem_toFinset hfin
  have hcardB : B.ncard = Bf.card := by
    rw [hBf]
    exact Set.ncard_eq_toFinset_card B hfin
  rw [hcardB] at hm
  have hBb : ∀ b ∈ Bf, t < b ∧ b ≤ t + N :=
    fun b hb => Set.mem_Ioc.mp (hB ((memBf b).mp hb))
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = Bf.image (fun b => b - t) := ⟨_, rfl⟩
  have hAsub : A ⊆ Finset.Icc 1 N := by
    intro z hz
    rw [hA, Finset.mem_image] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    have h := hBb b hb
    rw [Finset.mem_Icc]
    omega
  have hAcard : A.card = Bf.card := by
    rw [hA]
    apply Finset.card_image_of_injOn
    intro y hy y' hy' h
    have h1 := hBb y (Finset.mem_coe.mp hy)
    have h2 := hBb y' (Finset.mem_coe.mp hy')
    have h' : y - t = y' - t := h
    omega
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.zero_mul] at hm
      have h4 : 0 < 4 * (s + 1) * N := Nat.mul_pos (by omega) hN
      omega
    · exact h0
  obtain ⟨σ, hσ⟩ := greedy N hN A hAsub m
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
    have h := Finset.card_le_card hAsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
    linarith
  have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one hpR]
    exact hle
  have hρ : 2 * ((s : ℝ) + 1) ≤ (m : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    have h : 4 * ((s : ℝ) + 1) * (N : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
      rw [hAcard]
      exact_mod_cast hm
    rw [← mul_div_assoc, le_div_iff₀ hpR]
    linarith
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h]
    nlinarith
  have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ m ≤ Real.exp (-(2 * ((s : ℝ) + 1))) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ m
        ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ m :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
      _ = Real.exp ((m : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(2 * ((s : ℝ) + 1))) := Real.exp_le_exp.mpr (by linarith)
  have hN4 : (N : ℝ) ≤ Real.exp ((s : ℝ) * 2) := by
    have h : (N : ℝ) ≤ (4 : ℝ) ^ s := by exact_mod_cast hNs
    rw [Real.exp_nat_mul]
    exact le_trans h (pow_le_pow_left₀ (by norm_num) e2 s)
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + σ i = a + N)).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + σ i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ m := hσ
      _ ≤ N * Real.exp (-(2 * ((s : ℝ) + 1))) := mul_le_mul_of_nonneg_left hpow hNR.le
      _ ≤ Real.exp ((s : ℝ) * 2) * Real.exp (-(2 * ((s : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hN4 (Real.exp_pos _).le
      _ = Real.exp (-2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < 1 := by
          have h := Real.exp_lt_exp.mpr (show (-2 : ℝ) < 0 by norm_num)
          rwa [Real.exp_zero] at h
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + σ i = a + N)).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A, x + σ i = a + N)).card < 1 := by
      exact_mod_cast hsmall
    omega
  have hall : ∀ x : ℕ, ∃ c : Fin m, x < N → x + (σ c + (t + 1 - N)) ∈ B := by
    intro x
    by_cases hx : x < N
    · by_contra hno
      push Not at hno
      have hmem : x + 1 ∈ (Finset.Icc 1 N).filter
          (fun x => ∀ i, ¬ ∃ a ∈ A, x + σ i = a + N) := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, fun i hi => (hno i).2 ?_⟩
        obtain ⟨a, ha, e⟩ := hi
        rw [hA, Finset.mem_image] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        have hbb := hBb b hb
        rw [show x + (σ i + (t + 1 - N)) = b by omega]
        exact (memBf b).mp hb
      rw [Finset.card_eq_zero] at hzero
      rw [hzero] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · exact ⟨⟨0, hmpos⟩, fun h => absurd h hx⟩
  choose color hcolor using hall
  exact ⟨fun c => σ c + (t + 1 - N), color, fun x hx => hcolor x hx⟩

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1.H2 :=
  fun N t s m hN hNt hNs B hB hm => OMACoverN.ncover N t s m hN hNt hNs B hB hm
