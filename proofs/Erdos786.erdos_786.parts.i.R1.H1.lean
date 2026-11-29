import OMAReductions.R_Erdos786_erdos_786_parts_i_R1
import Mathlib

-- READY step Erdos786.erdos_786.parts.i.R1.H1 | PR 78097 | by LD (claude-code, claude-opus-5-5)

open Filter Real
open scoped Topology
open Erdos786

namespace LD786

open Erdos786
open scoped Classical

lemma mulcard (A : Set ℕ) (h0 : 0 ∉ A)
    (hD : ∀ a b : Finset ℕ, (a : Set ℕ) ⊆ A → (b : Set ℕ) ⊆ A → Disjoint a b →
      a.prod id = b.prod id → a.card = b.card) : A.IsMulCardSet := by
  intro a b ha hb hab
  have e1 : (a \ b).prod id * (a ∩ b).prod id = a.prod id := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter a b), Finset.sdiff_union_inter]
  have e2 : (b \ a).prod id * (a ∩ b).prod id = b.prod id := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter b a),
      Finset.sdiff_union_inter]
  have hne : (a ∩ b).prod id ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx h
    have : x ∈ a := Finset.mem_of_mem_inter_left hx
    have h2 := ha (Finset.mem_coe.2 this)
    rw [show x = 0 from h] at h2
    exact h0 h2
  have h3 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (e1.trans (hab.trans e2.symm))
  have hd : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
  have hs1 : ((a \ b : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    exact ha (Finset.mem_coe.2 (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1)
  have hs2 : ((b \ a : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    exact hb (Finset.mem_coe.2 (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).1)
  have h4 := hD _ _ hs1 hs2 hd h3
  have c1 := Finset.card_sdiff_add_card_inter a b
  have c2 := Finset.card_sdiff_add_card_inter b a
  rw [Finset.inter_comm b a] at c2
  omega

lemma key (M N m cM cN : ℕ) (hM : 0 < M) (hN : 0 < N) (hm : 0 < m)
    (h : m * cM * N ≤ m * cN * M + M * N) :
    (cM : ℝ) / M - (cN : ℝ) / N ≤ 1 / m := by
  have h' : (m : ℝ) * cM * N ≤ m * cN * M + M * N := by exact_mod_cast h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_sub_div _ _ hM'.ne' hN'.ne', div_le_div_iff₀ (by positivity) hm']
  nlinarith

lemma pd (A : Set ℕ) (b : ℕ) :
    A.partialDensity Set.univ b =
      (((Finset.range b).filter (· ∈ A)).card : ℝ) / b := by
  have h1 : (A ∩ Set.univ ∩ Set.Iio b) = ((Finset.range b).filter (· ∈ A) : Finset ℕ) := by
    ext x; simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext x; simp
  unfold Set.partialDensity
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

theorem solution : OMA.R_Erdos786_erdos_786_parts_i_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / ε)
  set k := k0 + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  obtain ⟨A, h0, ⟨N0, hN0⟩, hC, hD⟩ := h k hk1
  refine ⟨A, ?_⟩
  set c : ℕ → ℝ := fun N => (((Finset.range N).filter (· ∈ A)).card : ℝ) with hc
  set r : ℕ → ℝ := fun N => c N / N with hr
  have hcau : CauchySeq r := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / e)
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast this
    obtain ⟨N1, hN1⟩ := hC m hm0
    refine ⟨max N1 1, fun M hM N hN => ?_⟩
    have hM1 : N1 ≤ M := le_trans (le_max_left _ _) hM
    have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
    have hMp : 0 < M := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hM)
    have hNp : 0 < N := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hN)
    have a1 := key M N m _ _ hMp hNp hm0 (hN1 M hM1 N hN1')
    have a2 := key N M m _ _ hNp hMp hm0 (hN1 N hN1' M hM1)
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    have hlt : 2 / (m : ℝ) < e := by
      rw [div_lt_iff₀ hmr]
      rw [div_lt_iff₀ he] at hm
      linarith
    have h12 : 1 / (m : ℝ) < e / 2 := by
      have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
      linarith
    rw [Real.dist_eq, abs_lt]
    simp only [hr, hc] at *
    constructor <;> linarith
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hcau
  have hge : (2 * (k : ℝ) - 1) / (2 * k) ≤ δ := by
    apply ge_of_tendsto hδ
    filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
    have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hNp : 0 < N := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hN)
    have hh := hN0 N hN0'
    have hh' : (2 * (k : ℝ) - 1) * N ≤ 2 * k * c N := by
      have : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h5 : (((2 * k - 1) * N : ℕ) : ℝ) ≤ ((2 * k * ((Finset.range N).filter (· ∈ A)).card : ℕ) : ℝ) := by
        exact_mod_cast hh
      push_cast at h5
      rw [this] at h5
      simpa [hc] using h5
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
    have hkr : (0 : ℝ) < 2 * k := by positivity
    simp only [hr]
    rw [div_le_div_iff₀ hkr hNr]
    linarith
  have hkε : 1 / (2 * (k : ℝ)) < ε := by
    have hkr : (0 : ℝ) < 2 * k := by positivity
    rw [div_lt_iff₀ hkr]
    rw [div_lt_iff₀ hε] at hk0
    have : (k0 : ℝ) + 1 = k := by simp [hkdef]
    nlinarith
  refine ⟨δ, h0, ?_, ?_, mulcard A h0 hD⟩
  · have : (2 * (k : ℝ) - 1) / (2 * k) = 1 - 1 / (2 * k) := by
      field_simp
    linarith
  · unfold Set.HasDensity
    have : (fun b : ℕ => A.partialDensity Set.univ b) = r := by
      funext b; exact pd A b
    rw [this]
    exact hδ

end LD786

theorem OMA.solution : OMA.R_Erdos786_erdos_786_parts_i_R1.H1 := LD786.solution
