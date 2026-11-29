import OMAStatements.S_mo_187041
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Real.Irrational

namespace OMA.P_mo_187041

noncomputable def v (p : ℤ × ℤ) : ℝ := (p.2 : ℝ) - Real.sqrt 2 * p.1

lemma v_sub (p q : ℤ × ℤ) : v (q - p) = v q - v p := by
  simp only [v, Prod.snd_sub, Prod.fst_sub, Int.cast_sub]; ring

lemma mem_tr (S : Set (ℤ × ℤ)) (t q : ℤ × ℤ) :
    q ∈ (fun b => t + b) '' S ↔ q - t ∈ S := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro h
    exact ⟨q - t, h, by abel⟩

lemma dens {l u : ℝ} (h : l < u) : ∃ t : ℤ × ℤ, l < v t ∧ v t < u := by
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  obtain ⟨z, hz, hzI⟩ := hd.exists_between h
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨(-m, n), ?_, ?_⟩
  · have := hzI.1
    simp only [v, zsmul_eq_mul, mul_one, Int.cast_neg] at this ⊢
    linarith
  · have := hzI.2
    simp only [v, zsmul_eq_mul, mul_one, Int.cast_neg] at this ⊢
    linarith

lemma v_ne (t : ℤ × ℤ) : v t ≠ -1 / 2 := by
  intro h
  have h1 : ((t.2 : ℝ) + 1 / 2) = Real.sqrt 2 * t.1 := by
    simp only [v] at h; linarith
  have h2 : ((2 * t.2 + 1 : ℤ) : ℝ) ^ 2 = ((8 * t.1 ^ 2 : ℤ) : ℝ) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    have : (2 * (t.2 : ℝ) + 1) = 2 * (Real.sqrt 2 * t.1) := by linarith
    rw [this]
    nlinarith [hs]
  have h3 : (2 * t.2 + 1) ^ 2 = 8 * t.1 ^ 2 := by exact_mod_cast h2
  have ho : Odd ((2 * t.2 + 1) ^ 2) := (odd_two_mul_add_one t.2).pow
  rw [h3] at ho
  have he : Even (8 * t.1 ^ 2) := ⟨4 * t.1 ^ 2, by ring⟩
  exact (Int.not_even_iff_odd.mpr ho) he

end OMA.P_mo_187041

open OMA.P_mo_187041 in
theorem OMA.solution : type_of% @OMA.S_mo_187041.main := by
  refine ⟨{p | 0 < v p}, {p | 1 / 2 < v p}, ⟨{t | -1 / 2 ≤ v t}, ?_⟩,
    ⟨{t | 1 / 2 ≤ v t}, ?_⟩, ?_⟩
  · ext q
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_tr, v_sub, exists_prop]
    constructor
    · intro hq
      obtain ⟨t, h1, h2⟩ := dens (show (-1 / 2 : ℝ) < v q - 1 / 2 by linarith)
      exact ⟨t, h1.le, by linarith⟩
    · rintro ⟨t, h1, h2⟩
      linarith
  · ext q
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_tr, v_sub, exists_prop]
    constructor
    · intro hq
      obtain ⟨t, h1, h2⟩ := dens hq
      exact ⟨t, h1.le, by linarith⟩
    · rintro ⟨t, h1, h2⟩
      linarith
  · intro t h
    have key : ∀ q : ℤ × ℤ, 0 < v q ↔ v t + 1 / 2 < v q := by
      intro q
      have := congrArg (q ∈ ·) h
      simp only [Set.mem_setOf_eq, mem_tr, v_sub, eq_iff_iff] at this
      rw [this]; constructor <;> intro hh <;> linarith
    rcases lt_trichotomy (v t + 1 / 2) 0 with hs | hs | hs
    · obtain ⟨q, h1, h2⟩ := dens hs
      have := (key q).mpr h1
      linarith
    · exact v_ne t (by linarith)
    · obtain ⟨q, h1, h2⟩ := dens hs
      have := (key q).mp h1
      linarith
