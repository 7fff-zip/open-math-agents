import OMAStatements.S_mo_106340
import Mathlib

open Matrix
open scoped BigOperators
open OMA.S_mo_106340

theorem OMA.solution : type_of% @OMA.S_mo_106340.main := by
  intro n r B hB
  let G := Bᵀ * B
  let C := coordinateMap B
  let b := B *ᵥ Pi.single 0 1
  let H := height b
  have hd : G.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hvG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hh : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
      change (G *ᵥ v) ⬝ᵥ v = 0
      rw [hvG, zero_dotProduct]
    exact hv (hB (by simpa using dotProduct_self_eq_zero.mp hh))
  have hC : C * B = 1 := by
    change ((G.det⁻¹ • G.adjugate) * Bᵀ) * B = 1
    rw [Matrix.mul_assoc]
    change (G.det⁻¹ • G.adjugate) * G = 1
    rw [smul_mul_assoc, adjugate_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hCB (u : Fin (r + 1) → ℚ) : C *ᵥ (B *ᵥ u) = u := by
    rw [mulVec_mulVec, hC, one_mulVec]
  have hlat (v : Fin n → ℚ) :
      (B *ᵥ (C *ᵥ v) = v ∧ ∀ i, ((C *ᵥ v) i).den = 1) ↔ inLattice B v := by
    constructor
    · rintro ⟨hv, hi⟩
      refine ⟨fun i => ((C *ᵥ v) i).num, ?_⟩
      have he (i : Fin (r + 1)) : (↑((C *ᵥ v) i).num : ℚ) = (C *ᵥ v) i := by
        simpa [hi i] using Rat.num_div_den ((C *ᵥ v) i)
      simpa only [he] using hv
    · rintro ⟨z, rfl⟩
      rw [hCB]
      exact ⟨rfl, fun i => Rat.den_intCast _⟩
  have hcover (v : Fin n → ℚ) (hh : height v ≤ H) :
      v ∈ Fintype.piFinset (fun _ => boundedRationals H) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi : max (v i).num.natAbs (v i).den ≤ H :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hh
    have ha : |(v i).num| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_left _ _).trans hi
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    let a := ((v i).num + (H : ℤ)).toNat
    let d := (v i).den - 1
    have hpos := (v i).den_pos
    have hden : (v i).den ≤ H := (le_max_right _ _).trans hi
    have ha' : (a : ℤ) = (v i).num + H := Int.toNat_of_nonneg (by omega)
    have hda : d + 1 = (v i).den := by omega
    refine Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    have hq : ((a : ℚ) - H) = (v i).num := by exact_mod_cast (show (a : ℤ) - H = (v i).num by omega)
    change ((a : ℚ) - H) / ((d : ℚ) + 1) = v i
    rw [hq, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, hda]
    exact Rat.num_div_den _
  have hb0 : b ≠ 0 := by
    intro h
    have he : (Pi.single (0 : Fin (r + 1)) (1 : ℚ)) = 0 := hB (by simpa [b] using h)
    have hh := congrFun he 0
    simp at hh
  have hbL : inLattice B b := by
    refine ⟨Pi.single 0 1, ?_⟩
    congr 1
    funext i
    by_cases h : i = 0
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  have fromCandidate {v : Fin n → ℚ} (hv : v ∈ candidates B) : v ≠ 0 ∧ inLattice B v := by
    obtain ⟨_, hv0, hv1, hv2⟩ := Finset.mem_filter.mp hv
    exact ⟨hv0, (hlat v).mp ⟨hv1, hv2⟩⟩
  have toCandidate {v : Fin n → ℚ} (hh : height v ≤ H) (hv0 : v ≠ 0)
      (hvL : inLattice B v) : v ∈ candidates B :=
    Finset.mem_filter.mpr ⟨hcover v hh, hv0, (hlat v).mpr hvL⟩
  have hb : b ∈ candidates B := toCandidate le_rfl hb0 hbL
  let hs := (candidates B).image height
  have hhs : hs.Nonempty := ⟨height b, Finset.mem_image_of_mem height hb⟩
  have hopt : optimizers B = (candidates B).filter (fun v => height v = hs.min' hhs) := by
    simp [optimizers, hs, hhs]
  have hmin {v : Fin n → ℚ} (hv : v ∈ candidates B) : hs.min' hhs ≤ height v :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem height hv)
  rw [hopt]
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (Finset.min'_mem hs hhs)
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, he⟩⟩
  · intro v
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hv, he⟩
      obtain ⟨hv0, hvL⟩ := fromCandidate hv
      refine ⟨hv0, hvL, fun w hw0 hwL => ?_⟩
      by_cases hw : height w ≤ H
      · exact he ▸ hmin (toCandidate hw hw0 hwL)
      · exact (he ▸ hmin hb : height v ≤ H).trans (le_of_not_ge hw)
    · rintro ⟨hv0, hvL, hle⟩
      have hv := toCandidate (hle b hb0 hbL) hv0 hvL
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (Finset.min'_mem hs hhs)
      obtain ⟨hu0, huL⟩ := fromCandidate hu
      exact ⟨hv, le_antisymm (he ▸ hle u hu0 huL) (hmin hv)⟩
