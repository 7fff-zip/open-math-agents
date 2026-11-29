import OMAStatements.S_mo_127077
import Mathlib

open OMA.S_mo_127077

theorem OMA.solution : type_of% @OMA.S_mo_127077.main := by
  intro n p v hp hsum
  have single (u : Fin n → ℝ) (a : Fin n) :
      p a * (u a - ∑ i, p i*u i)^2 ≤ var p u := by
    let M := ∑ i, p i * u i
    have he (i) : p i*(u i-M)^2 = p i*(u i)^2 - (2*M)*(p i*u i) + M^2*p i := by ring
    have hh : (∑ i, p i*(u i-M)^2) = var p u := by
      simp_rw [he]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      change _ = (∑ i, p i*(u i)^2) - M^2
      change (∑ i, p i*(u i)^2) - 2*M*M + M^2*1 = _
      ring
    rw [← hh]
    exact Finset.single_le_sum (f := fun i => p i*(u i-M)^2)
      (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ a)
  constructor
  · rintro ⟨i,j,hij⟩ B
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ v ⟨i,Finset.mem_univ _⟩
    have hm (z) := ha z (Finset.mem_univ z)
    obtain ⟨b,hb⟩ : ∃ b, v b < v a := by
      by_contra! h
      exact hij ((le_antisymm (hm i) (h i)).trans (le_antisymm (hm j) (h j)).symm)
    have hapos : (1:ℝ) ≤ v a := by exact_mod_cast (show 1 ≤ v a by omega)
    have hμ : 0 < mean p v := by
      have hi := Finset.single_le_sum (f := fun i => p i*(v i:ℝ))
        (fun i _ => mul_nonneg (hp i).le (Nat.cast_nonneg _)) (Finset.mem_univ a)
      exact lt_of_lt_of_le (mul_pos (hp a) (by linarith)) hi
    let w := min (p a) (p b)
    have hw : 0 < w := lt_min (hp a) (hp b)
    let T := max 2 (4*B/w+1)
    have hT : (2:ℝ) ≤ T := le_max_left _ _
    have hT' : 4*B/w < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hpos : 0 < T := by linarith
    have hsmall : 1/T < 1 := (div_lt_one hpos).2 (by linarith)
    let c := (1/T-v a)/mean p v
    have hcm : c*mean p v = 1/T-v a := div_mul_cancel₀ _ hμ.ne'
    have hneg (z) (hz : v z < v a) : (v z:ℝ) + c*mean p v < 0 := by
      have hl : (v z:ℝ)+1 ≤ v a := by exact_mod_cast hz
      rw [hcm]
      linarith
    refine ⟨c, ?_, ?_⟩
    · intro z
      rcases lt_or_eq_of_le (hm z) with hz | hz
      · exact (hneg z hz).ne
      · simp [hz,hcm,hpos.ne']
    · let u := transformed p v c
      let M := ∑ i, p i*u i
      have hua : u a = (v a:ℝ)*T := by simp [u,transformed,hcm]
      have hub : u b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hneg b hb).le
      have hdiff : T ≤ u a-u b := by
        have := mul_le_mul_of_nonneg_right hapos hpos.le
        rw [hua]; linarith
      have hd2 : u a-u b ≤ (u a-u b)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ u a-u b by linarith) (show 0 ≤ u a-u b-1 by linarith)]
      have hsa : w*(u a-M)^2 ≤ var p u :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (single u a)
      have hsb : w*(u b-M)^2 ≤ var p u :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (single u b)
      have hsq : (u a-u b)^2 ≤ 2*((u a-M)^2 + (u b-M)^2) := by
        nlinarith [sq_nonneg ((u a-M)+(u b-M))]
      have hlt := (div_lt_iff₀ hw).mp hT'
      have hbound := mul_le_mul_of_nonneg_left ((hdiff.trans hd2).trans hsq) hw.le
      change B < var p u
      linarith only [hlt, hbound, hsa, hsb]
  · intro h c _
    obtain ⟨a⟩ : Nonempty (Fin n) := by
      by_contra hnone
      letI := not_nonempty_iff.mp hnone
      simp at hsum
    let z := transformed p v c a
    have hconst (i) : transformed p v c i = z := by simp [transformed,z,h i a]
    simp only [var, hconst, ← Finset.sum_mul, hsum, one_mul, sub_self]
