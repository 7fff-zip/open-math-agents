import OMAStatements.S_oeis_a289777
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

open Finset Real OMA.S_oeis_a289777

def indices (n : ℕ) := (range n).filter fun j => (j+1).Prime

lemma power_eq (n k : ℕ) (t : ℝ) (ht : t = 2 * π * k / n) :
    power n k = ‖∑ j ∈ indices n, Complex.exp (((j:ℝ)*t : ℝ) * Complex.I)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum]
  have angle (j : ℕ) : (j:ℝ)*t = 2 * π * j * k / n := by rw [ht]; ring
  simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,angle,
    indices,Finset.sum_filter,power,pow_two]

lemma pair_norm (t : ℝ) (j : ℕ) :
    ‖Complex.exp (((j:ℝ)*t : ℝ) * Complex.I) +
      Complex.exp ((((j+2:ℕ):ℝ)*t : ℝ) * Complex.I)‖ = 2 * |Real.cos t| := by
  let e (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
  have add (x y : ℝ) : e (x+y) = e x * e y := by simp [e,add_mul,Complex.exp_add]
  have mid : e (-t) + e t = ((2 * Real.cos t : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [e,Complex.add_re,Complex.add_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,Real.cos_neg,Real.sin_neg] <;> ring
  change ‖e _ + e _‖ = _
  rw [show (j:ℝ)*t = ((j:ℝ)+1)*t + -t by ring,
    show ((j+2:ℕ):ℝ)*t = ((j:ℝ)+1)*t+t by push_cast; ring,
    add,add,← mul_add,mid,norm_mul]
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  norm_num

lemma deficit {n : ℕ} (hn : 32 ≤ n) (t : ℝ) (hc : |Real.cos t| < 3/4) :
    ‖∑ j ∈ indices n, Complex.exp (((j:ℝ)*t : ℝ) * Complex.I)‖ < (indices n).card - (2:ℝ) := by
  classical
  let f (j : ℕ) := Complex.exp (((j:ℝ)*t : ℝ) * Complex.I)
  let D : Finset ℕ := {2,4,10,12,16,18,28,30}
  have sub : D ⊆ indices n := by
    intro j hj
    simp only [D,mem_insert,mem_singleton] at hj
    rcases hj with h|h|h|h|h|h|h|h <;> subst j <;>
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have size : D.card = 8 := by decide
  have hp (j : ℕ) : ‖f j + f (j+2)‖ < 3/2 := by
    change ‖Complex.exp _ + Complex.exp _‖ < _
    rw [pair_norm t j]
    linarith
  have small : ‖∑ j ∈ D, f j‖ < 6 := by
    have he : ∑ j ∈ D, f j = (f 2 + f 4) + (f 10 + f 12) +
        (f 16 + f 18) + (f 28 + f 30) := by norm_num [D]; abel
    rw [he]
    calc
      _ ≤ (‖f 2 + f 4‖ + ‖f 10 + f 12‖ + ‖f 16 + f 18‖) + ‖f 28 + f 30‖ := by
        exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
      _ < 6 := by linarith [hp 2,hp 10,hp 16,hp 28]
  have remn := norm_sum_le (indices n \ D) f
  have hcard := card_le_card sub
  have unit (j : ℕ) : ‖f j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [unit,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,size] at remn
  rw [Nat.cast_sub (by omega : 8 ≤ (indices n).card),Nat.cast_ofNat] at remn
  change ‖∑ j ∈ indices n, f j‖ < _
  rw [← sum_sdiff sub]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

lemma nyquist {m : ℕ} (hm : 16 ≤ m) :
    power (2*m) m = ((indices (2*m)).card - (2:ℝ))^2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [power_eq (2*m) m π (by push_cast; field_simp)]
  let P := indices (2*m)
  have h1 : 1 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have val (j : ℕ) (hj : j ∈ P.erase 1) : Complex.exp (((j:ℝ)*π : ℝ) * Complex.I) = 1 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have hprime := (mem_filter.mp hmem).2
    have hpar := hprime.eq_two_or_odd
    have he : Even j := ⟨j/2,by omega⟩
    apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi,he.neg_one_pow,Complex.one_re,Complex.one_im]
  change ‖∑ j ∈ P, Complex.exp (((j:ℝ)*π : ℝ) * Complex.I)‖^2 = _
  rw [← sum_erase_add _ _ h1,sum_congr rfl val]
  have hp := card_pos.mpr (show P.Nonempty from ⟨1,h1⟩)
  have eqc : (↑((P.erase 1).card) : ℂ) = (P.card : ℂ)-1 := by
    rw [card_erase_of_mem h1,Nat.cast_sub (by omega)]; simp
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_one,one_mul,
    Complex.exp_pi_mul_I,eqc]
  change ‖(P.card:ℂ)-1 + -1‖^2 = ((P.card:ℝ)-2)^2
  rw [show (P.card:ℂ)-1 + -1 = (((P.card:ℝ)-2 : ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma maximizing {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ a n ∧ a n ≤ n-1 ∧ ∀ q, 2 ≤ q → q ≤ n-1 → power n (q-1) ≤ power n (a n-1) := by
  apply Nat.sInf_mem (s := {p : ℕ | 2 ≤ p ∧ p ≤ n-1 ∧ ∀ q, 2 ≤ q → q ≤ n-1 → power n (q-1) ≤ power n (p-1)})
  obtain ⟨p,hp,hm⟩ := (Icc 2 (n-1)).exists_max_image (fun q => power n (q-1))
    ⟨2,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  exact ⟨p,(mem_Icc.mp hp).1,(mem_Icc.mp hp).2,fun q hq hq' => hm q (mem_Icc.mpr ⟨hq,hq'⟩)⟩

end OMAproof

open OMAproof OMA.S_oeis_a289777 Filter Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289777.main) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const (show (1/3:ℝ) < 5/12 by norm_num))
  let m := N+32
  have hm : 32 ≤ m := by dsimp [m]; omega
  have he := hN (2*m) (by dsimp [m]; omega)
  have ⟨ha,_,hmax⟩ := maximizing (n := 2*m) (by omega)
  let k := a (2*m)-1
  have hk : (k:ℝ)+1 = a (2*m) := by exact_mod_cast (show k+1 = _ by dsimp [k]; omega)
  change |4*(a (2*m):ℝ)/((2*m:ℕ):ℝ)-1| < 5/12 at he
  push_cast at he
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  have hm' : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0:ℝ) < 2*m := by linarith
  have hl' : -(5/12:ℝ)+1 < 4*(a (2*m):ℝ)/(2*m) := by linarith
  have hu' : 4*(a (2*m):ℝ)/(2*m) < 5/12+1 := by linarith
  have low := (lt_div_iff₀ hden).mp hl'
  have high := (div_lt_iff₀ hden).mp hu'
  let t := π*(k:ℝ)/m
  have hmp : (0:ℝ) < m := by linarith
  have htl : π/4 ≤ t := by
    apply (le_div_iff₀ hmp).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (k:ℝ)-m/4 by linarith)]
  have htu : t ≤ 3*π/4 := by
    apply (div_le_iff₀ hmp).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 3*(m:ℝ)/4-k by linarith)]
  have bound (u : ℝ) (h₁ : π/4 ≤ u) (h₂ : u ≤ π) : Real.cos u < 3/4 := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/4 by positivity) h₂ h₁
    rw [Real.cos_pi_div_four] at hh
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hc : |Real.cos t| < 3/4 := by
    apply abs_lt.mpr
    have hh := bound (π-t) (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_sub] at hh
    exact ⟨by linarith,bound t htl (by linarith [Real.pi_pos])⟩
  have hd := deficit (n := 2*m) (by omega) t hc
  have hh := hmax (m+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,nyquist (by omega)] at hh
  change _ ≤ power (2*m) k at hh
  rw [power_eq _ _ t (by dsimp [t]; push_cast; ring)] at hh
  nlinarith [norm_nonneg (∑ j ∈ indices (2*m), Complex.exp (((j:ℝ)*t : ℝ) * Complex.I))]
