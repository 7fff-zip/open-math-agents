import OMAReductions.R_oeis_a074980_R2
import Mathlib

-- Step H1 of reduction oeis-a074980.R2: 35 Mordell curves y^2 = X^3 - x by descent.
-- Credit: @7fff-zip

/-!
# `m^3 = n^2 + x` has no solution in natural numbers for 35 listed `x`

For each of the 35 values the curve `y^2 = X^3 - x` has no integral point at all. The proof is the
descent of Lebesgue and Mordell, through `apply_cert` of the reduction file: a certificate
`(t, c, D, d)` with `c^3 - D d^2 = -t^3 x` gives `(t^2 y)^2 - A d^2 = t (tX + c) F` with
`F = (tX)^2 - c (tX) + c^2` and `A = -tD`; congruences of `X` (modulo `8`, and modulo `9`, `3`, `5`,
`7` where needed) give the Jacobi symbol `(A / F) = -1`, and then a prime `q` with `(A / q) = -1`
would have to divide `d`, which a direct check excludes. The certificates were found by a computer
search; the kernel checks each one.
-/

namespace OMA.R_oeis_a074980_R2.H1Proof

open OMA.R_oeis_a074980_R2

theorem curve_m6 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-6)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-6) : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -2) (D := -2) (d := 1) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_m10 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-10)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-10) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 2) (D := 2) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m14 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-14)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-14) : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + (((-14) : ℤ) : ZMod 3) → X = 0 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 0) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := 1) (D := 1) (d := 55) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 6) (c := 1) (D := 1) (d := 55) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m34 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-34)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-34) : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-34) : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -5) (D := 3) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -5) (D := 3) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := -5) (D := 3) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m42 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-42)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-42) : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-42) : ℤ) : ZMod 9) → X = 1 ∨ X = 4 ∨ X = 7 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 3) (D := 3) (d := 11) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 19 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 3) (D := 3) (d := 11) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 19 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 3) (D := 3) (d := 11) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 19 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m46 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-46)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-46) : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + (((-46) : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 2) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 2) (D := 2) (d := 25) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m58 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-58)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-58) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -7) (D := 1) (d := 11) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m62 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-62)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-62) : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := -2) (d := 1) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_m66 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-66)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-66) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := 2) (d := 1) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_m70 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-70)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-70) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-70) : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 1) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 1) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 1) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [] (by norm_num) (by simp) (by simp))

theorem curve_m78 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-78)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-78) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-78) : ℤ) : ZMod 9) → X = 1 ∨ X = 4 ∨ X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 6) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 6) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 6) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m82 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-82)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-82) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := 2) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m86 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-86)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-86) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-86) : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m134 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-134)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-134) : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -7) (D := 1) (d := 27) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3, 3, 3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num))

theorem curve_m158 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-158)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-158) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-158) : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 5) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m162 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-162)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-162) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 36) (D := 2) (d := 153) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3, 3, 17] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num))

theorem curve_m166 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-166)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-166) : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + (((-166) : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 79) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 79) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [79] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m178 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-178)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-178) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := 4) (D := 2) (d := 11) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m194 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-194)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-194) : ℤ) : ZMod 8) → X = 3 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-194) : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 11) (D := 3) (d := 31) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [31] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 11) (D := 3) (d := 31) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [31] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 2) (c := 11) (D := 3) (d := 31) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 3 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [31] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m206 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-206)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-206) : ℤ) : ZMod 8) → X = 7 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := 17) (D := 1) (d := 81) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 7 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3, 3, 3, 3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num))

theorem curve_m210 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-210)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-210) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := 1) (D := 1) (d := 41) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [41] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m214 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-214)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-214) : ℤ) : ZMod 8) → X = 7 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + (((-214) : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 83) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 7 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [83] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := 20) (D := 2) (d := 83) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [83] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m226 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-226)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-226) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := 2) (d := 9) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3, 3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m230 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-230)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-230) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-230) : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := 4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m234 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-234)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-234) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -6) (D := 2) (d := 3) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m250 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-250)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-250) : ℤ) : ZMod 8) → X = 3 := by decide
  have k3 : ∀ X Y : ZMod 3, Y ^ 2 = X ^ 3 + (((-250) : ℤ) : ZMod 3) → X = 1 ∨ X = 2 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k3 _ _ (cast_curve 3 h) with e3 | e3
  · have h3 := emod_of_cast (b := 1) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := -20) (D := -2) (d := 25) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 19 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))
  · have h3 := emod_of_cast (b := 2) e3 (by norm_num)
    norm_num at h3
    exact apply_cert h (t := 3) (c := -20) (D := -2) (d := 25) (A := 6) (by norm_num) (by norm_num)
      24 (by norm_num) 11 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [5, 5] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m258 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-258)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-258) : ℤ) : ZMod 8) → X = 3 := by decide
  have k5 : ∀ X Y : ZMod 5, Y ^ 2 = X ^ 3 + (((-258) : ℤ) : ZMod 5) → X = 2 ∨ X = 3 ∨ X = 4 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k5 _ _ (cast_curve 5 h) with e5 | e5 | e5
  · have h5 := emod_of_cast (b := 2) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := 2) (D := 2) (d := 127) (A := -10) (by norm_num) (by norm_num)
      40 (by norm_num) 27 (by push_cast; omega) 39 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [127] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 3) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := 2) (D := 2) (d := 127) (A := -10) (by norm_num) (by norm_num)
      40 (by norm_num) 3 (by push_cast; omega) 39 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [127] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h5 := emod_of_cast (b := 4) e5 (by norm_num)
    norm_num at h5
    exact apply_cert h (t := 5) (c := 2) (D := 2) (d := 127) (A := -10) (by norm_num) (by norm_num)
      40 (by norm_num) 19 (by push_cast; omega) 39 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [127] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m274 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-274)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-274) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -7) (D := 1) (d := 43) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [43] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m302 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-302)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-302) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-302) : ℤ) : ZMod 9) → X = 0 ∨ X = 3 ∨ X = 6 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 0) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 3) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 6) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -2) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 15 (by push_cast; omega) 19 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m306 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-306)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-306) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -4) (D := 2) (d := 11) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 5 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [11] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m314 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-314)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-314) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -17) (D := -1) (d := 49) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [7, 7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m338 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-338)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-338) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 2) (c := -17) (D := -1) (d := 47) (A := 2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 3 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [47] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m358 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-358)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-358) : ℤ) : ZMod 8) → X = 7 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-358) : ℤ) : ZMod 9) → X = 2 ∨ X = 5 ∨ X = 8 := by decide
  have h8 := emod_of_cast (b := 7) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
  · have h9 := emod_of_cast (b := 2) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 5) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h9 := emod_of_cast (b := 8) e9 (by norm_num)
    norm_num at h9
    exact apply_cert h (t := 1) (c := -4) (D := 6) (d := 7) (A := -6) (by norm_num) (by norm_num)
      24 (by norm_num) 23 (by push_cast; omega) 13 (by norm_num) (by norm_num) (by norm_num)
      (bad_of_list [7] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem curve_m378 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-378)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-378) : ℤ) : ZMod 8) → X = 3 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  exact apply_cert h (t := 1) (c := -6) (D := 2) (d := 9) (A := -2) (by norm_num) (by norm_num)
    8 (by norm_num) 3 (by push_cast; omega) 7 (by norm_num) (by norm_num) (by norm_num)
    (bad_of_list [3, 3] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num))

theorem curve_m114 (x y : ℤ) (h : y ^ 2 = x ^ 3 + (-114)) : False := by
  have k8 : ∀ X Y : ZMod 8, Y ^ 2 = X ^ 3 + (((-114) : ℤ) : ZMod 8) → X = 3 := by decide
  have k7 : ∀ X Y : ZMod 7, Y ^ 2 = X ^ 3 + (((-114) : ℤ) : ZMod 7) → X = 3 ∨ X = 5 ∨ X = 6 := by decide
  have k9 : ∀ X Y : ZMod 9, Y ^ 2 = X ^ 3 + (((-114) : ℤ) : ZMod 9) → X = 1 ∨ X = 4 ∨ X = 7 := by decide
  have h8 := emod_of_cast (b := 3) (k8 _ _ (cast_curve 8 h)) (by norm_num)
  norm_num at h8
  rcases k7 _ _ (cast_curve 7 h) with e7 | e7 | e7
  · have h7 := emod_of_cast (b := 3) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 115 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 115 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 115 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 5) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 19 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 19 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 19 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
  · have h7 := emod_of_cast (b := 6) e7 (by norm_num)
    norm_num at h7
    rcases k9 _ _ (cast_curve 9 h) with e9 | e9 | e9
    · have h9 := emod_of_cast (b := 1) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 139 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 4) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 139 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))
    · have h9 := emod_of_cast (b := 7) e9 (by norm_num)
      norm_num at h9
      exact apply_cert h (t := 7) (c := 54) (D := 6) (d := 181) (A := -42) (by norm_num) (by norm_num)
        168 (by norm_num) 139 (by push_cast; omega) 151 (by norm_num) (by norm_num) (by norm_num)
        (bad_of_list [181] (by norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num) (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; norm_num))

theorem minus_desc : ∀ x ∈ ({6, 10, 14, 34, 42, 46, 58, 62, 66, 70, 78, 82, 86, 114, 134, 158, 162,
    166, 178, 194, 206, 210, 214, 226, 230, 234, 250, 258, 274, 302,
    306, 314, 338, 358, 378} : Finset ℕ),
    ∀ X Y : ℤ, Y ^ 2 = X ^ 3 + (-(x : ℤ)) → False := by
  intro x hx X Y h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact curve_m6 X Y (by push_cast at h; exact h)
  · exact curve_m10 X Y (by push_cast at h; exact h)
  · exact curve_m14 X Y (by push_cast at h; exact h)
  · exact curve_m34 X Y (by push_cast at h; exact h)
  · exact curve_m42 X Y (by push_cast at h; exact h)
  · exact curve_m46 X Y (by push_cast at h; exact h)
  · exact curve_m58 X Y (by push_cast at h; exact h)
  · exact curve_m62 X Y (by push_cast at h; exact h)
  · exact curve_m66 X Y (by push_cast at h; exact h)
  · exact curve_m70 X Y (by push_cast at h; exact h)
  · exact curve_m78 X Y (by push_cast at h; exact h)
  · exact curve_m82 X Y (by push_cast at h; exact h)
  · exact curve_m86 X Y (by push_cast at h; exact h)
  · exact curve_m114 X Y (by push_cast at h; exact h)
  · exact curve_m134 X Y (by push_cast at h; exact h)
  · exact curve_m158 X Y (by push_cast at h; exact h)
  · exact curve_m162 X Y (by push_cast at h; exact h)
  · exact curve_m166 X Y (by push_cast at h; exact h)
  · exact curve_m178 X Y (by push_cast at h; exact h)
  · exact curve_m194 X Y (by push_cast at h; exact h)
  · exact curve_m206 X Y (by push_cast at h; exact h)
  · exact curve_m210 X Y (by push_cast at h; exact h)
  · exact curve_m214 X Y (by push_cast at h; exact h)
  · exact curve_m226 X Y (by push_cast at h; exact h)
  · exact curve_m230 X Y (by push_cast at h; exact h)
  · exact curve_m234 X Y (by push_cast at h; exact h)
  · exact curve_m250 X Y (by push_cast at h; exact h)
  · exact curve_m258 X Y (by push_cast at h; exact h)
  · exact curve_m274 X Y (by push_cast at h; exact h)
  · exact curve_m302 X Y (by push_cast at h; exact h)
  · exact curve_m306 X Y (by push_cast at h; exact h)
  · exact curve_m314 X Y (by push_cast at h; exact h)
  · exact curve_m338 X Y (by push_cast at h; exact h)
  · exact curve_m358 X Y (by push_cast at h; exact h)
  · exact curve_m378 X Y (by push_cast at h; exact h)

end OMA.R_oeis_a074980_R2.H1Proof

theorem OMA.solution : OMA.R_oeis_a074980_R2.H1 := by
  intro x hx m n h
  apply OMA.R_oeis_a074980_R2.H1Proof.minus_desc x hx (m : ℤ) (n : ℤ)
  have h' : ((m ^ 3 : ℕ) : ℤ) = ((n ^ 2 + x : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith
