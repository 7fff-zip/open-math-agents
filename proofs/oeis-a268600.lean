import OMAStatements.S_oeis_a268600
import Mathlib

open PowerSeries

set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem OMA.a268600_ode (T W G : ℚ⟦X⟧)
    (r_T_0 : -1 + T ^ 2 + 4 * X = 0)
    (r_W_0 : -1 + W ^ 2 - 4 * X = 0)
    (r_G_0 : -4 + 2 * W - 2 * T + 8 * T * G - 4 * T * W * G = 0)
    (hM : (32768 * T ^ 6 * W ^ 3 - 49152 * T ^ 6 * W ^ 4 + 24576 * T ^ 6 * W ^ 5 - 4096 * T ^ 6 * W ^ 6 : ℚ⟦X⟧) ≠ 0) :
    -12 * X ^ 2 - 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 16 * X ^ 2 * ((d⁄dX ℚ) G) + 68 * X ^ 2 * G - 48 * X ^ 3 + 40 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 112 * X ^ 3 * ((d⁄dX ℚ) G) + 160 * X ^ 3 * G - 640 * X ^ 4 * ((d⁄dX ℚ) G) + 576 * X ^ 4 * G - 640 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2304 * X ^ 5 * ((d⁄dX ℚ) G) + 768 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d8 : (d⁄dX ℚ) (8 : ℚ⟦X⟧) = 0 := by
    rw [show (8 : ℚ⟦X⟧) = C (8 : ℚ) from (map_ofNat C 8).symm]; exact derivative_C
  have d16 : (d⁄dX ℚ) (16 : ℚ⟦X⟧) = 0 := by
    rw [show (16 : ℚ⟦X⟧) = C (16 : ℚ) from (map_ofNat C 16).symm]; exact derivative_C
  have r_T_1 : 4 + 2 * T * ((d⁄dX ℚ) T) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_T_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have r_W_1 : -4 + 2 * W * ((d⁄dX ℚ) W) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_W_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : 2 * ((d⁄dX ℚ) W) - 2 * ((d⁄dX ℚ) T) + 8 * ((d⁄dX ℚ) T) * G - 4 * ((d⁄dX ℚ) T) * W * G + 8 * T * ((d⁄dX ℚ) G) - 4 * T * ((d⁄dX ℚ) W) * G - 4 * T * W * ((d⁄dX ℚ) G) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have r_T_2 : 2 * ((d⁄dX ℚ) T) ^ 2 + 2 * T * ((d⁄dX ℚ) ((d⁄dX ℚ) T)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_T_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have r_W_2 : 2 * ((d⁄dX ℚ) W) ^ 2 + 2 * W * ((d⁄dX ℚ) ((d⁄dX ℚ) W)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_W_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have r_G_2 : 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) W)) - 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) T)) + 8 * ((d⁄dX ℚ) ((d⁄dX ℚ) T)) * G - 4 * ((d⁄dX ℚ) ((d⁄dX ℚ) T)) * W * G + 16 * ((d⁄dX ℚ) T) * ((d⁄dX ℚ) G) - 8 * ((d⁄dX ℚ) T) * ((d⁄dX ℚ) W) * G - 8 * ((d⁄dX ℚ) T) * W * ((d⁄dX ℚ) G) + 8 * T * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 4 * T * ((d⁄dX ℚ) ((d⁄dX ℚ) W)) * G - 8 * T * ((d⁄dX ℚ) W) * ((d⁄dX ℚ) G) - 4 * T * W * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_1
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d4, d8, d16] at h'
    push_cast at h'
    linear_combination h'
  have key : (32768 * T ^ 6 * W ^ 3 - 49152 * T ^ 6 * W ^ 4 + 24576 * T ^ 6 * W ^ 5 - 4096 * T ^ 6 * W ^ 6) * (-12 * X ^ 2 - 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 16 * X ^ 2 * ((d⁄dX ℚ) G) + 68 * X ^ 2 * G - 48 * X ^ 3 + 40 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 112 * X ^ 3 * ((d⁄dX ℚ) G) + 160 * X ^ 3 * G - 640 * X ^ 4 * ((d⁄dX ℚ) G) + 576 * X ^ 4 * G - 640 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2304 * X ^ 5 * ((d⁄dX ℚ) G) + 768 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G))) = 0 := by
    linear_combination (-12288 * X ^ 2 * T ^ 5 * W ^ 3 + 12288 * X ^ 2 * T ^ 5 * W ^ 4 - 3072 * X ^ 2 * T ^ 5 * W ^ 5 + 163840 * X ^ 3 * T ^ 5 * W ^ 3 - 163840 * X ^ 3 * T ^ 5 * W ^ 4 + 40960 * X ^ 3 * T ^ 5 * W ^ 5 - 2621440 * X ^ 5 * T ^ 5 * W ^ 3 + 2621440 * X ^ 5 * T ^ 5 * W ^ 4 - 655360 * X ^ 5 * T ^ 5 * W ^ 5 + 3145728 * X ^ 6 * T ^ 5 * W ^ 3 - 3145728 * X ^ 6 * T ^ 5 * W ^ 4 + 786432 * X ^ 6 * T ^ 5 * W ^ 5) * r_G_2 + (12288 * X ^ 2 * T ^ 5 * W ^ 2 - 12288 * X ^ 2 * T ^ 5 * W ^ 3 + 3072 * X ^ 2 * T ^ 5 * W ^ 4 - 24576 * X ^ 2 * T ^ 6 * W ^ 2 * G + 24576 * X ^ 2 * T ^ 6 * W ^ 3 * G - 6144 * X ^ 2 * T ^ 6 * W ^ 4 * G - 163840 * X ^ 3 * T ^ 5 * W ^ 2 + 163840 * X ^ 3 * T ^ 5 * W ^ 3 - 40960 * X ^ 3 * T ^ 5 * W ^ 4 + 327680 * X ^ 3 * T ^ 6 * W ^ 2 * G - 327680 * X ^ 3 * T ^ 6 * W ^ 3 * G + 81920 * X ^ 3 * T ^ 6 * W ^ 4 * G + 2621440 * X ^ 5 * T ^ 5 * W ^ 2 - 2621440 * X ^ 5 * T ^ 5 * W ^ 3 + 655360 * X ^ 5 * T ^ 5 * W ^ 4 - 5242880 * X ^ 5 * T ^ 6 * W ^ 2 * G + 5242880 * X ^ 5 * T ^ 6 * W ^ 3 * G - 1310720 * X ^ 5 * T ^ 6 * W ^ 4 * G - 3145728 * X ^ 6 * T ^ 5 * W ^ 2 + 3145728 * X ^ 6 * T ^ 5 * W ^ 3 - 786432 * X ^ 6 * T ^ 5 * W ^ 4 + 6291456 * X ^ 6 * T ^ 6 * W ^ 2 * G - 6291456 * X ^ 6 * T ^ 6 * W ^ 3 * G + 1572864 * X ^ 6 * T ^ 6 * W ^ 4 * G) * r_W_2 + (-12288 * X ^ 2 * T ^ 4 * W ^ 3 + 49152 * X ^ 2 * T ^ 4 * W ^ 3 * G + 12288 * X ^ 2 * T ^ 4 * W ^ 4 - 73728 * X ^ 2 * T ^ 4 * W ^ 4 * G - 3072 * X ^ 2 * T ^ 4 * W ^ 5 + 36864 * X ^ 2 * T ^ 4 * W ^ 5 * G - 6144 * X ^ 2 * T ^ 4 * W ^ 6 * G + 163840 * X ^ 3 * T ^ 4 * W ^ 3 - 655360 * X ^ 3 * T ^ 4 * W ^ 3 * G - 163840 * X ^ 3 * T ^ 4 * W ^ 4 + 983040 * X ^ 3 * T ^ 4 * W ^ 4 * G + 40960 * X ^ 3 * T ^ 4 * W ^ 5 - 491520 * X ^ 3 * T ^ 4 * W ^ 5 * G + 81920 * X ^ 3 * T ^ 4 * W ^ 6 * G - 2621440 * X ^ 5 * T ^ 4 * W ^ 3 + 10485760 * X ^ 5 * T ^ 4 * W ^ 3 * G + 2621440 * X ^ 5 * T ^ 4 * W ^ 4 - 15728640 * X ^ 5 * T ^ 4 * W ^ 4 * G - 655360 * X ^ 5 * T ^ 4 * W ^ 5 + 7864320 * X ^ 5 * T ^ 4 * W ^ 5 * G - 1310720 * X ^ 5 * T ^ 4 * W ^ 6 * G + 3145728 * X ^ 6 * T ^ 4 * W ^ 3 - 12582912 * X ^ 6 * T ^ 4 * W ^ 3 * G - 3145728 * X ^ 6 * T ^ 4 * W ^ 4 + 18874368 * X ^ 6 * T ^ 4 * W ^ 4 * G + 786432 * X ^ 6 * T ^ 4 * W ^ 5 - 9437184 * X ^ 6 * T ^ 4 * W ^ 5 * G + 1572864 * X ^ 6 * T ^ 4 * W ^ 6 * G) * r_T_2 + (24576 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 - 24576 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 + 6144 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 5 - 65536 * X ^ 2 * T ^ 5 * W ^ 3 - 12288 * X ^ 2 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) + 65536 * X ^ 2 * T ^ 5 * W ^ 4 + 6144 * X ^ 2 * T ^ 5 * W ^ 4 * ((d⁄dX ℚ) W) - 16384 * X ^ 2 * T ^ 5 * W ^ 5 - 327680 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 + 327680 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 - 81920 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 5 - 458752 * X ^ 3 * T ^ 5 * W ^ 3 + 163840 * X ^ 3 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) + 458752 * X ^ 3 * T ^ 5 * W ^ 4 - 81920 * X ^ 3 * T ^ 5 * W ^ 4 * ((d⁄dX ℚ) W) - 114688 * X ^ 3 * T ^ 5 * W ^ 5 - 2621440 * X ^ 4 * T ^ 5 * W ^ 3 + 2621440 * X ^ 4 * T ^ 5 * W ^ 4 - 655360 * X ^ 4 * T ^ 5 * W ^ 5 + 5242880 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 - 5242880 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 + 1310720 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 5 + 9437184 * X ^ 5 * T ^ 5 * W ^ 3 - 2621440 * X ^ 5 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) - 9437184 * X ^ 5 * T ^ 5 * W ^ 4 + 1310720 * X ^ 5 * T ^ 5 * W ^ 4 * ((d⁄dX ℚ) W) + 2359296 * X ^ 5 * T ^ 5 * W ^ 5 - 6291456 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 + 6291456 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 - 1572864 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 5 + 3145728 * X ^ 6 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) - 1572864 * X ^ 6 * T ^ 5 * W ^ 4 * ((d⁄dX ℚ) W)) * r_G_1 + (-24576 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 2 + 24576 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 - 6144 * X ^ 2 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 - 24576 * X ^ 2 * T ^ 5 + 49152 * X ^ 2 * T ^ 5 * W - 12288 * X ^ 2 * T ^ 5 * W * ((d⁄dX ℚ) W) + 47104 * X ^ 2 * T ^ 5 * W ^ 2 + 24576 * X ^ 2 * T ^ 5 * W ^ 2 * ((d⁄dX ℚ) W) - 65536 * X ^ 2 * T ^ 5 * W ^ 3 - 9216 * X ^ 2 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) + 16384 * X ^ 2 * T ^ 5 * W ^ 4 - 12288 * X ^ 2 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 + 49152 * X ^ 2 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 * G + 6144 * X ^ 2 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 - 49152 * X ^ 2 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 * G + 12288 * X ^ 2 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 4 * G + 49152 * X ^ 2 * T ^ 6 * G - 98304 * X ^ 2 * T ^ 6 * W * G + 24576 * X ^ 2 * T ^ 6 * W * ((d⁄dX ℚ) W) * G - 94208 * X ^ 2 * T ^ 6 * W ^ 2 * G - 49152 * X ^ 2 * T ^ 6 * W ^ 2 * ((d⁄dX ℚ) W) * G + 131072 * X ^ 2 * T ^ 6 * W ^ 3 * G + 18432 * X ^ 2 * T ^ 6 * W ^ 3 * ((d⁄dX ℚ) W) * G - 32768 * X ^ 2 * T ^ 6 * W ^ 4 * G + 327680 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 2 - 327680 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 + 81920 * X ^ 3 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 + 327680 * X ^ 3 * T ^ 5 - 655360 * X ^ 3 * T ^ 5 * W + 163840 * X ^ 3 * T ^ 5 * W * ((d⁄dX ℚ) W) + 704512 * X ^ 3 * T ^ 5 * W ^ 2 - 327680 * X ^ 3 * T ^ 5 * W ^ 2 * ((d⁄dX ℚ) W) - 458752 * X ^ 3 * T ^ 5 * W ^ 3 + 122880 * X ^ 3 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) + 114688 * X ^ 3 * T ^ 5 * W ^ 4 + 163840 * X ^ 3 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 - 655360 * X ^ 3 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 * G - 81920 * X ^ 3 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 + 655360 * X ^ 3 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 * G - 163840 * X ^ 3 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 4 * G - 655360 * X ^ 3 * T ^ 6 * G + 1310720 * X ^ 3 * T ^ 6 * W * G - 327680 * X ^ 3 * T ^ 6 * W * ((d⁄dX ℚ) W) * G - 1409024 * X ^ 3 * T ^ 6 * W ^ 2 * G + 655360 * X ^ 3 * T ^ 6 * W ^ 2 * ((d⁄dX ℚ) W) * G + 917504 * X ^ 3 * T ^ 6 * W ^ 3 * G - 245760 * X ^ 3 * T ^ 6 * W ^ 3 * ((d⁄dX ℚ) W) * G - 229376 * X ^ 3 * T ^ 6 * W ^ 4 * G + 2621440 * X ^ 4 * T ^ 5 * W ^ 2 - 2621440 * X ^ 4 * T ^ 5 * W ^ 3 + 655360 * X ^ 4 * T ^ 5 * W ^ 4 - 5242880 * X ^ 4 * T ^ 6 * W ^ 2 * G + 5242880 * X ^ 4 * T ^ 6 * W ^ 3 * G - 1310720 * X ^ 4 * T ^ 6 * W ^ 4 * G - 5242880 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 2 + 5242880 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 - 1310720 * X ^ 5 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 - 5242880 * X ^ 5 * T ^ 5 + 10485760 * X ^ 5 * T ^ 5 * W - 2621440 * X ^ 5 * T ^ 5 * W * ((d⁄dX ℚ) W) - 13369344 * X ^ 5 * T ^ 5 * W ^ 2 + 5242880 * X ^ 5 * T ^ 5 * W ^ 2 * ((d⁄dX ℚ) W) + 9437184 * X ^ 5 * T ^ 5 * W ^ 3 - 1966080 * X ^ 5 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) - 2359296 * X ^ 5 * T ^ 5 * W ^ 4 - 2621440 * X ^ 5 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 + 10485760 * X ^ 5 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 * G + 1310720 * X ^ 5 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 - 10485760 * X ^ 5 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 * G + 2621440 * X ^ 5 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 4 * G + 10485760 * X ^ 5 * T ^ 6 * G - 20971520 * X ^ 5 * T ^ 6 * W * G + 5242880 * X ^ 5 * T ^ 6 * W * ((d⁄dX ℚ) W) * G + 26738688 * X ^ 5 * T ^ 6 * W ^ 2 * G - 10485760 * X ^ 5 * T ^ 6 * W ^ 2 * ((d⁄dX ℚ) W) * G - 18874368 * X ^ 5 * T ^ 6 * W ^ 3 * G + 3932160 * X ^ 5 * T ^ 6 * W ^ 3 * ((d⁄dX ℚ) W) * G + 4718592 * X ^ 5 * T ^ 6 * W ^ 4 * G + 6291456 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 2 - 6291456 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 3 + 1572864 * X ^ 6 * T ^ 4 * ((d⁄dX ℚ) T) * W ^ 4 + 6291456 * X ^ 6 * T ^ 5 - 12582912 * X ^ 6 * T ^ 5 * W + 3145728 * X ^ 6 * T ^ 5 * W * ((d⁄dX ℚ) W) + 4718592 * X ^ 6 * T ^ 5 * W ^ 2 - 6291456 * X ^ 6 * T ^ 5 * W ^ 2 * ((d⁄dX ℚ) W) + 2359296 * X ^ 6 * T ^ 5 * W ^ 3 * ((d⁄dX ℚ) W) + 3145728 * X ^ 6 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 - 12582912 * X ^ 6 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 2 * G - 1572864 * X ^ 6 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 + 12582912 * X ^ 6 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 3 * G - 3145728 * X ^ 6 * T ^ 5 * ((d⁄dX ℚ) T) * W ^ 4 * G - 12582912 * X ^ 6 * T ^ 6 * G + 25165824 * X ^ 6 * T ^ 6 * W * G - 6291456 * X ^ 6 * T ^ 6 * W * ((d⁄dX ℚ) W) * G - 9437184 * X ^ 6 * T ^ 6 * W ^ 2 * G + 12582912 * X ^ 6 * T ^ 6 * W ^ 2 * ((d⁄dX ℚ) W) * G - 4718592 * X ^ 6 * T ^ 6 * W ^ 3 * ((d⁄dX ℚ) W) * G) * r_W_1 + (-73728 * X ^ 2 * T ^ 2 * W ^ 3 + 294912 * X ^ 2 * T ^ 2 * W ^ 3 * G + 73728 * X ^ 2 * T ^ 2 * W ^ 4 - 442368 * X ^ 2 * T ^ 2 * W ^ 4 * G - 18432 * X ^ 2 * T ^ 2 * W ^ 5 + 221184 * X ^ 2 * T ^ 2 * W ^ 5 * G - 36864 * X ^ 2 * T ^ 2 * W ^ 6 * G - 49152 * X ^ 2 * T ^ 3 * W ^ 2 + 49152 * X ^ 2 * T ^ 3 * W ^ 3 - 12288 * X ^ 2 * T ^ 3 * W ^ 4 + 36864 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 - 147456 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 * G - 36864 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 + 221184 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 * G + 9216 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 - 110592 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 * G + 18432 * X ^ 2 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 6 * G - 24576 * X ^ 2 * T ^ 4 * W ^ 2 + 98304 * X ^ 2 * T ^ 4 * W ^ 2 * G - 53248 * X ^ 2 * T ^ 4 * W ^ 3 + 163840 * X ^ 2 * T ^ 4 * W ^ 3 * G + 65536 * X ^ 2 * T ^ 4 * W ^ 4 - 368640 * X ^ 2 * T ^ 4 * W ^ 4 * G - 16384 * X ^ 2 * T ^ 4 * W ^ 5 + 196608 * X ^ 2 * T ^ 4 * W ^ 5 * G - 32768 * X ^ 2 * T ^ 4 * W ^ 6 * G + 983040 * X ^ 3 * T ^ 2 * W ^ 3 - 3932160 * X ^ 3 * T ^ 2 * W ^ 3 * G - 983040 * X ^ 3 * T ^ 2 * W ^ 4 + 5898240 * X ^ 3 * T ^ 2 * W ^ 4 * G + 245760 * X ^ 3 * T ^ 2 * W ^ 5 - 2949120 * X ^ 3 * T ^ 2 * W ^ 5 * G + 491520 * X ^ 3 * T ^ 2 * W ^ 6 * G + 655360 * X ^ 3 * T ^ 3 * W ^ 2 - 655360 * X ^ 3 * T ^ 3 * W ^ 3 + 163840 * X ^ 3 * T ^ 3 * W ^ 4 - 491520 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 + 1966080 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 * G + 491520 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 - 2949120 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 * G - 122880 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 + 1474560 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 * G - 245760 * X ^ 3 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 6 * G + 327680 * X ^ 3 * T ^ 4 * W ^ 2 - 1310720 * X ^ 3 * T ^ 4 * W ^ 2 * G - 622592 * X ^ 3 * T ^ 4 * W ^ 3 + 3145728 * X ^ 3 * T ^ 4 * W ^ 3 * G + 458752 * X ^ 3 * T ^ 4 * W ^ 4 - 3080192 * X ^ 3 * T ^ 4 * W ^ 4 * G - 114688 * X ^ 3 * T ^ 4 * W ^ 5 + 1376256 * X ^ 3 * T ^ 4 * W ^ 5 * G - 229376 * X ^ 3 * T ^ 4 * W ^ 6 * G - 2621440 * X ^ 4 * T ^ 4 * W ^ 3 + 10485760 * X ^ 4 * T ^ 4 * W ^ 3 * G + 2621440 * X ^ 4 * T ^ 4 * W ^ 4 - 15728640 * X ^ 4 * T ^ 4 * W ^ 4 * G - 655360 * X ^ 4 * T ^ 4 * W ^ 5 + 7864320 * X ^ 4 * T ^ 4 * W ^ 5 * G - 1310720 * X ^ 4 * T ^ 4 * W ^ 6 * G - 15728640 * X ^ 5 * T ^ 2 * W ^ 3 + 62914560 * X ^ 5 * T ^ 2 * W ^ 3 * G + 15728640 * X ^ 5 * T ^ 2 * W ^ 4 - 94371840 * X ^ 5 * T ^ 2 * W ^ 4 * G - 3932160 * X ^ 5 * T ^ 2 * W ^ 5 + 47185920 * X ^ 5 * T ^ 2 * W ^ 5 * G - 7864320 * X ^ 5 * T ^ 2 * W ^ 6 * G - 10485760 * X ^ 5 * T ^ 3 * W ^ 2 + 10485760 * X ^ 5 * T ^ 3 * W ^ 3 - 2621440 * X ^ 5 * T ^ 3 * W ^ 4 + 7864320 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 - 31457280 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 * G - 7864320 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 + 47185920 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 * G + 1966080 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 - 23592960 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 * G + 3932160 * X ^ 5 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 6 * G - 5242880 * X ^ 5 * T ^ 4 * W ^ 2 + 20971520 * X ^ 5 * T ^ 4 * W ^ 2 * G + 12058624 * X ^ 5 * T ^ 4 * W ^ 3 - 58720256 * X ^ 5 * T ^ 4 * W ^ 3 * G - 9437184 * X ^ 5 * T ^ 4 * W ^ 4 + 61865984 * X ^ 5 * T ^ 4 * W ^ 4 * G + 2359296 * X ^ 5 * T ^ 4 * W ^ 5 - 28311552 * X ^ 5 * T ^ 4 * W ^ 5 * G + 4718592 * X ^ 5 * T ^ 4 * W ^ 6 * G + 18874368 * X ^ 6 * T ^ 2 * W ^ 3 - 75497472 * X ^ 6 * T ^ 2 * W ^ 3 * G - 18874368 * X ^ 6 * T ^ 2 * W ^ 4 + 113246208 * X ^ 6 * T ^ 2 * W ^ 4 * G + 4718592 * X ^ 6 * T ^ 2 * W ^ 5 - 56623104 * X ^ 6 * T ^ 2 * W ^ 5 * G + 9437184 * X ^ 6 * T ^ 2 * W ^ 6 * G + 12582912 * X ^ 6 * T ^ 3 * W ^ 2 - 12582912 * X ^ 6 * T ^ 3 * W ^ 3 + 3145728 * X ^ 6 * T ^ 3 * W ^ 4 - 9437184 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 + 37748736 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 3 * G + 9437184 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 - 56623104 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 4 * G - 2359296 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 + 28311552 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 5 * G - 4718592 * X ^ 6 * T ^ 3 * ((d⁄dX ℚ) T) * W ^ 6 * G + 6291456 * X ^ 6 * T ^ 4 * W ^ 2 - 25165824 * X ^ 6 * T ^ 4 * W ^ 2 * G - 3145728 * X ^ 6 * T ^ 4 * W ^ 3 + 25165824 * X ^ 6 * T ^ 4 * W ^ 3 * G - 6291456 * X ^ 6 * T ^ 4 * W ^ 4 * G) * r_T_1 + (-147456 * X ^ 2 * T * W ^ 3 + 147456 * X ^ 2 * T * W ^ 4 - 36864 * X ^ 2 * T * W ^ 5 - 49152 * X ^ 2 * T ^ 3 * W ^ 2 - 106496 * X ^ 2 * T ^ 3 * W ^ 3 + 131072 * X ^ 2 * T ^ 3 * W ^ 4 - 32768 * X ^ 2 * T ^ 3 * W ^ 5 + 24576 * X ^ 2 * T ^ 5 - 36864 * X ^ 2 * T ^ 5 * W - 65536 * X ^ 2 * T ^ 5 * W ^ 2 + 311296 * X ^ 2 * T ^ 5 * W ^ 3 - 278528 * X ^ 2 * T ^ 5 * W ^ 4 + 69632 * X ^ 2 * T ^ 5 * W ^ 5 + 1966080 * X ^ 3 * T * W ^ 3 - 1966080 * X ^ 3 * T * W ^ 4 + 491520 * X ^ 3 * T * W ^ 5 + 655360 * X ^ 3 * T ^ 3 * W ^ 2 - 1245184 * X ^ 3 * T ^ 3 * W ^ 3 + 917504 * X ^ 3 * T ^ 3 * W ^ 4 - 229376 * X ^ 3 * T ^ 3 * W ^ 5 - 327680 * X ^ 3 * T ^ 5 + 491520 * X ^ 3 * T ^ 5 * W - 458752 * X ^ 3 * T ^ 5 * W ^ 2 + 884736 * X ^ 3 * T ^ 5 * W ^ 3 - 655360 * X ^ 3 * T ^ 5 * W ^ 4 + 163840 * X ^ 3 * T ^ 5 * W ^ 5 - 5242880 * X ^ 4 * T ^ 3 * W ^ 3 + 5242880 * X ^ 4 * T ^ 3 * W ^ 4 - 1310720 * X ^ 4 * T ^ 3 * W ^ 5 - 2621440 * X ^ 4 * T ^ 5 * W ^ 2 + 3670016 * X ^ 4 * T ^ 5 * W ^ 3 - 2359296 * X ^ 4 * T ^ 5 * W ^ 4 + 589824 * X ^ 4 * T ^ 5 * W ^ 5 - 31457280 * X ^ 5 * T * W ^ 3 + 31457280 * X ^ 5 * T * W ^ 4 - 7864320 * X ^ 5 * T * W ^ 5 - 10485760 * X ^ 5 * T ^ 3 * W ^ 2 + 24117248 * X ^ 5 * T ^ 3 * W ^ 3 - 18874368 * X ^ 5 * T ^ 3 * W ^ 4 + 4718592 * X ^ 5 * T ^ 3 * W ^ 5 + 5242880 * X ^ 5 * T ^ 5 - 7864320 * X ^ 5 * T ^ 5 * W + 9437184 * X ^ 5 * T ^ 5 * W ^ 2 - 4718592 * X ^ 5 * T ^ 5 * W ^ 3 + 37748736 * X ^ 6 * T * W ^ 3 - 37748736 * X ^ 6 * T * W ^ 4 + 9437184 * X ^ 6 * T * W ^ 5 + 12582912 * X ^ 6 * T ^ 3 * W ^ 2 - 6291456 * X ^ 6 * T ^ 3 * W ^ 3 - 6291456 * X ^ 6 * T ^ 5 + 9437184 * X ^ 6 * T ^ 5 * W) * r_G_0 + (958464 * X ^ 2 * T - 1032192 * X ^ 2 * T * W + 958464 * X ^ 2 * T * W ^ 2 - 442368 * X ^ 2 * T * W ^ 3 + 73728 * X ^ 2 * T * W ^ 4 + 851968 * X ^ 2 * T ^ 3 - 917504 * X ^ 2 * T ^ 3 * W + 851968 * X ^ 2 * T ^ 3 * W ^ 2 - 393216 * X ^ 2 * T ^ 3 * W ^ 3 + 65536 * X ^ 2 * T ^ 3 * W ^ 4 - 1810432 * X ^ 2 * T ^ 5 + 1949696 * X ^ 2 * T ^ 5 * W - 1810432 * X ^ 2 * T ^ 5 * W ^ 2 + 835584 * X ^ 2 * T ^ 5 * W ^ 3 - 139264 * X ^ 2 * T ^ 5 * W ^ 4 - 49152 * X ^ 2 * T ^ 6 + 73728 * X ^ 2 * T ^ 6 * W + 81920 * X ^ 2 * T ^ 6 * W ^ 2 - 155648 * X ^ 2 * T ^ 6 * W ^ 3 + 49152 * X ^ 2 * T ^ 6 * W ^ 4 - 8650752 * X ^ 3 * T + 11993088 * X ^ 3 * T * W - 12484608 * X ^ 3 * T * W ^ 2 + 5898240 * X ^ 3 * T * W ^ 3 - 983040 * X ^ 3 * T * W ^ 4 + 9633792 * X ^ 3 * T ^ 3 - 7995392 * X ^ 3 * T ^ 3 * W + 6225920 * X ^ 3 * T ^ 3 * W ^ 2 - 2752512 * X ^ 3 * T ^ 3 * W ^ 3 + 458752 * X ^ 3 * T ^ 3 * W ^ 4 - 12058624 * X ^ 3 * T ^ 5 + 7929856 * X ^ 3 * T ^ 5 * W - 4816896 * X ^ 3 * T ^ 5 * W ^ 2 + 1966080 * X ^ 3 * T ^ 5 * W ^ 3 - 327680 * X ^ 3 * T ^ 5 * W ^ 4 + 851968 * X ^ 3 * T ^ 6 - 1277952 * X ^ 3 * T ^ 6 * W + 1441792 * X ^ 3 * T ^ 6 * W ^ 2 - 851968 * X ^ 3 * T ^ 6 * W ^ 3 + 196608 * X ^ 3 * T ^ 6 * W ^ 4 - 53870592 * X ^ 4 * T + 23592960 * X ^ 4 * T * W - 3932160 * X ^ 4 * T * W ^ 2 + 60817408 * X ^ 4 * T ^ 3 - 47710208 * X ^ 4 * T ^ 3 * W + 35913728 * X ^ 4 * T ^ 3 * W ^ 2 - 15728640 * X ^ 4 * T ^ 3 * W ^ 3 + 2621440 * X ^ 4 * T ^ 3 * W ^ 4 - 35913728 * X ^ 4 * T ^ 5 + 24379392 * X ^ 4 * T ^ 5 * W - 16646144 * X ^ 4 * T ^ 5 * W ^ 2 + 7077888 * X ^ 4 * T ^ 5 * W ^ 3 - 1179648 * X ^ 4 * T ^ 5 * W ^ 4 - 3407872 * X ^ 4 * T ^ 6 + 5111808 * X ^ 4 * T ^ 6 * W - 3932160 * X ^ 4 * T ^ 6 * W ^ 2 + 1179648 * X ^ 4 * T ^ 6 * W ^ 3 + 188743680 * X ^ 5 * T - 220200960 * X ^ 5 * T * W + 204472320 * X ^ 5 * T * W ^ 2 - 94371840 * X ^ 5 * T * W ^ 3 + 15728640 * X ^ 5 * T * W ^ 4 + 31457280 * X ^ 5 * T ^ 3 + 69206016 * X ^ 5 * T ^ 3 * W - 112197632 * X ^ 5 * T ^ 3 * W ^ 2 + 56623104 * X ^ 5 * T ^ 3 * W ^ 3 - 9437184 * X ^ 5 * T ^ 3 * W ^ 4 - 71303168 * X ^ 5 * T ^ 5 + 28311552 * X ^ 5 * T ^ 5 * W - 4718592 * X ^ 5 * T ^ 5 * W ^ 2 + 3145728 * X ^ 5 * T ^ 6 - 4718592 * X ^ 5 * T ^ 6 * W + 635437056 * X ^ 6 * T - 113246208 * X ^ 6 * T * W - 182452224 * X ^ 6 * T * W ^ 2 + 113246208 * X ^ 6 * T * W ^ 3 - 18874368 * X ^ 6 * T * W ^ 4 - 486539264 * X ^ 6 * T ^ 3 + 226492416 * X ^ 6 * T ^ 3 * W - 37748736 * X ^ 6 * T ^ 3 * W ^ 2 - 18874368 * X ^ 6 * T ^ 5 - 805306368 * X ^ 7 * T + 452984832 * X ^ 7 * T * W - 75497472 * X ^ 7 * T * W ^ 2 - 150994944 * X ^ 7 * T ^ 3 - 301989888 * X ^ 8 * T) * r_W_0 + (-958464 * X ^ 2 * T + 1032192 * X ^ 2 * T * W - 1810432 * X ^ 2 * T ^ 3 + 1949696 * X ^ 2 * T ^ 3 * W + 983040 * X ^ 3 * T - 3735552 * X ^ 3 * T * W - 19300352 * X ^ 3 * T ^ 3 + 15728640 * X ^ 3 * T ^ 3 * W + 92405760 * X ^ 4 * T - 86507520 * X ^ 4 * T * W - 84148224 * X ^ 4 * T ^ 3 + 56098816 * X ^ 4 * T ^ 3 * W + 396361728 * X ^ 5 * T - 220200960 * X ^ 5 * T * W - 214958080 * X ^ 5 * T ^ 3 + 125829120 * X ^ 5 * T ^ 3 * W + 195035136 * X ^ 6 * T + 113246208 * X ^ 6 * T * W - 304087040 * X ^ 6 * T ^ 3 + 113246208 * X ^ 6 * T ^ 3 * W - 956301312 * X ^ 7 * T + 452984832 * X ^ 7 * T * W - 75497472 * X ^ 7 * T ^ 3 - 301989888 * X ^ 8 * T) * r_T_0
  exact (mul_eq_zero.mp key).resolve_left hM

theorem OMA.a268600_xd (f : ℚ⟦X⟧) (n : ℕ) : coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem OMA.a268600_crec (G : ℚ⟦X⟧)
    (ode : -12 * X ^ 2 - 3 * X ^ 2 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 16 * X ^ 2 * ((d⁄dX ℚ) G) + 68 * X ^ 2 * G - 48 * X ^ 3 + 40 * X ^ 3 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) - 112 * X ^ 3 * ((d⁄dX ℚ) G) + 160 * X ^ 3 * G - 640 * X ^ 4 * ((d⁄dX ℚ) G) + 576 * X ^ 4 * G - 640 * X ^ 5 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) + 2304 * X ^ 5 * ((d⁄dX ℚ) G) + 768 * X ^ 6 * ((d⁄dX ℚ) ((d⁄dX ℚ) G)) = 0) (k : ℕ) :
    (-3*(k : ℚ) ^ 2 - 21*(k : ℚ) - 36) * coeff (k + 4) G + (40*(k : ℚ) ^ 2 + 184*(k : ℚ) + 192) * coeff (k + 3) G + (-112*(k : ℚ) - 156) * coeff (k + 2) G + (-640*(k : ℚ) ^ 2 - 1280*(k : ℚ) - 480) * coeff (k + 1) G + (768*(k : ℚ) ^ 2 + 1536*(k : ℚ) + 576) * coeff (k) G = 0 := by
  have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
  have k40 : (40 : ℚ⟦X⟧) = C (40 : ℚ) := (map_ofNat C 40).symm
  have k48 : (48 : ℚ⟦X⟧) = C (48 : ℚ) := (map_ofNat C 48).symm
  have k56 : (56 : ℚ⟦X⟧) = C (56 : ℚ) := (map_ofNat C 56).symm
  have k68 : (68 : ℚ⟦X⟧) = C (68 : ℚ) := (map_ofNat C 68).symm
  have k112 : (112 : ℚ⟦X⟧) = C (112 : ℚ) := (map_ofNat C 112).symm
  have k160 : (160 : ℚ⟦X⟧) = C (160 : ℚ) := (map_ofNat C 160).symm
  have k576 : (576 : ℚ⟦X⟧) = C (576 : ℚ) := (map_ofNat C 576).symm
  have k640 : (640 : ℚ⟦X⟧) = C (640 : ℚ) := (map_ofNat C 640).symm
  have k768 : (768 : ℚ⟦X⟧) = C (768 : ℚ) := (map_ofNat C 768).symm
  have k1536 : (1536 : ℚ⟦X⟧) = C (1536 : ℚ) := (map_ofNat C 1536).symm
  have e : -((3 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 0)) + (3 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 0) + (40 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 1) - (56 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 1) - (112 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 2) + (68 : ℚ⟦X⟧) * (G * X ^ 2) - (640 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 3) + (160 : ℚ⟦X⟧) * (G * X ^ 3) + (768 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) (X * (d⁄dX ℚ) G)) * X ^ 4) + (1536 : ℚ⟦X⟧) * ((X * (d⁄dX ℚ) G) * X ^ 4) + (576 : ℚ⟦X⟧) * (G * X ^ 4) - (48 : ℚ⟦X⟧) * (1 * X ^ 3) - (12 : ℚ⟦X⟧) * (1 * X ^ 2) = 0 := by
    have h := ode
    try simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul]
    linear_combination h
  rw [k3, k12, k40, k48, k56, k68, k112, k160, k576, k640, k768, k1536] at e
  have hc := congrArg (coeff (k + 4)) e
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', OMA.a268600_xd,
    coeff_one] at hc
  have c1 : (1 : ℕ) ≤ k + 4 := by omega
  have s1 : k + 4 - 1 = k + 3 := by omega
  have c2 : (2 : ℕ) ≤ k + 4 := by omega
  have s2 : k + 4 - 2 = k + 2 := by omega
  have c3 : (3 : ℕ) ≤ k + 4 := by omega
  have s3 : k + 4 - 3 = k + 1 := by omega
  have c4 : (4 : ℕ) ≤ k + 4 := by omega
  have s4 : k + 4 - 4 = k := by omega
  have t0 : ¬ (k + 4 = 0) := by omega
  have t1 : ¬ (k + 3 = 0) := by omega
  have t2 : ¬ (k + 2 = 0) := by omega
  have t3 : ¬ (k + 1 = 0) := by omega
  simp only [c1, s1, c2, s2, c3, s3, c4, s4, t0, t1, t2, t3, zero_le, if_true, if_false, Nat.sub_zero] at hc
  push_cast at hc
  linear_combination hc

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268600.main := by
  intro T W G h1 h2 h3 h4 h5 h6 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hcT : constantCoeff T = 1 := by
    simpa using h2
  have hcW : constantCoeff W = 1 := by
    simpa using h4
  have hM : (32768 * T ^ 6 * W ^ 3 - 49152 * T ^ 6 * W ^ 4 + 24576 * T ^ 6 * W ^ 5 - 4096 * T ^ 6 * W ^ 6 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero, hcT, hcW] at h2
    norm_num at h2
  have ode := OMA.a268600_ode T W G (by linear_combination h1) (by linear_combination h3) (by linear_combination h5) hM
  have hc := OMA.a268600_crec G ode k
  have zm4 : k + 4 - 4 = k := by omega
  have zm3 : k + 4 - 3 = k + 1 := by omega
  have zm2 : k + 4 - 2 = k + 2 := by omega
  have zm1 : k + 4 - 1 = k + 3 := by omega
  rw [zm4, zm3, zm2, zm1]
  push_cast
  linear_combination (1 / 1 : ℚ) * hc
