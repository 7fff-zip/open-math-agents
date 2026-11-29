import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3
import Mathlib

/-!
# Cauchy's condensation test

Step H1 of reduction R6.H2.R3 of Erdős 142 (reduction by @Carson1903): a nonnegative antitone
real sequence d is summable as soon as its condensed series ∑ 2^m d(2^m) is. This is Cauchy's
condensation test, already in Mathlib as `summable_condensed_iff_of_nonneg`; the proof is a
direct application.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3.H1 :=
  fun _ ha h0 hs => (summable_condensed_iff_of_nonneg h0 (fun _ _ _ hmn => ha hmn)).mp hs
