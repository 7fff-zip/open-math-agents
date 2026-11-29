import OMAStatements.S_oeis_a147800
import Mathlib

namespace OMA_A147800_Proof

open UniqueFactorizationMonoid

/-- For odd `B` and `0 < m < B`, the radical of `m * (B - m)` is even. -/
theorem even_radical_mul_sub {B m : ℕ} (hB : Odd B) (h0 : 0 < m) (hm : m < B) :
    Even (radical (m * (B - m))) := by
  have hne : m * (B - m) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h2 : 2 ∣ m * (B - m) := by
    rcases Nat.even_or_odd m with he | ho
    · exact Dvd.dvd.mul_right (even_iff_two_dvd.mp he) _
    · have : Even (B - m) := Nat.Odd.sub_odd hB ho
      exact Dvd.dvd.mul_left (even_iff_two_dvd.mp this) _
  have hirr : Irreducible (2 : ℕ) := Nat.prime_iff.mp Nat.prime_two |>.irreducible
  exact even_iff_two_dvd.mpr ((dvd_radical_iff_of_irreducible hirr hne).mpr h2)

/-- The minimum over a nonempty set all of whose elements are even is even. -/
theorem even_sInf {s : Set ℕ} (hne : s.Nonempty) (h : ∀ r ∈ s, Even r) : Even (sInf s) :=
  h _ (Nat.sInf_mem hne)

end OMA_A147800_Proof

open OMA_A147800_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a147800.main := by
  intro n hn
  unfold OMA.S_oeis_a147800.a
  apply even_sInf
  · exact ⟨_, 1, by norm_num, Nat.one_lt_pow (by omega) (by norm_num), rfl⟩
  · rintro r ⟨m, hc, hlt, rfl⟩
    have h0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · norm_num at hc
      · exact h
    exact even_radical_mul_sub (Odd.pow (by decide)) h0 hlt
