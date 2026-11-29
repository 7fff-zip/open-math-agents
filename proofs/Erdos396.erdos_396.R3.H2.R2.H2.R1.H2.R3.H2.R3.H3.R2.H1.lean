import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- New proof of H1 of the reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R2 (proxical, PR 72290).
-- Kummer (Nat.factorization_choose) and the shift (m + i) % p ^ j = m % p ^ j + i for p ∣ m, i < p.

namespace D4Shift

open Finset

/-- Two multiples of `q` with `r < P` are at least `q` apart. -/
lemma gap (q r P : ℕ) (hr : q ∣ r) (hP : q ∣ P) (h : r < P) : r + q ≤ P := by
  obtain ⟨t, rfl⟩ := hr
  obtain ⟨s, rfl⟩ := hP
  have h1 : t < s := by
    by_contra hc
    push Not at hc
    have h2 := Nat.mul_le_mul_left q hc
    omega
  have h3 := Nat.mul_le_mul_left q (show t + 1 ≤ s by omega)
  nlinarith

/-- With `p ∣ m` and `i < p`, the window shift changes the carry test only at `j = 1`
(when `p ≤ 2 i`), and at `j ≥ 2` only if `p ^ 2 ∤ m`. -/
theorem shift (m p i : ℕ) (hp : p.Prime) (hm : 0 < m) (hip : i + 1 < p) (hpm : p ∣ m) :
    (padicValNat p m ≤ m.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) ↔
      padicValNat p m ≤ ((Icc 1 (Nat.log p (2 * (m + i)))).filter
        fun j => p ^ j ≤ 2 * ((m + i) % p ^ j)).card) := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 1 < p := hp.one_lt
  have hmp : p ≤ m := Nat.le_of_dvd hm hpm
  have hmod : ∀ j, 1 ≤ j → (m + i) % p ^ j = m % p ^ j + i := by
    intro j hj
    have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
    have hr : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpj).mpr hpm
    have hg := gap p (m % p ^ j) (p ^ j) hr hpj (Nat.mod_lt _ (pow_pos hp0 j))
    have hip' : i < p ^ j := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) p)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hip', Nat.mod_eq_of_lt (by omega)]
  have hb : Nat.log p (m + m) < Nat.log p (2 * (m + i)) + 1 := by
    have := Nat.log_mono_right (b := p) (show m + m ≤ 2 * (m + i) by omega)
    omega
  have hA : m.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (2 * (m + i)) + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
    simp only [two_mul]
  have hIcc : Icc 1 (Nat.log p (2 * (m + i))) = Ico 1 (Nat.log p (2 * (m + i)) + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hA, hIcc]
  set L := Nat.log p (2 * (m + i)) with hL
  set SA := (Ico 1 (L + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j) with hSA
  set SB := (Ico 1 (L + 1)).filter fun j => p ^ j ≤ 2 * ((m + i) % p ^ j) with hSB
  have hsub : SA ⊆ SB := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj.1).1
    rw [hmod j hj1]
    have := hj.2
    linarith
  by_cases h2i : p ≤ 2 * i
  · rw [if_pos h2i]
    have h1B : 1 ∈ SB := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨le_refl 1, ?_⟩, ?_⟩
      · have : 1 ≤ L := Nat.le_log_of_pow_le hp1 (by rw [pow_one]; omega)
        omega
      · rw [hmod 1 le_rfl, pow_one, Nat.mod_eq_zero_of_dvd hpm]
        omega
    have h1A : 1 ∉ SA := by
      rw [Finset.mem_filter]
      rintro ⟨-, h⟩
      rw [pow_one, Nat.mod_eq_zero_of_dvd hpm] at h
      omega
    by_cases hp2 : p ^ 2 ∣ m
    · have heq : SB = insert 1 SA := by
        apply Finset.Subset.antisymm
        · intro j hj
          by_cases hj1 : j = 1
          · rw [hj1]
            exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨hj.1, ?_⟩
            have hj2 : 2 ≤ j := by
              have := (Finset.mem_Ico.mp hj.1).1
              omega
            have hjb := hj.2
            rw [hmod j (by omega)] at hjb
            by_contra hc
            push Not at hc
            have hq : p ^ 2 ∣ p ^ j := pow_dvd_pow p hj2
            have hr : p ^ 2 ∣ m % p ^ j := (Nat.dvd_mod_iff hq).mpr hp2
            have hg := gap (p ^ 2) (2 * (m % p ^ j)) (p ^ j) (Dvd.dvd.mul_left hr 2) hq hc
            have hpp : 2 * i < p ^ 2 := by nlinarith
            linarith
        · intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · rw [h]
            exact h1B
          · exact hsub h
      rw [heq, Finset.card_insert_of_notMem h1A]
    · have hv : padicValNat p m ≤ 1 := by
        have := Fact.mk hp
        by_contra hc
        push Not at hc
        exact hp2 ((padicValNat_dvd_iff_le hm.ne').mpr hc)
      have hpos : 1 ≤ SB.card := Finset.card_pos.mpr ⟨1, h1B⟩
      constructor <;> intro _ <;> omega
  · rw [if_neg h2i, add_zero]
    have heq : SA = SB := by
      apply Finset.Subset.antisymm hsub
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj.1).1
      have hjb := hj.2
      rw [hmod j hj1] at hjb
      by_contra hc
      push Not at hc
      have hpj : p ∣ p ^ j := dvd_pow_self p (by omega)
      have hr : p ∣ m % p ^ j := (Nat.dvd_mod_iff hpj).mpr hpm
      have hg := gap p (2 * (m % p ^ j)) (p ^ j) (Dvd.dvd.mul_left hr 2) hpj hc
      linarith
    rw [heq]

end D4Shift

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro m p i hp hm hip hpm
  exact D4Shift.shift m p i hp hm hip hpm
