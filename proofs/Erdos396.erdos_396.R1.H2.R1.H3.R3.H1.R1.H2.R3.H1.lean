import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3
import Mathlib

open Finset
open scoped Classical

namespace OMAA6deDigitsAP

theorem carry (p m s : ℕ) (hr : p ≤ 2 * (m / p ^ s % p)) : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ s * p = p * p ^ s := by ring
    _ ≤ 2 * (m / p ^ s % p) * p ^ s := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ s * (m / p ^ s % p)) := by ring
    _ ≤ 2 * (m % p ^ s + p ^ s * (m / p ^ s % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem part1 : ∀ m p : ℕ, p.Prime → 0 < m →
    ((Finset.range (Nat.log p m + 1)).filter
      (fun s => p ≤ 2 * ((m / p ^ s) % p))).card ≤
    ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  intro m p hp _
  apply Finset.card_le_card_of_injOn (fun s => s + 1)
  · intro s hs
    simp only [coe_filter, Set.mem_setOf_eq, mem_range, mem_Ico] at hs ⊢
    have hc := carry p m s hs.2
    have hle : 2 * (m % p ^ (s + 1)) ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.mod_le _ _)
    have hlog := Nat.le_log_of_pow_le hp.one_lt (hc.trans hle)
    exact ⟨⟨by omega, by omega⟩, hc⟩
  · intro a _ b _ h
    simp only at h
    omega

theorem transfer (P : ℕ → Prop) [DecidablePred P] (Q r d M : ℕ) (hQ : 0 < Q)
    (h : ∃ T ≥ max M 1, T ≤ d * ((range T).filter fun t => P (Q * t + r)).card) :
    ∃ N ≥ M, N ≤ (Q + r) * d * ((range N).filter P).card := by
  obtain ⟨T, hT, hTd⟩ := h
  have hMT : M ≤ T := le_of_max_le_left hT
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  refine ⟨Q * T + r, ?_, ?_⟩
  · have : T ≤ Q * T := Nat.le_mul_of_pos_left T hQ
    omega
  · have hG : ((range T).filter fun t => P (Q * t + r)).card ≤ ((range (Q * T + r)).filter P).card := by
      apply Finset.card_le_card_of_injOn (fun t => Q * t + r)
      · intro t ht
        simp only [coe_filter, Set.mem_setOf_eq, mem_range] at ht ⊢
        refine ⟨?_, ht.2⟩
        have : Q * t < Q * T := Nat.mul_lt_mul_of_pos_left ht.1 hQ
        omega
      · intro a _ b _ hab
        simp only at hab
        exact Nat.eq_of_mul_eq_mul_left hQ (by omega)
    generalize ((range T).filter fun t => P (Q * t + r)).card = G at hG hTd
    generalize ((range (Q * T + r)).filter P).card = G' at hG
    have h1 : 1 ≤ d * G := by omega
    have h2 : d * G ≤ d * G' := Nat.mul_le_mul_left d hG
    calc Q * T + r ≤ Q * (d * G) + r * (d * G) := by
          have := Nat.mul_le_mul_left Q hTd
          have := Nat.le_mul_of_pos_right r h1
          omega
      _ = (Q + r) * (d * G) := by ring
      _ ≤ (Q + r) * (d * G') := Nat.mul_le_mul_left _ h2
      _ = (Q + r) * d * G' := by ring

theorem main : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  refine ⟨part1, ?_⟩
  intro k Q r d M hQ _ h
  exact transfer _ Q r d M hQ h

end OMAA6deDigitsAP

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := OMAA6deDigitsAP.main
