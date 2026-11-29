import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H2 (reduction head 355c5362d5): the digit box, the
-- residues c below p ^ (R + 1) with c % p = i and the next R base-p digits all below p / 2, has at most
-- ((p + 1) / 2) ^ R elements.
-- c maps injectively to c / p (its lowest digit is fixed to i), and c / p lies below p ^ R with all its
-- R lowest digits below p / 2. Those numbers are counted by induction on R: d maps injectively to the
-- pair (d % p, d / p) in range ((p + 1) / 2) times the same set for R - 1.

open Finset

namespace OMA.Desk1R41Digits

theorem lowDigitsCount (p : ℕ) (hp : 0 < p) : ∀ R : ℕ,
    ((range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p).card ≤
      ((p + 1) / 2) ^ R := by
  intro R
  induction R with
  | zero =>
    calc _ ≤ (range (p ^ 0)).card := card_filter_le _ _
      _ = ((p + 1) / 2) ^ 0 := by simp
  | succ R ih =>
    calc _ ≤ ((range ((p + 1) / 2)) ×ˢ
          ((range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p)).card := by
          apply card_le_card_of_injOn (fun d => (d % p, d / p))
          · intro d hd
            rw [coe_filter, Set.mem_ofPred_eq, mem_range] at hd
            obtain ⟨hdlt, hdig⟩ := hd
            rw [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, coe_filter, Set.mem_ofPred_eq,
              mem_range]
            refine ⟨?_, ?_, ?_⟩
            · have h0 := hdig 0 (by simp)
              rw [pow_zero, Nat.div_one] at h0
              show d % p < (p + 1) / 2
              omega
            · show d / p < p ^ R
              rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
              exact hdlt
            · intro r hr
              have h1 := hdig (r + 1) (by rw [mem_range] at hr ⊢; omega)
              show 2 * ((d / p / p ^ r) % p) < p
              rwa [Nat.div_div_eq_div_mul, ← pow_succ']
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, hab.1, hab.2]
      _ ≤ ((p + 1) / 2) ^ (R + 1) := by
          rw [card_product, card_range, pow_succ']
          exact Nat.mul_le_mul_left _ ih

end OMA.Desk1R41Digits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H2 := by
  intro p R i hp
  have hp0 : 0 < p := hp.pos
  calc _ ≤ ((range (p ^ R)).filter fun d => ∀ r ∈ range R, 2 * ((d / p ^ r) % p) < p).card := by
        apply card_le_card_of_injOn (fun c => c / p)
        · intro c hc
          rw [coe_filter, Set.mem_ofPred_eq, mem_range] at hc
          obtain ⟨hclt, _, hdig⟩ := hc
          rw [coe_filter, Set.mem_ofPred_eq, mem_range]
          refine ⟨?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
            exact hclt
          · intro r hr
            have h1 := hdig r hr
            show 2 * ((c / p / p ^ r) % p) < p
            rwa [Nat.div_div_eq_div_mul, ← pow_succ']
        · intro a ha b hb hab
          rw [coe_filter, Set.mem_ofPred_eq] at ha hb
          have hab' : a / p = b / p := hab
          rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, ha.2.1, hb.2.1, hab']
    _ ≤ ((p + 1) / 2) ^ R := OMA.Desk1R41Digits.lowDigitsCount p hp0 R

