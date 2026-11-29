import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib

-- Original proof by @Hankyone.

open Finset

namespace OMA.E396R5H2

def digitBox (p R : ℕ) : Finset ℕ :=
  (range (p ^ R)).filter fun c => ∀ r ∈ range R, 2 * ((c / p ^ r) % p) < p

lemma eq_of_quotient_remainder {a b p : ℕ} (hq : a / p = b / p)
    (hr : a % p = b % p) : a = b := by
  rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hq, hr]

lemma mem_digitBox_div {c p R : ℕ} (hp : 0 < p) (hc : c < p ^ (R + 1))
    (hd : ∀ r ∈ range R, 2 * (c / p ^ (r + 1) % p) < p) : c / p ∈ digitBox p R := by
  refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ?_), ?_⟩
  · simpa only [pow_succ] using hc
  · intro r hr
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hd r hr

lemma card_digitBox {p : ℕ} (hp : 0 < p) (R : ℕ) :
    (digitBox p R).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero => simp [digitBox]
  | succ R ih =>
    have bound : (digitBox p (R + 1)).card ≤ (digitBox p R ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun c => (c / p, c % p))
      · intro c hc
        obtain ⟨hc, hd⟩ := mem_filter.mp hc
        have h₀ := hd 0 (mem_range.mpr (Nat.succ_pos R))
        simp only [pow_zero, Nat.div_one] at h₀
        exact mem_product.mpr ⟨mem_digitBox_div hp (mem_range.mp hc)
          (fun r hr => hd (r + 1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hr)))),
          mem_range.mpr (by change c % p < (p + 1) / 2; omega)⟩
      · intro a _ b _ h
        exact eq_of_quotient_remainder (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact bound.trans (by simpa only [card_product, card_range, pow_succ] using
      (Nat.mul_le_mul_right ((p + 1) / 2) ih))

end OMA.E396R5H2

open OMA.E396R5H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H2 := by
  intro p R i hp
  refine (card_le_card_of_injOn (t := digitBox p R) (fun c => c / p) ?_ ?_).trans
    (card_digitBox hp.pos R)
  · intro c hc
    obtain ⟨hb, _, hd⟩ := mem_filter.mp hc
    exact mem_digitBox_div hp.pos (mem_range.mp hb) hd
  · intro a ha b hb h
    exact eq_of_quotient_remainder h ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
