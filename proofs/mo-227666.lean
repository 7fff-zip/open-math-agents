import OMAStatements.S_mo_227666
import Mathlib

open OMA.S_mo_227666

namespace MO227666Aux

/-- One step of the De Bruijn graph of order 3: shift in the bit `b`. -/
def step (u : Fin (2 ^ 3)) (b : Bool) : Fin (2 ^ 3) :=
  ⟨(2 * u.val + if b then 1 else 0) % 2 ^ 3, Nat.mod_lt _ (by norm_num)⟩

/-- The walk from `s` that shifts in the bits `b 0, b 1, ...`. -/
def w (s : Fin (2 ^ 3)) (b : ℕ → Bool) : ℕ → Fin (2 ^ 3)
  | 0 => s
  | k + 1 => step (w s b k) (b k)

/-- The candidate closed walk of length 6 with start `s` and bits `b`. -/
def cand (p : Fin (2 ^ 3) × (Fin 6 → Bool)) : Fin 6 → Fin (2 ^ 3) :=
  fun i => w p.1 (fun k => if h : k < 6 then p.2 ⟨k, h⟩ else false) i.val

theorem walk_eq (c : Fin 6 → Fin (2 ^ 3)) (hc : IsCycleWalk 3 6 c) :
    ∃ p, cand p = c := by
  let bits : Fin 6 → Bool := fun i =>
    if h : i.val + 1 < 6 then
      decide ((c ⟨i.val + 1, h⟩).val = (2 * (c i).val + 1) % 2 ^ 3) else false
  refine ⟨(c 0, bits), ?_⟩
  have key : ∀ k (hk : k < 6), w (c 0) (fun k => if h : k < 6 then bits ⟨k, h⟩ else false) k
      = c ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      simp only [w, ih']
      have hadj := hc.2 ⟨k, by omega⟩
      have hrot : finRotate 6 ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext; rw [coe_finRotate_of_ne_last]; simp [Fin.ext_iff, Fin.last]; omega
      rw [hrot] at hadj
      unfold Adj at hadj
      apply Fin.ext
      simp only [step, bits, dif_pos (show k < 6 by omega), dif_pos hk]
      by_cases h1 : (c ⟨k + 1, hk⟩).val = (2 * (c ⟨k, by omega⟩).val + 1) % 2 ^ 3
      · simp [h1]
      · simp only [h1, decide_false]
        rcases hadj with h | h
        · simp [h]
        · exact absurd h h1
  funext i
  exact key i.val i.isLt

theorem filter_eq :
    Finset.univ.filter (IsCycleWalk 3 6) =
      ((Finset.univ : Finset (Fin (2 ^ 3) × (Fin 6 → Bool))).image cand).filter
        (IsCycleWalk 3 6) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h; exact ⟨walk_eq c h, h⟩
  · intro h; exact h.2

set_option maxRecDepth 2000000 in
theorem count : (((Finset.univ : Finset (Fin (2 ^ 3) × (Fin 6 → Bool))).image cand).filter
    (IsCycleWalk 3 6) |>.image edgeSet).card = 3 := by
  decide +kernel

theorem numCycles_3 : numCycles 3 6 = 3 := by
  unfold numCycles
  rw [filter_eq]
  exact count

end MO227666Aux

open MO227666Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227666.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  have e : (2 : ℕ) ^ 3 - 2 = 6 := by norm_num
  rw [e, numCycles_3] at h3
  norm_num at h3
