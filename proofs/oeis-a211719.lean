import OMAStatements.S_oeis_a211719
import Mathlib

namespace OMA.S_oeis_a211719

def sign (i : ℕ) : ℤ := (-1) ^ i
def B {n : ℕ} (M : Mat n) (i j : Fin (n+1)) : ℤ := sign i.val * sign j.val * (M i j : ℤ)

theorem sign_succ (i : ℕ) : sign (i+1) = -sign i := by simp [sign, pow_succ]
theorem sign_square (i : ℕ) : sign i * sign i = 1 := by
  simp [sign, ← pow_add, ← two_mul, pow_mul]

theorem cross {n : ℕ} (M : Mat n) (h : Valid M) (i j : Fin n) :
    B M i.succ j.succ - B M i.succ j.castSucc - B M i.castSucc j.succ + B M i.castSucc j.castSucc = 0 := by
  have h0 := h.2 i j
  simp only [B, Fin.val_succ, Fin.val_castSucc, sign_succ]
  linear_combination (sign i.val * sign j.val) * h0

theorem rowdiff {n : ℕ} (M : Mat n) (h : Valid M) (i : Fin n) :
    ∀ j : Fin (n+1), B M i.succ j - B M i.castSucc j = B M i.succ 0 - B M i.castSucc 0 := by
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hc := cross M h i j
    linarith

theorem rectangle {n : ℕ} (M : Mat n) (h : Valid M) :
    ∀ i j : Fin (n+1), B M i j + B M 0 0 = B M i 0 + B M 0 j := by
  intro i j
  induction i using Fin.induction with
  | zero => ring
  | succ i ih =>
    have hc := rowdiff M h i j
    linarith

theorem Bsymm {n : ℕ} (M : Mat n) (h : Valid M) (i j : Fin (n+1)) : B M i j = B M j i := by
  unfold B
  rw [h.1 i j]
  ring

theorem diagonal_formula {n : ℕ} (M : Mat n) (h : Valid M) (i j : Fin (n+1)) :
    2 * B M i j = (M i i : ℤ) + (M j j : ℤ) := by
  have h1 := rectangle M h i j
  have h2 := rectangle M h i i
  have h3 := rectangle M h j j
  have h4 := Bsymm M h i 0
  have h5 := Bsymm M h j 0
  have h6 : B M i i = (M i i : ℤ) := by simp [B, sign_square]
  have h7 : B M j j = (M j j : ℤ) := by simp [B, sign_square]
  linarith

abbrev Diag (n : ℕ) := {d : Fin (n+1) → Entry // ∀ i, (d i : ℤ) % 2 = (d 0 : ℤ) % 2}
noncomputable instance (n : ℕ) : Fintype (Diag n) := Fintype.ofFinite _

theorem diag_parity {n : ℕ} (M : Mat n) (h : Valid M) (i : Fin (n+1)) :
    (M i i : ℤ) % 2 = (M 0 0 : ℤ) % 2 := by
  have h1 := diagonal_formula M h i 0
  omega

def diag {n : ℕ} (M : Good n) : Diag n := ⟨fun i => M.1 i i, fun i => diag_parity M.1 M.2 i⟩

def decode {n : ℕ} (d : Diag n) (i j : Fin (n+1)) : Entry := by
  let x : ℤ := ((d.1 i : ℤ) + d.1 j) / 2
  have hi := (d.1 i).2
  have hj := (d.1 j).2
  simp only [Finset.mem_Icc] at hi hj ⊢
  have hx : -11 ≤ x ∧ x ≤ 11 := by dsimp [x]; omega
  refine ⟨sign i.val * sign j.val * x, ?_⟩
  simp only [Finset.mem_Icc]
  rcases neg_one_pow_eq_or ℤ i.val with h | h <;>
    rcases neg_one_pow_eq_or ℤ j.val with k | k <;>
    simp only [sign, h, k] <;> omega

theorem decode_valid {n : ℕ} (d : Diag n) : Valid (decode d) := by
  constructor
  · intro i j
    simp only [decode]
    ring
  · intro i j
    have p1 := d.2 i.castSucc
    have p2 := d.2 i.succ
    have p3 := d.2 j.castSucc
    have p4 := d.2 j.succ
    have hsum : ((d.1 i.castSucc : ℤ) + d.1 j.castSucc) / 2 +
        ((d.1 i.succ : ℤ) + d.1 j.succ) / 2 =
        ((d.1 i.succ : ℤ) + d.1 j.castSucc) / 2 +
        ((d.1 i.castSucc : ℤ) + d.1 j.succ) / 2 := by omega
    simp only [decode, Fin.val_succ, Fin.val_castSucc, sign_succ]
    linear_combination (sign i.val * sign j.val) * hsum

def make {n : ℕ} (d : Diag n) : Good n := ⟨decode d, decode_valid d⟩

theorem make_diag {n : ℕ} (M : Good n) : make (diag M) = M := by
  apply Subtype.ext
  funext i j
  apply Subtype.ext
  have hf := diagonal_formula M.1 M.2 i j
  have hi := sign_square i.val
  have hj := sign_square j.val
  have hs : sign i.val * sign j.val * B M.1 i j = (M.1 i j : ℤ) := by
    unfold B
    calc
      sign i.val * sign j.val * (sign i.val * sign j.val * (M.1 i j : ℤ)) =
          (sign i.val * sign i.val) * (sign j.val * sign j.val) * (M.1 i j : ℤ) := by ring
      _ = (M.1 i j : ℤ) := by rw [hi, hj]; ring
  change sign i.val * sign j.val * (((M.1 i i : ℤ) + M.1 j j) / 2) = M.1 i j
  have hh : ((M.1 i i : ℤ) + M.1 j j) / 2 = B M.1 i j := by omega
  rw [hh]
  exact hs

theorem diag_make {n : ℕ} (d : Diag n) : diag (make d) = d := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change sign i.val * sign i.val * (((d.1 i : ℤ) + d.1 i) / 2) = d.1 i
  rw [sign_square]
  omega

def equivalence (n : ℕ) : Good n ≃ Diag n := ⟨diag, make, make_diag, diag_make⟩

abbrev EvenEntry := {x : Entry // (x : ℤ) % 2 = 0}
abbrev OddEntry := {x : Entry // (x : ℤ) % 2 = 1}

def diagSplit (n : ℕ) : Diag n ≃ ((Fin (n+1) → EvenEntry) ⊕ (Fin (n+1) → OddEntry)) where
  toFun d := if h : (d.1 0 : ℤ) % 2 = 0 then
    Sum.inl (fun i => ⟨d.1 i, by rw [d.2 i, h]⟩)
  else
    Sum.inr (fun i => ⟨d.1 i, by have := d.2 i; omega⟩)
  invFun x := match x with
    | Sum.inl f => ⟨fun i => (f i).1, fun i => by rw [(f i).2, (f 0).2]⟩
    | Sum.inr f => ⟨fun i => (f i).1, fun i => by rw [(f i).2, (f 0).2]⟩
  left_inv d := by
    by_cases h : (d.1 0 : ℤ) % 2 = 0 <;> simp [h]
  right_inv x := by
    cases x with
    | inl f => simp [show ((f 0).1 : ℤ) % 2 = 0 from (f 0).2]
    | inr f => simp [show ((f 0).1 : ℤ) % 2 ≠ 0 by have := (f 0).2; omega]

theorem even_count : Fintype.card EvenEntry = 11 := by decide +kernel
theorem odd_count : Fintype.card OddEntry = 12 := by decide +kernel

theorem main_aux (n : ℕ) : Fintype.card (Good n) = 11^(1+n)+12^(1+n) := by
  rw [Fintype.card_congr (equivalence n), Fintype.card_congr (diagSplit n), Fintype.card_sum,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, even_count, odd_count]
  simp [Nat.add_comm]
end OMA.S_oeis_a211719

theorem OMA.solution : type_of% @OMA.S_oeis_a211719.main := fun n _ => OMA.S_oeis_a211719.main_aux n