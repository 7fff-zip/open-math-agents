import OMAStatements.S_oeis_a107267
import Mathlib

/-!
The card of the sigma type is `∑_j C(n, 2j) * catalan j * colors^(n-j)` (Mathlib's
`Fintype.card_finset_len` and `DyckWord.card_dyckWord_semilength_eq_catalan`).
Reflecting the index `i = n - j` of `entry`, each term matches by
`C(n,j) * C(n-j+1, j+1) = (n-j+1) * C(n,2j) * catalan j`, which follows from
`(m+1) C(m,j) = C(m+1,j+1) (j+1)`, `(j+1) catalan j = C(2j,j)` and
`C(n,2j) C(2j,j) = C(n,j) C(n-j,j)` (both sides vanish when `2j > n`).
-/

namespace OMA.A107267Proof

theorem key_id (n j : ℕ) :
    n.choose j * (n - j + 1).choose (j + 1) = (n - j + 1) * (n.choose (2 * j) * catalan j) := by
  rcases le_or_gt (2 * j) n with h | h
  · apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
    have h1 := Nat.add_one_mul_choose_eq (n - j) j
    have h2 := succ_mul_catalan_eq_centralBinom j
    have h3 : n.choose (2 * j) * (2 * j).choose j = n.choose j * (n - j).choose j := by
      have := Nat.choose_mul (n := n) (k := 2 * j) (s := j) (by omega)
      rw [this, show 2 * j - j = j by omega]
    rw [Nat.centralBinom_eq_two_mul_choose] at h2
    calc (j + 1) * (n.choose j * (n - j + 1).choose (j + 1))
        = n.choose j * ((n - j + 1).choose (j + 1) * (j + 1)) := by ring
      _ = n.choose j * ((n - j + 1) * (n - j).choose j) := by rw [← h1]
      _ = (n - j + 1) * (n.choose j * (n - j).choose j) := by ring
      _ = (n - j + 1) * (n.choose (2 * j) * (2 * j).choose j) := by rw [h3]
      _ = (n - j + 1) * (n.choose (2 * j) * ((j + 1) * catalan j)) := by rw [h2]
      _ = (j + 1) * ((n - j + 1) * (n.choose (2 * j) * catalan j)) := by ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n - j + 1 < j + 1)]
    simp

theorem E_eq (n j : ℕ) (hj : j ≤ n) :
    n.choose (n - j) * (n - j + 1).choose (n - (n - j) + 1) / (n - j + 1) =
      n.choose (2 * j) * catalan j := by
  rw [Nat.choose_symm hj, show n - (n - j) = j by omega, key_id n j,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

end OMA.A107267Proof

open OMA.S_oeis_a107267 OMA.A107267Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a107267.main := by
  intro colors n
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset_len,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  rw [Fin.sum_univ_eq_sum_range (fun j => n.choose (2 * j) * (catalan j * colors ^ (n - j))) (n + 1)]
  unfold entry
  rw [← Finset.sum_range_reflect
    (fun i => colors ^ i * (n.choose i * (i + 1).choose (n - i + 1) / (i + 1))) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    rw [Finset.mem_range] at hj
    omega
  simp only [show n + 1 - 1 - j = n - j by omega]
  rw [E_eq n j hj']
  ring
