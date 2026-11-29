import OMAStatements.S_oeis_a377714
import Mathlib

/-! Proof. Let `c k` be the coefficient function of `μ^k` in the group ring `ℤ[C4 × C2]`, where
`μ = [S] + [T]`; that is, `c 0 = δ₀` and `c (k + 1) g = c k (g - S) + c k (g - T)`. Splitting a
word into its first letter and the rest gives the same recursion for `words`, so
`words m g = c m g`. In the group ring, `μ⁸ = 4μ⁶ - 4μ⁴ + 16μ²` (a finite check, by `decide`;
the eigenvalues of `μ²` are `0, 4, ±2i`), hence `c (k + 8) = 4 c (k + 6) - 4 c (k + 4) + 16 c (k + 2)`
for all `k`, which at `g = 0` and `k = 2n - 8` is the recurrence. The generating function follows
coefficientwise from the recurrence and the first values `1, 1, 2, 16`. -/

namespace OMA.P377714

open OMA.S_oeis_a377714

/-- The number of words of length `m` in `S` and `T` whose product is `g`. -/
def words (m : ℕ) (g : ZMod 4 × ZMod 2) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 2 => ∑ i, gen (w i) = g)).card

/-- Coefficients of `μ^k` in `ℤ[C4 × C2]`, `μ = [S] + [T]`. -/
def c : ℕ → ZMod 4 × ZMod 2 → ℤ
  | 0, g => if g = 0 then 1 else 0
  | k + 1, g => c k (g - gen 0) + c k (g - gen 1)

lemma words_succ (m : ℕ) (g : ZMod 4 × ZMod 2) :
    words (m + 1) g = words m (g - gen 0) + words m (g - gen 1) := by
  have hfib : ∀ b : Fin 2,
      ((Finset.univ.filter (fun w : Fin (m + 1) → Fin 2 => ∑ i, gen (w i) = g)).filter
        (fun w => w 0 = b)).card = words m (g - gen b) := by
    intro b
    unfold words
    refine Finset.card_bij' (fun w _ => Fin.tail w) (fun v _ => Fin.cons b v)
      (hi := fun w hw => ?_) (hj := fun v hv => ?_) (left_inv := fun w hw => ?_)
      (right_inv := fun v _ => Fin.tail_cons _ _)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨h1, h2⟩ := hw
      rw [Fin.sum_univ_succ, h2] at h1
      rw [eq_sub_iff_add_eq, add_comm]
      exact h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, Fin.cons_zero _ _⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hv]
      abel
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [← hw.2]
      exact Fin.cons_self_tail w
  unfold words
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (m + 1) → Fin 2 => w 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Fin.sum_univ_two]
  have h0 := hfib 0
  have h1 := hfib 1
  unfold words at h0 h1
  rw [h0, h1]

lemma words_eq_c (m : ℕ) : ∀ g, (words m g : ℤ) = c m g := by
  induction m with
  | zero =>
    intro g
    unfold words
    simp only [Finset.univ_unique, Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hg : g = 0
    · subst hg
      simp [c]
    · rw [Finset.filter_singleton]
      simp [c, Ne.symm hg, hg]
  | succ m ih =>
    intro g
    rw [words_succ]
    push_cast
    rw [ih, ih]
    rfl

lemma c_rec : ∀ k g, c (k + 8) g = 4 * c (k + 6) g - 4 * c (k + 4) g + 16 * c (k + 2) g := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    intro g
    have e1 : c (k + 1 + 8) g = c (k + 8) (g - gen 0) + c (k + 8) (g - gen 1) := rfl
    have e2 : c (k + 1 + 6) g = c (k + 6) (g - gen 0) + c (k + 6) (g - gen 1) := rfl
    have e3 : c (k + 1 + 4) g = c (k + 4) (g - gen 0) + c (k + 4) (g - gen 1) := rfl
    have e4 : c (k + 1 + 2) g = c (k + 2) (g - gen 0) + c (k + 2) (g - gen 1) := rfl
    rw [e1, e2, e3, e4, ih, ih]
    ring

lemma a_eq (n : ℕ) : (a n : ℤ) = c (2 * n) 0 := words_eq_c (2 * n) 0

end OMA.P377714

open OMA.S_oeis_a377714 OMA.P377714 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a377714.main := by
  have hrec : ∀ n : ℕ, 3 < n → (a n : ℤ) = 4 * a (n - 1) - 4 * a (n - 2) + 16 * a (n - 3) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [a_eq, a_eq, a_eq, a_eq]
    have h := c_rec (2 * k) 0
    rw [show 2 * (k + 4) = 2 * k + 8 by ring, show 2 * (k + 4 - 1) = 2 * k + 6 by omega,
      show 2 * (k + 4 - 2) = 2 * k + 4 by omega, show 2 * (k + 4 - 3) = 2 * k + 2 by omega]
    exact h
  refine ⟨hrec, ?_⟩
  have h0 : (a 0 : ℤ) = 1 := by rw [a_eq]; decide
  have h1 : (a 1 : ℤ) = 1 := by rw [a_eq]; decide
  have h2 : (a 2 : ℤ) = 2 := by rw [a_eq]; decide
  have h3 : (a 3 : ℤ) = 16 := by rw [a_eq]; decide
  have hL : PowerSeries.mk (fun n => (a n : ℤ)) * ((4 * X - 1) * (4 * X ^ 2 + 1)) =
      C (16 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3)
        - C (4 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + C (4 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        - PowerSeries.mk (fun n => (a n : ℤ)) := by
    simp only [map_ofNat]
    ring
  have hR : (4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ) =
      C (4 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 1 - 1 := by
    simp only [map_ofNat]
    ring
  have hLc : ∀ n, coeff n (PowerSeries.mk (fun n => (a n : ℤ)) * ((4 * X - 1) * (4 * X ^ 2 + 1))) =
      16 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0) - 4 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
        + 4 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) - (a n : ℤ) := by
    intro n
    rw [hL]
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have hRc : ∀ n, coeff n (4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ) =
      4 * (if n = 3 then 1 else 0) - 2 * (if n = 2 then 1 else 0) + 3 * (if n = 1 then 1 else 0)
        - (if n = 0 then 1 else 0) := by
    intro n
    rw [hR]
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_one]
  ext n
  rw [hLc, hRc]
  rcases n with _ | _ | _ | _ | n
  · norm_num [h0]
  · norm_num [h0, h1]
  · norm_num [h0, h1, h2]
  · norm_num [h0, h1, h2, h3]
  · have := hrec (n + 4) (by omega)
    rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega] at this
    have e1 : 3 ≤ n + 1 + 1 + 1 + 1 := by omega
    have e2 : 2 ≤ n + 1 + 1 + 1 + 1 := by omega
    have e3 : 1 ≤ n + 1 + 1 + 1 + 1 := by omega
    have f1 : ¬ (n + 1 + 1 + 1 + 1 = 3) := by omega
    have f2 : ¬ (n + 1 + 1 + 1 + 1 = 2) := by omega
    have f3 : ¬ (n + 1 + 1 + 1 + 1 = 1) := by omega
    have f4 : ¬ (n + 1 + 1 + 1 + 1 = 0) := by omega
    rw [if_pos e1, if_pos e2, if_pos e3, if_neg f1, if_neg f2, if_neg f3, if_neg f4,
      show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega, show n + 1 + 1 + 1 + 1 - 2 = n + 2 by omega,
      show n + 1 + 1 + 1 + 1 - 1 = n + 3 by omega, show n + 1 + 1 + 1 + 1 = n + 4 by omega]
    linarith
