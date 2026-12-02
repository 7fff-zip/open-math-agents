import OMAReductions.R_oeis_a357961_R1

namespace OMA.P_oeis_a357961_R1_H1

open OMA.S_oeis_a357961

/-- The first 134 terms of A357961, oldest first. -/
def vals : List ℕ := [1, 2, 3, 5, 6, 7, 9, 8, 4, 10, 12, 13, 15, 17, 14, 18, 16, 11, 21, 22, 23,
  25, 24, 20, 26, 28, 29, 31, 33, 27, 34, 30, 36, 32, 19, 38, 39, 41, 40, 37, 43, 45, 46, 47, 49,
  44, 48, 42, 51, 53, 54, 55, 57, 56, 52, 58, 60, 61, 63, 65, 50, 62, 67, 64, 35, 68, 66, 69, 71,
  73, 72, 70, 75, 77, 78, 79, 81, 76, 80, 74, 83, 85, 86, 87, 89, 88, 84, 90, 92, 93, 95, 97, 91,
  98, 94, 100, 96, 82, 101, 103, 105, 104, 102, 107, 109, 110, 111, 113, 108, 112, 106, 115, 117,
  118, 119, 121, 120, 116, 122, 124, 125, 127, 129, 99, 126, 131, 123, 133, 128, 59, 135, 134,
  132, 130]

/-- The first `k + 1` terms, newest first. -/
def pre (k : ℕ) : List ℕ := (vals.take (k + 1)).reverse

/-- The certificate that `v` is the next term after `l`. -/
def StepOK (l : List ℕ) (v : ℕ) : Prop :=
  (0 < v ∧ v ∉ l) ∧ Nat.count (fun m => 0 < m ∧ m ∉ l) v = weight (l.headD 0) - 1

instance (l : List ℕ) (v : ℕ) : Decidable (StepOK l v) := by
  unfold StepOK; infer_instance

theorem next_eq (l : List ℕ) (v : ℕ) (h : StepOK l v) : next l = v := by
  unfold next
  rw [← h.2]
  exact Nat.nth_count h.1

theorem steps_ok : ∀ k < 133, StepOK (pre k) (vals.getD (k + 1) 0) ∧
    pre (k + 1) = vals.getD (k + 1) 0 :: pre k := by
  decide +kernel

theorem terms_eq : ∀ k, k ≤ 133 → terms k = pre k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h := steps_ok k (by omega)
    rw [terms, ih (by omega), next_eq _ _ h.1, h.2]

def g (m : ℕ) : ℕ := vals.getD (m - 1) 0

theorem head_ok : ∀ k < 134, (pre k).headD 0 = vals.getD k 0 := by
  decide +kernel

theorem a_eq (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 134) : a m = g m := by
  unfold a g
  rw [terms_eq _ (by omega), head_ok _ (by omega)]

theorem iter_eq : ∀ k n, (∀ j < k, 1 ≤ g^[j] n ∧ g^[j] n ≤ 134) → a^[k] n = g^[k] n := by
  intro k
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n h
    have h0 := h 0 (by omega)
    simp only [Function.iterate_zero, id] at h0
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a_eq n h0.1 h0.2]
    apply ih
    intro j hj
    have := h (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem cycles : ∀ n < 101, 1 ≤ n → ∃ k < 60, 1 ≤ k ∧ g^[k] n = n ∧
    ∀ j < k, 1 ≤ g^[j] n ∧ g^[j] n ≤ 134 := by
  decide +kernel

end OMA.P_oeis_a357961_R1_H1

open OMA.P_oeis_a357961_R1_H1

theorem OMA.solution : OMA.R_oeis_a357961_R1.H1 := by
  intro n hn h1
  obtain ⟨k, -, hk1, hk, hj⟩ := cycles n (by omega) h1
  exact ⟨k, hk1, by rw [iter_eq k n hj, hk]⟩
