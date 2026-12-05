import OMAReductions.R_oeis_a141822_R2

-- Step oeis-a141822.R2.H1: the folding identity for continuants.
-- With step a (p, q) = (a * p + q, p) and K(w) = (w.foldr step (1, 0)).1:
--   K(u ++ [c + 1, y, 1, c] ++ reverse u) = (y + 1) * K(u ++ [c + 1]) ^ 2.
-- Proof: the fold is linear in its starting pair, so w.foldr step (s, t) = s * P(w) + t * Q(w) with
-- P(w) = w.foldr step (1, 0) and Q(w) = w.foldr step (0, 1) (the columns of the matrix product
-- M(a_1) ... M(a_n), M(a) = [[a, 1], [1, 0]]). Reversing the list transposes the product, so
-- (reverse u).foldr step (1, 0) = (P(u).1, Q(u).1). With p = P(u).1 and p' = Q(u).1 the middle
-- block [c + 1, y, 1, c] turns (p, p') into an expression whose first row against (p, p') is
-- (y + 1) * ((c + 1) * p + p') ^ 2, and K(u ++ [c + 1]) = (c + 1) * p + p'.

namespace OMA.Step_oeis_a141822_R2_H1

/-- The pair fold is linear in its starting pair. -/
theorem foldr_lin (l : List ℕ) (s t : ℕ) :
    l.foldr (fun a p => (a * p.1 + p.2, p.1)) (s, t) =
      (s * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1 +
          t * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).1,
        s * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2 +
          t * (l.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    ext <;> dsimp only <;> ring

/-- Reversal transposes the matrix of the fold. -/
theorem foldr_rev (u : List ℕ) :
    u.reverse.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ)) =
        ((u.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).1,
          (u.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).1) ∧
      u.reverse.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ)) =
        ((u.foldr (fun a p => (a * p.1 + p.2, p.1)) ((1 : ℕ), (0 : ℕ))).2,
          (u.foldr (fun a p => (a * p.1 + p.2, p.1)) ((0 : ℕ), (1 : ℕ))).2) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    constructor
    · rw [foldr_lin, h1, h2]
      simp only [Prod.mk.injEq]
      constructor <;> ring
    · rw [foldr_lin, h1, h2]
      simp only [Prod.mk.injEq]
      constructor <;> ring

end OMA.Step_oeis_a141822_R2_H1

theorem OMA.solution : OMA.R_oeis_a141822_R2.H1 := by
  intro u c y
  rw [List.foldr_append, List.foldr_append, List.foldr_append,
    (OMA.Step_oeis_a141822_R2_H1.foldr_rev u).1]
  simp only [List.foldr_cons, List.foldr_nil]
  conv_rhs => rw [OMA.Step_oeis_a141822_R2_H1.foldr_lin]
  conv_lhs => rw [OMA.Step_oeis_a141822_R2_H1.foldr_lin]
  dsimp only
  ring
