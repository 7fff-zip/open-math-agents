import Mathlib

/-!
# A question on equivalence of binary quartic forms

Source: https://mathoverflow.net/questions/264550/a-question-on-equivalence-of-binary-quartic-forms
Credit: @xor2k

The question (MathOverflow 264550) reads:
  Here $h_1, h_2, u_1, u_1, v_1, v_2$ are binary quadratic forms with integer coefficients, and
  $\Delta(h_1) = \Delta(h_2)$ (here $\Delta$ is the discriminant of a binary form). Put
  $$\displaystyle F_1 = h_1(u_1(x,y), v_1(x,y)), F_2 = h_2(u_2(x,y), v_2(x,y)),$$
  so that $F_1, F_2$ are binary quartic forms. Suppose that $F_1, F_2$ are
  $\operatorname{GL}_2(\mathbb{Z})$-equivalent; that is, there exists
  $T = \left(\begin{smallmatrix} t_1 & t_2 \\ t_3 & t_4 \end{smallmatrix}\right) \in
  \operatorname{GL}_2(\mathbb{Z})$ such that
  $$\displaystyle F_1(t_1 x + t_2 y, t_3 x + t_4 y) = F_2(x,y),$$
  and that $u_1, v_1, u_2, v_2$ are pairwise non-proportional. Does it follow that $h_1, h_2$ are
  $\operatorname{GL}_2(\mathbb{Z})$-equivalent?

What is stated: the answer YES, for all integral binary quadratic forms h1, h2, u1, v1, u2, v2
satisfying the hypotheses. (The page has no answer post. The answer is NO; the proof file is a
disproof.) The list 'h_1, h_2, u_1, u_1, v_1, v_2' of the question is read as
h1, h2, u1, u2, v1, v2.

Conventions and reading choices:
* A binary quadratic form with integer coefficients is a triple (a, b, c) of integers, standing
  for a x^2 + b x y + c y^2; its discriminant is b^2 - 4 a c. No primitivity, definiteness or
  nondegeneracy is assumed, since the question assumes none.
* F1 and F2 are taken as functions on Z x Z. Two integral polynomials in x, y agree as polynomials
  if and only if they agree at all integer points, so the identity
  F1(t1 x + t2 y, t3 x + t4 y) = F2(x, y) is stated for all integers x, y.
* T in GL_2(Z): an integer matrix with determinant t1 t4 - t2 t3 equal to 1 or -1. The same
  notion (`GL2Equiv`, same direction F(T(x, y)) = G(x, y)) is used for F1, F2 and for h1, h2;
  since GL_2(Z) is a group, the direction does not matter.
* Two forms u = (a, b, c) and v = (a', b', c') are proportional if some nontrivial rational
  combination vanishes, i.e. all 2 x 2 minors a b' - b a', a c' - c a', b c' - c b' vanish (so the
  zero form is proportional to every form). Pairwise non-proportional: none of the six pairs
  among u1, v1, u2, v2 is proportional.
-/

namespace OMA.S_mo_264550

/-- An integral binary quadratic form `a x^2 + b x y + c y^2`. -/
structure BQF where
  a : ℤ
  b : ℤ
  c : ℤ

/-- The value of the form at `(x, y)`. -/
def BQF.eval (f : BQF) (x y : ℤ) : ℤ := f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- The discriminant `b^2 - 4 a c`. -/
def BQF.disc (f : BQF) : ℤ := f.b ^ 2 - 4 * f.a * f.c

/-- `u` and `v` are proportional: all 2 x 2 minors of their coefficient vectors vanish. -/
def Proportional (u v : BQF) : Prop :=
  u.a * v.b = u.b * v.a ∧ u.a * v.c = u.c * v.a ∧ u.b * v.c = u.c * v.b

/-- The quartic form `h(u(x, y), v(x, y))`. -/
def compose (h u v : BQF) (x y : ℤ) : ℤ := h.eval (u.eval x y) (v.eval x y)

/-- `F` and `G` are `GL_2(ℤ)`-equivalent: `F(t1 x + t2 y, t3 x + t4 y) = G(x, y)` for an
integer matrix `(t1, t2; t3, t4)` of determinant `1` or `-1`. -/
def GL2Equiv (F G : ℤ → ℤ → ℤ) : Prop :=
  ∃ t1 t2 t3 t4 : ℤ, (t1 * t4 - t2 * t3 = 1 ∨ t1 * t4 - t2 * t3 = -1) ∧
    ∀ x y : ℤ, F (t1 * x + t2 * y) (t3 * x + t4 * y) = G x y

/-- If `Δ(h1) = Δ(h2)`, `F1 = h1(u1, v1)` and `F2 = h2(u2, v2)` are `GL_2(ℤ)`-equivalent and
`u1, v1, u2, v2` are pairwise non-proportional, then `h1` and `h2` are `GL_2(ℤ)`-equivalent. -/
theorem main : ∀ h1 h2 u1 v1 u2 v2 : BQF, h1.disc = h2.disc →
    GL2Equiv (compose h1 u1 v1) (compose h2 u2 v2) →
    ¬ Proportional u1 v1 → ¬ Proportional u1 u2 → ¬ Proportional u1 v2 →
    ¬ Proportional v1 u2 → ¬ Proportional v1 v2 → ¬ Proportional u2 v2 →
    GL2Equiv h1.eval h2.eval := by
  sorry

end OMA.S_mo_264550
