import Mathlib

/-!
MathOverflow 404347. Entries in trace-compatible sequences.
https://mathoverflow.net/questions/404347
Credit: @marcusbuffett

The assertion holds for every tower of finite separable field extensions,
in particular the Lubin–Tate division fields in the question. These are
finite splitting fields. In characteristic zero separability is automatic,
and in residue characteristic p equal to the field characteristic the
derivative of πX + X^q is the nonzero constant π, giving derivative π^n
for its nth iterate. The entries are in the fields themselves.
-/
namespace OMA.S_mo_404347

def Compatible (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra (K n) (K (n+1))]
    (a : ∀ n, K n) : Prop := ∀ n, Algebra.trace (K n) (K (n+1)) (a (n+1)) = a n

theorem main : ∀ (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra (K n) (K (n+1))]
    [∀ n, FiniteDimensional (K n) (K (n+1))] [∀ n, Algebra.IsSeparable (K n) (K (n+1))],
    ∀ (n : ℕ) (α π : K n), (∃ a, Compatible K a ∧ a n = α) ∧
      ∀ k : ℕ, ∃ a, Compatible K a ∧ a n = π^k * α := by sorry
end OMA.S_mo_404347
