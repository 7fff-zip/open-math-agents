import Mathlib

/-!
# Two composable crossed modules: the answer to the question is negative

The question: let (G, H, alpha, tau) and (H, J, alpha', tau') be two crossed modules of groups
(tau : H -> G, alpha : G -> Aut(H), tau' : J -> H, alpha' : H -> Aut(J)), with
ker(tau) intersect im(tau') trivial. Does there always exist, for every h in H, some j in J with
tau'(j) * h in ker(tau)?

A crossed module (G, H, alpha, tau) means: tau(alpha(g)(h)) = g * tau(h) * g^-1 and
alpha(tau(h))(h') = h * h' * h^-1. The statement below asserts that the answer is NO, i.e. it is
the negation of the universal claim "for all such data (with G, H, J groups in `Type`) the
conclusion holds".

Source: https://mathoverflow.net/questions/342523
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_342523

theorem main : ¬ ∀ (G H J : Type) [Group G] [Group H] [Group J]
    (τ : H →* G) (α : G →* MulAut H) (τ' : J →* H) (α' : H →* MulAut J),
    (∀ g h, τ (α g h) = g * τ h * g⁻¹) → (∀ h h', α (τ h) h' = h * h' * h⁻¹) →
    (∀ h j, τ' (α' h j) = h * τ' j * h⁻¹) → (∀ j j', α' (τ' j) j' = j * j' * j⁻¹) →
    (∀ x, x ∈ τ.ker → x ∈ τ'.range → x = 1) →
    ∀ h : H, ∃ j : J, τ' j * h ∈ τ.ker := by sorry

end OMA.S_mo_342523
