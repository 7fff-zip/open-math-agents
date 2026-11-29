import Mathlib

/-!
# Definition 2.3 in Lusztig's Character Sheaves I

Source: https://mathoverflow.net/questions/306430
Credit: @xor2k

The question (MathOverflow 306430) reads:
  About Definition 2.3 in Character Sheaves I: We have the usual $G$, $B$, $T$, Weyl group $W$
  and roots $R$. Lusztig wrote down a definition of $R_{\mathcal{L}}$ as:
  $$R_{\mathcal{L}}=\{\alpha\in R\;|\;r_{\alpha}\in W_{\mathcal{L}}'\}=\{\alpha\in R\;|\;
  \langle\alpha^{\vee},\lambda\rangle\equiv 0\;(\text{mod }n)\}$$
  The question is: aren't these two different in general? I think only the right most one is
  correct, is it the case?
  Here $r_{\alpha}\in W$ is the reflection associated to $\alpha\in R$,
  $\lambda\in\mathrm{Hom}(T,\mathbb{G}_m)$, $n$ some strictly positive integer,
  $\mathcal{L}=\lambda^*(\mathcal{E}_{n,\psi})$, $\mathcal{E}_{n,\psi}$ a character sheaf of
  order $n$ on $\mathbb{G}_m$ and
  $W_{\mathcal{L}}'=\{w\in W\;|\;w^*\mathcal{L}=\mathcal{L}\}=\{w\in W\;|\;w(\lambda)-\lambda\in
  n\cdot\mathrm{Hom}(T,\mathbb{G}_m)\}$.

What is stated: the answer YES to 'aren't these two different in general?', read as: for some
root datum (of a connected reductive group), some weight λ and some n ≥ 1, the two sets are
different. With the description of W'_L given in the question, the root α lies in the first set
iff r_α(λ) - λ ∈ n X, where X = Hom(T, G_m); so `main` asserts a root α with
r_α(λ) - λ ∈ n X but ⟨α^∨, λ⟩ not divisible by n. (The inclusion of the second set in the first
always holds, since r_α(λ) - λ = -⟨α^∨, λ⟩ α.) The second sentence of the question (whether
only the right-most description is the correct one, i.e. what Lusztig intended) is a question
about the intent of the paper and is not stated.

Conventions:
* A root datum is Mathlib's `RootDatum ι X Y` (a `RootPairing` over ℤ): X is the character
  lattice Hom(T, G_m) containing the roots `P.root i`, Y the cocharacter lattice containing the
  coroots `P.coroot i`, `P.toLinearMap` the perfect pairing ⟨-, -⟩ : X × Y → ℤ, and
  `P.reflection i` the reflection r_α of X, x ↦ x - ⟨x, α^∨⟩ α, for α = `P.root i`.
* The root datum is required to be finite (`Finite ι`) and reduced (`P.IsReduced`), as the
  root datum of a connected reductive group is; conversely every finite reduced root datum is
  the root datum of a connected reductive group over any algebraically closed field (the
  existence theorem), so ranging over these root data is the same as ranging over G.
* The quotient n Hom(T, G_m) is the subgroup {n • μ}; n is a natural number with 0 < n.
-/

namespace OMA.S_mo_306430

/-- The two descriptions of `R_L` differ for some finite reduced root datum: there are a
weight `lam`, an integer `n ≥ 1` and a root `α = root i` such that `r_α lam - lam ∈ n X`
(so `r_α ∈ W'_L`) but `⟨lam, α^∨⟩` is not divisible by `n`. -/
theorem main : ∃ (ι X Y : Type) (_ : AddCommGroup X) (_ : AddCommGroup Y) (_ : Finite ι)
    (P : RootDatum ι X Y), P.IsReduced ∧
    ∃ (lam : X) (n : ℕ) (i : ι), 0 < n ∧
      (∃ μ : X, P.reflection i lam - lam = n • μ) ∧
      ¬ (n : ℤ) ∣ P.toLinearMap lam (P.coroot i) := by
  sorry

end OMA.S_mo_306430
