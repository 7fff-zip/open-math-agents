import Mathlib

/-!
# A step in Silverman's proof of the main theorem of complex multiplication

Source: https://mathoverflow.net/questions/364216

Status: MathOverflow 364216 had no answers in the catalogue snapshot. `main` is the statement the
question asks about (from the proof of Proposition 4.2 on page 126 of J. Silverman's "Advanced
topics in the arithmetic of elliptic curves").

Question (Hair80, MathOverflow 364216, 2020; CC BY-SA 4.0). Let `p` be a prime of `ℤ` which splits
completely in the quadratic field extension `K`, so that `p O_K = 𝔭 𝔮`. Then it is always possible
to find an ideal `𝔞` in `O_K`, coprime with `p O_K` and such that `𝔞 𝔭` is principal. I do not see
any immediate reason why this should be true. Is there any simple proof I am missing?

Formalization notes:
* `K` is a quadratic number field (`[K : ℚ] = 2`) and `O_K` is its ring of integers `𝓞 K`.
* "`p` splits completely, `p O_K = 𝔭 𝔮`" is read as: `p O_K = 𝔭 * 𝔮` for two distinct prime
  ideals `𝔭 ≠ 𝔮` of `𝓞 K`.
* "`𝔞` is coprime with `p O_K`" means `𝔞 + p O_K = O_K`, i.e. `𝔞 ⊔ span {p} = ⊤`.
-/

namespace OMA.S_mo_364216

open NumberField

/-- If `p O_K = 𝔭 𝔮` splits in a quadratic field `K`, some ideal `𝔞` coprime to `p` makes `𝔞 𝔭`
principal. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (p : ℕ), p.Prime → ∀ (P Q : Ideal (𝓞 K)), P.IsPrime → Q.IsPrime → P ≠ Q →
      Ideal.span {(p : 𝓞 K)} = P * Q →
      ∃ a : Ideal (𝓞 K), a ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ ∧ (a * P).IsPrincipal := by
  sorry

end OMA.S_mo_364216
