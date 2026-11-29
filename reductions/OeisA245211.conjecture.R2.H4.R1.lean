import OMAReductions.R_OeisA245211_conjecture_R2
import Mathlib
/-!
# A245211, step `OeisA245211.conjecture.R2.H4`: a congruence obstruction modulo a prime factor
Write `G(n) = Σ_{d ∣ n} d τ(d)`, so `a(n) = G(n) - n τ(n)` and `a(n) = n` means
`G(n) = n (τ(n) + 1)`. `G` is multiplicative and `G(p^e) = Σ_{i ≤ e} (i + 1) p^i ≡ 1 (mod p)`, so
for a prime `p ∣ n` with `p`-free part `m = n / p^{v_p(n)}`, `G(n) ≡ G(m) (mod p)` while
`p ∣ n (τ(n) + 1)`. Hence `a(n) = n` forces `p ∣ G(m)` for every prime `p ∣ n`.
* `H1`: some prime `p ∣ n` has `p ∤ G(m)` (covers every prime power, for instance);
* `H2`: every prime `p ∣ n` divides `G(m)` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA245211_conjecture_R2_H4_R1

/-- Some prime factor `p` does not divide `G` of the `p`-free part. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → ¬ Squarefree n → p.Prime → p ∣ n →
    ¬ p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card →
    OeisA245211.a n ≠ n

/-- Every prime factor `p` divides `G` of the `p`-free part. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2.H4 := by
  intro h1 h2 n hn hsq
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
      ¬ p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card
  · obtain ⟨p, hp, hpn, hnd⟩ := h
    exact h1 n p hn hsq hp hpn hnd
  · push_neg at h
    exact h2 n hn hsq h

end OMA.R_OeisA245211_conjecture_R2_H4_R1
