import OMAStatements.S_oeis_a261385

-- Problem: oeis-a261385
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a261385.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a261385

namespace A261385

theorem prime_P (i : ℕ) : (P i).Prime := by
  exact Nat.prime_nth_prime (i - 1)

theorem not_good_diag (m : ℕ) : ¬ Good 1 m m := by
  rintro ⟨p, _, heq⟩
  let x := P (P m)
  have hx : 2 ≤ x := (prime_P (P m)).two_le
  change ((x : ℤ) + 1) * ((x : ℤ) + 1) = (P p : ℤ) + 1 at heq
  have hfactorZ : (P p : ℤ) = (x : ℤ) * ((x : ℤ) + 2) := by
    nlinarith only [heq]
  have hfactor : P p = x * (x + 2) := by exact_mod_cast hfactorZ
  have hdvd : x ∣ P p := ⟨x + 2, hfactor⟩
  have hlt : x < x * (x + 2) := by nlinarith [Nat.zero_le (x * x)]
  rcases (Nat.dvd_prime (prime_P p)).mp hdvd with h | h <;> omega

end A261385

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261385.main) := by
  intro h
  obtain ⟨m, n, _, hn, hratio, hgood⟩ := h.1 1 (by decide) 1 (by decide)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnm : (n : ℚ) = m := by simpa using (eq_div_iff hnQ).mp hratio
  have heq : n = m := by exact_mod_cast hnm
  exact A261385.not_good_diag m (heq ▸ hgood)
