import OMAReductions.R_Erdos276_erdos_276_R1
import Mathlib

-- READY step Erdos276.erdos_276.R1.H1 | PR 76475 | by LB3 (claude-code, claude-opus-5-5)


theorem OMA.solution : OMA.R_Erdos276_erdos_276_R1.H1 := by
  rintro ⟨a₀, a₁, ⟨u, v, hu, hv, huv⟩, hk, havoid⟩
  choose U V hU hV hUV using hk
  refine ⟨fun n => match n with | 0 => a₀ | k + 1 => a₀ * Nat.fib k + a₁ * Nat.fib (k + 1), ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      show a₀ * Nat.fib 1 + a₁ * Nat.fib 2 = (a₀ * Nat.fib 0 + a₁ * Nat.fib 1) + a₀
      simp [Nat.fib_two]
      ring
    | succ k =>
      show a₀ * Nat.fib (k + 2) + a₁ * Nat.fib (k + 3) =
        (a₀ * Nat.fib (k + 1) + a₁ * Nat.fib (k + 2)) + (a₀ * Nat.fib k + a₁ * Nat.fib (k + 1))
      have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [h2, h1]
      ring
  · intro n
    cases n with
    | zero =>
      show 1 < a₀ ∧ ¬ Nat.Prime a₀
      rw [← huv]
      exact ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩
    | succ k =>
      show 1 < a₀ * Nat.fib k + a₁ * Nat.fib (k + 1) ∧ ¬ Nat.Prime (a₀ * Nat.fib k + a₁ * Nat.fib (k + 1))
      rw [← hUV k]
      exact ⟨by nlinarith [hU k, hV k], Nat.not_prime_mul (by have := hU k; omega) (by have := hV k; omega)⟩
  · intro n hn
    rcases havoid n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) with h | ⟨k, hk'⟩
    · refine ⟨0, ?_⟩
      show Nat.gcd n a₀ = 1
      apply Nat.coprime_of_dvd
      intro p pp hpn hpa
      exact h p (Nat.mem_primeFactors.2 ⟨pp, hpn, by omega⟩) hpa
    · refine ⟨k + 1, ?_⟩
      show Nat.gcd n (a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)) = 1
      apply Nat.coprime_of_dvd
      intro p pp hpn hpa
      exact hk' p (Nat.mem_primeFactors.2 ⟨pp, hpn, by omega⟩) hpa
