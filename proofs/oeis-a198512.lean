import OMAStatements.S_oeis_a198512

/-!
# OEIS A198512, conditional on de Polignac: every positive integer occurs infinitely often

AI-assisted (Claude). Credit @timlantin.

For a prime `p` whose next prime is `p + 2m`, the number `N = p (p + 2m)` is an odd squarefree
semiprime with least prime factor `p`, so its half difference is `m`. Distinct `p` give distinct
`N`, hence distinct indices `count N + 1`.
-/

namespace OMA.P198512

open OMA.S_oeis_a198512

theorem key (m : ℕ) (hm : 1 ≤ m) (p : ℕ) (hp : p.Prime) (hq : (p + 2 * m).Prime) :
    IsOddSqfreeSemiprime (p * (p + 2 * m)) ∧ halfDiff (p * (p + 2 * m)) = m := by
  have h2 := hp.two_le
  have h3 : 3 ≤ p := by
    by_contra hlt
    have hd : 2 ∣ p + 2 * m := by omega
    rcases hq.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  refine ⟨⟨p, p + 2 * m, hp, hq, h3, by omega, rfl⟩, ?_⟩
  have hne : p * (p + 2 * m) ≠ 1 := by
    have := Nat.mul_le_mul h3 (show 3 ≤ p + 2 * m by omega)
    omega
  have hpr := Nat.minFac_prime hne
  have h1 : (p * (p + 2 * m)).minFac ∣ p * (p + 2 * m) := Nat.minFac_dvd _
  have hle : (p * (p + 2 * m)).minFac ≤ p := Nat.minFac_le_of_dvd h2 (Dvd.intro _ rfl)
  have hN : (p * (p + 2 * m)).minFac = p := by
    rcases (Nat.Prime.dvd_mul hpr).mp h1 with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      omega
  unfold halfDiff
  rw [hN, Nat.mul_div_cancel_left _ hp.pos]
  omega

theorem result : DePolignac → ∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m} := by
  intro hD m hm
  classical
  have hS := hD m hm
  have hinj : Set.InjOn (fun p : ℕ => Nat.count IsOddSqfreeSemiprime (p * (p + 2 * m)) + 1)
      {p : ℕ | p.Prime ∧ (p + 2 * m).Prime ∧ ∀ r, p < r → r < p + 2 * m → ¬ r.Prime} := by
    rintro p ⟨hp, hq, _⟩ p' ⟨hp', hq', _⟩ h
    have h' : Nat.count IsOddSqfreeSemiprime (p * (p + 2 * m))
        = Nat.count IsOddSqfreeSemiprime (p' * (p' + 2 * m)) := Nat.add_right_cancel h
    have a1 := Nat.nth_count (key m hm p hp hq).1
    have a2 := Nat.nth_count (key m hm p' hp' hq').1
    rw [h'] at a1
    have e : p * (p + 2 * m) = p' * (p' + 2 * m) := a1.symm.trans a2
    rcases Nat.lt_trichotomy p p' with hlt | heq | hlt
    · have := Nat.mul_lt_mul'' hlt (show p + 2 * m < p' + 2 * m by omega)
      exact absurd e (Nat.ne_of_lt this)
    · exact heq
    · have := Nat.mul_lt_mul'' hlt (show p' + 2 * m < p + 2 * m by omega)
      exact absurd e.symm (Nat.ne_of_lt this)
  refine (hS.image hinj).mono ?_
  rintro _ ⟨p, ⟨hp, hq, _⟩, rfl⟩
  obtain ⟨h1, h2⟩ := key m hm p hp hq
  refine ⟨Nat.le_add_left _ _, ?_⟩
  show halfDiff (Nat.nth IsOddSqfreeSemiprime
    (Nat.count IsOddSqfreeSemiprime (p * (p + 2 * m)) + 1 - 1)) = m
  rw [Nat.add_sub_cancel, Nat.nth_count h1]
  exact h2

end OMA.P198512

theorem OMA.solution : type_of% @OMA.S_oeis_a198512.main := OMA.P198512.result
