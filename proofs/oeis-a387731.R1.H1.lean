import OMAReductions.R_oeis_a387731_R1

/-! Positivity of the terms: an invariant of the history list (the two latest terms are at least 2
and coprime), as in the companion proof of H2. The fallback sInf
set is always nonempty (q * s for a large prime s is admissible), so the junk value 0 never occurs. -/

namespace OMA_a387731_R1_H1

open OMA.S_oeis_a387731

/-- The invariant of the history: the two latest terms are at least 2 and coprime. -/
def Inv (l : List ℕ) : Prop :=
  ∃ p q r, l = p :: q :: r ∧ 2 ≤ p ∧ 2 ≤ q ∧ Nat.gcd p q = 1

open Classical in
/-- The next term is admissible: when no smaller candidate exists, `q * r` for a large
prime `r` is a larger admissible candidate, so the infimum is attained. -/
theorem next_ok (p q : ℕ) (r : List ℕ) (hq : 2 ≤ q) (hp : 2 ≤ p) (hpq : Nat.gcd p q = 1) :
    ok (p :: q :: r) p q (next (p :: q :: r)) := by
  dsimp only [next]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · refine (Nat.sInf_mem (s := {k | p < k ∧ ok (p :: q :: r) p q k}) ?_).2
    obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes ((p :: q :: r).sum + p + 1)
    refine ⟨q * s, ?_, ?_⟩
    · have : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
      omega
    · refine ⟨Nat.mul_pos (by omega) hsp.pos, ?_, ?_, ?_⟩
      · intro hm
        have h1 := List.le_sum_of_mem hm
        have : s ≤ q * s := Nat.le_mul_of_pos_left s (by omega)
        omega
      · have c1 : Nat.Coprime q p := by rw [Nat.Coprime, Nat.gcd_comm]; exact hpq
        have c2 : Nat.Coprime s p := by
          apply (Nat.Prime.coprime_iff_not_dvd hsp).2
          intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
        exact Nat.Coprime.mul_left c1 c2
      · rw [Nat.gcd_mul_right_left]
        omega

theorem inv_hist (m : ℕ) : Inv (hist m) := by
  induction m with
  | zero => exact ⟨3, 2, [1], rfl, by norm_num, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨p, q, r, hl, hp, hq, hpq⟩ := ih
    have hk := next_ok p q r hq hp hpq
    obtain ⟨hk0, _, hkp, hkq⟩ := hk
    have hh : hist (m + 1) = next (p :: q :: r) :: p :: q :: r := by
      show next (hist m) :: hist m = _
      rw [hl]
    refine ⟨next (p :: q :: r), p, q :: r, hh, ?_, hp, hkp⟩
    · have : Nat.gcd (next (p :: q :: r)) q ≤ next (p :: q :: r) :=
        Nat.le_of_dvd hk0 (Nat.gcd_dvd_left _ _)
      omega

end OMA_a387731_R1_H1

open OMA.S_oeis_a387731 OMA_a387731_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a387731_R1.H1 := by
  intro n hn
  unfold a
  split_ifs with h
  · exact hn
  · obtain ⟨p, q, r, hl, hp, _, _⟩ := inv_hist (n - 3)
    rw [hl]
    show 0 < p
    omega
