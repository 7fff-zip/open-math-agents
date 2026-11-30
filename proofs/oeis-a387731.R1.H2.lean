import OMAReductions.R_oeis_a387731_R1

namespace OMA_a387731_R1_H2

open OMA.S_oeis_a387731

/-- The invariant of the history: the two latest terms are at least 2 and coprime,
and the history has no repeated term. -/
def Inv (l : List ℕ) : Prop :=
  ∃ p q r, l = p :: q :: r ∧ 2 ≤ p ∧ 2 ≤ q ∧ Nat.gcd p q = 1 ∧ l.Nodup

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
  | zero => exact ⟨3, 2, [1], rfl, by norm_num, by norm_num, by norm_num, by decide⟩
  | succ m ih =>
    obtain ⟨p, q, r, hl, hp, hq, hpq, hnd⟩ := ih
    have hk := next_ok p q r hq hp hpq
    obtain ⟨hk0, hkl, hkp, hkq⟩ := hk
    have hh : hist (m + 1) = next (p :: q :: r) :: p :: q :: r := by
      show next (hist m) :: hist m = _
      rw [hl]
    refine ⟨next (p :: q :: r), p, q :: r, hh, ?_, hp, hkp, ?_⟩
    · have : Nat.gcd (next (p :: q :: r)) q ≤ next (p :: q :: r) :=
        Nat.le_of_dvd hk0 (Nat.gcd_dvd_left _ _)
      omega
    · rw [hh]
      rw [hl] at hnd
      exact List.nodup_cons.mpr ⟨hkl, hnd⟩

theorem hist_get (m : ℕ) : ∀ n, 1 ≤ n → n ≤ m + 3 → (hist m)[m + 3 - n]? = some (a n) := by
  induction m with
  | zero =>
    intro n h1 h2
    interval_cases n <;> simp [hist, a]
  | succ m ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (m + 4) with h | h
    · have e : m + 1 + 3 - n = (m + 3 - n) + 1 := by omega
      rw [e]
      show (next (hist m) :: hist m)[(m + 3 - n) + 1]? = some (a n)
      rw [List.getElem?_cons_succ]
      exact ih n h1 (by omega)
    · have e : n = m + 4 := by omega
      subst e
      have e2 : m + 1 + 3 - (m + 4) = 0 := by omega
      rw [e2]
      simp [a, hist]

end OMA_a387731_R1_H2

open OMA.S_oeis_a387731 OMA_a387731_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a387731_R1.H2 := by
  intro n n' hn hn' he
  obtain ⟨p, q, r, _, _, _, _, hnd⟩ := inv_hist (n + n')
  have h1 := hist_get (n + n') n hn (by omega)
  have h2 := hist_get (n + n') n' hn' (by omega)
  have hlen1 : n + n' + 3 - n < (hist (n + n')).length := by
    by_contra hc
    push Not at hc
    rw [List.getElem?_eq_none hc] at h1
    simp at h1
  have hlen2 : n + n' + 3 - n' < (hist (n + n')).length := by
    by_contra hc
    push Not at hc
    rw [List.getElem?_eq_none hc] at h2
    simp at h2
  rw [List.getElem?_eq_getElem hlen1] at h1
  rw [List.getElem?_eq_getElem hlen2] at h2
  rw [he, ← h2] at h1
  have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h1)
  omega
