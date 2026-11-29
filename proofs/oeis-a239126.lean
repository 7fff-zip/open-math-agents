import OMAStatements.S_oeis_a239126

open OMA.S_oeis_a239126

private theorem classify (n m : ℕ) : followsUD n m ↔ 2 ^ (n+1) ∣ m+1 := by
  induction n generalizing m with
  | zero =>
    change m % 2 = 1 ↔ 2 ∣ m+1
    omega
  | succ n ih =>
    rw [followsUD, ih, pow_succ 2 (n+1)]
    by_cases h : m % 2 = 1
    · rw [and_iff_right h]
      let a := m / 2
      have hm : m+1 = (a+1)*2 := by dsimp [a]; omega
      have hnext : (3*m+1)/2+1 = 3*(a+1) := by dsimp [a]; omega
      rw [hnext, hm, Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)]
      exact (Nat.Coprime.pow_left (n+1) (by decide : Nat.Coprime 2 3)).dvd_mul_left
    · constructor
      · exact fun hf => (h hf.1).elim
      · intro hd
        have : 2 ∣ m+1 := dvd_trans (dvd_mul_left 2 _) hd
        omega

private theorem maximal (n m : ℕ) :
    ups (2*n) m ≤ n ∧ (followsUD n m → ups (2*n) m = n) := by
  induction n generalizing m with
  | zero => simp [ups]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, ups]
    by_cases h : m % 2 = 1
    · have he : (3*m+1) % 2 ≠ 1 := by omega
      simp only [h, if_true, ups, he, if_false, followsUD, true_and]
      have ⟨hle, heq⟩ := ih ((3*m+1)/2)
      exact ⟨by omega, fun hf => by rw [heq hf]; omega⟩
    · simp only [h, if_false, ups, followsUD, false_and, false_implies, and_true]
      split
      · have := (ih (3*(m/2)+1)).1
        omega
      · have := (ih (m/2/2)).1
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a239126.main := by
  intro n _ m
  constructor
  · rw [classify]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by by_contra! h; interval_cases k; simp_all, hk⟩
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
  · exact fun h => ⟨(maximal n m).2 h, fun x => (maximal n x).1⟩
