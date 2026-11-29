import OMAStatements.S_oeis_a317175

/-!
For a column with proposed maximum `B`, multiply the input one decimal place at a
time by all the multipliers `1, …, B`. After reading a suffix `u` of length `j`,
the carry for multiplier `m` is `⌊m u / 10^j⌋`. Thus one fraction represents the
whole vector of carries. For each column we give a finite set of representative
fractions. Reading a digit either produces the desired digit in some product or
moves the carries to another listed state. The last (nonzero) input digit always
gives a hit. Explicit inputs then show that every upper bound is attained.
-/

namespace A317175Proof

open OMA.S_oeis_a317175

private abbrev State := ℕ × ℕ

private def carry (s : State) (m : ℕ) : ℕ := m * s.1 / s.2

private abbrev LastDigit (k B : ℕ) (states : List State) :=
  ∀ s ∈ states, ∀ d : Fin 9, ∃ j : Fin B,
    k ∈ Nat.digits 10 ((j.val + 1) * (d.val + 1) + carry s (j.val + 1))

private abbrev NextDigit (k B : ℕ) (states : List State) :=
  ∀ s ∈ states, ∀ d : Fin 10,
    (∃ j : Fin B, ((j.val + 1) * d.val + carry s (j.val + 1)) % 10 = k) ∨
    ∃ t ∈ states, ∀ j : Fin B,
      ((j.val + 1) * d.val + carry s (j.val + 1)) / 10 = carry t (j.val + 1)

private theorem multiply_digit (m n c : ℕ) :
    m * n + c = m * (n % 10) + c + 10 * (m * (n / 10)) := by
  calc
    m * n + c = m * (n % 10 + 10 * (n / 10)) + c := by rw [Nat.mod_add_div]
    _ = _ := by ring

private theorem hit (k B : ℕ) (states : List State) (start : (0, 1) ∈ states)
    (last : LastDigit k B states) (step : NextDigit k B states) (n : ℕ) (hn : 0 < n) :
    ∃ j : Fin B, k ∈ Nat.digits 10 ((j.val + 1) * n) := by
  have allStates : ∀ x : ℕ, 0 < x → ∀ s ∈ states, ∃ j : Fin B,
      k ∈ Nat.digits 10 ((j.val + 1) * x + carry s (j.val + 1)) := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx s hs
      by_cases small : x < 10
      · let d : Fin 9 := ⟨x - 1, by omega⟩
        have hd : d.val + 1 = x := by dsimp [d]; omega
        simpa only [hd] using last s hs d
      · let d : Fin 10 := ⟨x % 10, Nat.mod_lt _ (by decide)⟩
        rcases step s hs d with ⟨j, hj⟩ | ⟨t, ht, trans⟩
        · refine ⟨j, ?_⟩
          have he := multiply_digit (j.val + 1) x (carry s (j.val + 1))
          have hp : 0 < (j.val + 1) * x + carry s (j.val + 1) := by positivity
          rw [Nat.digits_of_two_le_of_pos (by decide) hp]
          apply List.mem_cons.mpr
          left
          change ((j.val + 1) * (x % 10) + carry s (j.val + 1)) % 10 = k at hj
          omega
        · obtain ⟨j, hj⟩ := ih (x / 10) (Nat.div_lt_self hx (by decide)) (by omega) t ht
          refine ⟨j, ?_⟩
          have he := multiply_digit (j.val + 1) x (carry s (j.val + 1))
          have hc : ((j.val + 1) * (x % 10) + carry s (j.val + 1)) / 10 =
              carry t (j.val + 1) := trans j
          have hp : 0 < (j.val + 1) * x + carry s (j.val + 1) := by positivity
          rw [Nat.digits_of_two_le_of_pos (by decide) hp]
          apply List.mem_cons.mpr
          right
          have he' : ((j.val + 1) * x + carry s (j.val + 1)) / 10 =
              (j.val + 1) * (x / 10) + carry t (j.val + 1) := by omega
          simpa only [he'] using hj
  simpa [carry] using allStates n hn (0, 1) start

private theorem column (k B w : ℕ) (states : List State) (hk : 0 < k) (hk' : k < 10)
    (hw : 0 < w) (start : (0, 1) ∈ states) (last : LastDigit k B states)
    (step : NextDigit k B states)
    (sharp : ∀ j : Fin B, k ∈ Nat.digits 10 ((j.val + 1) * w) → j.val + 1 = B) :
    IsGreatest {t : ℕ | ∃ n : ℕ, 0 < n ∧ T n k = t} B := by
  have occurs (z : ℕ) : (Nat.digits 10 k <:+: Nat.digits 10 z) ↔ k ∈ Nat.digits 10 z := by
    rw [Nat.digits_of_lt 10 k hk.ne' hk', List.singleton_infix_iff]
  have leastHit (n : ℕ) (hn : 0 < n) :
      T n k ≤ B ∧ 0 < T n k ∧ k ∈ Nat.digits 10 (T n k * n) := by
    obtain ⟨j, hj⟩ := hit k B states start last step n hn
    let choices := {m : ℕ | 0 < m ∧ Nat.digits 10 k <:+: Nat.digits 10 (m * n)}
    have hm : j.val + 1 ∈ choices := ⟨by omega, (occurs _).mpr hj⟩
    have hleast : sInf choices ∈ choices := Nat.sInf_mem (Set.nonempty_of_mem hm)
    have hle : sInf choices ≤ j.val + 1 := Nat.sInf_le hm
    exact ⟨hle.trans (by have := j.isLt; omega), hleast.1, (occurs _).mp hleast.2⟩
  constructor
  · refine ⟨w, hw, ?_⟩
    obtain ⟨hle, hpos, hd⟩ := leastHit w hw
    let j : Fin B := ⟨T w k - 1, by omega⟩
    have hj : j.val + 1 = T w k := by dsimp [j]; omega
    have he := sharp j (by simpa only [hj] using hd)
    omega
  · rintro t ⟨n, hn, rfl⟩
    exact (leastHit n hn).1

end A317175Proof

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a317175.main := by
  intro k hk hk'
  interval_cases k
  · exact A317175Proof.column 1 5 2
      [(0, 1), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4), (4, 5)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 2 12 16835
      [(0, 1), (1, 6), (2, 11), (1, 3), (3, 8), (5, 11), (1, 2), (7, 12), (2, 3), (5, 7), (7, 9), (5, 6), (7, 8), (11, 12)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 3 17 14
      [(0, 1), (1, 5), (4, 17), (1, 4), (2, 5), (8, 17), (1, 2), (3, 5), (11, 15), (3, 4), (4, 5), (16, 17)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 4 32 125
      [(0, 1), (1, 8), (6, 31), (1, 4), (3, 8), (11, 28), (1, 2), (19, 32), (5, 8), (21, 32), (3, 4), (23, 29), (7, 8), (31, 32)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 5 25 2
      [(0, 1), (1, 5), (2, 5), (3, 5), (4, 5)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 6 24 25
      [(0, 1), (1, 4), (1, 2), (3, 4)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 7 35 2
      [(0, 1), (1, 5), (2, 5), (1, 2), (3, 5), (4, 5)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 8 32 25
      [(0, 1), (1, 4), (1, 2), (3, 4)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A317175Proof.column 9 72 125
      [(0, 1), (1, 8), (1, 5), (1, 4), (3, 8), (2, 5), (1, 2), (3, 5), (5, 8), (3, 4), (4, 5), (7, 8)]
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
