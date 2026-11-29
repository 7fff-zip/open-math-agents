import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H3.R3.H2
-- Credit: @ChristFollower873461

/-!
# z = 41, a = 2 (mod 4): one more layer of the frontier search, 10 sets of simple primes remain

Setting of the parent: the single repeated odd prime 41, exponent divisible by 65536, `a = v2(n) = 2 mod 4`, and all members of one of the 6 sets of primes listed in the
parent divide `n`.

For each of those sets the frontier search of the merged `z = 17` step `...H1.R2.H2.R1.H1` by @cristian-frunze
(from @aroth01's `z = 13` step; it takes the repeated prime `z` as a parameter) is run again, now with the
members of the set known to be simple primes. It still follows chains of states whose weight tends to 2 from
below; every such chain passes through a state whose simple primes contain one of the larger sets below.
With the states that contain one of these sets closed, a port of the search ends after 12142 states in
total. Closing the states that contain a fixed set is the idea of @Kay0k1's reductions for `z = 41` and `z = 53`.

* 7, 13, 127, 163, 1303, 2131, 3361, 131071
* 7, 13, 127, 163, 1303, 2131, 4261, 41983
* 7, 13, 127, 163, 1303, 1663, 8191, 41983, 53791
* 7, 13, 127, 163, 1303, 1663, 8191, 41983, 83311
* 7, 13, 127, 163, 1303, 1663, 8191, 53791, 83311
* 7, 13, 127, 163, 1303, 1663, 8191, 53791, 107581
* 7, 13, 127, 163, 1303, 2131, 8191, 16381, 17047
* 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407
* 7, 13, 127, 163, 1303, 3301, 3361, 8191, 41983
* 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791

* H1: of each listed set some member does not divide `n`. This is the search.
* H2: all members of one listed set divide `n`. These are the cores that remain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R3_H2_R1

/-- Of each listed set some member does not divide `n`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    65536 ∣ n.factorization 41 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∃ C ∈ ([{7, 13, 127, 163, 1303, 2131, 3361}, {7, 13, 127, 163, 1303, 2131, 4261},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791},
      {7, 13, 127, 163, 1303, 2131, 8191, 16381},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∀ C ∈ ([{7, 13, 127, 163, 1303, 2131, 3361, 131071}, {7, 13, 127, 163, 1303, 2131, 4261, 41983},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 53791},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 107581},
      {7, 13, 127, 163, 1303, 2131, 8191, 16381, 17047},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 41983},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) → padicValNat 2 n ≤ A

/-- All members of one listed set divide `n`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    65536 ∣ n.factorization 41 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∃ C ∈ ([{7, 13, 127, 163, 1303, 2131, 3361}, {7, 13, 127, 163, 1303, 2131, 4261},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791},
      {7, 13, 127, 163, 1303, 2131, 8191, 16381},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∃ C ∈ ([{7, 13, 127, 163, 1303, 2131, 3361, 131071}, {7, 13, 127, 163, 1303, 2131, 4261, 41983},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 53791},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 107581},
      {7, 13, 127, 163, 1303, 2131, 8191, 16381, 17047},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 41983},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he h20 h28 ha hold => ?_⟩
  by_cases hc : ∃ C ∈ ([{7, 13, 127, 163, 1303, 2131, 3361, 131071}, {7, 13, 127, 163, 1303, 2131, 4261, 41983},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 53791},
      {7, 13, 127, 163, 1303, 1663, 8191, 41983, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 83311},
      {7, 13, 127, 163, 1303, 1663, 8191, 53791, 107581},
      {7, 13, 127, 163, 1303, 2131, 8191, 16381, 17047},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 41983},
      {7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n
  · exact (h2 n h hS he h20 h28 ha hold hc).trans (le_max_right _ _)
  · refine (h1 n h hS he h20 h28 ha hold fun C hC => ?_).trans (le_max_left _ _)
    by_contra hne
    exact hc ⟨C, hC, fun p hp => Classical.byContradiction fun hpn => hne ⟨p, hp, hpn⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R3_H2_R1
