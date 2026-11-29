import OMAStatements.S_oeis_a229608

-- Problem: oeis-a229608
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a229608.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A229608

open OMA.S_oeis_a229608

theorem least_eq {S : Set ℕ} {r : ℕ} (hr : r ∈ S)
    (small : ∀ n < r, n ∉ S) : sInf S = r := by
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨r, hr⟩)
  exact le_antisymm (Nat.sInf_le hr) (le_of_not_gt fun h => small _ h hm)

theorem next_gt (p : ℕ) : 2 * p < nextp p := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (2 * p + 1)
  have hn : ({t : ℕ | t.Prime ∧ 2 * p < t} : Set ℕ).Nonempty :=
    ⟨q, hp, by omega⟩
  exact (Nat.sInf_mem hn).2

theorem edge {p t : ℕ} (prime : t.Prime) (above : 2 * p < t)
    (gap : ∀ i : Fin t, 2 * p < i.val → ¬ i.val.Prime) : nextp p = t := by
  apply least_eq (S := {n : ℕ | n.Prime ∧ 2 * p < n}) ⟨prime, above⟩
  exact fun n hn h => gap ⟨n, hn⟩ h.2 h.1

theorem shift (s k : ℕ) : chain s (k + 1) = chain (nextp s) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg nextp ih

theorem lower (s k : ℕ) : s ≤ chain s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change s ≤ nextp (chain s k)
    have := next_gt (chain s k)
    omega

def Row (s : ℕ) (xs : List ℕ) : Prop :=
  ∀ q ≤ 131, q ∈ xs ↔ ∃ k, chain s k = q

theorem last_cell {s : ℕ} (stop : 131 ≤ 2 * s) : Row s [s] := by
  intro q hq
  simp only [List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨0, rfl⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact hk.symm
    | succ k =>
      rw [shift] at hk
      have := lower (nextp s) k
      have := next_gt s
      omega

theorem add_cell {s t : ℕ} {xs : List ℕ} (e : nextp s = t)
    (tail : Row t xs) : Row s (s :: xs) := by
  subst t
  intro q hq
  rw [List.mem_cons, tail q hq]
  constructor
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k+1, (shift s k).trans hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk.symm
    | succ k => exact Or.inr ⟨k, (shift s k).symm.trans hk⟩

def Covered (m : ℕ) (xs : List ℕ) : Prop :=
  ∀ q ≤ 131, q ∈ xs ↔ ∃ s ∈ starts m, ∃ k, chain s k = q

theorem empty_rows : Covered 0 [] := by simp [Covered, starts]

theorem next_start {m r : ℕ} {xs : List ℕ} (old : Covered m xs)
    (bound : r ≤ 131) (prime : r.Prime) (fresh : r ∉ xs)
    (used : ∀ i : Fin r, i.val.Prime → i.val ∈ xs) :
    starts (m+1) = starts m ++ [r] := by
  let S := {q : ℕ | q.Prime ∧ ∀ s ∈ starts m, ∀ k, chain s k ≠ q}
  have hr : r ∈ S := ⟨prime, fun s hs k hk => fresh ((old r bound).2 ⟨s, hs, k, hk⟩)⟩
  have hmin : sInf S = r := by
    apply least_eq hr
    intro n hn h
    obtain ⟨s, hs, k, hk⟩ := (old n (by omega)).1 (used ⟨n, hn⟩ h.1)
    exact h.2 s hs k hk
  change starts m ++ [sInf S] = _
  rw [hmin]

theorem extend_rows {m r : ℕ} {xs ys : List ℕ} (old : Covered m xs)
    (step : starts (m+1) = starts m ++ [r]) (row : Row r ys) :
    Covered (m+1) (xs ++ ys) := by
  intro q hq
  rw [List.mem_append, old q hq, row q hq, step]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨s, hs, hit⟩ | hit)
    · exact ⟨s, Or.inl hs, hit⟩
    · exact ⟨r, Or.inr rfl, hit⟩
  · rintro ⟨s, hs | rfl, hit⟩
    · exact Or.inl ⟨s, hs, hit⟩
    · exact Or.inr hit

theorem row2 : Row 2 [2, 5, 11, 23, 47, 97] := by
  apply add_cell (t := 5) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 11) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 23) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 47) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 97) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row3 : Row 3 [3, 7, 17, 37, 79] := by
  apply add_cell (t := 7) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 17) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 37) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 79) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row13 : Row 13 [13, 29, 59, 127] := by
  apply add_cell (t := 29) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 59) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 127) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row19 : Row 19 [19, 41, 83] := by
  apply add_cell (t := 41) (edge (by decide) (by decide) (by decide))
  apply add_cell (t := 83) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row31 : Row 31 [31, 67] := by
  apply add_cell (t := 67) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row43 : Row 43 [43, 89] := by
  apply add_cell (t := 89) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row53 : Row 53 [53, 107] := by
  apply add_cell (t := 107) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row61 : Row 61 [61, 127] := by
  apply add_cell (t := 127) (edge (by decide) (by decide) (by decide))
  exact last_cell (by decide)

theorem row71 : Row 71 [71] := by
  exact last_cell (by decide)

theorem row73 : Row 73 [73] := by
  exact last_cell (by decide)

theorem row101 : Row 101 [101] := by
  exact last_cell (by decide)

theorem row103 : Row 103 [103] := by
  exact last_cell (by decide)

theorem row109 : Row 109 [109] := by
  exact last_cell (by decide)

theorem row113 : Row 113 [113] := by
  exact last_cell (by decide)

theorem column_entry : T 15 1 = 131 := by
  have c0 := empty_rows
  have s1 := next_start (r := 2) c0 (by decide) (by decide) (by decide) (by decide)
  have c1 := extend_rows c0 s1 row2
  have s2 := next_start (r := 3) c1 (by decide) (by decide) (by decide) (by decide)
  have c2 := extend_rows c1 s2 row3
  have s3 := next_start (r := 13) c2 (by decide) (by decide) (by decide) (by decide)
  have c3 := extend_rows c2 s3 row13
  have s4 := next_start (r := 19) c3 (by decide) (by decide) (by decide) (by decide)
  have c4 := extend_rows c3 s4 row19
  have s5 := next_start (r := 31) c4 (by decide) (by decide) (by decide) (by decide)
  have c5 := extend_rows c4 s5 row31
  have s6 := next_start (r := 43) c5 (by decide) (by decide) (by decide) (by decide)
  have c6 := extend_rows c5 s6 row43
  have s7 := next_start (r := 53) c6 (by decide) (by decide) (by decide) (by decide)
  have c7 := extend_rows c6 s7 row53
  have s8 := next_start (r := 61) c7 (by decide) (by decide) (by decide) (by decide)
  have c8 := extend_rows c7 s8 row61
  have s9 := next_start (r := 71) c8 (by decide) (by decide) (by decide) (by decide)
  have c9 := extend_rows c8 s9 row71
  have s10 := next_start (r := 73) c9 (by decide) (by decide) (by decide) (by decide)
  have c10 := extend_rows c9 s10 row73
  have s11 := next_start (r := 101) c10 (by decide) (by decide) (by decide) (by decide)
  have c11 := extend_rows c10 s11 row101
  have s12 := next_start (r := 103) c11 (by decide) (by decide) (by decide) (by decide)
  have c12 := extend_rows c11 s12 row103
  have s13 := next_start (r := 109) c12 (by decide) (by decide) (by decide) (by decide)
  have c13 := extend_rows c12 s13 row109
  have s14 := next_start (r := 113) c13 (by decide) (by decide) (by decide) (by decide)
  have c14 := extend_rows c13 s14 row113
  have s15 := next_start (r := 131) c14 (by decide) (by decide) (by decide) (by decide)
  change (starts 15).getLastD 0 = 131
  rw [s15]
  simp

set_option maxRecDepth 8192 in
theorem counts : Nat.primeCounting 131 = 32 ∧ Nat.primeCounting 65 = 18 := by decide

set_option maxRecDepth 8192 in
theorem different : A193507 15 ≠ 131 := by
  let S := {p : ℕ | p.Prime ∧ ∀ x : ℕ, x.Prime → p ≤ x →
    15 ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}
  change sInf S ≠ 131
  intro he
  by_cases hn : S.Nonempty
  · have hm := Nat.sInf_mem hn
    rw [he] at hm
    have h := hm.2 131 (by decide) le_rfl
    change 15 ≤ Nat.primeCounting 131 - Nat.primeCounting 65 at h
    rw [counts.1, counts.2] at h
    omega
  · have hempty := Set.not_nonempty_iff_eq_empty.mp hn
    simp [hempty] at he

end A229608

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229608.main) := by
  intro h
  exact A229608.different ((h.2.1 15 (by decide)).symm.trans A229608.column_entry)
