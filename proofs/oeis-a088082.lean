import OMAStatements.S_oeis_a088082

open OMA.S_oeis_a088082

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082.main) := by
  intro h
  have good5 : Good 5 3 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨hlo, hhi⟩ := hr
    interval_cases r
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨3, 5, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 5, by decide, by decide, by decide, by decide, by decide⟩
  have good7 : Good 7 4 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    by_cases h4 : r = 4
    · subst r
      exact ⟨3, 7, by decide, by decide, by decide, by decide, by decide⟩
    · obtain ⟨q, q', hq, hq', hlt, hle, hd⟩ :=
        good5 r (Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)
      exact ⟨q, q', hq, hq', hlt, by omega, hd⟩
  have upper : A088081 3 ≤ 5 :=
    Nat.sInf_le (s := {p : ℕ | p.Prime ∧ Good p 3}) ⟨by decide, good5⟩
  have lower : 5 < A088081 4 := by
    have hp : (A088081 4).Prime ∧ Good (A088081 4) 4 :=
      Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ Good p 4}) ⟨7, by decide, good7⟩
    obtain ⟨q, q', hq, _, hlt, hle, hd⟩ := hp.2 4 (by decide)
    have hq2 := hq.two_le
    have hgap := Nat.le_of_dvd (by omega : 0 < q' - q) hd
    omega
  exact (by decide : ¬ Nat.Prime 4) (h 3 (by decide) (upper.trans_lt lower))
