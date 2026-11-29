import OMAStatements.S_oeis_a166245

open OMA.S_oeis_a166245 Function

private theorem stepPos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step
  split <;> first | decide | (split <;> omega)

private theorem orbitMax {x b : ℕ} (hb : ∀ j : ℕ, step^[j] x ≤ b) :
    ∃ i : ℕ, ∀ j : ℕ, step^[j] x ≤ step^[i] x := by
  let s := Set.range (fun j : ℕ => step^[j] x)
  have hfin : s.Finite := (Set.finite_Iic b).subset (by
    rintro _ ⟨j, rfl⟩
    exact hb j)
  obtain ⟨_, ⟨i, rfl⟩, hm⟩ := Set.exists_max_image s id hfin (Set.range_nonempty _)
  exact ⟨i, fun j => hm _ ⟨j, rfl⟩⟩

private theorem memberAtMax {x i : ℕ} (hx : 0 < x)
    (hm : ∀ j : ℕ, step^[j] x ≤ step^[i] x) : step^[i] x ∈ members := by
  refine ⟨hx.trans_le (hm 0), fun k => ?_⟩
  simpa only [iterate_add_apply] using hm (k + i)

private theorem cyclesIff : noNontrivialCycles ↔ strictAtMembers := by
  constructor
  · intro hc x hx
    constructor
    · intro hm k hk
      exact lt_of_le_of_ne (hm.2 k) (hc x hx k hk)
    · intro hs
      refine ⟨by omega, fun k => ?_⟩
      cases k with
      | zero => exact le_rfl
      | succ k => exact (hs _ (Nat.succ_pos k)).le
  · intro hs x hx p hp hreturn
    have hperiod : IsPeriodicPt step p x := hreturn
    have hb (j : ℕ) : step^[j] x ≤ (Finset.range p).sup (fun i => step^[i] x) := by
      rw [← hperiod.iterate_mod_apply j]
      exact Finset.le_sup (f := fun i => step^[i] x) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
    obtain ⟨i, hm⟩ := orbitMax hb
    have hbig : 2 < step^[i] x := hx.trans_le (hm 0)
    have hlt := (hs _ hbig).mp (memberAtMax (by omega) hm) p hp
    have hsame : step^[p] (step^[i] x) = step^[i] x := by
      rw [← iterate_add_apply, Nat.add_comm p i, iterate_add_apply, hreturn]
    exact hlt.ne hsame

private theorem boundedIff (x : ℕ) (hx : 0 < x) :
    (∃ b : ℕ, ∀ j : ℕ, step^[j] x ≤ b) ↔ reachesMember x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, hm⟩ := orbitMax hb
    exact ⟨i, memberAtMax hx hm⟩
  · rintro ⟨i, hi⟩
    let pre := (Finset.range i).sup (fun k => step^[k] x)
    refine ⟨max pre (step^[i] x), fun j => ?_⟩
    by_cases hj : j < i
    · exact (Finset.le_sup (f := fun k => step^[k] x) (Finset.mem_range.mpr hj)).trans
        (le_max_left _ _)
    · have heq : j - i + i = j := by omega
      have hle := hi.2 (j - i)
      rw [← iterate_add_apply, heq] at hle
      exact hle.trans (le_max_right _ _)

theorem OMA.solution : type_of% @OMA.S_oeis_a166245.main := by
  refine ⟨cyclesIff, boundedIff, ?_⟩
  have hone : IsFixedPt step 1 := by decide
  constructor
  · intro hc
    constructor
    · apply cyclesIff.mp
      intro x hx p hp hret
      obtain ⟨i, hi⟩ := hc x (by omega)
      have hper : IsPeriodicPt step p x := hret
      have hr := (hper.const_mul i).eq
      have hge : i ≤ i * p := by simpa using Nat.mul_le_mul_left i hp
      have heq : i * p = (i * p - i) + i := by omega
      rw [heq, iterate_add_apply, hi, (hone.iterate _).eq] at hr
      omega
    · intro x hx
      obtain ⟨i, hi⟩ := hc x hx
      exact ⟨i, hi ▸ (show 1 ∈ members from ⟨by decide, fun k => (hone.iterate k).eq.le⟩)⟩
  · rintro ⟨hs, reaches⟩
    have fromMember : ∀ x ∈ members, ∃ t : ℕ, step^[t] x = 1 := by
      intro x
      induction x using Nat.strong_induction_on with
      | h x ih =>
        intro hm
        by_cases hx : x = 1
        · exact ⟨0, hx⟩
        by_cases hx2 : x = 2
        · subst x
          exact ⟨1, by decide⟩
        have hbig : 2 < x := by have := hm.1; omega
        obtain ⟨j, hj⟩ := reaches (step x) (stepPos hm.1)
        have hlt : step^[j] (step x) < x := (hs x hbig).mp hm (j + 1) (by omega)
        obtain ⟨t, ht⟩ := ih _ hlt hj
        exact ⟨t + (j + 1), by simpa only [iterate_add_apply, iterate_succ_apply] using ht⟩
    intro x hx
    obtain ⟨j, hj⟩ := reaches x hx
    obtain ⟨t, ht⟩ := fromMember _ hj
    exact ⟨t + j, by simpa only [iterate_add_apply] using ht⟩
