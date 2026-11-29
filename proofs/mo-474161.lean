import OMAStatements.S_mo_474161

open OMA.S_mo_474161

private def checkWords : ℕ → List Permutation → Permutation → Bool
  | 0, _, _ => true
  | n + 1, remaining, accumulated =>
      remaining.eraseDups.all fun p =>
        decide (accumulated * p ≠ 1) &&
          checkWords n (remaining.erase p) (accumulated * p)

private lemma checkWords_sound (n : ℕ) (remaining word : List Permutation)
    (accumulated : Permutation) (h : checkWords n remaining accumulated = true)
    (hlen : word.length ≤ n) (hsub : word.Subperm remaining) (hne : word ≠ []) :
    accumulated * word.prod ≠ 1 := by
  induction n generalizing remaining word accumulated with
  | zero =>
    have hz : word.length = 0 := Nat.eq_zero_of_le_zero hlen
    exact (hne (List.length_eq_zero_iff.mp hz)).elim
  | succ n ih =>
    cases word with
    | nil => exact (hne rfl).elim
    | cons p tail =>
      have hp : p ∈ remaining.eraseDups := List.mem_eraseDups.mpr
        (hsub.subset List.mem_cons_self)
      have hb := List.all_eq_true.mp h p hp
      rw [Bool.and_eq_true] at hb
      have hsmall : tail.Subperm (remaining.erase p) := by simpa using hsub.erase p
      cases tail with
      | nil => simpa using of_decide_eq_true hb.1
      | cons q rest =>
        simpa only [List.prod_cons, ← mul_assoc] using
          ih (remaining.erase p) (q :: rest) (accumulated * p) hb.2 (by simpa using hlen)
            hsmall (by simp)

private def t (i j : Fin 5) : Permutation := Equiv.swap i j
private def a : Permutation := t 0 1 * t 2 3 * t 3 4
private def b : Permutation := t 0 2 * t 1 4 * t 4 3

private def witness : List Permutation :=
  [t 3 4, t 2 3, t 1 2, a] ++ List.replicate 5 b

private lemma sign_t {i j : Fin 5} (h : i ≠ j) : Equiv.Perm.sign (t i j) = -1 :=
  Equiv.Perm.sign_swap h

private lemma all_odd : ∀ g ∈ witness, Equiv.Perm.sign g = -1 := by
  intro g hg
  simp [witness, or_assoc] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact sign_t (by decide)
  · exact sign_t (by decide)
  · exact sign_t (by decide)
  · rw [a, map_mul, map_mul, sign_t (by decide : (0 : Fin 5) ≠ 1),
      sign_t (by decide : (2 : Fin 5) ≠ 3), sign_t (by decide : (3 : Fin 5) ≠ 4)]
    decide
  · rw [b, map_mul, map_mul, sign_t (by decide : (0 : Fin 5) ≠ 2),
      sign_t (by decide : (1 : Fin 5) ≠ 4), sign_t (by decide : (4 : Fin 5) ≠ 3)]
    decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma witness_checked : checkWords 9 witness 1 = true := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474161.main) := by
  intro h
  have hlen : witness.length = 9 := by rfl
  obtain ⟨word, hne, hsub, hprod⟩ := h witness hlen all_odd
  have hn : word.length ≤ 9 := hlen ▸ hsub.length_le
  have hzero := checkWords_sound 9 witness word 1 witness_checked hn hsub hne
  exact hzero (by rw [one_mul, hprod])
