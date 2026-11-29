import OMAStatements.S_oeis_a264866

/-!
A264866: infinitely many primes `p = 2^x + y` with `y < 2^x` such that no shift
`2^(x+a) + (y-a)` with `0 < a ≤ y` is prime.

Start from any prime `P > N`, written `P = 2^x + y` with `x = log₂ P`. Take the largest shift
`a₀ ≤ y` for which `2^(x+a₀) + (y-a₀)` is prime (the shift `0` is one). That prime is at least `P`,
and a further prime shift by `b` would be the shift `a₀ + b` of `P`, contradicting maximality.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a264866.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨P, hPN, hP⟩ := Nat.exists_infinite_primes (N + 1)
  set x := Nat.log 2 P
  have hle : 2 ^ x ≤ P := Nat.pow_log_le_self 2 hP.ne_zero
  have hlt : P < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
  rw [pow_succ] at hlt
  set a₀ := Nat.findGreatest (fun a => (2 ^ (x + a) + (P - 2 ^ x - a)).Prime) (P - 2 ^ x)
  have ha₀ : a₀ ≤ P - 2 ^ x := Nat.findGreatest_le _
  have hsp : (2 ^ (x + a₀) + (P - 2 ^ x - a₀)).Prime :=
    Nat.findGreatest_spec (P := fun a => (2 ^ (x + a) + (P - 2 ^ x - a)).Prime) (m := 0)
      (Nat.zero_le _) (by simp only [add_zero, Nat.sub_zero]; rwa [show 2 ^ x + (P - 2 ^ x) = P by omega])
  have hmx : ∀ m ≤ P - 2 ^ x, (2 ^ (x + m) + (P - 2 ^ x - m)).Prime → m ≤ a₀ :=
    fun m => Nat.le_findGreatest (P := fun a => (2 ^ (x + a) + (P - 2 ^ x - a)).Prime)
  clear_value a₀
  have := Nat.lt_two_pow_self (n := a₀)
  have := Nat.one_le_two_pow (n := x)
  have : 2 ^ x + a₀ ≤ 2 ^ (x + a₀) := by rw [pow_add]; nlinarith
  refine ⟨_, ⟨hsp, x + a₀, P - 2 ^ x - a₀, rfl, by omega, fun b hb hby hp => ?_⟩, by omega⟩
  have := hmx (a₀ + b) (by omega) (by rw [← add_assoc, ← Nat.sub_sub]; exact hp)
  omega
