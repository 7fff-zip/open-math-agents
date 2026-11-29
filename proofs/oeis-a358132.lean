import OMAStatements.S_oeis_a358132

open OMA.S_oeis_a358132

private def family (t : ℕ) : ℕ := 9 * 2 ^ (18 + 60 * t)

private lemma family_succ (t : ℕ) : family (t + 1) = family t * 2 ^ 60 := by
  unfold family
  rw [show 18 + 60 * (t + 1) = (18 + 60 * t) + 60 by omega, pow_add, mul_assoc]

private lemma family_sum (t : ℕ) : sopfr (family t) = 42 + 120 * t := by
  unfold sopfr family
  rw [(Nat.perm_primeFactorsList_mul (by decide : (9 : ℕ) ≠ 0)
    (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))).sum_eq, List.sum_append,
    show Nat.primeFactorsList 9 = [3, 3] from
      (by decide : Nat.Prime 3).primeFactorsList_pow 2,
    Nat.prime_two.primeFactorsList_pow, List.sum_replicate]
  simp
  omega

private lemma family_bound (t : ℕ) : 52 + 120 * t ≤ family t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [family_succ]
    have h := Nat.mul_le_mul_left (family t) (by decide : 4 ≤ 2 ^ 60)
    omega

private lemma family_residue {m : ℕ} (period : 2 ^ 60 % m = 1) (t : ℕ) :
    family t % m = family 0 % m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [family_succ, Nat.mul_mod, period, mul_one, Nat.mod_mod, ih]

private lemma prime_eq_of_dvd {d n : ℕ} (hn : n.Prime) (hd : d ∣ n) (h : d ≠ 1) :
    d = n :=
  (hn.eq_one_or_self_of_dvd d hd).resolve_left h

private lemma factor_not_five {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : p + q = k)
    (hk : k % 11 = 5) (hb : 16 < k) : ¬ 5 ∣ p := by
  intro hd
  have hp₅ := prime_eq_of_dvd hp hd (by decide)
  have hd₁₁ : 11 ∣ q := by omega
  have hq₁₁ := prime_eq_of_dvd hq hd₁₁ (by decide)
  omega

private lemma family_not_mem (t : ℕ) : ¬ InSeq (family t) := by
  rintro ⟨p, q, hp, hq, hsum, h₁, h₂, h₃, h₄⟩
  have hk₅ : family t % 5 = 1 :=
    (family_residue (by decide) t).trans (by decide)
  have hk₁₁ : family t % 11 = 5 :=
    (family_residue (by decide) t).trans (by decide)
  have hs₅ : sopfr (family t) % 5 = 2 := by rw [family_sum]; omega
  have hb := family_bound t
  have hs := family_sum t
  have hpq : 2 * (family t - 2) ≤ p * q := by
    have hp₂ := hp.two_le
    have hq₂ := hq.two_le
    have he : p = (p - 2) + 2 := by omega
    have hf : q = (q - 2) + 2 := by omega
    have h : p * q = (p - 2) * (q - 2) + 2 * (p - 2) + 2 * (q - 2) + 4 := by
      calc
        p * q = ((p - 2) + 2) * ((q - 2) + 2) := congrArg₂ (· * ·) he hf
        _ = _ := by ring
    omega
  have hn : ¬ 5 ∣ p * q := (by decide : Nat.Prime 5).not_dvd_mul
    (factor_not_five hp hq hsum hk₁₁ (by omega))
    (factor_not_five hq hp ((Nat.add_comm q p).trans hsum) hk₁₁ (by omega))
  have exclude {n : ℕ} (hn : n.Prime) (hb : 5 < n) : ¬ 5 ∣ n := by
    intro hd
    exact (Nat.ne_of_lt hb) (prime_eq_of_dvd hn hd (by decide))
  have h₁' := exclude h₁ (by omega)
  have h₂' := exclude h₂ (by omega)
  have h₃' := exclude h₃ (by omega)
  have h₄' := exclude h₄ (by omega)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a358132.main) := by
  rintro ⟨N, hN⟩
  refine family_not_mem N (hN (family N) ?_ ?_ ?_)
  · have := family_bound N
    omega
  · have divisible (t : ℕ) : 6 ∣ family t := by
      induction t with
      | zero => decide
      | succ t ih =>
        rw [family_succ]
        exact ih.trans (dvd_mul_right _ _)
    exact divisible N
  · rw [family_sum]
    omega
