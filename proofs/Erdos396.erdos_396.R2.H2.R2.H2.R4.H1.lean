import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R4
-- Credit: @Dolcruz

/-!
# Base-p digit equivalence for Kummer carries

Proves `OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H1`: for an odd prime `p > 2` and any `n : ℕ`,
there exists `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)` if and only if some base-`p` digit
`(n / p ^ r) % p` satisfies `p < 2 * ((n / p ^ r) % p)`.

Using the base-`p` digit split `n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r`:
- If `p < 2 * ((n / p ^ r) % p)`, then `j = r + 1 ≥ 1` gives `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`.
- Conversely, if every base-`p` digit satisfies `2 * d ≤ p`, oddness of `p` yields `2 * d ≤ p - 1`,
  and induction on `j` gives `2 * (n % p ^ j) + 1 ≤ p ^ j` for every `j`.
-/

private lemma mod_pow_succ_split (n p r : ℕ) (hp : 0 < p) :
    n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
  have hpr : 0 < p ^ r := pow_pos hp r
  have hlt_r : n % p ^ r < p ^ r := Nat.mod_lt n hpr
  have hlt_d : (n / p ^ r) % p < p := Nat.mod_lt _ hp
  have hlt : ((n / p ^ r) % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
    have hle : ((n / p ^ r) % p) + 1 ≤ p := hlt_d
    calc
      ((n / p ^ r) % p) * p ^ r + n % p ^ r
          < ((n / p ^ r) % p) * p ^ r + p ^ r := Nat.add_lt_add_left hlt_r _
      _ = (((n / p ^ r) % p) + 1) * p ^ r := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hle
      _ = p ^ (r + 1) := by rw [pow_succ']
  have hdecomp :
      n = p ^ (r + 1) * ((n / p ^ r) / p) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
    have h1 : p ^ r * (n / p ^ r) + n % p ^ r = n := Nat.div_add_mod n (p ^ r)
    have h2 : p * ((n / p ^ r) / p) + (n / p ^ r) % p = n / p ^ r := Nat.div_add_mod (n / p ^ r) p
    calc
      n = p ^ r * (n / p ^ r) + n % p ^ r := h1.symm
      _ = p ^ r * (p * ((n / p ^ r) / p) + (n / p ^ r) % p) + n % p ^ r := by rw [h2]
      _ = (p ^ r * p) * ((n / p ^ r) / p) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by ring
      _ = p ^ (r + 1) * ((n / p ^ r) / p) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
        rw [pow_succ]
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma small_digits_no_carry {n p : ℕ} (hp : p.Prime) (h2p : 2 < p)
    (hsmall : ∀ r : ℕ, 2 * ((n / p ^ r) % p) ≤ p) :
    ∀ j : ℕ, 2 * (n % p ^ j) + 1 ≤ p ^ j := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hsplit := mod_pow_succ_split n p j hp.pos
    have hd_le : 2 * ((n / p ^ j) % p) ≤ p - 1 := by
      have hle := hsmall j
      omega
    have hmul : 2 * ((n / p ^ j) % p) * p ^ j ≤ (p - 1) * p ^ j :=
      Nat.mul_le_mul_right (p ^ j) hd_le
    have hpow_sub : (p - 1) * p ^ j + p ^ j = p ^ (j + 1) := by
      have h1 : (p - 1 + 1) * p ^ j = p * p ^ j := by
        have hp1 : p - 1 + 1 = p := by omega
        rw [hp1]
      calc
        (p - 1) * p ^ j + p ^ j = (p - 1 + 1) * p ^ j := by ring
        _ = p * p ^ j := h1
        _ = p ^ (j + 1) := by rw [pow_succ']
    calc
      2 * (n % p ^ (j + 1)) + 1
          = 2 * ((n / p ^ j) % p) * p ^ j + (2 * (n % p ^ j) + 1) := by
            rw [hsplit]
            ring
      _ ≤ (p - 1) * p ^ j + p ^ j := Nat.add_le_add hmul ih
      _ = p ^ (j + 1) := hpow_sub

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4.H1 := by
  intro n p hp h2p
  constructor
  · rintro ⟨j, _, hj⟩
    by_contra hnone
    push Not at hnone
    have hbound := small_digits_no_carry hp h2p hnone j
    omega
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, Nat.succ_le_succ (Nat.zero_le r), ?_⟩
    have hsplit := mod_pow_succ_split n p r hp.pos
    have hmul : p * p ^ r ≤ 2 * ((n / p ^ r) % p) * p ^ r :=
      Nat.mul_le_mul_right (p ^ r) (le_of_lt hr)
    calc
      p ^ (r + 1) = p * p ^ r := by rw [pow_succ']
      _ ≤ 2 * ((n / p ^ r) % p) * p ^ r := hmul
      _ ≤ 2 * (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
        rw [mul_add, mul_assoc]
        exact Nat.le_add_right _ _
      _ = 2 * (n % p ^ (r + 1)) := by rw [hsplit]
