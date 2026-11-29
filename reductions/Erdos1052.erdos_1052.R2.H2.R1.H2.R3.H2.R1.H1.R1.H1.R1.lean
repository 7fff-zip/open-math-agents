import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1

/-!
# Reduction of Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1.H1

Using `2 ^ a + 1 = q ^ j * ordCompl[q] (2 ^ a + 1)` and `2 * q ^ j < 3 * 2 ^ (k₀ - 1)`, we first
prove unconditionally for every solution `(a, S')`:
1. `2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p`, and
2. if `3 ∈ S'`, then `∀ p ∈ S', p = 3 ∨ 11 ≤ p` (since `(4/3) * (6/5) = 8/5 > 3/2` and
   `(4/3) * (8/7) = 32/21 > 3/2`, eliminating `5` and `7` from `S'`).

We then split the exponent `a` by parity:
- `H1` (`Odd a`): `3 ∣ 2 ^ a + 1`, carrying the `2 * ∏ (1 + p) < 3 * ∏ p` and `3 ∈ S' → p = 3 ∨ 11 ≤ p` bounds.
- `H2` (`Even a`): `¬ 3 ∣ 2 ^ a + 1` closes `q = 3` (forcing `5 ≤ q`), and `q ∣ 2 ^ a + 1` with `Even a`
  closes `q % 4 = 3` (forcing `q % 4 = 1` via `orderOf (2 ^ m : ZMod q) = 4`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1.H1
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

open scoped BigOperators Classical

private lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])

private lemma not_three_dvd_two_pow_even_add_one {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (k + k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + (k + 1) = (k + k) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  intro h
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, hmod] at h0
  omega

private lemma q_mod_four_eq_one_of_dvd_two_pow_even_add_one {q a : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : Even a) (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  obtain ⟨m, rfl⟩ := ha
  have : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (2 ^ m : ℕ)
  have hsq : x ^ 2 = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (m + m) + 1) q).mpr hd
    rw [show m + m = 2 * m by omega, mul_comm, pow_mul] at h0
    have h0' : x ^ 2 + 1 = 0 := by
      dsimp only [x]
      push_cast at h0 ⊢
      exact h0
    exact eq_neg_iff_add_eq_zero.mpr h0'
  have h4 : x ^ 4 = 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hsq]
      _ = 1 := by ring
  have hne1 : x ^ 2 ≠ 1 := by
    rw [hsq]
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = -1 + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) hd2
    have hge := hq.two_le
    exact hq2 (le_antisymm hle hge)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
    have h10 : (1 : ZMod q) = 0 := by
      have := congrArg Neg.neg hsq
      simpa using this.symm
    exact one_ne_zero h10
  have hfermat : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hndvd2 : ¬ orderOf x ∣ 2 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord : orderOf x = 4 := by
    have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases h : orderOf x
    · exact absurd (by decide : 1 ∣ 2) hndvd2
    · exact absurd (dvd_refl 2) hndvd2
    · exact absurd hdvd4 (by decide)
    · rfl
  have h4dvd : 4 ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

private lemma prod_lt_three_halves {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hk₀ : 3 ≤ k₀) (ha : k₀ ≤ a) (hqj : 2 * q ^ j < 3 * 2 ^ (k₀ - 1))
    (hfac : (2 ^ a + 1).factorization q = j)
    (hp : ∀ p ∈ S', p.Prime)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p := by
  have hdecomp : q ^ j * ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 := by
    rw [← hfac]
    exact Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
  have hmul : (2 ^ a + 1) * (2 * ∏ p ∈ S', (1 + p)) =
      2 ^ (a + 1 - k₀) * (2 * q ^ j) * ∏ p ∈ S', p := by
    calc (2 ^ a + 1) * (2 * ∏ p ∈ S', (1 + p))
        = 2 * ((q ^ j * ordCompl[q] (2 ^ a + 1)) * (∏ p ∈ S', (1 + p))) := by rw [hdecomp]; ring
      _ = 2 * (q ^ j * (ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)))) := by ring
      _ = 2 * (q ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)) := by rw [hbal]
      _ = 2 ^ (a + 1 - k₀) * (2 * q ^ j) * ∏ p ∈ S', p := by ring
  have hprod_pos : 0 < ∏ p ∈ S', p := Finset.prod_pos (fun p h => (hp p h).pos)
  have hpow_eq : 2 ^ (a + 1 - k₀) * (3 * 2 ^ (k₀ - 1)) = 3 * 2 ^ a := by
    calc 2 ^ (a + 1 - k₀) * (3 * 2 ^ (k₀ - 1))
        = 3 * (2 ^ (a + 1 - k₀) * 2 ^ (k₀ - 1)) := by ring
      _ = 3 * 2 ^ ((a + 1 - k₀) + (k₀ - 1)) := by rw [← pow_add]
      _ = 3 * 2 ^ a := by congr 2; omega
  have hlt_rhs : 2 ^ (a + 1 - k₀) * (2 * q ^ j) < 3 * 2 ^ a := by
    rw [← hpow_eq]
    exact Nat.mul_lt_mul_of_pos_left hqj (pow_pos (by decide) _)
  have h1 : (2 ^ a + 1) * (2 * ∏ p ∈ S', (1 + p)) < 3 * 2 ^ a * ∏ p ∈ S', p := by
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_right hlt_rhs hprod_pos
  by_contra hc
  have hge : 3 * ∏ p ∈ S', p ≤ 2 * ∏ p ∈ S', (1 + p) := by omega
  have h2 : (2 ^ a + 1) * (3 * ∏ p ∈ S', p) ≤ (2 ^ a + 1) * (2 * ∏ p ∈ S', (1 + p)) :=
    Nat.mul_le_mul_left _ hge
  have h3' : 3 * 2 ^ a * ∏ p ∈ S', p ≤ (2 ^ a + 1) * (3 * ∏ p ∈ S', p) := by
    have : (2 ^ a + 1) * (3 * ∏ p ∈ S', p) = 3 * 2 ^ a * ∏ p ∈ S', p + 3 * ∏ p ∈ S', p := by ring
    omega
  omega

private lemma no_five_or_seven_if_three_mem {S' : Finset ℕ}
    (hp : ∀ p ∈ S', p.Prime ∧ p ≠ 2) (h3 : 3 ∈ S')
    (hlt : 2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p) :
    ∀ p ∈ S', p = 3 ∨ 11 ≤ p := by
  intro p hpS
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  · right
    have hpp := (hp p hpS).1
    have hp2 := (hp p hpS).2
    have hnot57 : p ≠ 5 ∧ p ≠ 7 := by
      have hp_er : p ∈ S'.erase 3 := Finset.mem_erase.mpr ⟨hp3, hpS⟩
      rw [← Finset.mul_prod_erase S' (fun x => 1 + x) h3,
        ← Finset.mul_prod_erase S' (fun x => x) h3,
        ← Finset.mul_prod_erase (S'.erase 3) (fun x => 1 + x) hp_er,
        ← Finset.mul_prod_erase (S'.erase 3) (fun x => x) hp_er] at hlt
      have hrem_pos : 0 < ∏ x ∈ (S'.erase 3).erase p, x :=
        Finset.prod_pos (fun x hx => (hp x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).1.pos)
      have hrem_le : ∏ x ∈ (S'.erase 3).erase p, x ≤ ∏ x ∈ (S'.erase 3).erase p, (1 + x) :=
        Finset.prod_le_prod' (fun x _ => by omega)
      have hbound : 8 * (1 + p) < 9 * p := by
        by_contra hge
        have hge' : 9 * p ≤ 8 * (1 + p) := by omega
        have h1 : 9 * p * ∏ x ∈ (S'.erase 3).erase p, x ≤
            8 * (1 + p) * ∏ x ∈ (S'.erase 3).erase p, (1 + x) :=
          Nat.mul_le_mul hge' hrem_le
        have h2 : 2 * ((1 + 3) * ((1 + p) * ∏ x ∈ (S'.erase 3).erase p, (1 + x))) =
            8 * (1 + p) * ∏ x ∈ (S'.erase 3).erase p, (1 + x) := by ring
        have h3' : 3 * (3 * (p * ∏ x ∈ (S'.erase 3).erase p, x)) =
            9 * p * ∏ x ∈ (S'.erase 3).erase p, x := by ring
        omega
      omega
    have hge2 := hpp.two_le
    have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    have hne6 : p ≠ 6 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    have hne8 : p ≠ 8 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    have hne9 : p ≠ 9 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    have hne10 : p ≠ 10 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
    omega

/-- Odd-exponent case (`Odd a`), with `3 ∣ 2 ^ a + 1`, `2 * ∏ (1 + p) < 3 * ∏ p`,
and `3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p`. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 3 ≤ k₀ → 1 ≤ j →
    2 ^ (k₀ - 1) < q ^ j → 2 * q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

/-- Even-exponent case (`Even a`): closes `q = 3` and `q % 4 = 3` unconditionally (forcing
`5 ≤ q` and `q % 4 = 1`), with `¬ 3 ∣ 2 ^ a + 1` and `2 * ∏ (1 + p) < 3 * ∏ p`. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → q % 4 = 1 → 3 ≤ k₀ → 1 ≤ j →
    2 ^ (k₀ - 1) < q ^ j → 2 * q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | Even a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 q k₀ j hq hq2 hk₀ hj hlow hhi
  let Eodd := {a : ℕ | Odd a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
    (2 ^ a + 1).factorization q = j ∧
    1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
    ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
      (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
      (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
      ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
      2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
      ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}
  let Eeven := {a : ℕ | Even a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
    (2 ^ a + 1).factorization q = j ∧
    1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
    ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
      (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
      (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
      ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
      2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
      ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}
  have hodd_fin : Eodd.Finite := h1 q k₀ j hq hq2 hk₀ hj hlow hhi
  have heven_fin : Eeven.Finite := by
    by_cases hq4 : q % 4 = 1
    · have hq5 : 5 ≤ q := by have := hq.two_le; omega
      exact h2 q k₀ j hq hq5 hq4 hk₀ hj hlow hhi
    · have hempty : Eeven = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hq4 (q_mod_four_eq_one_of_dvd_two_pow_even_add_one hq hq2 ha.1 ha.2.2.2.2.1)
      rw [hempty]
      exact Set.finite_empty
  apply (hodd_fin.union heven_fin).subset
  intro a ha
  rcases ha with ⟨hak₀, ha5, hqd, hfac, hu1, husq, S', hS'1, hS'le, hS'p, hcS', hudvd, hbal⟩
  have hlt : 2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p :=
    prod_lt_three_halves hk₀ hak₀ hhi hfac (fun p hp => (hS'p p hp).1) hbal
  have hno57 : 3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p := fun h3 =>
    no_five_or_seven_if_three_mem (fun p hp => ⟨(hS'p p hp).1, (hS'p p hp).2.1⟩) h3 hlt
  rcases Nat.even_or_odd a with heven | hodd
  · right
    exact ⟨heven, hak₀, ha5, not_three_dvd_two_pow_even_add_one heven, hqd, hfac, hu1, husq,
      S', hS'1, hS'le, hS'p, hno57, hcS', hudvd, hlt, hbal⟩
  · left
    exact ⟨hodd, hak₀, ha5, three_dvd_two_pow_odd_add_one hodd, hqd, hfac, hu1, husq,
      S', hS'1, hS'le, hS'p, hno57, hcS', hudvd, hlt, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1
