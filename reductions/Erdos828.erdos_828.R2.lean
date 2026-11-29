import FormalConjectures.ErdosProblems.«828»

/-!
# Reduction Erdos828.erdos_828.R2 of Erdős Problem 828

Erdős Problem 828 (a conjecture of Graham) asks whether for every `a : ℤ` there are
infinitely many `n` with `φ n ∣ n + a`.

This reduction removes the even shifts and the shift `a = 0` from the problem, leaving
only the odd shifts, split into the positive (H1) and negative (H2) ones:

* `main : H1 → H2 → target`: every integer `a ≠ 0` is `2 ^ r * b` with `b` odd, and a
  solution `n` for the shift `b` lifts to the solution `2 ^ r * n` for the shift `2 ^ r * b`,
  because `φ (2 ^ r * n) = 2 ^ (r-1) * φ n` for odd `n` and `r ≥ 1`. So the even shifts need
  no separate work.
* `a = 0` is settled inside this file by `n = 2 ^ k` (`φ (2^k) = 2^(k-1)`).

The lifting is an elementary remark recorded in the forum thread of erdosproblems.com/828:
to resolve the conjecture for all `a` it is necessary and sufficient to prove it for all
odd shifts.

Credit: this file follows that remark and the earlier step
`Erdos828.erdos_828.R1` (H1: the cases `a = 0` and `a = -m` with `φ m ∣ m`, proved there).
-/

namespace OMA.R_Erdos828_erdos_828_R2

open scoped Nat

/-- The positive odd shifts (`a = 1, 3, 5, ...`), with the solutions restricted to odd `n`. -/
def H1 : Prop :=
  ∀ a : ℤ, Odd a → 0 < a →
    Set.Infinite {n : ℕ | Odd n ∧ ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + a}

/-- The negative odd shifts (`a = -3, -5, -7, ...`), with odd solutions. -/
def H2 : Prop :=
  ∀ a : ℤ, Odd a → a < 0 →
    Set.Infinite {n : ℕ | Odd n ∧ ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + a}

/-- The shift `a = 0` is settled: `φ (2^k) = 2^(k-1)` divides `2^k`. -/
lemma infinite_shift_zero : Set.Infinite {n : ℕ | ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ)} := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
    (Nat.pow_right_injective (by norm_num)) ?_
  intro k
  rw [Set.mem_ofPred_eq, Int.natCast_dvd_natCast]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · rw [Nat.totient_prime_pow Nat.prime_two hk]
    norm_num
    exact Nat.pow_dvd_pow 2 (Nat.sub_le k 1)

/-- Every nonzero integer is `2 ^ r * b` with `b` odd. -/
lemma exists_odd_part (a : ℤ) (ha : a ≠ 0) :
    ∃ r : ℕ, ∃ b : ℤ, Odd b ∧ a = (2 : ℤ) ^ r * b := by
  have key : ∀ m : ℕ, ∀ a : ℤ, a.natAbs = m → a ≠ 0 →
      ∃ r : ℕ, ∃ b : ℤ, Odd b ∧ a = (2 : ℤ) ^ r * b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a hm ha
      by_cases hodd : Odd a
      · exact ⟨0, a, hodd, by simp⟩
      · obtain ⟨c, hc⟩ : ∃ c : ℤ, a = 2 * c := by
          rcases Int.not_odd_iff_even.mp hodd with ⟨c, hc⟩
          exact ⟨c, by rw [hc]; ring⟩
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hc
          exact ha hc
        have hlt : c.natAbs < m := by
          have hmul : a.natAbs = 2 * c.natAbs := by
            rw [hc, Int.natAbs_mul]
            norm_num
          omega
        obtain ⟨r, b, hb, hcb⟩ := ih c.natAbs hlt c rfl hc0
        refine ⟨r + 1, b, hb, ?_⟩
        rw [hc, hcb, pow_succ]
        ring
  exact key a.natAbs a rfl ha

/-- Lifting: an odd solution `n` of the shift `b` gives the solution `2 ^ r * n` of
`2 ^ r * b`, for `r ≥ 1`. -/
lemma lift_mem {b : ℤ} {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : Odd n)
    (h : ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + b) :
    ((Nat.totient (2 ^ r * n) : ℕ) : ℤ) ∣ ((2 ^ r * n : ℕ) : ℤ) + (2 : ℤ) ^ r * b := by
  have hcop : Nat.Coprime (2 ^ r) n :=
    Nat.Coprime.pow_left r (Nat.coprime_two_left.mpr hn)
  have htot : Nat.totient (2 ^ r * n) = 2 ^ (r - 1) * Nat.totient n := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hr]
    norm_num
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k, ?_⟩
  rw [htot]
  push_cast
  have hrw : (2 : ℤ) ^ r = (2 : ℤ) ^ (r - 1) * 2 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨s, hs⟩
    subst hs
    simp [pow_succ]
  rw [hrw]
  linear_combination ((2 : ℤ) ^ (r - 1) * 2) * hk

theorem main : H1 → H2 → type_of% @Erdos828.erdos_828 := by
  intro h1 h2 a
  by_cases ha : a = 0
  · subst ha
    simpa using infinite_shift_zero
  · obtain ⟨r, b, hb, hab⟩ := exists_odd_part a ha
    have hb0 : b ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℤ)) hb
    have key := if hpos : 0 < b then h1 b hb hpos else h2 b hb (by omega)
    rcases r with _ | r
    · have haeq : a = b := by simpa using hab
      have key' : Set.Infinite {n : ℕ | Odd n ∧ ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + a} := by
        simpa only [haeq] using key
      exact Set.Infinite.mono (fun n hn => hn.2) key'
    · have hmaps : Set.MapsTo (fun n : ℕ => 2 ^ (r + 1) * n)
          {n : ℕ | Odd n ∧ ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + b}
          {m : ℕ | ((Nat.totient m : ℕ) : ℤ) ∣ (m : ℤ) + a} := by
        rintro n ⟨hnodd, hndvd⟩
        have h := lift_mem (b := b) (r := r + 1) (by omega) hnodd hndvd
        simpa only [hab, Set.mem_ofPred_eq] using h
      refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => 2 ^ (r + 1) * n) ?_ hmaps key
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hxy

end OMA.R_Erdos828_erdos_828_R2
