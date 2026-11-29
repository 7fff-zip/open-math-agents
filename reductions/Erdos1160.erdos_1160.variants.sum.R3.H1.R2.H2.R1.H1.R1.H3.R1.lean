import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

/-!
Decompose involution existence in finite nonabelian simple groups of order `> 60`
(`R3.H1.R2.H2.R1.H1.R1.H3`) into:
* `H1`: Burnside normal `p`-complement cube-divisibility `((Nat.card S).minFac) ^ 3 ∣ Nat.card S`
  for odd-order simple groups.
* `H2`: Non-existence of odd-order simple groups of order `< 1000` with `minFac ^ 3 ∣ |S|`.
* `H3`: Non-existence of two-prime odd-order simple groups (`p ^ a * q ^ b`, Burnside's `p^a q^b` case).
* `H4`: Non-existence of odd-order simple groups of order `≥ 1000` with `minFac ^ 3 ∣ |S|` and
  at least three distinct prime factors.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1

/-- For any odd-order nonabelian simple group `S`, the cube of its smallest prime factor divides `|S|`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S

/-- No odd-order nonabelian simple group has order `< 1000`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    Nat.card S < 1000 → False

/-- No odd-order nonabelian simple group has at most two distinct prime divisors. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    1000 ≤ Nat.card S →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) →
    False

/-- No odd-order nonabelian simple group of order `≥ 1000` has three or more distinct prime divisors. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    1000 ≤ Nat.card S →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 h4 S _ _ _ hnc _hgt60
  by_cases hev : Even (Nat.card S)
  · let _ : Fintype S := Fintype.ofFinite S
    have h2_dvd : 2 ∣ Fintype.card S := by
      rw [← Nat.card_eq_fintype_card]
      exact even_iff_two_dvd.mp hev
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact exists_prime_orderOf_dvd_card 2 h2_dvd
  · exfalso
    have hodd : Odd (Nat.card S) := Nat.not_even_iff_odd.mp hev
    have hcube := h1 S hnc hodd
    by_cases hlt : Nat.card S < 1000
    · exact h2 S hnc hodd hcube hlt
    · have hge : 1000 ≤ Nat.card S := Nat.le_of_not_lt hlt
      by_cases hex3 : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
          p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S
      · exact h4 S hnc hodd hcube hge hex3
      · refine h3 S hnc hodd hcube hge (fun p q r hp hq hr hpd hqd hrd => ?_)
        by_contra hneq
        have hpq : p ≠ q := fun h => hneq (Or.inl h)
        have hpr : p ≠ r := fun h => hneq (Or.inr (Or.inl h))
        have hqr : q ≠ r := fun h => hneq (Or.inr (Or.inr h))
        apply hex3
        rcases lt_or_gt_of_ne hpq with hpq' | hqp'
        · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
          · exact ⟨p, q, r, hp, hq, hr, hpq', hqr', hpd, hqd, hrd⟩
          · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
            · exact ⟨p, r, q, hp, hr, hq, hpr', hrq', hpd, hrd, hqd⟩
            · exact ⟨r, p, q, hr, hp, hq, hrp', hpq', hrd, hpd, hqd⟩
        · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
          · exact ⟨q, p, r, hq, hp, hr, hqp', hpr', hqd, hpd, hrd⟩
          · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
            · exact ⟨q, r, p, hq, hr, hp, hqr', hrp', hqd, hrd, hpd⟩
            · exact ⟨r, q, p, hr, hq, hp, hrq', hqp', hrd, hqd, hpd⟩

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H3_R1
