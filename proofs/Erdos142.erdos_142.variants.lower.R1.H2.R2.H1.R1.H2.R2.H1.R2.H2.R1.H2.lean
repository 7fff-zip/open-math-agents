import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# A colouring with 3^k colours whose monochromatic three-term progressions have step divisible by 12^k

Step H2 of reduction R1.H2.R2.H1.R1.H2.R2.H1.R2.H2.R1 of Erdős 142 (reduction by @LordMike): for every k
there is c : ℕ → Fin (3^k) such that c a = c (a + t) = c (a + 2t) forces 12^k ∣ t.

Proof. The residues mod 12 have a colouring `gl` with three colours, 0 0 1 0 0 1 1 2 2 1 2 2,
in which no three residues r, r + s, r + 2s with s ≠ 0 mod 12 get one colour (checked by
`decide`, 144 cases). Colour a by the colours of its first k digits in base 12: if a, a + t,
a + 2t have the same colour then their last digits form a monochromatic progression mod 12,
so 12 ∣ t, the three numbers have the same last digit, and the quotients by 12 form a
progression with step t / 12 to which induction applies.
-/

namespace OMABase12

/-- A colouring of the residues mod 12 with three colours in which a + c = 2 b forces b = a. -/
def gl (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

theorem gl_lt : ∀ r < 12, gl r < 3 := by decide

theorem gl_spec : ∀ r < 12, ∀ s < 12, gl r = gl ((r + s) % 12) →
    gl ((r + s) % 12) = gl ((r + 2 * s) % 12) → s = 0 := by decide

/-- Colour a by the colours of its first k digits in base 12. -/
theorem col : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
    c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => ⟨0, by norm_num⟩, fun a t _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hg : ∀ a : ℕ, gl (a % 12) < 3 := fun a => gl_lt _ (Nat.mod_lt _ (by norm_num))
    have hlt : ∀ a : ℕ, gl (a % 12) + 3 * (c (a / 12)).val < 3 ^ (k + 1) := by
      intro a
      have h1 := hg a
      have h2 := (c (a / 12)).isLt
      rw [pow_succ]
      omega
    refine ⟨fun a => ⟨gl (a % 12) + 3 * (c (a / 12)).val, hlt a⟩, ?_⟩
    intro a t h1 h2
    have e1 : gl (a % 12) + 3 * (c (a / 12)).val
        = gl ((a + t) % 12) + 3 * (c ((a + t) / 12)).val := congrArg Fin.val h1
    have e2 : gl ((a + t) % 12) + 3 * (c ((a + t) / 12)).val
        = gl ((a + 2 * t) % 12) + 3 * (c ((a + 2 * t) / 12)).val := congrArg Fin.val h2
    have g0 := hg a
    have g1 := hg (a + t)
    have g2 := hg (a + 2 * t)
    have d1 : gl (a % 12) = gl ((a + t) % 12) := by omega
    have d2 : gl ((a + t) % 12) = gl ((a + 2 * t) % 12) := by omega
    have v1 : (c (a / 12)).val = (c ((a + t) / 12)).val := by omega
    have v2 : (c ((a + t) / 12)).val = (c ((a + 2 * t) / 12)).val := by omega
    have m1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := Nat.add_mod _ _ _
    have m2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
    rw [m1] at d1 d2
    rw [m2] at d2
    have hs := gl_spec (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12)
      (Nat.mod_lt _ (by norm_num)) d1 d2
    obtain ⟨t', rfl⟩ := Nat.dvd_of_mod_eq_zero hs
    have q1 : (a + 12 * t') / 12 = a / 12 + t' := by omega
    have q2 : (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' := by omega
    rw [q1] at v1 v2
    rw [q2] at v2
    have hk := hc (a / 12) t' (Fin.ext v1) (Fin.ext v2)
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 hk

end OMABase12

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 :=
  OMABase12.col
