import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1
import Mathlib.Data.Fin.VecNotation

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1.R2.H2.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1.R2.H2.R1
-- Credit: @C3lly91

namespace OMA.GrokTwelveColor

/-- A 3-colouring of residues modulo 12 with no monochromatic 3-term progression of nonzero step. -/
def pal : Fin 12 → Fin 3 := ![0, 1, 0, 2, 1, 0, 2, 2, 1, 0, 2, 1]

def digit (x : ℕ) : Fin 3 := pal ⟨x % 12, Nat.mod_lt x (by decide)⟩

lemma digit_mod (x : ℕ) : digit x = digit (x % 12) := by
  simp [digit]

lemma pal_step_zero :
    ∀ r s : Fin 12,
      pal r = pal ⟨(r.val + s.val) % 12, Nat.mod_lt _ (by decide)⟩ →
      pal ⟨(r.val + s.val) % 12, Nat.mod_lt _ (by decide)⟩ =
        pal ⟨(r.val + 2 * s.val) % 12, Nat.mod_lt _ (by decide)⟩ →
      s.val = 0 := by
  decide

lemma digit_dvd_twelve (a t : ℕ)
    (h1 : digit a = digit (a + t))
    (h2 : digit (a + t) = digit (a + 2 * t)) : 12 ∣ t := by
  have hm1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := Nat.add_mod a t 12
  have hm2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  have e1 : digit (a % 12) = digit ((a % 12 + t % 12) % 12) := by
    rw [← digit_mod a, ← hm1, ← digit_mod (a + t)]
    exact h1
  have e2 : digit ((a % 12 + t % 12) % 12) = digit ((a % 12 + 2 * (t % 12)) % 12) := by
    rw [← hm1, ← digit_mod (a + t), ← hm2, ← digit_mod (a + 2 * t)]
    exact h2
  have hs := pal_step_zero ⟨a % 12, Nat.mod_lt a (by decide)⟩ ⟨t % 12, Nat.mod_lt t (by decide)⟩ ?_ ?_
  · exact Nat.dvd_of_mod_eq_zero hs
  · simpa [digit] using e1
  · simpa [digit] using e2

/-- Colour of `x` from its first `k` base-12 digits, each digit 3-coloured by `pal`. -/
def color : (k : ℕ) → ℕ → Fin (3 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, x =>
    ⟨(digit x).val + 3 * (color k (x / 12)).val, by
      have hd : (digit x).val < 3 := (digit x).isLt
      have ht : (color k (x / 12)).val < 3 ^ k := (color k (x / 12)).isLt
      rw [pow_succ]
      omega⟩

lemma color_split {k x y : ℕ}
    (h : color (k + 1) x = color (k + 1) y) :
    digit x = digit y ∧ color k (x / 12) = color k (y / 12) := by
  have hv : (digit x).val + 3 * (color k (x / 12)).val =
      (digit y).val + 3 * (color k (y / 12)).val := congrArg Fin.val h
  have hx : (digit x).val < 3 := (digit x).isLt
  have hy : (digit y).val < 3 := (digit y).isLt
  have hd : (digit x).val = (digit y).val := by omega
  have ht : (color k (x / 12)).val = (color k (y / 12)).val := by omega
  exact ⟨Fin.ext hd, Fin.ext ht⟩

theorem color_forces (k a t : ℕ)
    (h1 : color k a = color k (a + t))
    (h2 : color k (a + t) = color k (a + 2 * t)) : 12 ^ k ∣ t := by
  induction k generalizing a t with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨hd1, ht1⟩ := color_split h1
    obtain ⟨hd2, ht2⟩ := color_split h2
    obtain ⟨u, rfl⟩ := digit_dvd_twelve a t hd1 hd2
    have d1 : (a + 12 * u) / 12 = a / 12 + u := by omega
    have d2 : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [d1] at ht1 ht2
    rw [d2] at ht2
    have hu := ih (a / 12) u ht1 ht2
    obtain ⟨v, hv⟩ := hu
    refine ⟨v, ?_⟩
    rw [hv, pow_succ]
    ring

theorem solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1.H3 := by
  intro k
  exact ⟨color k, fun a t h1 h2 => color_forces k a t h1 h2⟩

end OMA.GrokTwelveColor

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1.H3 :=
  OMA.GrokTwelveColor.solution
