import OMAStatements.S_oeis_a301375
import Mathlib

-- Reduction oeis-a301375.R1 of A301375: x^2 + y^2 + z^2 + w^2 with x(y + 3z) a cube or twice a cube.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A301375 to `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`
Credit: @loopstudioapp

Taking `x = 0` makes `x (y + 3 z) = 0 = 0 ^ 3`, so every positive sum of three squares works
once the three squares are sorted. Multiplying all four variables by 8 multiplies `x (y + 3 z)`
by `64 = 4 ^ 3`, which keeps cubes and half cubes, the order and `0 < w`. Writing
`n = 64 ^ a m` with `64 ∤ m`, the numbers left are `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`
(for `4 ^ b m` with `m % 8 ≠ 7`, scale a three-square representation by `2 ^ b`).
H1 is the needed part of Legendre's three-square theorem (true, but not in Mathlib).
H2 is the open core.
-/

namespace OMA.R_oeis_a301375_R1

/-- Legendre's three-square theorem for `n` with `4 ∤ n` and `n % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 4 ∣ n → n % 8 ≠ 7 → ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The statement for `m`, `4 m` and `16 m` with `m ≡ 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → ∀ t ∈ ({m, 4 * m, 16 * m} : Finset ℕ),
    ∃ x y z w : ℕ, 0 < w ∧ t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w)

theorem reduce64 (P : ℕ → Prop) (h1 : H1) (h0 : P 0) (hs : ∀ n, P n → P (64 * n))
    (h3 : ∀ a b c : ℕ, P (a ^ 2 + b ^ 2 + c ^ 2))
    (h7 : ∀ m, m % 8 = 7 → P m ∧ P (4 * m) ∧ P (16 * m)) : ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h64 : 64 ∣ n
    · obtain ⟨k, rfl⟩ := h64
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h0
      · exact hs k (ih k (by omega))
    · by_cases h16 : 16 ∣ n
      · obtain ⟨k, rfl⟩ := h16
        have hk4 : ¬ 4 ∣ k := by omega
        by_cases h7k : k % 8 = 7
        · exact (h7 k h7k).2.2
        · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
          have e : 16 * k = (4 * a) ^ 2 + (4 * b) ^ 2 + (4 * c) ^ 2 := by rw [h]; ring
          rw [e]; exact h3 _ _ _
      · by_cases h4 : 4 ∣ n
        · obtain ⟨k, rfl⟩ := h4
          have hk4 : ¬ 4 ∣ k := by omega
          by_cases h7k : k % 8 = 7
          · exact (h7 k h7k).2.1
          · obtain ⟨a, b, c, h⟩ := h1 k hk4 h7k
            have e : 4 * k = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by rw [h]; ring
            rw [e]; exact h3 _ _ _
        · by_cases h7n : n % 8 = 7
          · exact (h7 n h7n).1
          · obtain ⟨a, b, c, h⟩ := h1 n h4 h7n
            rw [h]; exact h3 a b c

theorem sort3 (a b c : ℕ) :
    ∃ y z w : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = y ^ 2 + z ^ 2 + w ^ 2 ∧ y ≤ z ∧ z ≤ w := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact ⟨a, b, c, by ring, hab, hbc⟩
    | exact ⟨a, c, b, by ring, hac, hbc⟩
    | exact ⟨b, a, c, by ring, hab, hac⟩
    | exact ⟨b, c, a, by ring, hbc, hac⟩
    | exact ⟨c, a, b, by ring, hac, hab⟩
    | exact ⟨c, b, a, by ring, hbc, hab⟩

theorem cube64 {v : ℕ} (h : OMA.S_oeis_a301375.IsCubeOrHalfCube v) :
    OMA.S_oeis_a301375.IsCubeOrHalfCube (64 * v) := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨4 * c, by rw [hc]; ring⟩
  · exact Or.inr ⟨4 * c, by rw [show 2 * (64 * v) = 64 * (2 * v) by ring, hc]; ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301375.main := by
  intro h1 h2
  refine reduce64 (fun n => 0 < n → ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      OMA.S_oeis_a301375.IsCubeOrHalfCube (x * (y + 3 * z)) ∧ (x = 0 → y ≤ z ∧ z ≤ w))
    h1 (fun h => absurd h (lt_irrefl 0)) ?_ ?_ ?_
  · intro n hn hpos
    obtain ⟨x, y, z, w, hw, he, hcube, hord⟩ := hn (by omega)
    refine ⟨8 * x, 8 * y, 8 * z, 8 * w, by omega, by rw [he]; ring, ?_, ?_⟩
    · have e : 8 * x * (8 * y + 3 * (8 * z)) = 64 * (x * (y + 3 * z)) := by ring
      rw [e]; exact cube64 hcube
    · intro hx
      obtain ⟨h1', h2'⟩ := hord (by omega)
      exact ⟨by omega, by omega⟩
  · intro a b c hpos
    obtain ⟨y, z, w, he, hyz, hzw⟩ := sort3 a b c
    refine ⟨0, y, z, w, ?_, by rw [he]; ring, Or.inl ⟨0, by simp⟩, fun _ => ⟨hyz, hzw⟩⟩
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · have hy : y = 0 := by omega
      have hz : z = 0 := by omega
      subst h0 hy hz; rw [he] at hpos; simp at hpos
    · exact h0
  · intro m hm
    exact ⟨fun _ => h2 m hm m (by simp), fun _ => h2 m hm (4 * m) (by simp),
      fun _ => h2 m hm (16 * m) (by simp)⟩

end OMA.R_oeis_a301375_R1
