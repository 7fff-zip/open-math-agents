import OMAStatements.S_oeis_a057368

-- Reduction oeis-a057368.R1 of A057368: Number of Gaussian primes (in the first half-quadrant; i.e., 0 to 45 degrees) with real part = n.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target asks, for every `n > 0`, for some `0 ≤ b ≤ n` with `n + b i` a Gaussian prime.

Proved here:
* If `n ^ 2 + b ^ 2` is a rational prime then `n + b i` is a Gaussian prime (its norm is prime,
  so it is irreducible, hence prime since `ℤ[i]` is a Euclidean domain).
* `n = 1`: take `b = 1` (`1 + i` has norm `2`).
* `n` a prime with `n % 4 = 3`: take `b = 0` (such primes stay prime in `ℤ[i]`).

Left open, in purely elementary terms (a prime of the form `n ^ 2 + b ^ 2` with `1 ≤ b ≤ n`):
* H1: `n` even.
* H2: `n` odd and composite.
* H3: `n` a prime with `n % 4 = 1`.
-/

namespace OMA.R_oeis_a057368_R1

/-- Even `n`: some `1 ≤ b ≤ n` makes `n ^ 2 + b ^ 2` prime. -/
def H1 : Prop := ∀ n : ℕ, Even n → 0 < n →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- Odd composite `n`: some `1 ≤ b ≤ n` makes `n ^ 2 + b ^ 2` prime. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n → ¬ n.Prime →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- Primes `n ≡ 1 (mod 4)`: some `1 ≤ b ≤ n` makes `n ^ 2 + b ^ 2` prime. -/
def H3 : Prop := ∀ n : ℕ, n.Prime → n % 4 = 1 →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- A Gaussian integer whose norm `a ^ 2 + b ^ 2` is a rational prime is a Gaussian prime. -/
lemma prime_of_sum_sq (a b : ℕ) (h : (a ^ 2 + b ^ 2).Prime) :
    Prime (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) := by
  have hn : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm.natAbs = a ^ 2 + b ^ 2 := by
    rw [GaussianInt.natAbs_norm_eq]
    simp [sq]
  refine irreducible_iff_prime.mp ⟨?_, ?_⟩
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff, hn] at hu
    exact h.one_lt.ne' hu
  · intro x y hxy
    have hxy' : x * y = (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) := hxy.symm
    have hmul : x.norm.natAbs * y.norm.natAbs = a ^ 2 + b ^ 2 := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, hxy', hn]
    rw [← hmul] at h
    rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h1)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h1)

/-- A rational prime `p ≡ 3 (mod 4)` is a Gaussian prime. -/
lemma prime_of_three_mod_four (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) :
    Prime (⟨(p : ℤ), 0⟩ : GaussianInt) := by
  have := Fact.mk hp
  have he : (⟨(p : ℤ), 0⟩ : GaussianInt) = (p : GaussianInt) := by
    apply Zsqrtd.ext <;> simp
  rw [he]
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a057368.main := by
  intro h1 h2 h3 n hn
  have use : ∀ b : ℕ, 1 ≤ b → b ≤ n → (n ^ 2 + b ^ 2).Prime →
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ n ∧ Prime (⟨n, b⟩ : GaussianInt) := by
    intro b _ hbn hp
    exact ⟨b, by positivity, by exact_mod_cast hbn, prime_of_sum_sq n b hp⟩
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨b, hb1, hbn, hp⟩ := h1 n he hn
    exact use b hb1 hbn hp
  · by_cases hn1 : n = 1
    · exact use 1 le_rfl (by omega) (by rw [hn1]; norm_num)
    · have hn3 : 3 ≤ n := by
        obtain ⟨k, hk⟩ := ho
        omega
      by_cases hpr : n.Prime
      · have h4 : n % 4 = 1 ∨ n % 4 = 3 := by
          obtain ⟨k, hk⟩ := ho
          omega
        rcases h4 with h4 | h4
        · obtain ⟨b, hb1, hbn, hp⟩ := h3 n hpr h4
          exact use b hb1 hbn hp
        · exact ⟨0, le_rfl, by positivity, prime_of_three_mod_four n hpr h4⟩
      · obtain ⟨b, hb1, hbn, hp⟩ := h2 n ho hn3 hpr
        exact use b hb1 hbn hp

end OMA.R_oeis_a057368_R1
