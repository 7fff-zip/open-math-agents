import Mathlib

/-!
# OEIS A264906

Name: a(n) is the denominator of the 2nd term of the power series which is the loop length
in a regular n-gon. (See comment.)
Offset: 5,1
Data (first 16 terms, n = 5..20):
25, 36, 49, 64, 81, 100, 121, 72, 169, 196, 225, 256, 289, 324, 361, 100

Comment (Kival Ngaokrajang, Nov 27 2015):
Inspired by A262343. Given a regular n-gon whose sides are of unit length, draw around each
vertex V a circular arc connecting vertex V's two next-to-nearest neighbors. Connect the n arcs
thus drawn into a single closed curve if n is odd, or a pair of identical (but rotated by 1/n
of a turn) closed curves if n mod 4 = 2, or four identical (but rotated by 1/n of a turn)
closed curves if n mod 4 = 0.
The values of the loop length L(n) appear to form a power series.
Conjectures: the coefficient of the first term is 2*A060819; the numerator and denominator
of the coefficient of the 2nd term are -1*A000265 and a(n), respectively; and the numerator
of the coefficient of the 3rd term is A109375.

Example:
L(5) = 2*Pi - 1/25*Pi^3 + 1/7500*Pi^5 - 1/5625000*Pi^7 + ...
L(6) = 2*Pi - 1/36*Pi^3 + 1/15552*Pi^5 - ...
L(7) = 6*Pi - 3/49*Pi^3 + 1/9604*Pi^5 - ...
L(8) = 2*Pi - 1/64*Pi^3 + 1/49152*Pi^5 - ...
Let T(n) be the total of the loop lengths (L(n) if n odd, 2*L(n) if n mod 4 = 2,
4*L(n) if n mod 4 = 0). Then T(n) = 2*(n-4) * Sum_{k>=0} (-1)^k * Pi^(2k+1) / ((2k)! * n^(2k)).
-/

namespace OMA.S_oeis_a264906

/-- Circumradius of a regular `n`-gon with unit side length. -/
noncomputable def circumradius (n : ℕ) : ℝ :=
  1 / (2 * Real.sin (Real.pi / (n : ℝ)))

/-- The `j`-th vertex (in `ℂ ≃ ℝ²`) of a unit-side regular `n`-gon centered at the origin. -/
noncomputable def vertex (n j : ℕ) : ℂ :=
  (circumradius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))

/-- Length of a single closed loop formed by connecting the `n` circular arcs around the
vertices of a unit-side regular `n`-gon (`n ≥ 5`), where each arc connects a vertex's two
next-to-nearest neighbors (chord radius `‖V₂ - V₀‖` and inscribed central angle `π(n - 4)/n`),
partitioned into `gcd(n, 4)` congruent loops. -/
noncomputable def loopLength (n : ℕ) : ℝ :=
  ((n : ℝ) / (Nat.gcd n 4 : ℝ)) *
    (‖vertex n 2 - vertex n 0‖ * (Real.pi * ((n - 4 : ℕ) : ℝ) / (n : ℝ)))

/-- OEIS A060819: `a(m) = m / gcd(m, 4)`. -/
def a060819 (m : ℕ) : ℕ :=
  m / Nat.gcd m 4

/-- OEIS A000265: the odd part of `m` (remove all factors of `2`). -/
noncomputable def a000265 (m : ℕ) : ℕ :=
  m / 2 ^ padicValNat 2 m

/-- Largest factorial `k!` dividing `n` (with `0! = 1`). -/
def largestFactDiv (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => k.factorial ∣ n)).sup Nat.factorial

/-- OEIS A093411: divide `n` repeatedly by the largest factorial dividing it until odd (`a(0) = 0`). -/
def a093411 (n : ℕ) : ℕ :=
  if _ : n = 0 ∨ n % 2 = 1 then n
  else a093411 (n / largestFactDiv n)
termination_by n
decreasing_by
  have hpos : 0 < n := by omega
  have h2mem : 2 ∈ (Finset.range (n + 1)).filter (fun k => k.factorial ∣ n) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simp [Nat.factorial]; omega⟩
  have hge2 : 2 ≤ largestFactDiv n := by
    unfold largestFactDiv
    exact Finset.le_sup (f := Nat.factorial) h2mem
  exact Nat.div_lt_self hpos (by omega)

/-- OEIS A109375: even bisection of A093411, `A109375(m) = A093411(2 * m)`. -/
def a109375 (m : ℕ) : ℕ :=
  a093411 (2 * m)

/-- Conjectures from OEIS A264906: for every `n ≥ 5`, the odd power series `∑ c_k t^(2k+1)`
representing the geometric loop length `L(n)` (which evaluates at `t = π` to `loopLength n`
and equals `(2(n-4)/gcd(n,4)) * t * cos(t/n)`) has 1st coefficient `2 * A060819(n - 4)`,
2nd coefficient with reduced numerator `-A000265(n - 4)`, and 3rd coefficient with reduced
numerator `A109375(n - 4)`. -/
theorem main :
    ∀ n : ℕ, 5 ≤ n →
      ∃ c : ℕ → ℚ,
        HasSum (fun k => (c k : ℝ) * Real.pi ^ (2 * k + 1)) (loopLength n) ∧
        (∀ t : ℝ, HasSum (fun k => (c k : ℝ) * t ^ (2 * k + 1))
          ((2 * ((n - 4 : ℕ) : ℝ) / (Nat.gcd n 4 : ℝ)) * t * Real.cos (t / (n : ℝ)))) ∧
        c 0 = (2 * a060819 (n - 4) : ℚ) ∧
        (c 1).num = -(a000265 (n - 4) : ℤ) ∧
        (c 2).num = (a109375 (n - 4) : ℤ) := by
  sorry

end OMA.S_oeis_a264906
