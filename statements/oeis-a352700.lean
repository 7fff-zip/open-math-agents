import Mathlib

/-!
# OEIS A352700: conjectured congruences for the Catalan-type generating function

Source: https://oeis.org/A352700
Credit: @max-otc

a(n) is the coefficient of x^n in Sum_{n>=0} binomial((n+1)*(2n+1),n)/(2n+1) * x^n / C(x)^(n*(2n+1)+1), where C is the Catalan series. Offset 0.
Computed with 1/C(x) = 1 - x*C(x), using truncated integer coefficient lists (only terms with index at most N contribute to the coefficient of x^N).
Stated: the conjunction of (1) A(x)^3 = A(x^3) mod 3, (2) A = C + x^2 C^3 = (2-x)C - 1 mod 3, (3) A = C mod 2, (5) a(n) = 2*Cat(n) - Cat(n-1) mod 3 for n >= 1, (6) a(n) = Cat(n) mod 2.
Not stated here: conjecture (4), whose binomial terms with a non-integer division are ambiguous mod 3.
-/

namespace OMA.S_oeis_a352700

/-- Catalan numbers as binomial(2k,k)/(k+1). -/
def cat (k : ℕ) : ℕ := (2 * k).choose k / (k + 1)

/-- Truncated product of coefficient lists, keeping indices 0..N. -/
def mulT (N : ℕ) (f g : List ℤ) : List ℤ :=
  (List.range (N+1)).map fun k =>
    (List.range (k+1)).foldl (fun s i => s + f.getD i 0 * g.getD (k-i) 0) 0

/-- Truncated power of a coefficient list. -/
def powT (N : ℕ) (f : List ℤ) : ℕ → List ℤ
  | 0 => (List.range (N+1)).map fun k => if k = 0 then (1 : ℤ) else 0
  | m+1 => mulT N (powT N f m) f

/-- Coefficients of 1/C(x) = 1 - x*C(x), indices 0..N. -/
def invC (N : ℕ) : List ℤ :=
  (List.range (N+1)).map fun k => if k = 0 then (1 : ℤ) else -(cat (k-1) : ℤ)

/-- a(N): coefficient of x^N in the generating function. -/
def a (N : ℕ) : ℤ :=
  (List.range (N+1)).foldl (fun s n =>
    s + ((((n+1)*(2*n+1)).choose n / (2*n+1) : ℕ) : ℤ) *
      (powT N (invC N) (n*(2*n+1)+1)).getD (N-n) 0) 0

/-- The series A reduced modulo m. -/
def A (m : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.mk fun n => (a n : ZMod m)

/-- The Catalan series reduced modulo m. -/
def catMod (m : ℕ) : PowerSeries (ZMod m) :=
  PowerSeries.mk fun n => (cat n : ZMod m)

theorem main :
    (A 3 ^ 3 = PowerSeries.mk fun n => if 3 ∣ n then (a (n/3) : ZMod 3) else 0) ∧
    (A 3 = catMod 3 + PowerSeries.X ^ 2 * catMod 3 ^ 3) ∧
    (A 3 = (2 - PowerSeries.X) * catMod 3 - 1) ∧
    (A 2 = catMod 2) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ZMod 3) = 2 * (cat n : ZMod 3) - (cat (n-1) : ZMod 3)) ∧
    (∀ n : ℕ, (a n : ZMod 2) = (cat n : ZMod 2)) := by
  sorry

end OMA.S_oeis_a352700
