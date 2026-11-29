import Mathlib

/-!
# A203399: dihedral classes of 2-color n-bead necklaces by size

Source: https://oeis.org/A203399
Credit: Petros Hadjicostas (formula section of A203399, Jun 06 2019)

T(n, k) is the number of classes of equivalent 2-color n-bead necklaces (turning over allowed)
that contain k necklaces; equivalently, the dihedral group of order 2n acts on the binary words
of length n and T(n, k) is the number of orbits with exactly k elements.

Conjecture (formula section of A203399): let b(n) be the number of bracelets of two colors with
n beads that are either periodic (period >= 2), or have reflection symmetry (achiral), or both.
For 1 <= k <= n, T(n, k) = Sum_{d|k} mu(d) * b(k/d) for k|n, and = 0 otherwise.

Conventions:
* Words of length n are maps `Fin n → Bool`, positions read cyclically (addition in `Fin n` is
  modulo n). The dihedral group acts by the rotations x ↦ x + i and the reflections x ↦ i - x, so
  the orbit of w is the set of words `fun x => w (x + i)` and `fun x => w (i - x)`.
* A bracelet is an orbit. It is periodic when some rotation by r with 0 < r < m (that is,
  `r.val ≠ 0` for `r : Fin m`) fixes its words, and achiral when some reflection fixes them; both
  properties do not depend on the chosen word, so we ask for one word of the orbit.
* The accompanying claim in the same comment (the closed formula b(n) = A000029(n) - A032239(n))
  is a separate statement and is not part of `main`.
-/

namespace OMA.S_oeis_a203399

/-- The dihedral orbit of a word `w` of length `n`. -/
def orbit {n : ℕ} (w : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.image (fun i : Fin n => fun x => w (x + i)) ∪
    Finset.univ.image (fun i : Fin n => fun x => w (i - x))

/-- A203399: T(n, k), the number of dihedral orbits of size `k` on binary words of length `n`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ.image (orbit (n := n))).filter (fun O => O.card = k)).card

/-- b(m): the number of 2-color bracelets with `m` beads that are periodic or achiral. -/
def b (m : ℕ) : ℕ :=
  ((Finset.univ.image (orbit (n := m))).filter (fun O => ∃ w ∈ O,
    (∃ r : Fin m, r.val ≠ 0 ∧ (fun x => w (x + r)) = w) ∨
      (∃ i : Fin m, (fun x => w (i - x)) = w))).card

/-- Hadjicostas' conjecture: for `1 <= k <= n`, `T(n, k) = Sum_{d|k} mu(d) b(k/d)` when `k | n`,
and `T(n, k) = 0` otherwise. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (k ∣ n → (T n k : ℤ) = ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (b (k / d) : ℤ)) ∧
    (¬ k ∣ n → T n k = 0) := by
  sorry

end OMA.S_oeis_a203399
