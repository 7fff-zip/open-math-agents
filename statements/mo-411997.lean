import Mathlib

/-!
Source: https://mathoverflow.net/questions/411997.
The positive width wᵢ counts the integers from 0 through floor(cᵢm). The
finite Fourier formula works for all moduli, and requires only one sum of m
terms. The example with two coefficients equal to 1 and c₁=c₂=1/3 has just
one solution along m=3(t+1), despite gcd(m,a₂)=1.
-/

namespace OMA.S_mo_411997

def count {k : ℕ} (m : ℕ) (a : Fin k → ℤ) (w : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter fun x : (i : Fin k) → Fin (w i) =>
    (∑ i, (a i : ZMod m) * ((x i : ℕ) : ZMod m)) = 0).card

noncomputable def geom (u : ℂ) (w : ℕ) : ℂ :=
  if u = 1 then w else (u^w-1)/(u-1)

theorem main : (∀ (k m : ℕ) [NeZero m] (a : Fin k → ℤ) (c : Fin k → ℝ), 2 ≤ k →
    (∀ i, a i ≠ 0 ∧ 0 < c i ∧ c i < 1) →
    let w := fun i => ⌊c i * m⌋₊ + 1
    (count m a w : ℂ) = (∑ h : ZMod m, ∏ i, geom (ZMod.stdAddChar ((a i : ZMod m)*h)) (w i)) / m) ∧
    (∀ t : ℕ, count (3*(t+1)) (fun _ : Fin 2 => 1) (fun _ => t+2) = 1) := by sorry

end OMA.S_mo_411997
