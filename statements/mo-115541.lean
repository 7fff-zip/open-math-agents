import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Prod

/-!
# Period of linear congruential generator

Source: https://mathoverflow.net/questions/115541
Credit: @marcusbuffett

Period means eventual cycle length. For a prime modulus the first iterate
is already on the cycle, including when the multiplier is zero. Parameter
pairs are equiprobable, so these exact counts divided by `p²` give the
probability mass function for any starting value.
-/

namespace OMA.S_mo_115541

def step {p : ℕ} (a c x : ZMod p) : ZMod p := a * x + c

noncomputable def period {p : ℕ} (a c x : ZMod p) : ℕ :=
  Function.minimalPeriod (step a c) (step a c x)

noncomputable def periodCount {p : ℕ} [Fact p.Prime] (x : ZMod p) (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun ac : ZMod p × ZMod p => period ac.1 ac.2 x = d).card

theorem main : ∀ (p : ℕ) [Fact p.Prime] (x : ZMod p) (d : ℕ),
    periodCount x d = if d = 1 then 2 * p - 1 else if d = p then p - 1
      else if d ∣ p - 1 then (p - 1) * d.totient else 0 := by
  sorry

end OMA.S_mo_115541
