import Mathlib

/-!
# OEIS A258900: e.g.f. Series_Reversion of Integral 1/(1-x^4)^(1/4) dx

Source: https://oeis.org/A258900
Credit: Sudharsan Rajendiran

A258900 is defined by S(x) = Series_Reversion(Integral 1/(1-x^4)^(1/4) dx), with
S(x) = Sum_{n>=0} a(n) x^(4n+1)/(4n+1)! and C(x) = S'(x) = Sum_{n>=0} a(n) x^(4n)/(4n)!, so that
C(x)^4 + S(x)^4 = 1 (formula (1) of the entry). Vaclav Kotesovec (Sep 2026) gave
a(n) ~ -c * 2^(14n) * n!^4 / (Pi^(4n) * n^(17/6)) with c = 0.0294128987... and conjectured
c = Gamma(1/3) / (2^(8/3) * 3^(1/6) * Pi^(13/6)). We state the asymptotic with this conjectured
value of c.

Conventions: we characterize the sequence by a(0) = 1 together with C^4 + S^4 = 1 as formal power
series over ℝ, where C and S are built from a as above. This determines a uniquely (comparing the
coefficient of x^(4n) gives a(n) in terms of earlier terms, since a(0) = 1), and it is satisfied by
the OEIS sequence (S' = (1 - S^4)^(1/4) = C for the series reversion S). The claim is stated for every
such a. Real powers use `Real.rpow`, Gamma is `Real.Gamma`.
-/

namespace OMA.S_oeis_a258900

/-- The e.g.f. C(x) = Sum_{n>=0} a(n) x^(4n)/(4n)!. -/
noncomputable def C (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => if m % 4 = 0 then a (m / 4) / (m.factorial : ℝ) else 0

/-- The e.g.f. S(x) = Sum_{n>=0} a(n) x^(4n+1)/(4n+1)!. -/
noncomputable def S (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => if m % 4 = 1 then a (m / 4) / (m.factorial : ℝ) else 0

/-- The conjectured constant c = Gamma(1/3) / (2^(8/3) * 3^(1/6) * Pi^(13/6)). -/
noncomputable def c : ℝ :=
  Real.Gamma (1 / 3) /
    ((2 : ℝ) ^ ((8 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 6) * Real.pi ^ ((13 : ℝ) / 6))

theorem main :
    ∀ a : ℕ → ℝ, a 0 = 1 → C a ^ 4 + S a ^ 4 = 1 →
      Asymptotics.IsEquivalent Filter.atTop a
        (fun n : ℕ => -c * (2 : ℝ) ^ (14 * n) * (n.factorial : ℝ) ^ 4 /
          (Real.pi ^ (4 * n) * (n : ℝ) ^ ((17 : ℝ) / 6))) := by
  sorry

end OMA.S_oeis_a258900
