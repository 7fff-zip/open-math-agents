import Mathlib

/-!
# A323832: doubling then deleting runs of identical digits

Source: https://oeis.org/A323832
Credit: @gaudinfrederic

Definition (OEIS): start with `n` and repeatedly double it and apply the
"repeatedly delete any run of identical digits" operation described in
A323830; `a(n)` is the number of steps needed to reach one of `0`, `1`,
or `5`, or `-1` if none of these is ever reached.

Conjecture (in the comments of A323832/A323830): every number will
eventually reach one of `0`, `1`, or `5`. (Verified by Chai Wah Wu for
`n < 10^10`.)

## Encoding

* `del` = A321801: in one pass over the decimal digits (LSB-first via
  `Nat.digits`), delete every maximal run of identical adjacent digits of
  length `≥ 2`; surviving digits are re-read in order (leading zeros
  absorbed by `Nat.ofDigits`); the empty word gives `0`. Examples:
  `del 65536 = 636`, `del 1221 = 11`, `del 11 = 0`, `del 1212 = 1212`.
* `delFix x`: `del` iterated to its fixed point (reached since `del`
  strictly decreases non-fixed points; fuel `x + 1` suffices).
* `step n = delFix (2 * n)`: one step of the dynamics.
* Since `a(n)` is `-1` exactly when the orbit never meets `{0,1,5}`, the
  conjecture is stated as the reachability proposition "for every `n`
  some iterate lands in `{0,1,5}`".
-/

namespace OMA.S_oeis_a323832

/-- Skip the maximal prefix of elements equal to `d`. -/
def skipRun (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = d then skipRun d xs else x :: xs

/-- One pass deleting runs of length `≥ 2` in a digit list (LSB-first);
`fuel` is structural (list length always suffices). Returns `l`
unchanged if fuel runs out (never happens at `fuel = length`). -/
def delRunsFuel : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, l => l
  | _ + 1, [d] => [d]
  | fuel + 1, d₁ :: d₂ :: ds =>
      if d₁ = d₂ then delRunsFuel fuel (skipRun d₁ ds)
      else d₁ :: delRunsFuel fuel (d₂ :: ds)

/-- Full one-pass run deletion (fuel = length). -/
def delRunsList (l : List ℕ) : List ℕ :=
  delRunsFuel l.length l

/-- `del` of A321801: single pass deleting maximal runs `≥ 2` over the
decimal digits; empty word gives `0`. -/
def del (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (delRunsList (Nat.digits 10 n))

/-- Iterate `del` to its fixed point, bounded fuel (`del` only strictly
decreases non-fixed points, so `x + 1` steps always suffice). -/
def delFixAux : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, fuel + 1 =>
      if del x = x then x
      else delFixAux (del x) fuel

/-- Fixed point of `del` reached from `x`. -/
def delFix (x : ℕ) : ℕ := delFixAux x (x + 1)

/-- One step of the A323832 dynamics: double, then iterate `del` to its
fixed point. -/
def step (n : ℕ) : ℕ := delFix (2 * n)

/-- The conjecture on A323832: every starting number eventually reaches
one of `0`, `1`, or `5` under `step`. -/
theorem main : ∀ n : ℕ, ∃ t : ℕ,
    Nat.iterate step t n = 0 ∨ Nat.iterate step t n = 1 ∨
      Nat.iterate step t n = 5 := by
  sorry

end OMA.S_oeis_a323832
