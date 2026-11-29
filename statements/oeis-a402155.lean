import Mathlib

/-!
# OEIS A402155: landing points of successive rotor walks from (0,1) to the x-axis

Source: https://oeis.org/A402155
Credit: Sudharsan Rajendiran

Every lattice point `(x,y)` with `y ≥ 1` carries an arrow, initially pointing south. Walkers are
released from `(0,1)` one after another. At each step a walker moves one unit in the direction of
the arrow at its point, and that arrow then turns 90 degrees counterclockwise
(south, east, north, west, south, ...). The walker stops when it first reaches a point `(x,0)`, and
`a(n)` is this `x` for the `n`-th walker (offset 1); arrows are never reset. The entry proves that
every walker stops. With `c(N,m)` the number of `n ≤ N` with `a(n) = m`, and
`q(m) = (1/Pi) Integral_{t=0..Pi} (2 - cos t - sqrt((2 - cos t)^2 - 1)) cos(m t) dt` the probability
that a simple random walk from `(0,1)` first hits the x-axis at `(m,0)`, the entry states the
following conjectures on the counts:
(1) `c(N,m)` and `c(N,-m)` never differ by more than `1`;
(2) among `a(1), ..., a(N)` there are always at least as many positive as negative terms;
(3) every `m ≥ 1` first appears before `-m` does;
(4) for each fixed `m`, `c(N,m) - N q(m)` remains bounded as `N` grows.
We state (1)-(4) as a conjunction. (The further conjectures (5)-(7) of the entry are asymptotic
and are not stated.)

Conventions: the whole process is one deterministic state machine. A state consists of the arrows
`rot : ℤ × ℤ → ℕ` (`0, 1, 2, 3` = south, east, north, west) and the current position. A step from a
point with `y ≠ 0` turns the arrow there and moves along its old direction; a step from a point
with `y = 0` (the walker has just stopped) releases the next walker at `(0,1)`. The `n`-th walker
stops at the `n`-th time (counting from `0`, so at index `n - 1`) at which the position lies on the
x-axis; this is `Nat.nth`. In (3), since every integer occurs in the sequence, appearing first
means: whenever `a(n) = -m` there is an earlier `k < n` (`k ≥ 1`) with `a(k) = m`.
-/

namespace OMA.S_oeis_a402155

/-- The state of the rotor process: arrow directions and the current walker position. -/
structure St where
  rot : ℤ × ℤ → ℕ
  pos : ℤ × ℤ

/-- The unit move for arrow direction `s`: `0` south, `1` east, `2` north, `3` west. -/
def dir (s : ℕ) : ℤ × ℤ :=
  if s % 4 = 0 then (0, -1) else if s % 4 = 1 then (1, 0) else if s % 4 = 2 then (0, 1) else (-1, 0)

/-- One step of the process. -/
def step (s : St) : St :=
  if s.pos.2 = 0 then ⟨s.rot, (0, 1)⟩
  else ⟨Function.update s.rot s.pos ((s.rot s.pos + 1) % 4), s.pos + dir (s.rot s.pos)⟩

/-- The initial state: all arrows point south, the first walker is at `(0,1)`. -/
def init : St := ⟨fun _ => 0, (0, 1)⟩

/-- The state after `t` steps. -/
def st (t : ℕ) : St := step^[t] init

/-- A402155(n) for `n ≥ 1`: the x-coordinate where the `n`-th walker first reaches the x-axis. -/
noncomputable def a (n : ℕ) : ℤ := (st (Nat.nth (fun t => (st t).pos.2 = 0) (n - 1))).pos.1

/-- `c(N,m)`: the number of `n` with `1 ≤ n ≤ N` and `a(n) = m`. -/
noncomputable def c (N : ℕ) (m : ℤ) : ℕ := ((Finset.Icc 1 N).filter (fun n => a n = m)).card

/-- `q(m)`: the probability that a simple random walk from `(0,1)` first reaches the x-axis at
`(m,0)`, given by the integral formula of the entry. -/
noncomputable def q (m : ℤ) : ℝ :=
  (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
    (2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) * Real.cos (m * t)

theorem main :
    (∀ N : ℕ, ∀ m : ℤ, |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1) ∧
    (∀ N : ℕ, ((Finset.Icc 1 N).filter (fun n => a n < 0)).card ≤
      ((Finset.Icc 1 N).filter (fun n => 0 < a n)).card) ∧
    (∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → a n = -m → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m) ∧
    (∀ m : ℤ, ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B) := by
  sorry

end OMA.S_oeis_a402155
