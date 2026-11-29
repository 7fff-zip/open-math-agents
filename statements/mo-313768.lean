import Mathlib

/-!
# Extremal stopping times for erasure with integer averages

Source: https://mathoverflow.net/questions/313768

A reachable erased set supplies both the running sum and the length.
The recurrence enumerates distinct erased sets at each length and
keeps the lengths with a terminal state.
-/

open scoped BigOperators

namespace OMA.S_mo_313768

def board (M : ℕ) : Finset ℕ := Finset.Icc 1 M

def moves (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (board M \ S).filter (fun x => (S.card + 1) ∣ (∑ i ∈ S, i) + x)

def level (M : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | k + 1 => (level M k).biUnion (fun S => (moves M S).image (fun x => insert x S))

def terminalLengths (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun k =>
    ((level M k).filter (fun S => moves M S = ∅)).Nonempty)

inductive History (M : ℕ) : ℕ → Finset ℕ → Prop
  | start : History M 0 ∅
  | erase {k : ℕ} {S : Finset ℕ} {x : ℕ} :
      History M k S → 1 ≤ x → x ≤ M → x ∉ S →
      (k + 1) ∣ (∑ i ∈ S, i) + x → History M (k + 1) (insert x S)

def canStop (M k : ℕ) : Prop :=
  ∃ S, History M k S ∧
    ∀ x, 1 ≤ x → x ≤ M → x ∉ S → ¬ (k + 1) ∣ (∑ i ∈ S, i) + x

theorem main : ∀ M : ℕ, 1 < M →
    ∃ h : (terminalLengths M).Nonempty,
      (∀ k, k ∈ terminalLengths M ↔ canStop M k) ∧
      IsLeast {k | canStop M k} ((terminalLengths M).min' h) ∧
      IsGreatest {k | canStop M k} ((terminalLengths M).max' h) := by sorry

end OMA.S_mo_313768
