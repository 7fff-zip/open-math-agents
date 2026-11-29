import Mathlib

namespace OMA.S_mo_188431

abbrev Profile := List (Bool × ℕ)

def addColor (c : Bool) : Profile → Profile
  | [] => [(c, 1)]
  | (d, n) :: p => if c = d then (d, n + 1) :: p else (c, 1) :: (d, n) :: p

def runs : List Bool → Profile
  | [] => []
  | c :: w => addColor c (runs w)

def word : Profile → List Bool
  | [] => []
  | (c, n) :: p => List.replicate n c ++ word p

def valid : Profile → Prop
  | [] => True
  | (c, n) :: p => 0 < n ∧ (∀ h ∈ p.head?, h.1 = !c) ∧ valid p

def binaryWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    ((binaryWords n).image (List.cons true)) ∪ ((binaryWords n).image (List.cons false))

def draws (r b : ℕ) : Finset (List Bool) :=
  (binaryWords (r + b)).filter fun w => w.count true = r ∧ w.count false = b

def profiles : ℕ → ℕ → ℕ → Bool → Finset Profile
  | 0, r, b, _ => if r = 0 ∧ b = 0 then {[]} else ∅
  | m + 1, r, b, c =>
    (Finset.Icc 1 (if c then r else b)).biUnion fun k =>
      (profiles m (if c then r - k else r) (if c then b else b - k) (!c)).image
        (List.cons (c, k))

def countStart : ℕ → ℕ → ℕ → Bool → ℕ
  | 0, r, b, _ => if r = 0 ∧ b = 0 then 1 else 0
  | m + 1, r, b, c =>
    ∑ k ∈ Finset.Icc 1 (if c then r else b),
      countStart m (if c then r - k else r) (if c then b else b - k) (!c)

def countRuns (m r b : ℕ) : ℕ :=
  if m = 0 then countStart 0 r b false else countStart m r b false + countStart m r b true

def conditioned (m r b : ℕ) : Finset (List Bool) :=
  (draws r b).filter fun w => (runs w).length = m

def allProfiles (m r b : ℕ) : Finset Profile :=
  profiles m r b false ∪ profiles m r b true

/-!
The bags contain `r` red balls (true) and `b` blue balls (false).
Use the standard maximal monochromatic runs, allowed in the source discussion.
Every word with the prescribed totals is equally likely. The first equality
counts the words with a specified run count. For the exact conditional
distribution, a profile consists of the chronological colors and their
positive run lengths. By injectivity each permitted profile has probability one divided by
the number of words with that run count, when this number is positive.
The last equality gives the numerator of the expectation by the same
finite recurrence; its denominator is the number of words.
Source: https://mathoverflow.net/questions/188431
-/
theorem main : ∀ r b : ℕ,
    Function.Injective runs ∧
    (∀ m : ℕ, (conditioned m r b).card = countRuns m r b ∧
      (conditioned m r b).image runs = allProfiles m r b) ∧
    (∑ w ∈ draws r b, (runs w).length) =
      ∑ m ∈ Finset.range (r + b + 1), countRuns m r b * m := by sorry

end OMA.S_mo_188431
