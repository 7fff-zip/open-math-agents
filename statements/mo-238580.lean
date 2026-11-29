import Mathlib

/-!
# Neighbourhood of a word and Levenshtein distance

Source: https://mathoverflow.net/questions/238580/neighbourhood-of-a-word-and-levenshtein-distance
Credit: @xor2k

The question (MathOverflow 238580) reads:
  The Levenshtein distance or Edit distance lev(U,V) between two strings U and V over a finite
  alphabet Σ of size |Σ| = σ, is the minimal number of insertions, deletions and replacements
  to make the strings equal.
  For k ∈ ℕ and U ∈ Σ^* we define :
    N_k(U) = { V ∈ Σ^* : lev(U,V) ≤ k }
  [...]
  My goal is to compute for Σ, n and k fixed :
    max_{U ∈ Σ^*, |U| = n} |N_k(U)|
  or an upper bound f(Σ,k,n).
  I conjecture that the maximum is reached for the words of the form :
    c_1c_2 … c_σ c_1c_2 … c_σ …
  where Σ = { c_1,c_2, …,c_σ }.
  Does anyone have an idea of how to compute max_{U ∈ Σ^*, |U| = n} |N_k(U)| or to prove this
  conjecture?

What is stated: the conjecture, for every alphabet size σ ≥ 1 and all n, k ∈ ℕ: the periodic
word c_1 c_2 … c_σ c_1 c_2 … of length n has a neighbourhood N_k at least as large as that of
every word of length n. The request to compute the maximum (or an upper bound) is open-ended and
is not stated.

Conventions and reading choices:
* The alphabet is `Fin σ` with the enumeration c_1 = 0, c_2 = 1, …, c_σ = σ - 1, so the
  periodic word of length n is the word whose letter at position i (from 0) is i mod σ
  (`periodic`). Every other enumeration of the alphabet gives the image of this word under a
  permutation of the letters, which maps every N_k(U) bijectively onto N_k of the image word;
  so the choice of enumeration does not matter.
* Words are lists. One edit (`OneEdit`) is the insertion of one letter at any position, the
  deletion of one letter, or the replacement of one letter by a letter (replacing a letter by
  itself is allowed and changes nothing, which does not change any minimum).
* `EditsIn m U V`: V is obtained from U by a sequence of exactly m edits. The Levenshtein
  distance `lev U V` is the least such m (`sInf`; such an m always exists).
* `N k U` is the set of all words V (of any length) with `lev U V ≤ k`; its size is measured by
  `Set.encard` (the set is finite).
* The maximum is reached at the periodic word means: for every word U of length n,
  `(N k U).encard ≤ (N k (periodic σ hσ n)).encard`.
-/

namespace OMA.S_mo_238580

/-- One edit: insert a letter, delete a letter, or replace a letter. -/
def OneEdit {α : Type*} (U V : List α) : Prop :=
  (∃ a b : List α, ∃ c : α, U = a ++ b ∧ V = a ++ c :: b) ∨
  (∃ a b : List α, ∃ c : α, U = a ++ c :: b ∧ V = a ++ b) ∨
  (∃ a b : List α, ∃ c d : α, U = a ++ c :: b ∧ V = a ++ d :: b)

/-- `EditsIn m U V`: `V` is obtained from `U` by exactly `m` successive edits. -/
def EditsIn {α : Type*} : ℕ → List α → List α → Prop
  | 0, U, V => U = V
  | m + 1, U, V => ∃ W, OneEdit U W ∧ EditsIn m W V

/-- The Levenshtein distance: the minimal number of insertions, deletions and replacements
turning `U` into `V`. -/
noncomputable def lev {α : Type*} (U V : List α) : ℕ :=
  sInf {m : ℕ | EditsIn m U V}

/-- The neighbourhood `N_k(U) = {V : lev(U,V) ≤ k}`. -/
def N {α : Type*} (k : ℕ) (U : List α) : Set (List α) :=
  {V | lev U V ≤ k}

/-- The periodic word `c_1 c_2 … c_σ c_1 c_2 …` of length `n` over `Fin σ`, with `c_i = i - 1`. -/
def periodic (σ : ℕ) (hσ : 0 < σ) (n : ℕ) : List (Fin σ) :=
  List.ofFn fun i : Fin n => (⟨i.val % σ, Nat.mod_lt _ hσ⟩ : Fin σ)

/-- The conjecture: among the words of length `n`, the periodic word has the largest
neighbourhood `N_k`. -/
theorem main : ∀ (σ : ℕ) (hσ : 0 < σ) (n k : ℕ) (U : List (Fin σ)), U.length = n →
    (N k U).encard ≤ (N k (periodic σ hσ n)).encard := by
  sorry

end OMA.S_mo_238580
