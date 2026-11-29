import Mathlib

/-!
# Size of Chowla sets
An exact threshold in terms of the distribution of element orders gives both bounds.
For each positive k count the elements of order greater than k. If there are at
least k, the maximum is at least k. Otherwise it is at most k - 1.
The maximum is taken as zero if no nonempty Chowla set exists.

Source: https://mathoverflow.net/questions/500735
-/

namespace OMA.S_mo_500735

def Chowla {G : Type} [Group G] (s : Finset G) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, s.card < orderOf x

noncomputable def chowlaSize (G : Type) [Group G] [Fintype G] : ℕ := by
  classical
  exact (Finset.univ : Finset (Finset G)).sup fun s => if Chowla s then s.card else 0

theorem main : ∀ (G : Type) [Group G] [Fintype G] (k : ℕ), 0 < k →
    (k ≤ chowlaSize G ↔ k ≤ (Finset.univ.filter (fun x : G => k < orderOf x)).card) := by sorry

end OMA.S_mo_500735
