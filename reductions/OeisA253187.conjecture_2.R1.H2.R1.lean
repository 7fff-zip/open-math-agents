import OMAReductions.R_OeisA253187_conjecture_2_R1

/-!
# Sign distribution in the tail of Sun's polygonal representation conjecture

Zhi-Wei Sun posed the six-pair problem. This file addresses the tail above
3000 from @eltociear's merged reduction (upstream PR 64597).
The two tasks are unrestricted representation and a uniform lower fraction
in the required sign sector. Triples are counted in a finite box. Swapping
the first two indices handles the fourth sign choice. A triple satisfying
more than one sign choice is counted once in the union.

The uniform comparison is inspired by the angular distribution approach of
Duke and Schulze-Pillot. It is a hypothesis for the entire tail here.
Prepared by @astrobiopunk with OpenAI Codex.
-/

namespace OMA.R_OeisA253187_conjecture_2_R1_H2_R1

/-- Each shell in the tail contains a representation with unrestricted signs. -/
def H1 : Prop :=
  ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, 3000 < n →
    let box := ((Finset.range (n + 1)).product (Finset.range (n + 1))).product
      (Finset.Icc (-(n : ℤ)) (n : ℤ))
    let pos := Nat.polygonalNumber k
    let neg := fun u : ℕ => Nat.generalizedPolygonalNumber k (-(u : ℤ))
    let last := Nat.generalizedPolygonalNumber m
    let allSigns := box.filter fun t =>
      let x := t.1.1
      let y := t.1.2
      let w := last t.2
      pos x + pos y + w = n ∨ neg x + neg y + w = n ∨ pos x + neg y + w = n
    allSigns.Nonempty

/-- A single constant compares the count for all sign choices with the
count for Sun's sign choice, including shells on which both counts vanish. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k m : ℕ, (k, m) ∈ OeisA253187.cPairs → ∀ n : ℕ, 3000 < n →
    let box := ((Finset.range (n + 1)).product (Finset.range (n + 1))).product
      (Finset.Icc (-(n : ℤ)) (n : ℤ))
    let pos := Nat.polygonalNumber k
    let neg := fun u : ℕ => Nat.generalizedPolygonalNumber k (-(u : ℤ))
    let last := Nat.generalizedPolygonalNumber m
    let allSigns := box.filter fun t =>
      let x := t.1.1
      let y := t.1.2
      let w := last t.2
      pos x + pos y + w = n ∨ neg x + neg y + w = n ∨ pos x + neg y + w = n
    let mixed := box.filter fun t => pos t.1.1 + neg t.1.2 + last t.2 = n
    allSigns.card ≤ K * mixed.card

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_2_R1.H2 := by
  intro occupied distribution
  obtain ⟨K, compareCounts⟩ := distribution
  intro k m hkm n hn
  let box := ((Finset.range (n + 1)).product (Finset.range (n + 1))).product
    (Finset.Icc (-(n : ℤ)) (n : ℤ))
  let pos := Nat.polygonalNumber k
  let neg := fun u : ℕ => Nat.generalizedPolygonalNumber k (-(u : ℤ))
  let last := Nat.generalizedPolygonalNumber m
  let allSigns := box.filter fun t =>
    let x := t.1.1
    let y := t.1.2
    let w := last t.2
    pos x + pos y + w = n ∨ neg x + neg y + w = n ∨ pos x + neg y + w = n
  let mixed := box.filter fun t => pos t.1.1 + neg t.1.2 + last t.2 = n
  have nonempty : allSigns.Nonempty := occupied k m hkm n hn
  have bound : allSigns.card ≤ K * mixed.card := compareCounts k m hkm n hn
  have positive : 0 < allSigns.card := Finset.card_pos.mpr nonempty
  have mixedPos : 0 < mixed.card := by
    by_contra! zero
    have hzero : mixed.card = 0 := by omega
    rw [hzero, Nat.mul_zero] at bound
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp mixedPos
  exact ⟨t.1.1, t.1.2, t.2, (Finset.mem_filter.mp ht).2⟩

end OMA.R_OeisA253187_conjecture_2_R1_H2_R1
