import Mathlib

/-!
# Gershgorin's second theorem (disjoint Gershgorin disks)

Source: https://mathoverflow.net/questions/403644

Theorem (Gershgorin's second theorem, MathOverflow 403644). Let `A` be an `n × n` complex matrix,
and for each `i : Fin n`, let
`D_i(A) = { z ∈ ℂ | ‖z - A i i‖ ≤ ∑ j ≠ i, ‖A i j‖ }`
be the `i`-th Gershgorin closed disk of `A`.
If a subset `S` of indices has the property that the union of disks `⋃ i ∈ S, D_i(A)` is disjoint
from the union of the remaining disks `⋃ i ∉ S, D_i(A)`, then the union `⋃ i ∈ S, D_i(A)` contains
exactly `S.card` eigenvalues of `A`, counted with algebraic multiplicity (i.e., roots of the
characteristic polynomial `A.charpoly`).
-/

namespace OMA.S_mo_403644

/-- The `i`-th Gershgorin closed disk of an `n × n` complex matrix `A`. -/
def gershDisk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : Set ℂ :=
  Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖)

/-- The union of Gershgorin disks indexed by a finset `S`. -/
def gershUnion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) : Set ℂ :=
  ⋃ i ∈ S, gershDisk A i

open Classical in
/-- Gershgorin's second theorem: if the union of Gershgorin disks over `S` is disjoint from the
union over `Sᶜ`, then it contains exactly `S.card` roots of `A.charpoly` counted with
multiplicity. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)),
    Disjoint (gershUnion A S) (gershUnion A Sᶜ) →
    (A.charpoly.roots.filter (fun z => z ∈ gershUnion A S)).card = S.card := by
  sorry

end OMA.S_mo_403644
