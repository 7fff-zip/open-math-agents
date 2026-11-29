import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2404_03851

abbrev Frequencies (n d : ℕ) := Fin n → Fin d → Fin (d + 1)

/-- Frequencies at actual parts, with the prescribed entries at indices zero and minus one. -/
def entry {n d : ℕ} (k : Fin (n + 1) → ℕ) (f : Frequencies n d)
    (r : Fin (2 * n)) (a : ℤ) : ℕ :=
  let c : Fin n := ⟨r.val / 2, by have := r.isLt; omega⟩
  if a = -1 then k c.succ
  else if a = 0 then if c.val = 0 then k 0 else 0
  else if h : 0 < a ∧ a.toNat ≤ d then (f c ⟨a.toNat - 1, by omega⟩).val
  else 0

def IsAdmissible {n d : ℕ} (k : Fin (n + 1) → ℕ) (f : Frequencies n d) : Prop :=
  (∑ c, ∑ i : Fin d, (i.val + 1) * (f c i).val) = d ∧
  ∀ p : Fin (2 * n) → ℤ,
    (∀ r, -1 ≤ p r ∧ p r % 2 = (r.val : ℤ) % 2) →
    (∀ r s, r.val + 1 = s.val → |p r - p s| = 1) →
    (∑ r, entry k f r (p r)) ≤ ∑ c, k c

noncomputable def pochhammer (d a m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range (d + 1), (1 - PowerSeries.X ^ (a + m * j))

noncomputable def theta (d a m : ℕ) : PowerSeries ℚ :=
  pochhammer d a m * pochhammer d (m - a) m

def height {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) + (n - i.val)

noncomputable def productSide {n : ℕ} (d : ℕ) (k : Fin (n + 1) → ℕ) : PowerSeries ℚ :=
  let m := 2 * (∑ i, k i) + 2 * n + 1
  (pochhammer d m m * PowerSeries.invOfUnit (pochhammer d 1 1) 1) ^ n *
    (∏ i, theta d (height k i) m) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      theta d (height k i - height k j) m * theta d (height k i + height k j) m)

/-- Conjecture 1.2, the type A CMPP colored partition product identity. -/
theorem main :
    ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ),
      (Nat.card {f : Frequencies n d // IsAdmissible k f} : ℚ) =
        PowerSeries.coeff d (productSide d k) := by
  sorry

end OMA.S_arxiv_2404_03851
