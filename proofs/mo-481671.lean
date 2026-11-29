import OMAStatements.S_mo_481671

namespace Mo481671

def inv (p : List (Fin 14)) (j : Fin 14) : Fin 14 :=
  ((List.finRange 14).find? fun i => decide (p.getD i.val 0 = j)).getD 0

def perm (p : List (Fin 14))
    (hp : ∀ i : Fin 14, p.getD (inv p i).val 0 = i := by decide)
    (hq : ∀ i : Fin 14, inv p (p.getD i.val 0) = i := by decide) : Equiv.Perm (Fin 14) :=
  ⟨fun i => p.getD i.val 0, inv p, hq, hp⟩

def bs : List (Equiv.Perm (Fin 14)) := [
  perm [8, 9, 10, 0, 6, 7, 4, 5, 11, 1, 12, 2, 13, 3],
  perm [10, 0, 6, 7, 8, 9, 4, 5, 11, 1, 12, 2, 13, 3],
  perm [10, 0, 11, 1, 4, 5, 12, 2, 6, 7, 8, 9, 13, 3],
  perm [3, 4, 5, 6, 12, 0, 13, 1, 7, 8, 9, 2, 10, 11],
  perm [5, 6, 7, 8, 12, 0, 13, 1, 9, 2, 3, 4, 10, 11],
  perm [11, 0, 12, 1, 13, 2, 9, 10, 3, 4, 5, 6, 7, 8]]

def a (i : Fin 7) : Fin 14 := ⟨2 * i, by omega⟩
def b (i : Fin 7) : Fin 14 := ⟨2 * i + 1, by omega⟩
def tri (t : Fin 12) : Fin 7 × Fin 7 × Fin 7 :=
  [(0,1,2),(0,4,3),(1,4,3),(2,4,3),(1,2,5),(2,5,3),
   (0,4,5),(1,4,5),(0,6,2),(0,6,3),(1,6,3),(2,4,6)].getD t.val (0,0,0)

end Mo481671

open Mo481671 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481671.main) := by
  intro h
  obtain ⟨p, q, cov⟩ := h 14 (by decide) bs (by decide)
  have hv : (∀ i : Fin 7, 1 ≤ _root_.OMA.S_mo_481671.multiplicity bs (a i) (b i)) ∧ ∀ t : Fin 12,
      2 ≤ _root_.OMA.S_mo_481671.multiplicity bs (b (tri t).1) (a (tri t).2.1) ∧
      2 ≤ _root_.OMA.S_mo_481671.multiplicity bs (b (tri t).2.1) (a (tri t).2.2) ∧
      2 ≤ _root_.OMA.S_mo_481671.multiplicity bs (b (tri t).2.2) (a (tri t).1) := by decide
  have hm1 {x y} (h1 : 1 ≤ _root_.OMA.S_mo_481671.multiplicity bs x y) : p x < p y ∨ q x < q y := by
    have := h1.trans (cov x y)
    by_cases e : x = y <;> by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
      simp [_root_.OMA.S_mo_481671.multiplicity, e, hp, hq] at this ⊢
  have hm2 {x y} (h2 : 2 ≤ _root_.OMA.S_mo_481671.multiplicity bs x y) : p x < p y ∧ q x < q y := by
    have := h2.trans (cov x y)
    by_cases e : x = y <;> by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
      simp [_root_.OMA.S_mo_481671.multiplicity, e, hp, hq] at this ⊢
  have mono : ∀ c : Fin 7 → Bool, ∃ t : Fin 12,
      c (tri t).1 = c (tri t).2.1 ∧ c (tri t).1 = c (tri t).2.2 := by decide +kernel
  obtain ⟨t, e₁, e₂⟩ := mono fun i => decide (p (a i) < p (b i))
  have u := hm2 (hv.2 t).1
  have v := hm2 (hv.2 t).2.1
  have w := hm2 (hv.2 t).2.2
  by_cases hp : p (a (tri t).1) < p (b (tri t).1)
  · simp [hp] at e₁ e₂
    omega
  · simp [hp] at e₁ e₂
    have q1 := (hm1 (hv.1 _)).resolve_left hp
    have q2 := (hm1 (hv.1 _)).resolve_left (not_lt.mpr e₁)
    have q3 := (hm1 (hv.1 _)).resolve_left (not_lt.mpr e₂)
    omega
