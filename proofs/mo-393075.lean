import OMAStatements.S_mo_393075

/-!
# The answer to MathOverflow question 393075 is no

Take three vertices and as edges all subsets with at least two elements (the three pairs
and the whole triple). The pairs force a coloring to be injective, so χ(H) ≥ 3. The triple
forces |S| ≤ 2 for an admissible S, and then the identity of S (or a single color when S is
empty) colors Gr_H(S) with at most two colors. This is the example of bof's comments on the
question, with three vertices.
-/

namespace MO393075Proof

open OMA.S_mo_393075 Cardinal

universe u

/-- Three vertices. -/
abbrev V3 : Type u := ULift.{u} (Fin 3)

/-- All sets of at least two vertices: the three pairs and the triple. -/
def E3 : Set (Set V3.{u}) := {e | 1 < e.encard}

lemma mk_V3 : Cardinal.mk V3.{u} = 3 := by simp

lemma three_le_chi : 3 ≤ chromaticNumber E3.{u} := by
  apply le_csInf
  · refine ⟨3, three_ne_zero, V3, id, mk_V3, fun e _ he => ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp he
    exact ⟨a, ha, b, hb, hab⟩
  · rintro κ ⟨-, C, c, rfl, hc⟩
    rw [← mk_V3]
    refine mk_le_of_injective (f := c) fun x y hxy => ?_
    by_contra hne
    have h2 : 1 < ({x, y} : Set V3.{u}).encard := by rw [Set.encard_pair hne]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := hc {x, y} h2 h2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

lemma chi_gr_le_two (S : Set V3.{u}) (hS : S.encard ≤ 2) :
    chromaticNumber (grEdges E3 S) ≤ 2 := by
  rw [chromaticNumber]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine (csInf_le' ?_).trans one_le_two
    refine ⟨one_ne_zero, PUnit, fun _ => PUnit.unit, mk_punit, ?_⟩
    rintro f ⟨s, -⟩
    exact s.2.elim
  · have hS' : Cardinal.mk S ≤ 2 := by rw [← Set.toENat_cardinalMk] at hS; exact toENat_le_ofNat.mp hS
    refine (csInf_le' ?_).trans hS'
    refine ⟨mk_ne_zero_iff.mpr hne.to_subtype, S, id, rfl, ?_⟩
    rintro f ⟨s, t, hst, -, rfl⟩ -
    exact ⟨s, Or.inl rfl, t, Or.inr rfl, hst⟩

end MO393075Proof

open MO393075Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393075.main) := by
  intro h
  have hu : (Set.univ : Set V3) ∈ E3 := by simp [E3]
  obtain ⟨S, hS, heq⟩ := h V3 E3 (Set.nonempty_iff_ne_empty.mp ⟨_, hu⟩) fun _ he => he
  have hS2 : S.encard ≤ 2 := by simpa using hS _ hu
  have := three_le_chi.trans (heq ▸ chi_gr_le_two S hS2)
  norm_num at this
