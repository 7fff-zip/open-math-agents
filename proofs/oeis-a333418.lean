import OMAStatements.S_oeis_a333418

open Finset
namespace OMA.A333418Proof

-- Below the middle rank, the sums on the next rank determine every coefficient.
private theorem incidence {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (k : ℕ) (hE : 2*k < E.card) (f : Finset α → ℚ)
    (hz : ∀ B ⊆ E, B.card = k+1 → ∑ A ∈ B.powersetCard k, f A = 0) :
    ∀ A ⊆ E, A.card = k → f A = 0 := by
  let P := (univ : Finset α).powersetCard k
  have sumEq (B C : Finset α) :
      (∑ A ∈ B.powersetCard k with C ⊆ A, f A) =
        ∑ A ∈ P, if A ⊆ B ∧ C ⊆ A then f A else 0 := by
    rw [← sum_filter]
    congr 1
    ext A
    simp [P, mem_powersetCard]
    tauto
  -- Sum over deletions from B. Each k-subset is counted exactly |B| - k times.
  have large (B : Finset α) (hB : B ⊆ E) (hb : k+1 ≤ B.card) :
      ∑ A ∈ B.powersetCard k, f A = 0 := by
    induction h : B.card using Nat.strong_induction_on generalizing B with
    | h b ih =>
      by_cases he : B.card = k+1
      · exact hz B hB he
      have hi (x : α) (hx : x ∈ B) : ∑ A ∈ (B.erase x).powersetCard k, f A = 0 :=
        ih _ (by rw [card_erase_of_mem ‹x ∈ B›]; omega) _ ((erase_subset _ _).trans hB)
          (by rw [card_erase_of_mem ‹x ∈ B›]; omega) rfl
      have unforced (D : Finset α) : (∑ A ∈ D.powersetCard k, f A) =
          ∑ A ∈ P, if A ⊆ D then f A else 0 := by simpa using sumEq D ∅
      have key : (∑ x ∈ B, ∑ A ∈ (B.erase x).powersetCard k, f A) =
          ((B.card - k : ℕ) : ℚ) * (∑ A ∈ B.powersetCard k, f A) := by
        simp_rw [unforced]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have ha : A.card = k := (mem_powersetCard.mp hA).2
        by_cases hs : A ⊆ B
        · simp only [hs, if_true]
          have iff' (x : α) : A ⊆ B.erase x ↔ x ∉ A := by
            constructor
            · intro hh hx
              exact (mem_erase.mp (hh hx)).1 rfl
            · intro hx a hax
              exact mem_erase.mpr ⟨fun e => hx (e ▸ hax), hs hax⟩
          simp_rw [iff', ← sum_filter]
          rw [sum_const, ← sdiff_eq_filter, card_sdiff_of_subset hs, ha, nsmul_eq_mul]
        · simp [hs, show ∀ x, ¬ A ⊆ B.erase x from
            fun x hx => hs (hx.trans (erase_subset _ _))]
      rw [sum_congr rfl hi, sum_const_zero] at key
      exact (mul_eq_zero.mp key.symm).resolve_left (by exact_mod_cast (show B.card - k ≠ 0 by omega))
  -- Force one more element by subtracting the sum over subsets that omit it.
  have forced (C B : Finset α) (hB : B ⊆ E) (hc : k+1+C.card ≤ B.card) :
      ∑ A ∈ B.powersetCard k with C ⊆ A, f A = 0 := by
    induction C using Finset.induction_on generalizing B with
    | empty => simpa using large B hB (by simpa using hc)
    | @insert x C hx ih =>
      rw [card_insert_of_notMem hx] at hc
      by_cases hxB : x ∈ B
      · have h₁ := ih B hB (by omega)
        have h₂ := ih (B.erase x) ((erase_subset _ _).trans hB)
          (by rw [card_erase_of_mem hxB]; omega)
        rw [sumEq] at h₁ h₂ ⊢
        calc
          _ = ∑ A ∈ P, ((if A ⊆ B ∧ C ⊆ A then f A else 0) -
              (if A ⊆ B.erase x ∧ C ⊆ A then f A else 0)) := by
            refine sum_congr rfl fun A _ => ?_
            simp only [insert_subset_iff]
            by_cases hAB : A ⊆ B <;> by_cases hCA : C ⊆ A <;> by_cases hxa : x ∈ A
            all_goals
              have he : A ⊆ B.erase x ↔ A ⊆ B ∧ x ∉ A := by
                constructor
                · intro h
                  exact ⟨h.trans (erase_subset _ _), fun hh => notMem_erase x B (h hh)⟩
                · rintro ⟨h, hn⟩ a ha
                  exact mem_erase.mpr ⟨fun e => hn (e ▸ ha), h ha⟩
              simp [he, hAB, hCA, hxa]
          _ = 0 := by rw [sum_sub_distrib, h₁, h₂, sub_zero]
      · apply sum_eq_zero
        intro A ha
        have h := mem_filter.mp ha
        exact (hxB ((mem_powersetCard.mp h.1).1 (h.2 (mem_insert_self _ _)))).elim
  intro A hA ha
  have hh := forced A E Subset.rfl (by omega)
  have he : (E.powersetCard k).filter (A ⊆ ·) = {A} := by
    ext D
    simp only [mem_filter, mem_powersetCard, mem_singleton]
    constructor
    · rintro ⟨⟨_, hD⟩, hAD⟩
      exact (eq_of_subset_of_card_le hAD (by omega)).symm
    · rintro rfl
      exact ⟨⟨hA, ha⟩, Subset.rfl⟩
  simpa [he] using hh


open OMA.S_oeis_a333418
open scoped Classical
noncomputable section

variable {n : ℕ}
private def edges (n : ℕ) : Finset (Sym2 (V n)) :=
  Set.toFinset (cube n).edgeSet

private abbrev Aut (n : ℕ) := (cube n) ≃g (cube n)

private def edgeEmb (φ : Aut n) : Sym2 (V n) ↪ Sym2 (V n) :=
  ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩

private theorem edgeEmb_trans (φ ψ : Aut n) :
    (edgeEmb φ).trans (edgeEmb ψ) = edgeEmb (φ.trans ψ) := by
  apply Function.Embedding.ext
  intro e
  exact congr_fun Sym2.map_comp.symm e

private theorem edgeEmb_refl :
    edgeEmb (SimpleGraph.Iso.refl : Aut n) = Function.Embedding.refl _ := by
  apply Function.Embedding.ext
  exact congr_fun Sym2.map_id

private theorem map_edges (φ : Aut n) : (edges n).map (edgeEmb φ) = edges n := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    change _ ∈ Set.toFinset (cube n).edgeSet
    exact Set.mem_toFinset.mpr (φ.map_mem_edgeSet_iff.mpr (Set.mem_toFinset.mp ha))
  · rw [card_map]

private theorem orbit_mem (S A : Finset (Sym2 (V n))) :
    A ∈ orbit n S ↔ ∃ φ : Aut n, A = S.map (edgeEmb φ) := by
  simp only [orbit, Set.mem_ofPred_eq, map_eq_image, edgeEmb, Function.Embedding.coeFn_mk]

private theorem orbit_map (S : Finset (Sym2 (V n))) (φ : Aut n) :
    orbit n (S.map (edgeEmb φ)) = orbit n S := by
  ext A
  simp only [orbit_mem]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨φ.trans ψ, by rw [map_map, edgeEmb_trans]⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨φ.symm.trans ψ, ?_⟩
    rw [map_map, edgeEmb_trans, ← RelIso.trans_assoc]
    simp

private theorem orbit_eq_iff (S A : Finset (Sym2 (V n))) :
    orbit n A = orbit n S ↔ ∃ φ : Aut n, A = S.map (edgeEmb φ) := by
  constructor
  · intro h
    apply (orbit_mem S A).mp
    rw [← h]
    exact (orbit_mem A A).mpr ⟨SimpleGraph.Iso.refl, by simp [edgeEmb_refl]⟩
  · rintro ⟨φ, rfl⟩
    exact orbit_map _ _

private abbrev Orbits (n k : ℕ) := ↑((fun S => orbit n S) '' family n k)

private theorem mem_family {k : ℕ} {S : Finset (Sym2 (V n))} :
    S ∈ family n k ↔ S ⊆ edges n ∧ S.card = k := by
  simp only [family, Set.mem_ofPred_eq, edges, ← coe_subset, Set.coe_toFinset]

private def orbitAt (n k : ℕ) (S : Finset (Sym2 (V n))) (h : S ⊆ edges n ∧ S.card = k) :
    Orbits n k := ⟨orbit n S, ⟨S, mem_family.mpr h, rfl⟩⟩

private theorem orbitAt_surj (o : Orbits n k) :
    ∃ S h, orbitAt n k S h = o := by
  obtain ⟨S, h, he⟩ := o.property
  exact ⟨S, mem_family.mp h, Subtype.ext he⟩

private theorem orbit_card (n k : ℕ) : Fintype.card (Orbits n k) = T n k := by
  unfold T
  rw [Set.ncard_eq_toFinset_card']
  simp

private def liftOrbit (f : Orbits n k → ℚ) (S : Finset (Sym2 (V n))) : ℚ :=
  if h : S ⊆ edges n ∧ S.card = k then f (orbitAt n k S h) else 0

private theorem liftOrbit_map (f : Orbits n k → ℚ) (φ : Aut n) (S : Finset (Sym2 (V n))) :
    liftOrbit f (S.map (edgeEmb φ)) = liftOrbit f S := by
  have h : S.map (edgeEmb φ) ⊆ edges n ↔ S ⊆ edges n := by
    conv_lhs => rw [← map_edges φ]
    exact map_subset_map
  by_cases hs : S ⊆ edges n ∧ S.card = k
  · rw [liftOrbit, dif_pos (by simpa only [h, card_map] using hs), liftOrbit, dif_pos hs]
    exact congrArg f (Subtype.ext (orbit_map S φ))
  · rw [liftOrbit, dif_neg (by simpa only [h, card_map] using hs), liftOrbit, dif_neg hs]

private theorem incidence_orbit (f : Orbits n k → ℚ) {A B : Finset (Sym2 (V n))}
    (h : orbit n A = orbit n B) :
    (∑ S ∈ A.powersetCard k, liftOrbit f S) = ∑ S ∈ B.powersetCard k, liftOrbit f S := by
  obtain ⟨φ, rfl⟩ := (orbit_eq_iff B A).mp h
  rw [powersetCard_map, sum_map]
  exact sum_congr rfl fun S _ => liftOrbit_map f φ S

private def rep (o : Orbits n k) : Finset (Sym2 (V n)) :=
  (orbitAt_surj o).choose

private theorem rep_spec (o : Orbits n k) : orbit n (rep o) = o.val :=
  congrArg Subtype.val (orbitAt_surj o).choose_spec.choose_spec

private def up (n k : ℕ) : (Orbits n k → ℚ) →ₗ[ℚ] (Orbits n (k+1) → ℚ) where
  toFun f o := ∑ S ∈ (rep o).powersetCard k, liftOrbit f S
  map_add' f g := by
    funext o
    rw [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    unfold liftOrbit
    split <;> simp
  map_smul' r f := by
    funext o
    change (∑ S ∈ (rep o).powersetCard k, liftOrbit (r • f) S) =
      r * ∑ S ∈ (rep o).powersetCard k, liftOrbit f S
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    unfold liftOrbit
    split <;> simp

private theorem step_up (n k : ℕ) (hk : 2*k < (edges n).card) : T n k ≤ T n (k+1) := by
  have hinj : Function.Injective (up n k) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hz := incidence (edges n) k hk (liftOrbit f) (by
      intro B hB hb
      let o := orbitAt n (k+1) B ⟨hB, hb⟩
      rw [incidence_orbit f (rep_spec o).symm]
      exact congrFun (show up n k f = 0 from hf) o)
    funext o
    obtain ⟨S, hS, rfl⟩ := orbitAt_surj o
    simpa only [liftOrbit, dif_pos hS, Pi.zero_apply] using hz S hS.1 hS.2
  simpa only [Module.finrank_fintype_fun_eq_card, orbit_card] using
    LinearMap.finrank_le_finrank_of_injective hinj


private theorem rep_family (o : Orbits n k) : rep o ⊆ edges n ∧ (rep o).card = k :=
  (orbitAt_surj o).choose_spec.choose

private theorem complement_card (n k : ℕ) (hk : k ≤ (edges n).card) :
    T n ((edges n).card - k) = T n k := by
  let c : Orbits n k → Orbits n ((edges n).card - k) := fun o =>
    orbitAt n _ (edges n \ rep o)
      ⟨sdiff_subset, by rw [card_sdiff_of_subset (rep_family o).1, (rep_family o).2]⟩
  have left {o p : Orbits n k} (h : c o = c p) : o = p := by
    have he : orbit n (edges n \ rep o) = orbit n (edges n \ rep p) :=
      congrArg Subtype.val h
    obtain ⟨φ, hφ⟩ := (orbit_eq_iff _ _).mp he
    rw [Finset.map_sdiff, map_edges] at hφ
    have hsub : (rep p).map (edgeEmb φ) ⊆ edges n := by
      rw [← map_edges φ, map_subset_map]
      exact (rep_family p).1
    have h' := congrArg (fun S => edges n \ S) hφ
    simp only [Finset.sdiff_sdiff_eq_self (rep_family o).1, Finset.sdiff_sdiff_eq_self hsub] at h'
    apply Subtype.ext
    rw [← rep_spec o, ← rep_spec p, h', orbit_map]
  have right (o : Orbits n ((edges n).card - k)) : ∃ p, c p = o := by
    let S := edges n \ rep o
    have hS : S ⊆ edges n ∧ S.card = k := by
      refine ⟨sdiff_subset, ?_⟩
      dsimp [S]
      rw [card_sdiff_of_subset (rep_family o).1, (rep_family o).2]
      omega
    let p := orbitAt n k S hS
    use p
    apply Subtype.ext
    change orbit n (edges n \ rep p) = o.val
    have he : orbit n (rep p) = orbit n S := rep_spec p
    obtain ⟨φ, hφ⟩ := (orbit_eq_iff _ _).mp he
    have hm : (edges n \ S).map (edgeEmb φ) = edges n \ rep p := by
      rw [Finset.map_sdiff, map_edges, hφ]
    rw [← hm, orbit_map]
    exact (congrArg (orbit n) (Finset.sdiff_sdiff_eq_self (rep_family o).1)).trans (rep_spec o)
  simpa only [orbit_card] using
    (Fintype.card_congr (Equiv.ofBijective c ⟨fun _ _ => left, right⟩)).symm

private theorem above (n j : ℕ) (hj : (edges n).card < j) : T n j = 0 := by
  have he : family n j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨hS, hcard⟩ := mem_family.mp hs
    have := card_le_card hS
    omega
  simp [T, he]

-- Any initial segment of the row inherits unimodality.
private theorem row (n M : ℕ) :
    ∃ m : ℕ, m ≤ M ∧
      (∀ i j : ℕ, i ≤ j → j ≤ m → T n i ≤ T n j) ∧
      (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ M → T n j ≤ T n i) := by
  let D := (edges n).card
  have inc (i j : ℕ) (hij : i ≤ j) (hj : j ≤ (D + 1) / 2) : T n i ≤ T n j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih => exact (ih (by omega)).trans (step_up n j (by omega))
  refine ⟨min ((D + 1) / 2) M, min_le_right .., ?_, ?_⟩
  · intro i j hij hj
    exact inc i j hij (hj.trans (min_le_left ..))
  · intro i j hi hij hj
    by_cases hm : M ≤ (D + 1) / 2
    · have : i = j := by rw [min_eq_right hm] at hi; omega
      simp [this]
    rw [min_eq_left (by omega)] at hi
    by_cases hd : j ≤ D
    · rw [← complement_card n i (hij.trans hd), ← complement_card n j hd]
      change T n (D - j) ≤ T n (D - i)
      exact inc _ _ (by omega) (by omega)
    · rw [above n j (by omega)]
      exact Nat.zero_le _

end
end OMA.A333418Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a333418.main := by
  intro n _
  exact OMA.A333418Proof.row n _
