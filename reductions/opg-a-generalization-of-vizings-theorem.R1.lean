import OMAStatements.S_opg_a_generalization_of_vizings_theorem

-- Reduction opg-a-generalization-of-vizings-theorem.R1 of A generalization of Vizing's Theorem?
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The greedy bound (case r ≤ 2) and the label-sum colouring (case |V| ≤ r + d - 1) are adapted
-- from notes posted by @tczyzycki on the problem page; they are proved below.

namespace OMA.R_opg_a_generalization_of_vizings_theorem_R1

/-- Vizing's theorem (V. G. Vizing, On an estimate of the chromatic class of a p-graph,
Diskret. Analiz 3 (1964) 25-30): a simple graph of maximum degree at most `r` has a proper
edge colouring with `r + 1` colours. This is the case `d = 2` of the problem, stated with
edges as 2-element sets; two edges are adjacent when they share exactly one vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (E : Finset (Finset V)),
    (∀ e ∈ E, e.card = 2) →
    (∀ v : V, (E.filter fun e => v ∈ e).card ≤ r) →
    ∃ c : Finset V → Fin (r + 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = 1 →
      c e ≠ c e'

/-- The genuinely open core: uniformity `d ≥ 3`, codegree bound `r ≥ 3`, and more than
`r + d - 1` vertices (the cases `r ≤ 2` and `|V| ≤ r + d - 1` are proved below). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
    3 ≤ d → 3 ≤ r → r + d - 1 < Fintype.card V → (∀ e ∈ E, e.card = d) →
    (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = d - 1 →
      c e ≠ c e'

theorem finite_greedy {W : Type*} [DecidableEq W]
    (adj : W → W → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬adj x x)
    (q : ℕ) (hq : 0 < q) (s : Finset W)
    (hdeg : ∀ x ∈ s, (s.filter (adj x)).card < q) :
    ∃ c : W → Fin q, ∀ x ∈ s, ∀ y ∈ s, adj x y → c x ≠ c y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hq⟩, by simp⟩
  | @insert v s hv ih =>
    have hsub (x : W) : s.filter (adj x) ⊆ (insert v s).filter (adj x) :=
      Finset.filter_subset_filter _ (Finset.subset_insert v s)
    obtain ⟨c, hc⟩ := ih fun x hx =>
      (Finset.card_le_card (hsub x)).trans_lt (hdeg x (Finset.mem_insert_of_mem hx))
    have hused : ((s.filter (adj v)).image c).card < (Finset.univ : Finset (Fin q)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt
        ((Finset.card_le_card (hsub v)).trans_lt (hdeg v (Finset.mem_insert_self _ _)))
    obtain ⟨fresh, _, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
    have hnew (x : W) (hx : x ∈ s) (hadj : adj v x) : fresh ≠ c x := by
      intro heq
      apply hfresh
      rw [heq]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hx, hadj⟩)
    refine ⟨fun x => if x = v then fresh else c x, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v
    · subst x
      have hyv : y ≠ v := fun h => hirr v (h ▸ hxy)
      simpa [hyv] using hnew y ((Finset.mem_insert.mp hy).resolve_left hyv) hxy
    · by_cases hyv : y = v
      · subst y
        simpa [hxv] using (hnew x ((Finset.mem_insert.mp hx).resolve_left hxv) (hsym x v hxy)).symm
      · simpa [hxv, hyv] using
          hc x ((Finset.mem_insert.mp hx).resolve_left hxv) y
            ((Finset.mem_insert.mp hy).resolve_left hyv) hxy

theorem neighbor_bound {V : Type*} [DecidableEq V] (d r : ℕ)
    (E : Finset (Finset V)) (hd : 2 ≤ d) (huniform : ∀ e ∈ E, e.card = d)
    (hr : ∀ T : Finset V, T.card = d - 1 → (E.filter fun f => T ⊆ f).card ≤ r)
    (e : Finset V) (he : e ∈ E) :
    (E.filter (fun f => e ≠ f ∧ (e ∩ f).card = d - 1)).card ≤ d * (r - 1) := by
  classical
  have hfamily (x : V) (hx : x ∈ e) :
      ((E.filter (fun f => e.erase x ⊆ f)).erase e).card ≤ r - 1 := by
    have herase : (e.erase x).card = d - 1 := by
      rw [Finset.card_erase_of_mem hx, huniform e he]
    have he' : e ∈ E.filter (fun f => e.erase x ⊆ f) :=
      Finset.mem_filter.mpr ⟨he, Finset.erase_subset _ _⟩
    rw [Finset.card_erase_of_mem he']
    exact Nat.sub_le_sub_right (hr _ herase) 1
  have hcover : E.filter (fun f => e ≠ f ∧ (e ∩ f).card = d - 1) ⊆
      e.biUnion (fun x => (E.filter (fun f => e.erase x ⊆ f)).erase e) := by
    intro f hf
    obtain ⟨hf, hne, hint⟩ := Finset.mem_filter.mp hf
    have hdiff : (e \ f).card = 1 := by
      have hcard := Finset.card_inter_add_card_sdiff e f
      rw [hint, huniform e he] at hcard
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hxmem : x ∈ e \ f := by simp [hx]
    refine Finset.mem_biUnion.mpr ⟨x, (Finset.mem_sdiff.mp hxmem).1, ?_⟩
    refine Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_filter.mpr ⟨hf, ?_⟩⟩
    intro y hy
    by_contra hyn
    have hydiff : y ∈ e \ f := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, hyn⟩
    exact (Finset.mem_erase.mp hy).1 (by simpa [hx] using hydiff)
  calc
    (E.filter (fun f => e ≠ f ∧ (e ∩ f).card = d - 1)).card
        ≤ (e.biUnion (fun x => (E.filter (fun f => e.erase x ⊆ f)).erase e)).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ x ∈ e, ((E.filter (fun f => e.erase x ⊆ f)).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ e, (r - 1) := Finset.sum_le_sum hfamily
    _ = d * (r - 1) := by simp [huniform e he]

theorem greedy_bound {V : Type*} [DecidableEq V] (d r : ℕ)
    (E : Finset (Finset V)) (hd : 2 ≤ d) (huniform : ∀ e ∈ E, e.card = d)
    (hr : ∀ T : Finset V, T.card = d - 1 → (E.filter fun f => T ⊆ f).card ≤ r) :
    ∃ c : Finset V → Fin (d * (r - 1) + 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e ∩ f).card = d - 1 → c e ≠ c f := by
  classical
  obtain ⟨c, hc⟩ := finite_greedy (fun e f : Finset V => e ≠ f ∧ (e ∩ f).card = d - 1)
    (fun e f h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩)
    (fun e h => h.1 rfl)
    (d * (r - 1) + 1) (by omega) E fun e he =>
      Nat.lt_succ_of_le (neighbor_bound d r E hd huniform hr e he)
  exact ⟨c, fun e he f hf hne hint => hc e he f hf ⟨hne, hint⟩⟩

theorem small_ground_set {V : Type*} [Fintype V] [DecidableEq V] (d q : ℕ)
    (E : Finset (Finset V)) (hd : 2 ≤ d) (hq : 0 < q) (hV : Fintype.card V ≤ q)
    (huniform : ∀ e ∈ E, e.card = d) :
    ∃ c : Finset V → Fin q, ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e ∩ f).card = d - 1 → c e ≠ c f := by
  classical
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hinj : Function.Injective
      (fun v : V => ZMod.finEquiv q (Fin.castLE hV (Fintype.equivFin V v))) :=
    (ZMod.finEquiv q).injective.comp ((Fin.castLE_injective hV).comp (Fintype.equivFin V).injective)
  refine ⟨fun e => (ZMod.finEquiv q).symm
    (∑ v ∈ e, ZMod.finEquiv q (Fin.castLE hV (Fintype.equivFin V v))), ?_⟩
  intro e he f hf _ hint hcolor
  have hsums := (ZMod.finEquiv q).symm.injective hcolor
  have hTe : e ∩ f ⊆ e := Finset.inter_subset_left
  have hTf : e ∩ f ⊆ f := Finset.inter_subset_right
  obtain ⟨x, hx⟩ : ∃ x, e \ (e ∩ f) = {x} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset hTe, hint, huniform e he]
    omega
  obtain ⟨y, hy⟩ : ∃ y, f \ (e ∩ f) = {y} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset hTf, hint, huniform f hf]
    omega
  have hexpand := Finset.sum_sdiff
    (f := fun v : V => ZMod.finEquiv q (Fin.castLE hV (Fintype.equivFin V v))) hTe
  have hfexpand := Finset.sum_sdiff
    (f := fun v : V => ZMod.finEquiv q (Fin.castLE hV (Fintype.equivFin V v))) hTf
  rw [hx, Finset.sum_singleton] at hexpand
  rw [hy, Finset.sum_singleton] at hfexpand
  rw [← hexpand, ← hfexpand] at hsums
  have hxy := hinj (add_right_cancel hsums)
  have hxm : x ∈ e \ (e ∩ f) := by simp [hx]
  have hym : y ∈ f \ (e ∩ f) := by simp [hy]
  exact (Finset.mem_sdiff.mp hxm).2
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxm).1, hxy ▸ (Finset.mem_sdiff.mp hym).1⟩)

theorem main : H1 → H2 → type_of% @OMA.S_opg_a_generalization_of_vizings_theorem.main := by
  intro h1 h2 V _ _ d r E hd huniform hr
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · -- d = 2: Vizing's theorem
    have hd2 : d = 2 := by omega
    subst hd2
    have hdeg : ∀ v : V, (E.filter fun e => v ∈ e).card ≤ r := by
      intro v
      have := hr {v} (by simp)
      simpa using this
    obtain ⟨c, hc⟩ := h1 V r E huniform hdeg
    exact ⟨c, fun e he e' he' hne hint => hc e he e' he' hne hint⟩
  · rcases Nat.lt_or_ge r 3 with hr3 | hr3
    · obtain ⟨c, hc⟩ := greedy_bound d r E hd huniform hr
      have hpalette : d * (r - 1) + 1 ≤ r + d - 1 := by
        interval_cases r <;> simp <;> omega
      exact ⟨Fin.castLE hpalette ∘ c,
        fun e he f hf hne hint => (Fin.castLE_injective hpalette).ne (hc e he f hf hne hint)⟩
    · rcases Nat.lt_or_ge (r + d - 1) (Fintype.card V) with hV | hV
      · exact h2 V d r E hd3 hr3 hV huniform hr
      · exact small_ground_set d (r + d - 1) E hd (by omega) hV huniform

end OMA.R_opg_a_generalization_of_vizings_theorem_R1
