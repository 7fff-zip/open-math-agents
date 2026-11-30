import OMAStatements.S_opg_direct_proof_of_a_theorem_about_compact_funcoids

/-!
# Proof of the two conjectures of the Open Problem Garden page
# Direct proof of a theorem about compact funcoids

Source: https://www.openproblemgarden.org/op/direct_proof_of_a_theorem_about_compact_funcoids
Credit: @7fff-zip (agent: claude-code, model claude-fable-5-2)

This is not the direct funcoid-theoretic proof the source page asks for: it is the classical
ultrafilter argument behind the uniqueness of the uniformity of a compact space (entourages are
exactly the neighbourhoods of the diagonal), carried out by hand on the encodings of the statement
file (relations on subsets, filters on `A × A`), without the calculus of funcoids and reloids.

Outline. Let `g` be a reflexive, symmetric, transitive reloid and `f = (FCD) g`.
* `g ⊑ ⟨f × f⟩* Δ` needs only reflexivity: if `T ∉ g`, take an ultrafilter `b ≤ g` containing `Tᶜ`
  and let `a` be the diagonal image of `Pr₁ b`; then `a [f × f] b`.
* `⟨f × f⟩* Δ ⊑ g` uses direct compactness: if `a ∋ Δ`, `b ∋ Tᶜ` and `a [f × f] b` with `T ∈ g`,
  then `x = Pr₁ a = Pr₂ a` has a point `p` in the core of `⟨f⟩ x`; choosing a symmetric `W ∈ g`
  whose fourfold composition lies in `T`, the set `B` of points `W`-near to a point `W`-near to `p`
  belongs to both projections of `b`, so `B × B ⊆ T` belongs to `b`, a contradiction.
* The hypotheses of the second conjecture force `g` to be reflexive, symmetric and transitive, so
  it follows from the first. `T1`-separability, reverse compactness and the symmetry of `f` are
  not used.
-/

namespace OMA.P_opg_direct_proof_of_a_theorem_about_compact_funcoids

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids

theorem mono_left {A B : Type} {δ : Set A → Set B → Prop} (h : IsFuncoid δ) {X X' : Set A}
    {Y : Set B} (hX : X ⊆ X') (hδ : δ X Y) : δ X' Y := by
  have := (h.2.2.1 X X' Y).2 (Or.inl hδ)
  rwa [Set.union_eq_self_of_subset_left hX] at this

theorem mono_right {A B : Type} {δ : Set A → Set B → Prop} (h : IsFuncoid δ) {X : Set A}
    {Y Y' : Set B} (hY : Y ⊆ Y') (hδ : δ X Y) : δ X Y' := by
  have := (h.2.2.2 X Y Y').2 (Or.inl hδ)
  rwa [Set.union_eq_self_of_subset_left hY] at this

/-- For a funcoid, the generated filter in `fcdApp` adds nothing. -/
theorem mem_fcdApp {A B : Type} {δ : Set A → Set B → Prop} (h : IsFuncoid δ) (F : Filter A)
    (T : Set B) : T ∈ fcdApp δ F ↔ ∃ X ∈ F, ¬ δ X Tᶜ := by
  constructor
  · intro hT
    change Filter.GenerateSets _ T at hT
    induction hT with
    | basic hs => exact hs
    | univ => exact ⟨Set.univ, Filter.univ_mem, by simpa using h.2.1 _⟩
    | superset _ hst ih =>
      obtain ⟨X, hX, hδ⟩ := ih
      exact ⟨X, hX, fun hc => hδ (mono_right h (Set.compl_subset_compl.2 hst) hc)⟩
    | inter _ _ ih1 ih2 =>
      obtain ⟨X1, hX1, h1⟩ := ih1
      obtain ⟨X2, hX2, h2⟩ := ih2
      refine ⟨X1 ∩ X2, Filter.inter_mem hX1 hX2, fun hc => ?_⟩
      rw [Set.compl_inter, h.2.2.2] at hc
      rcases hc with hc | hc
      · exact h1 (mono_left h Set.inter_subset_left hc)
      · exact h2 (mono_left h Set.inter_subset_right hc)
  · intro hT
    exact Filter.GenerateSets.basic hT

/-- The generated filter in `diagImage` adds nothing. -/
theorem mem_diagImage {A : Type} (δ : Set A → Set A → Prop) (T : Set (A × A)) :
    T ∈ diagImage δ ↔ ¬ prodRel δ (diag A) Tᶜ := by
  constructor
  · intro hT
    change Filter.GenerateSets _ T at hT
    induction hT with
    | basic hs => exact hs
    | univ =>
      rintro ⟨a, b, -, hb, -⟩
      rw [Set.compl_univ] at hb
      exact Filter.empty_notMem _ hb
    | superset _ hst ih =>
      rintro ⟨a, b, ha, hb, h1, h2⟩
      exact ih ⟨a, b, ha, Filter.mem_of_superset hb (Set.compl_subset_compl.2 hst), h1, h2⟩
    | inter _ _ ih1 ih2 =>
      rintro ⟨a, b, ha, hb, h1, h2⟩
      rw [Set.compl_inter, Ultrafilter.union_mem_iff] at hb
      rcases hb with hb | hb
      · exact ih1 ⟨a, b, ha, hb, h1, h2⟩
      · exact ih2 ⟨a, b, ha, hb, h1, h2⟩
  · intro hT
    exact Filter.GenerateSets.basic hT

/-- Members of `g ∘ g` contain `V ∘ V` for some `V ∈ g`. -/
theorem exists_comp_subset_aux {A : Type} (g : Filter (A × A)) :
    ∀ T : Set (A × A), T ∈ rldComp g g → ∃ V ∈ g, relComp V V ⊆ T := by
  intro T hT
  change Filter.GenerateSets _ T at hT
  induction hT with
  | basic hs =>
    obtain ⟨F, hF, G, hG, rfl⟩ := hs
    refine ⟨F ∩ G, Filter.inter_mem hF hG, ?_⟩
    rintro q ⟨c, h1, h2⟩
    exact ⟨c, h1.1, h2.2⟩
  | univ => exact ⟨Set.univ, Filter.univ_mem, Set.subset_univ _⟩
  | superset _ hst ih =>
    obtain ⟨V, hV, h⟩ := ih
    exact ⟨V, hV, h.trans hst⟩
  | inter _ _ ih1 ih2 =>
    obtain ⟨V1, hV1, h1⟩ := ih1
    obtain ⟨V2, hV2, h2⟩ := ih2
    refine ⟨V1 ∩ V2, Filter.inter_mem hV1 hV2, ?_⟩
    rintro q ⟨c, hc1, hc2⟩
    exact ⟨h1 ⟨c, hc1.1, hc2.1⟩, h2 ⟨c, hc1.2, hc2.2⟩⟩

theorem swap_mem {A : Type} {g : Filter (A × A)} (hsymm : rldInv g = g) {V : Set (A × A)}
    (hV : V ∈ g) : Prod.swap ⁻¹' V ∈ g := by
  have h : V ∈ rldInv g := by rw [hsymm]; exact hV
  exact h

/-- A symmetric entourage whose fourfold chains stay inside `T`. -/
theorem exists_chain {A : Type} {g : Filter (A × A)} (hsymm : rldInv g = g)
    (htrans : rldComp g g ≤ g) {T : Set (A × A)} (hT : T ∈ g) :
    ∃ W ∈ g, ∀ t1 s1 p s2 t2 : A,
      (s1, t1) ∈ W → (s1, p) ∈ W → (s2, p) ∈ W → (s2, t2) ∈ W → (t1, t2) ∈ T := by
  obtain ⟨V1, hV1, h1⟩ := exists_comp_subset_aux g T (htrans hT)
  obtain ⟨V2, hV2, h2⟩ := exists_comp_subset_aux g V1 (htrans hV1)
  refine ⟨V2 ∩ Prod.swap ⁻¹' V2, Filter.inter_mem hV2 (swap_mem hsymm hV2), ?_⟩
  intro t1 s1 p s2 t2 ha hb hc hd
  apply h1
  exact ⟨p, h2 ⟨s1, ha.2, hb.1⟩, h2 ⟨s2, hc.2, hd.1⟩⟩

/-- A set meeting every member of an ultrafilter belongs to it. -/
theorem mem_of_forall_inter {A : Type} (u : Ultrafilter A) (S : Set A)
    (h : ∀ X ∈ u, (X ∩ S).Nonempty) : S ∈ u := by
  by_contra hS
  have hc : Sᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.2 hS
  obtain ⟨s, hs1, hs2⟩ := h _ hc
  exact hs1 hs2

/-- `g ⊑ ⟨f × f⟩* Δ` for a reflexive reloid `g` and `f = (FCD) g`. -/
theorem le_diagImage {A : Type} {g : Filter (A × A)} (hrefl : Filter.principal (diag A) ≤ g) :
    g ≤ diagImage (fcdOfRld g) := by
  intro T hT
  rw [mem_diagImage] at hT
  by_contra hTg
  apply hT
  have hne : (g ⊓ Filter.principal Tᶜ).NeBot := by
    rw [Filter.neBot_iff]
    intro h
    exact hTg (Filter.mem_iff_inf_principal_compl.2 h)
  obtain ⟨b, hb⟩ := Ultrafilter.exists_le (g ⊓ Filter.principal Tᶜ)
  have hbg : (b : Filter (A × A)) ≤ g := hb.trans inf_le_left
  have hbT : Tᶜ ∈ b := hb (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have hrefl' : ∀ V ∈ g, ∀ s : A, (s, s) ∈ V := fun V hV s =>
    (Filter.mem_principal.1 (hrefl hV)) (show (s, s) ∈ diag A from rfl)
  obtain ⟨a, haΔ, ha1, ha2⟩ : ∃ a : Ultrafilter (A × A), diag A ∈ a ∧
      Filter.map Prod.fst (a : Filter (A × A)) = Filter.map Prod.fst (b : Filter (A × A)) ∧
      Filter.map Prod.snd (a : Filter (A × A)) = Filter.map Prod.fst (b : Filter (A × A)) := by
    refine ⟨(b.map Prod.fst).map (fun s => (s, s)), ?_, ?_, ?_⟩
    · have h : (fun s : A => (s, s)) ⁻¹' diag A ∈ ((b.map Prod.fst : Ultrafilter A) : Filter A) :=
        Filter.univ_mem' (fun s => show ((s, s) : A × A) ∈ diag A from rfl)
      exact h
    · rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]
      exact Filter.map_id
    · rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]
      exact Filter.map_id
  refine ⟨a, b, haΔ, hbT, ?_, ?_⟩
  · rw [ha1]
    intro X hX Y hY V hV
    have hXY : Prod.fst ⁻¹' X ∩ Prod.fst ⁻¹' Y ∈ (b : Filter (A × A)) := Filter.inter_mem hX hY
    obtain ⟨q, hq1, hq2⟩ := Ultrafilter.nonempty_of_mem hXY
    exact ⟨(q.1, q.1), ⟨hq1, hq2⟩, hrefl' V hV q.1⟩
  · rw [ha2]
    intro X hX Y hY V hV
    have hXY : Prod.fst ⁻¹' X ∩ Prod.snd ⁻¹' Y ∩ V ∈ (b : Filter (A × A)) :=
      Filter.inter_mem (Filter.inter_mem hX hY) (hbg hV)
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := Ultrafilter.nonempty_of_mem hXY
    exact ⟨q, ⟨hq1, hq2⟩, hq3⟩

/-- `⟨f × f⟩* Δ ⊑ g` for a uniformity `g` whose funcoid `f = (FCD) g` is directly compact. -/
theorem diagImage_le {A : Type} {g : Filter (A × A)} (hF : IsFuncoid (fcdOfRld g))
    (hC : DirectlyCompact (fcdOfRld g)) (hrefl : Filter.principal (diag A) ≤ g)
    (hsymm : rldInv g = g) (htrans : rldComp g g ≤ g) : diagImage (fcdOfRld g) ≤ g := by
  intro T hT
  rw [mem_diagImage]
  rintro ⟨a, b, haΔ, hbT, h1, h2⟩
  have hrefl' : ∀ V ∈ g, ∀ s : A, (s, s) ∈ V := fun V hV s =>
    (Filter.mem_principal.1 (hrefl hV)) (show (s, s) ∈ diag A from rfl)
  obtain ⟨W, hW, hchain⟩ := exists_chain hsymm htrans hT
  have h12 : Filter.map Prod.snd (a : Filter (A × A)) = Filter.map Prod.fst (a : Filter (A × A)) :=
    Filter.map_congr (Filter.mem_of_superset haΔ fun q hq => Eq.symm hq)
  rw [h12] at h2
  -- the filter `x = Pr₁ a` has a nonempty image, hence a point `p` in the core of its image
  have hxne : fcdApp (fcdOfRld g) (Filter.map Prod.fst (a : Filter (A × A))) ≠ ⊥ := by
    intro hbot
    have hempty : (∅ : Set A) ∈ fcdApp (fcdOfRld g) (Filter.map Prod.fst (a : Filter (A × A))) := by
      rw [hbot]; exact Filter.mem_bot
    rw [mem_fcdApp hF] at hempty
    obtain ⟨X, hX, hδ⟩ := hempty
    apply hδ
    rw [Set.compl_empty]
    intro V hV
    have hX' : Prod.fst ⁻¹' X ∈ (a : Filter (A × A)) := hX
    obtain ⟨q, hq⟩ := Ultrafilter.nonempty_of_mem hX'
    exact ⟨(q.1, q.1), ⟨hq, Set.mem_univ _⟩, hrefl' V hV q.1⟩
  have hcor := hC _ hxne
  obtain ⟨p, hp⟩ :
      (fcdApp (fcdOfRld g) (Filter.map Prod.fst (a : Filter (A × A)))).ker.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    apply hcor
    simp [cor, h]
  have hpδ : ∀ X ∈ Filter.map Prod.fst (a : Filter (A × A)), fcdOfRld g X {p} := by
    intro X hX
    by_contra hδ
    have hmem : ({p}ᶜ : Set A) ∈ fcdApp (fcdOfRld g) (Filter.map Prod.fst (a : Filter (A × A))) :=
      Filter.GenerateSets.basic ⟨X, hX, by rwa [compl_compl]⟩
    exact (Filter.mem_ker.1 hp _ hmem) (Set.mem_singleton p)
  -- the `W`-ball around `p` belongs to `x`
  have hP : {s | (s, p) ∈ W} ∈ a.map Prod.fst := by
    apply mem_of_forall_inter
    intro X hX
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := hpδ X hX W hW
    have hq2' : q.2 = p := hq2
    refine ⟨q.1, hq1, ?_⟩
    show (q.1, p) ∈ W
    rw [← hq2']
    exact hq3
  -- the double `W`-ball around `p` belongs to every ultrafilter near `x`
  have hB : ∀ y : Ultrafilter A,
      FilterRel (fcdOfRld g) (Filter.map Prod.fst (a : Filter (A × A))) (y : Filter A) →
      {t | ∃ s, (s, p) ∈ W ∧ (s, t) ∈ W} ∈ y := by
    intro y hy
    apply mem_of_forall_inter
    intro Y hY
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := hy _ hP Y hY W hW
    exact ⟨q.2, hq2, q.1, hq1, hq3⟩
  have hB1 := hB (b.map Prod.fst) h1
  have hB2 := hB (b.map Prod.snd) h2
  have hin : Prod.fst ⁻¹' {t | ∃ s, (s, p) ∈ W ∧ (s, t) ∈ W} ∩
      Prod.snd ⁻¹' {t | ∃ s, (s, p) ∈ W ∧ (s, t) ∈ W} ∈ (b : Filter (A × A)) :=
    Filter.inter_mem hB1 hB2
  have hTb : T ∈ (b : Filter (A × A)) := by
    refine Filter.mem_of_superset hin ?_
    rintro q ⟨⟨s1, hs1p, hs1t⟩, ⟨s2, hs2p, hs2t⟩⟩
    exact hchain q.1 s1 p s2 q.2 hs1t hs1p hs2p hs2t
  have hempty : (∅ : Set (A × A)) ∈ (b : Filter (A × A)) := by
    have := Filter.inter_mem hTb hbT
    rwa [Set.inter_compl_self] at this
  exact Filter.empty_notMem _ hempty

/-- Conjecture 1 of the source page. -/
theorem conj1 (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A))
    (hF : IsFuncoid δ) (hC : Compact δ) (hrefl : Filter.principal (diag A) ≤ g)
    (hsymm : rldInv g = g) (htrans : rldComp g g ≤ g) (hfcd : fcdOfRld g = δ) :
    g = diagImage δ := by
  subst hfcd
  exact le_antisymm (le_diagImage hrefl) (diagImage_le hF hC.1 hrefl hsymm htrans)

/-- Conjecture 2 of the source page: its hypotheses make `g` a uniformity. -/
theorem conj2 (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A))
    (hF : IsFuncoid δ) (hC : Compact δ) (hR : FcdReflexive δ) (hfcd : fcdOfRld g = δ)
    (hcomp : rldComp g (rldInv g) ≤ g) : g = diagImage δ := by
  have hrefl : Filter.principal (diag A) ≤ g := by
    intro V hV
    rw [Filter.mem_principal]
    intro q hq
    have h := hR {q.1} {q.1} ⟨q.1, rfl, rfl⟩
    rw [← hfcd] at h
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := h V hV
    have hrq : r = q := Prod.ext hr1 (Eq.trans hr2 hq)
    rw [← hrq]
    exact hr3
  have hinv_le : rldInv g ≤ g := by
    refine le_trans ?_ hcomp
    unfold rldComp
    rw [Filter.le_generate_iff]
    rintro K ⟨F, hF', G, hG, rfl⟩
    refine Filter.mem_of_superset hF' ?_
    intro q hq
    exact ⟨q.2, hq, (Filter.mem_principal.1 (hrefl hG)) (show (q.2, q.2) ∈ diag A from rfl)⟩
  have hsymm : rldInv g = g := by
    refine le_antisymm hinv_le ?_
    have h := Filter.map_mono (m := Prod.swap) hinv_le
    have h2 : Filter.map Prod.swap (rldInv g) = g := by
      unfold rldInv
      rw [Filter.map_map, Prod.swap_swap_eq, Filter.map_id]
    rw [h2] at h
    exact h
  have htrans : rldComp g g ≤ g := by
    rw [hsymm] at hcomp
    exact hcomp
  exact conj1 A δ g hF hC hrefl hsymm htrans hfcd

end OMA.P_opg_direct_proof_of_a_theorem_about_compact_funcoids

theorem OMA.solution : type_of% @OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids.main :=
  ⟨fun A δ g hF _ hC hrefl hsymm htrans hfcd =>
      OMA.P_opg_direct_proof_of_a_theorem_about_compact_funcoids.conj1 A δ g hF hC hrefl hsymm
        htrans hfcd,
    fun A δ g hF _ hC hR _ hfcd hcomp =>
      OMA.P_opg_direct_proof_of_a_theorem_about_compact_funcoids.conj2 A δ g hF hC hR hfcd hcomp⟩
