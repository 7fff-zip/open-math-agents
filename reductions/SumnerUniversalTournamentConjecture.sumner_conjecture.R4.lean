import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4 of Sumner's universal
tournament conjecture.
Credit: @Stefano299. The helper lemmas `embeds_of_le_subdigraph`, `isTournament_induce`,
`exists_orientedTree_of_acyclic`, `embeds_induced_forest_of_ih` and `embeds_rev` are copied from
@iskamag's merged reduction R1.

**Why a new root reduction.** R1 proves the conjecture by strong induction on `n`, but its open
core (R1.H3, then R1.H3.R1.H3, the only part of R1's tree still open) is stated without the
induction hypothesis, so no inductive argument can be used there. This reduction splits off
exactly that core and keeps the induction hypothesis (Sumner for every `m < n`) in it.

**H1 (everything outside the core, with the induction hypothesis).** Every case except the core
conditions of R1.H3.R1.H3 (`n ≥ 10`, no heart of order ≤ 4, `k ≥ 5` leaves, `n + 4 ≤ 3k`,
`n - k ≥ 5`, `G` 2-strong and not near-regular). This is already settled by merged work: R1's case
analysis (its non-2-strong case uses the induction hypothesis), the merged proofs of R1.H1, R1.H2,
R1.H3.R1.H1, R1.H3.R1.H2, and R1.H3.R1's heart-3 theorem. It is stated here because a root
reduction may only import the problem file.

**H2 (the open core, now with the induction hypothesis).** R1.H3.R1.H3 plus the induction
hypothesis, and only for tournaments without an absorbing or dominating set as below.

**Proved here, using the induction hypothesis (`embeds_of_absorbing_leaves`,
`embeds_of_dominating_leaves`).** Suppose the tree has `j ≥ 1` out-leaves (`j + 2 ≤ n`) and the
tournament has a set `Z` of `2j` vertices such that every vertex outside `Z` has at least `j`
out-neighbours in `Z`. Delete the `j` leaves and the `2j` vertices: by induction the rest of the
tree, on `n - j` vertices, embeds in the rest of the tournament, on `2(n - j) - 2` vertices. Every
parent of a deleted leaf lands outside `Z`, so it has `j` out-neighbours in `Z`, and the leaves
go there injectively (Hall). The dual holds for in-leaves and in-neighbours. For `j = 1`: a tree
with an out-leaf embeds in any tournament with a pair `{x, y}` such that every other vertex beats
`x` or `y`.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        ¬ (10 ≤ n ∧
        (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
          (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
          ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
            (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
            (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
            (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) ∧
        4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) ∧
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2)) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) →
        (¬ ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) →
        Embeds D G

lemma adj_ne_of_isOrientation {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (h : D.Adj u v) : u ≠ v :=
  T.ne_of_adj (hO.1 u v h)

lemma embeds_of_le_subdigraph {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D1 D2 : Digraph W} {G : Digraph V} (hle : ∀ u v, D1.Adj u v → D2.Adj u v)
    (hemb : Embeds D2 G) : Embeds D1 G := by
  obtain ⟨f, hf⟩ := hemb
  exact ⟨⟨f.toFun, fun h => f.map_adj' (hle _ _ h)⟩, hf⟩

lemma isTournament_induce {V : Type*} {G : Digraph V} (hG : G.IsTournament) (S : Finset V) :
    (⟨fun u v : S => G.Adj u.1 v.1⟩ : Digraph S).IsTournament :=
  ⟨fun u => hG.1 u.1, fun u v huv => hG.2 u.1 v.1 (fun h => huv (Subtype.ext h))⟩

lemma exists_orientedTree_of_acyclic {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) {H : SimpleGraph W} (hH : H.IsAcyclic) (hO : D.IsOrientation H) :
    ∃ D' : Digraph W, (∀ u v, D.Adj u v → D'.Adj u v) ∧ IsOrientedTree D' := by
  classical
  have htop : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
  obtain ⟨F, hHF, _, hFtree⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  let e := Fintype.equivFin W
  let D' : Digraph W := ⟨fun u v =>
    if H.Adj u v then D.Adj u v
    else F.Adj u v ∧ (e u).val < (e v).val⟩
  refine ⟨D', ?_, F, hFtree, ?_, ?_⟩
  · intro u v huv
    have hHuv : H.Adj u v := hO.1 u v huv
    simp [D', hHuv, huv]
  · intro u v huv
    dsimp [D'] at huv
    split_ifs at huv with hHuv
    · exact hHF hHuv
    · exact huv.1
  · intro u v hFuv
    dsimp [D']
    by_cases hHuv : H.Adj u v
    · have hHvu : H.Adj v u := hHuv.symm
      simp only [hHuv, hHvu, ↓reduceIte]
      exact hO.2 u v hHuv
    · have hHvu : ¬ H.Adj v u := fun h => hHuv h.symm
      have hFvu : F.Adj v u := hFuv.symm
      have hne : u ≠ v := F.ne_of_adj hFuv
      have hne' : (e u).val ≠ (e v).val := fun h => hne (e.injective (Fin.ext h))
      simp only [hHuv, hHvu, ↓reduceIte, hFuv, hFvu, true_and]
      omega

lemma embeds_induced_forest_of_ih {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} (hD : IsOrientedTree D)
    {A : Finset W} (hA_pos : 1 ≤ A.card) (hA_lt : A.card < n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsTournament)
    {U : Finset V} (hU_pos : 1 ≤ U.card) (hU_ge : 2 * A.card - 2 ≤ U.card) :
    Embeds (⟨fun x y : A => D.Adj x.1 y.1⟩ : Digraph A)
           (⟨fun x y : U => G.Adj x.1 y.1⟩ : Digraph U) := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  by_cases hA1 : A.card = 1
  · obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    refine ⟨⟨fun _ => ⟨u0, hu0⟩, ?_⟩, ?_⟩
    · intro x y hxy
      have hne : x.1 ≠ y.1 := adj_ne_of_isOrientation hO hxy
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hA1
      have hx : x.1 = w0 := by simpa [hw0] using x.2
      have hy : y.1 = w0 := by simpa [hw0] using y.2
      exact absurd (hx.trans hy.symm) hne
    · intro x y _
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hA1
      exact Subtype.ext (by
        have hx : x.1 = w0 := by simpa [hw0] using x.2
        have hy : y.1 = w0 := by simpa [hw0] using y.2
        exact hx.trans hy.symm)
  · have hA2 : 2 ≤ A.card := by omega
    have hAne : Nonempty A := (Finset.card_pos.mp (by omega)).to_subtype
    let DA : Digraph A := ⟨fun x y => D.Adj x.1 y.1⟩
    let TA : SimpleGraph A := T.induce (A : Set W)
    have hTA : TA.IsAcyclic := hT.isAcyclic.induce _
    have hOA : DA.IsOrientation TA := ⟨fun x y h => hO.1 x.1 y.1 h, fun x y h => hO.2 x.1 y.1 h⟩
    obtain ⟨DA', hle, hDA'_tree⟩ := exists_orientedTree_of_acyclic DA hTA hOA
    obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU_ge
    let GU' : Digraph U' := ⟨fun x y => G.Adj x.1 y.1⟩
    have hGU' : GU'.IsTournament := isTournament_induce hG U'
    have hcardA : Fintype.card A = A.card := Fintype.card_coe A
    have hcardU' : Fintype.card U' = 2 * A.card - 2 := by rw [Fintype.card_coe, hU'card]
    have hemb' : Embeds DA' GU' := ih A.card hA2 hA_lt DA' hcardA hDA'_tree GU' hcardU' hGU'
    have hembA : Embeds DA GU' := embeds_of_le_subdigraph hle hemb'
    obtain ⟨f, hf⟩ := hembA
    refine ⟨⟨fun x => ⟨(f x).1, hU'sub (f x).2⟩, fun h => f.map_adj' h⟩, ?_⟩
    intro x y hxy
    have hval : (f x).1 = (f y).1 := congrArg (fun z : U => z.1) hxy
    exact hf (Subtype.ext hval)

lemma embeds_rev {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (h : Embeds (⟨fun u v => D.Adj v u⟩ : Digraph W) (⟨fun u v => G.Adj v u⟩ : Digraph V)) :
    Embeds D G := by
  obtain ⟨f, hfinj⟩ := h
  exact ⟨⟨f, fun huv => f.map_adj' huv⟩, hfinj⟩

/-- **Leaf absorption (uses the induction hypothesis).** Let `L` be a set of `j ≥ 1` out-leaves of
an oriented tree on `n ≥ j + 2` vertices, and `Z` a set of `2j` tournament vertices such that every
vertex outside `Z` has at least `j` out-neighbours in `Z`. Embed the forest `D - L` in the
tournament `G - Z` (it has `2(n - j) - 2` vertices) by the induction hypothesis, then send the
leaves of `L` injectively into `Z`: every image of a parent has `j = |L|` out-neighbours there. -/
lemma embeds_of_absorbing_leaves {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (j : ℕ) (hj1 : 0 < j) (hjn : j + 2 ≤ n)
    (L : Finset W) (hL : L.card = j)
    (hLin : ∀ l ∈ L, #{z | D.Adj z l} = 1) (hLout : ∀ l ∈ L, ∀ z, ¬ D.Adj l z)
    (Z : Finset V) (hZ : Z.card = 2 * j)
    (habs : ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}) : Embeds D G := by
  classical
  let A : Finset W := Lᶜ
  let U : Finset V := Zᶜ
  have hAcard : A.card = n - j := by simp only [A, card_compl, hW, hL]
  have hUcard : U.card = 2 * n - 2 - 2 * j := by simp only [U, card_compl, hV, hZ]
  obtain ⟨f, hf⟩ := embeds_induced_forest_of_ih ih hD (A := A) (by omega) (by omega) hG
    (U := U) (by omega) (by omega)
  have hpar : ∀ l : L, ∃ p : W, D.Adj p l.1 := by
    intro l
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [hLin l.1 l.2]; exact Nat.one_pos :
      0 < #{z | D.Adj z l.1})
    exact ⟨p, (mem_filter.mp hp).2⟩
  choose par hpar using hpar
  have hparA : ∀ l : L, par l ∈ A := fun l =>
    mem_compl.mpr (fun h => hLout _ h l.1 (hpar l))
  have hpar_uniq : ∀ l : L, ∀ z, D.Adj z l.1 → z = par l := by
    intro l z hz
    obtain ⟨a, ha⟩ := card_eq_one.mp (hLin l.1 l.2)
    have h1 : z ∈ ({a} : Finset W) := ha ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    have h2 : par l ∈ ({a} : Finset W) := ha ▸ mem_filter.mpr ⟨mem_univ _, hpar l⟩
    rw [mem_singleton] at h1 h2
    rw [h1, h2]
  let img : L → V := fun l => (f ⟨par l, hparA l⟩).1
  have himgZ : ∀ l, img l ∉ Z := fun l => mem_compl.mp (f ⟨par l, hparA l⟩).2
  let t : L → Finset V := fun l => Z.filter (fun z => G.Adj (img l) z)
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    · have h1 : s.card ≤ j := by
        have := card_le_univ s
        rwa [Fintype.card_coe, hL] at this
      have h2 := card_le_card (subset_biUnion_of_mem t hl)
      have h3 := habs _ (himgZ l)
      change j ≤ (t l).card at h3
      omega)
  have hgZ : ∀ l, g l ∈ Z := fun l => (mem_filter.mp (hg_mem l)).1
  have hgAdj : ∀ l, G.Adj (img l) (g l) := fun l => (mem_filter.mp (hg_mem l)).2
  let φ : W → V := fun w => if hw : w ∈ L then g ⟨w, hw⟩ else (f ⟨w, mem_compl.mpr hw⟩).1
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ L
    · exact absurd hxy (hLout x hx y)
    by_cases hy : y ∈ L
    · have hxp : x = par ⟨y, hy⟩ := hpar_uniq ⟨y, hy⟩ x hxy
      have e1 : φ x = img ⟨y, hy⟩ := by
        simp only [φ, hx, dif_neg, not_false_eq_true, img]
        subst hxp
        rfl
      have e2 : φ y = g ⟨y, hy⟩ := by simp only [φ, hy, dif_pos]
      show G.Adj (φ x) (φ y)
      rw [e1, e2]
      exact hgAdj _
    · show G.Adj (φ x) (φ y)
      simp only [φ, hx, hy, dif_neg, not_false_eq_true]
      exact f.map_adj' (u := ⟨x, mem_compl.mpr hx⟩) (v := ⟨y, mem_compl.mpr hy⟩) hxy
  · intro x y hxy
    change φ x = φ y at hxy
    have hfU : ∀ w (hw : w ∉ L), φ w = (f ⟨w, mem_compl.mpr hw⟩).1 := by
      intro w hw; simp only [φ, hw, dif_neg, not_false_eq_true]
    have hgL : ∀ w (hw : w ∈ L), φ w = g ⟨w, hw⟩ := by
      intro w hw; simp only [φ, hw, dif_pos]
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · rw [hgL x hx, hgL y hy] at hxy
      exact congrArg Subtype.val (hg_inj hxy)
    · rw [hgL x hx, hfU y hy] at hxy
      exact absurd (hxy ▸ hgZ _) (mem_compl.mp (f ⟨y, mem_compl.mpr hy⟩).2)
    · rw [hfU x hx, hgL y hy] at hxy
      exact absurd (hxy ▸ hgZ _) (mem_compl.mp (f ⟨x, mem_compl.mpr hx⟩).2)
    · rw [hfU x hx, hfU y hy] at hxy
      exact congrArg Subtype.val (hf (Subtype.ext hxy))

/-- The dual of `embeds_of_absorbing_leaves`: `j` in-leaves and a set `Z` of `2j` vertices such
that every vertex outside `Z` has at least `j` in-neighbours in `Z` (reverse every arc). -/
lemma embeds_of_dominating_leaves {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (j : ℕ) (hj1 : 0 < j) (hjn : j + 2 ≤ n)
    (L : Finset W) (hL : L.card = j)
    (hLout : ∀ l ∈ L, #{z | D.Adj l z} = 1) (hLin : ∀ l ∈ L, ∀ z, ¬ D.Adj z l)
    (Z : Finset V) (hZ : Z.card = 2 * j)
    (hdom : ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}) : Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  let Dr : Digraph W := ⟨fun u v => D.Adj v u⟩
  let Gr : Digraph V := ⟨fun u v => G.Adj v u⟩
  letI : DecidableRel Dr.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  letI : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  apply embeds_rev
  exact embeds_of_absorbing_leaves ih Dr hW
    ⟨T, hT, ⟨fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩⟩ Gr hV
    ⟨hG.1, fun u v h => hG.2 v u h.symm⟩ j hj1 hjn L hL
    (fun l hl => by convert hLout l hl using 2) hLin Z hZ
    (fun w hw => by convert hdom w hw using 2)

theorem main : H1 → H2 → type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  intro hH1 hH2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn W _ _ D _ hW hD V _ _ G _ hV hG
    by_cases hc : (10 ≤ n ∧
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, #{z | D.Adj z x} = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → #{z | D.Adj y z} = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) ∧
      4 < #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
      n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
      5 ≤ n - #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} ∧
      (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
        (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) ∧
      (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2))
    · obtain ⟨hn10, hH4D, hk5, h3k, hInt5, h2S, hNonNR⟩ := hc
      by_cases hAbs : ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj z w} = 1 ∧ ∀ z, ¬ D.Adj w z} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj w z}
      · obtain ⟨j, Z, hj, hjn, hZ, hjL, habs⟩ := hAbs
        obtain ⟨L, hLsub, hL⟩ := Finset.exists_subset_card_eq hjL
        exact embeds_of_absorbing_leaves (fun m hm2 hmn => ih m hmn hm2) D hW hD G hV hG j hj hjn
          L hL (fun l hl => (mem_filter.mp (hLsub hl)).2.1)
          (fun l hl => (mem_filter.mp (hLsub hl)).2.2) Z hZ habs
      by_cases hDom : ∃ j : ℕ, ∃ Z : Finset V, 0 < j ∧ j + 2 ≤ n ∧ #Z = 2 * j ∧
          j ≤ #{w | #{z | D.Adj w z} = 1 ∧ ∀ z, ¬ D.Adj z w} ∧ ∀ w ∉ Z, j ≤ #{z ∈ Z | G.Adj z w}
      · obtain ⟨j, Z, hj, hjn, hZ, hjL, hdom⟩ := hDom
        obtain ⟨L, hLsub, hL⟩ := Finset.exists_subset_card_eq hjL
        exact embeds_of_dominating_leaves (fun m hm2 hmn => ih m hmn hm2) D hW hD G hV hG j hj hjn
          L hL (fun l hl => (mem_filter.mp (hLsub hl)).2.1)
          (fun l hl => (mem_filter.mp (hLsub hl)).2.2) Z hZ hdom
      exact hH2 n hn10 (fun m hm2 hmn => ih m hmn hm2) D hW hD hH4D hk5 h3k hInt5 G hV hG h2S
        hNonNR hAbs hDom
    · exact hH1 n hn (fun m hm2 hmn => ih m hmn hm2) D hW hD G hV hG hc

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
