import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
Reduction of the remaining Sumner step by comparing the number of exceptional
tournament vertices with the number of tree leaves. The branch with fewer
exceptional vertices is proved below by rooted embedding and Hall matching.
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1

open SimpleGraph Digraph SumnerUniversalTournamentConjecture

def H1 : Prop :=
  ∀ (n : ℕ) {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
    Fintype.card W = n → IsOrientedTree D →
    let L := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    2 ≤ n - L.card →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * n - 2 → G.IsTournament →
      let B := Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
      B.card < L.card → Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ (u : Fin 4 → W), Function.Injective u ∧
        (∀ i : Fin 4, i.val ≠ 0 → ∃ j : Fin 4, j.val < i.val ∧ (D.Adj (u j) (u i) ∨ D.Adj (u i) (u j))) ∧
        ∃ A : Finset W, (∀ i : Fin 4, u i ∉ A) ∧
          (∀ x ∈ A, (Finset.univ.filter (fun z : W => D.Adj z x)).card = 1) ∧
          (∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A →
            (Finset.univ.filter (fun z : W => D.Adj y z)).card = 1) ∧
          (∀ x ∈ A, ∀ y : W, (∀ i : Fin 4, y ≠ u i) → y ∉ A → ¬ D.Adj x y ∧ ¬ D.Adj y x)) →
      let L := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1 ∧
          (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2) →
        let B := Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
        L.card ≤ B.card → Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1.H3 := by
  intro h1 h2 n hn W _ _ D _ hW hT hcore hk h3k hi V _ _ G _ hV hG hstrong hnr
  let L := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let B := Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1)
  by_cases h : B.card < L.card
  · exact h1 n D hW hT (by omega) G hV hG h
  · exact h2 n hn D hW hT hcore hk h3k hi G hV hG hstrong hnr (Nat.le_of_not_gt h)

-- The rooted greedy embedding lemma comes from iskamag, PR 1552.
private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

private lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

-- Every oriented tree on m vertices (1 <= m <= d + 1) embeds into any irreflexive digraph G
-- with min(outdeg, indeg) >= d, sending a prescribed root r to ANY prescribed vertex v0!
private lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · -- Base case: |W| = 1, every vertex equals r!
      subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w
        by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · -- Inductive step: |W| = m' + 1 >= 2. Pick a leaf l != r!
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      -- Unique neighbor p of l in T
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      -- Remove l: T' = T.induce {l}ᶜ is a tree on m' vertices containing r and p!
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l)) ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      -- Choose image z of l in N+(f' p) \ img or N-(f' p) \ img!
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal
          have hbp : b = p := hl_uniq b (hO.1 a b hab)
          subst hbp
          simp only [f, hbl, ↓reduceDIte]
          exact hz_in hab
        · subst hbl
          have hap : a = p := hl_uniq a (hO.1 a b hab).symm
          subst hap
          simp only [f, hal, ↓reduceDIte]
          exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]
          exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]
        exact hf'_r

private theorem degree_sum {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (v : V) :
    (Finset.univ.filter (G.Adj v)).card + (Finset.univ.filter (fun u => G.Adj u v)).card = Fintype.card V - 1 := by
  have hdisj : Disjoint (Finset.univ.filter (G.Adj v))
      (Finset.univ.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hv =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hunion : Finset.univ.filter (G.Adj v) ∪
      Finset.univ.filter (fun u => G.Adj u v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact (ne_of_adj_tourn hG h).symm
      · exact ne_of_adj_tourn hG h
    · intro h
      exact adj_or_rev_tourn hG h.symm
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hc
  exact hc

section Tree

variable {W : Type} [Fintype W] [DecidableEq W]
variable (T : SimpleGraph W) [DecidableRel T.Adj]


private theorem degree_ge_two {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

private theorem unique_neighbor {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) → ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h
          apply hno
          subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1
        omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

private theorem core_isTree (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W))) :
    (T.induce (({w : W | T.degree w ≠ 1} : Set W))).IsTree := by
  have hpre : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private theorem path_of_adjacent_leaves {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

private theorem no_adjacent_leaves (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W)))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

private theorem leaf_parent_exists (hT : T.IsTree) (hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W))) (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) := fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

private theorem distinct_leaf_parents (hT : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).IsTree)
    (hsmall : 1 < Fintype.card (({w : W | T.degree w ≠ 1} : Set W)))
    (parent : ({w : W | T.degree w = 1} : Set W) → ({w : W | T.degree w ≠ 1} : Set W)) (hp : ∀ a, T.Adj a.val (parent a).val) :
    ∃ a b : ({w : W | T.degree w = 1} : Set W), parent a ≠ parent b := by
  classical
  have : Nontrivial (({w : W | T.degree w ≠ 1} : Set W)) := Fintype.one_lt_card_iff_nontrivial.mp hsmall
  obtain ⟨p, q, hpq, hdp, hdq⟩ := hT.exists_ne_and_degree_eq_one
  have hasLeaf (v : ({w : W | T.degree w ≠ 1} : Set W)) (hv : (T.induce (({w : W | T.degree w ≠ 1} : Set W))).degree v = 1) :
      ∃ a : ({w : W | T.degree w = 1} : Set W), parent a = v := by
    by_contra! h
    have hs : T.neighborSet v.val ⊆ ({w : W | T.degree w ≠ 1} : Set W) := by
      intro w hw
      show T.degree w ≠ 1
      intro hleaf
      let a : ({w : W | T.degree w = 1} : Set W) := ⟨w, hleaf⟩
      have e := unique_neighbor T hleaf (T.adj_symm hw) (hp a)
      exact h a (Subtype.ext e.symm)
    have he := SimpleGraph.degree_induce_of_neighborSet_subset hs
    exact v.property (he.symm.trans hv)
  obtain ⟨a, ha⟩ := hasLeaf p hdp
  obtain ⟨b, hb⟩ := hasLeaf q hdq
  exact ⟨a, b, fun h => hpq (ha.symm.trans (h.trans hb))⟩

end Tree


private theorem match_leaves {L V : Type} [Fintype L] [DecidableEq V]
    (used : Finset V) (raw : L → Finset V) (pivot : L → V)
    (hp : ∀ l, pivot l ∈ used ∧ pivot l ∉ raw l)
    (hdeg : ∀ l, used.card + Fintype.card L ≤ (raw l).card + 2)
    (hstrong : ∃ l, used.card + Fintype.card L ≤ (raw l).card + 1 ∨
      ∃ v ∈ used, v ≠ pivot l ∧ v ∉ raw l) :
    ∃ f : L → V, Function.Injective f ∧ ∀ l, f l ∈ raw l ∧ f l ∉ used := by
  classical
  let choices (l : L) := raw l \ used
  have hdecomp (l : L) : (choices l).card + (raw l ∩ used).card = (raw l).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hsub (l : L) : raw l ∩ used ⊆ used.erase (pivot l) :=
    fun v hv => Finset.mem_erase.mpr ⟨fun h => (hp l).2
      (h ▸ (Finset.mem_inter.mp hv).1), (Finset.mem_inter.mp hv).2⟩
  have hinter (l : L) : (raw l ∩ used).card + 1 ≤ used.card := by
    have h := Finset.card_le_card (hsub l)
    rw [Finset.card_erase_of_mem (hp l).1] at h
    have := Finset.card_pos.mpr ⟨_, (hp l).1⟩
    omega
  have hroom (l : L) : Fintype.card L - 1 ≤ (choices l).card := by
    have h := hdecomp l
    have := hinter l
    have := hdeg l
    omega
  obtain ⟨l, h⟩ := hstrong
  have hfull : Fintype.card L ≤ (choices l).card := by
    have h1 := hdecomp l
    have h2 := hinter l
    have h3 := hdeg l
    rcases h with h | ⟨v, hv, hne, hnot⟩
    · omega
    · have hv' : v ∈ used.erase (pivot l) := Finset.mem_erase.mpr ⟨hne, hv⟩
      have hsub' : raw l ∩ used ⊆ (used.erase (pivot l)).erase v :=
        fun x hx => Finset.mem_erase.mpr ⟨fun he => hnot
          (he ▸ (Finset.mem_inter.mp hx).1), hsub l hx⟩
      have h' := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem (hp l).1] at h'
      have hpos := Finset.card_pos.mpr ⟨_, hv'⟩
      rw [Finset.card_erase_of_mem (hp l).1] at hpos
      omega
  have sub_union {s : Finset L} {a : L} (ha : a ∈ s) : choices a ⊆ s.biUnion choices :=
    fun v hv => Finset.mem_biUnion.mpr ⟨a, ha, hv⟩
  have hh : ∀ s : Finset L, s.card ≤ (s.biUnion choices).card := by
    intro s
    by_cases hs : s.Nonempty
    · have hcard := Finset.card_le_univ s
      by_cases hlt : s.card < Fintype.card L
      · obtain ⟨a, ha⟩ := hs
        exact (show s.card ≤ Fintype.card L - 1 by omega).trans
          ((hroom a).trans (Finset.card_le_card (sub_union ha)))
      · have eq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using not_lt.mp hlt)
        exact hcard.trans (hfull.trans (Finset.card_le_card
          (sub_union (eq.symm ▸ Finset.mem_univ l))))
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hh
  exact ⟨f, hf, fun a => Finset.mem_sdiff.mp (hm a)⟩


private theorem restricted_degree {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset V) (Q : V → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card - B.card ≤
      (Finset.univ.filter (fun u : (Finset.univ \ B : Finset V) => Q u.val)).card := by
  let i : (Finset.univ \ B : Finset V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have h : (Finset.univ.filter (fun u : (Finset.univ \ B : Finset V) => Q u.val)).map i =
      (Finset.univ.filter Q) \ B := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2⟩, (Finset.mem_sdiff.mp u.property).2⟩
    · intro hv
      obtain ⟨hQ, hvB⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_map.mpr ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩, rfl⟩
  rw [← Finset.card_map i, h]
  exact Finset.le_card_sdiff _ _

/-- An oriented tree with at least two non-leaves embeds whenever the
tournament has fewer exceptional vertices than the tree has leaves. -/
private theorem embeds_of_few_exceptions {n : ℕ} {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (D : Digraph W) [DecidableRel D.Adj]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = n) (hm : 1 < Fintype.card (({w : W | T.degree w ≠ 1} : Set W)))
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (hV : Fintype.card V = 2 * n - 2) (hB : ((Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))).card < Fintype.card (({w : W | T.degree w = 1} : Set W))) :
    Embeds D G := by
  classical
  let B := (Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))
  let host := (Finset.univ \ B : Finset V)
  let m := Fintype.card (({w : W | T.degree w ≠ 1} : Set W))
  let k := Fintype.card (({w : W | T.degree w = 1} : Set W))
  have htotal : m + k = n := by
    have h := Fintype.card_subtype_compl (fun w : W => T.degree w = 1)
    change m = Fintype.card W - k at h
    have hk := Fintype.card_le_of_injective (fun l : ({w : W | T.degree w = 1} : Set W) => l.val) Subtype.val_injective
    change k ≤ Fintype.card W at hk
    omega
  have hm' : 1 < m := hm
  have hb' : B.card < k := hB
  have hc : Nonempty (({w : W | T.degree w ≠ 1} : Set W)) := Fintype.card_pos_iff.mp (by omega)
  have hTc := core_isTree T hT hc
  choose parent hparent using leaf_parent_exists T hT hc
  let outD (v : V) := (Finset.univ.filter (G.Adj v)).card
  let inD (v : V) := (Finset.univ.filter (fun u => G.Adj u v)).card
  have scores (v : V) : outD v + inD v = 2 * n - 3 := by
    have h := degree_sum hG v
    change outD v + inD v = Fintype.card V - 1 at h
    omega
  have normal (v : host) : outD v.val = n - 2 ∨ outD v.val = n - 1 := by
    have h := (Finset.mem_sdiff.mp v.property).2
    by_contra! h'
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have hmin (v : host) : n - 2 ≤ outD v.val ∧ n - 2 ≤ inD v.val := by
    have h := scores v.val
    rcases normal v with he | he <;> omega
  have hsize : host.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (Finset.univ \ B : Finset V).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hV]
    omega
  obtain ⟨v₀, hv₀⟩ := hsize
  let v0 : host := ⟨v₀, hv₀⟩
  let isOut (l : ({w : W | T.degree w = 1} : Set W)) := D.Adj (parent l).val l.val
  let rawAt (l : ({w : W | T.degree w = 1} : Set W)) (v : V) : Finset V :=
    if isOut l then Finset.univ.filter (G.Adj v)
    else Finset.univ.filter (fun u => G.Adj u v)
  have minRaw (l : ({w : W | T.degree w = 1} : Set W)) (v : host) : n - 2 ≤ (rawAt l v.val).card := by
    by_cases h : isOut l
    · simpa [rawAt, h, outD] using (hmin v).1
    · simpa [rawAt, h, inD] using (hmin v).2
  obtain ⟨r, hroot⟩ : ∃ r : ({w : W | T.degree w ≠ 1} : Set W),
      (∃ l, n - 1 ≤ (rawAt l v0.val).card) →
        ∃ l, parent l = r ∧ n - 1 ≤ (rawAt l v0.val).card := by
    by_cases h : ∃ l, n - 1 ≤ (rawAt l v0.val).card
    · obtain ⟨l, hl⟩ := h
      exact ⟨parent l, fun _ => ⟨l, rfl, hl⟩⟩
    · exact ⟨Classical.choice hc, fun hl => (h hl).elim⟩
  let Dc : Digraph (({w : W | T.degree w ≠ 1} : Set W)) := ⟨fun u v => D.Adj u.val v.val⟩
  let Gc : Digraph host := ⟨fun u v => G.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc := ⟨T.induce (({w : W | T.degree w ≠ 1} : Set W)), hTc,
    fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hsmall (v : host) :
      n - 2 - B.card ≤ (Finset.univ.filter (Gc.Adj v)).card ∧
      n - 2 - B.card ≤ (Finset.univ.filter (fun u => Gc.Adj u v)).card := by
    have ho := restricted_degree B (G.Adj v.val)
    have hi := restricted_degree B (fun u => G.Adj u v.val)
    have hmin' := hmin v
    exact ⟨Nat.le_trans (Nat.sub_le_sub_right hmin'.1 _) ho,
      Nat.le_trans (Nat.sub_le_sub_right hmin'.2 _) hi⟩
  obtain ⟨f, hf, hr⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc rfl hDc r
    Gc (fun v => hG.1 v.val) (n - 2 - B.card) (by omega) hsmall v0
  let fc (w : ({w : W | T.degree w ≠ 1} : Set W)) : V := (f w).val
  have hfc : Function.Injective fc := fun _ _ e => hf (Subtype.ext e)
  let used : Finset V := Finset.univ.image fc
  let pivot (l : ({w : W | T.degree w = 1} : Set W)) := fc (parent l)
  let raw (l : ({w : W | T.degree w = 1} : Set W)) := rawAt l (pivot l)
  have hused : used.card = m := by
    dsimp only [used]
    rw [Finset.card_image_of_injective _ hfc, Finset.card_univ]
  have usedMem (w : ({w : W | T.degree w ≠ 1} : Set W)) : fc w ∈ used :=
    Finset.mem_image_of_mem fc (Finset.mem_univ w)
  have hpivot (l : ({w : W | T.degree w = 1} : Set W)) : pivot l ∈ used ∧ pivot l ∉ raw l := by
    refine ⟨usedMem (parent l), ?_⟩
    by_cases h : isOut l <;> simp [raw, rawAt, h, hG.1]
  have hdeg (l : ({w : W | T.degree w = 1} : Set W)) : used.card + Fintype.card (({w : W | T.degree w = 1} : Set W)) ≤ (raw l).card + 2 := by
    have h := minRaw l (f (parent l))
    change n - 2 ≤ (raw l).card at h
    rw [hused]; change m + k ≤ (raw l).card + 2; omega
  have hstrong : ∃ l, used.card + Fintype.card (({w : W | T.degree w = 1} : Set W)) ≤ (raw l).card + 1 ∨
      ∃ v ∈ used, v ≠ pivot l ∧ v ∉ raw l := by
    by_cases hm : ∃ l, n - 1 ≤ (rawAt l v0.val).card
    · obtain ⟨l, hl, hd⟩ := hroot hm
      have he : pivot l = v0.val := by
        change (f (parent l)).val = v0.val
        rw [hl, hr]
      refine ⟨l, Or.inl ?_⟩
      rw [hused]
      change m + k ≤ (rawAt l (pivot l)).card + 1
      rw [he]
      omega
    · obtain ⟨l, j, hlj⟩ := distinct_leaf_parents T hTc hm' parent hparent
      have hv : pivot l ≠ pivot j := fun he => hlj (hfc he)
      have he : isOut l ↔ isOut j := by
        have hNo (u : ({w : W | T.degree w = 1} : Set W)) := not_exists.mp hm u
        by_cases hh : outD v0.val = n - 1
        · have hdir (u : ({w : W | T.degree w = 1} : Set W)) : ¬isOut u := by
            intro hu
            have e : (rawAt u v0.val).card = n - 1 := by simpa [rawAt, hu, outD] using hh
            exact (hNo u) e.ge
          exact iff_of_false (hdir l) (hdir j)
        · have hin : inD v0.val = n - 1 := by
            have hs := scores v0.val
            rcases normal v0 with h | h <;> omega
          have hdir (u : ({w : W | T.degree w = 1} : Set W)) : isOut u := by
            by_contra hu
            have e : (rawAt u v0.val).card = n - 1 := by simpa [rawAt, hu, inD] using hin
            exact (hNo u) e.ge
          exact iff_of_true (hdir l) (hdir j)
      rcases adj_or_rev_tourn hG hv with hjl | hlj'
      · by_cases ho : isOut l
        · have hoj := he.mp ho
          exact ⟨j, Or.inr ⟨pivot l, (hpivot l).1, hv, by
            simpa [raw, rawAt, hoj] using not_adj_rev_tourn hG hjl⟩⟩
        · exact ⟨l, Or.inr ⟨pivot j, (hpivot j).1, hv.symm, by
            simpa [raw, rawAt, ho] using not_adj_rev_tourn hG hjl⟩⟩
      · by_cases ho : isOut j
        · have hol := he.mpr ho
          exact ⟨l, Or.inr ⟨pivot j, (hpivot j).1, hv.symm, by
            simpa [raw, rawAt, hol] using not_adj_rev_tourn hG hlj'⟩⟩
        · exact ⟨j, Or.inr ⟨pivot l, (hpivot l).1, hv, by
            simpa [raw, rawAt, ho] using not_adj_rev_tourn hG hlj'⟩⟩
  obtain ⟨gL, hgL, hplaces⟩ := match_leaves used raw pivot hpivot hdeg hstrong
  have gOut (l : ({w : W | T.degree w = 1} : Set W)) (h : isOut l) : G.Adj (pivot l) (gL l) := by
    have hv := (hplaces l).1
    simpa [raw, rawAt, h] using hv
  have gIn (l : ({w : W | T.degree w = 1} : Set W)) (h : D.Adj l.val (parent l).val) : G.Adj (gL l) (pivot l) := by
    have hn : ¬isOut l := (hO.2 _ _ (hparent l)).mp h
    have hv := (hplaces l).1
    simpa [raw, rawAt, hn] using hv
  let g (w : W) : V := if h : T.degree w = 1 then gL ⟨w, h⟩ else fc ⟨w, h⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y h
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ h)).elim
    · let l : ({w : W | T.degree w = 1} : Set W) := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ h) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ h
      simp only [g, hx, hy, dif_pos, e']
      exact gIn l h'
    · let l : ({w : W | T.degree w = 1} : Set W) := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ h).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by
        change D.Adj (parent l).val y
        rwa [← e]
      simp only [g, hx, hy, dif_pos, e']
      exact gOut l h'
    · simp only [g, hx, hy]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) h
  · intro x y h
    change g x = g y at h
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, dif_pos] at h
      exact congrArg Subtype.val (hgL h)
    · simp only [g, hx, hy, dif_pos] at h
      exact ((hplaces ⟨x, hx⟩).2 (h.symm ▸ usedMem ⟨y, hy⟩)).elim
    · simp only [g, hx, hy, dif_pos] at h
      exact ((hplaces ⟨y, hy⟩).2 (h ▸ usedMem ⟨x, hx⟩)).elim
    · simp only [g, hx, hy] at h
      exact congrArg Subtype.val (hfc h)

theorem few_branch : H1 := by
  intro n W _ _ D _ hW hT L hi V _ _ G _ hV hG B hb
  classical
  obtain ⟨T, hT, hO⟩ := hT
  have hdeg (w : W) : T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  have hleaves : Fintype.card {w : W // T.degree w = 1} =
      (Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card := by
    rw [Fintype.card_subtype]
    simp only [hdeg]
  have hcore : 1 < Fintype.card {w : W // T.degree w ≠ 1} := by
    rw [Fintype.card_subtype_compl, hW, hleaves]
    change 1 < n - L.card
    exact (show 1 < 2 by decide).trans_le hi
  have hbad : ((Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 2 ∧
      (Finset.univ.filter (fun u : V => G.Adj v u)).card ≠ n - 1))).card < Fintype.card {w : W // T.degree w = 1} := by
    rw [hleaves]
    exact hb
  exact embeds_of_few_exceptions D T hT hO hW hcore G hG hV hbad

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1
