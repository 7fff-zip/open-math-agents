import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Admissible paths in rooted 2-connected graphs (Dean conjecture reduction step H2)

We prove `OMA.R_Arxiv_2605_02731_dean_conjecture_R1.H2` by formalizing Theorem 3 of
Chiba, Ota, and Yamashita (2023), Minimum degree conditions for the existence of a
sequence of cycles whose lengths differ by one or two, J. Graph Theory 103(2):340-358,
and applying it with `m = k - 1`.

## Proof outline
- **Section 1-3**: Graph contractions, vertex additions, block-chain decompositions,
  a connected-graph trichotomy, and optimal cores of types 1, 2, 3 (Facts 1-3, Remark 1).
- **Section 4**: Strong induction on `|V(G)| + |E(G)|`: Claims 1-2 reduce a minimal
  counterexample to a 2-connected graph with `{x, y, z}` independent; Claims 3-7
  (Cases 1.1-1.3) rule out the singleton component `C = {y}`.
- **Section 5**: Claims 8-12 establish feasible blocks and rule out core types 1 and 2;
  Claims 13-16 show `l = 1`, `3 <= m`, non-2-connectedness of `C`, and derive the
  final degree contradiction on the penultimate cut-vertex of the `(z, y)` block-chain.
- **Section 6**: Assemble `COY.coy_main` and deduce `OMA.solution`.
-/


namespace COY

open SimpleGraph

/-! ### Section 1: Core definitions and basic graph/walk/connectivity lemmas -/

def twoConn {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, (G.induce {w | w ≠ v}).Connected

def addEdge {V : Type} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  symm := ⟨fun a b h => by
    rcases h with h | ⟨hxy, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hxy, by tauto⟩⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨hxy, h⟩
    · exact G.loopless.irrefl a h
    · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hxy (h₁.symm.trans h₂)
      · exact hxy (h₂.symm.trans h₁)⟩

def delEdge {V : Type} (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def PathOfLength {V : Type} (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n

/-- `m` admissible `(x, y)`-paths in `G`: lengths `a, a+s, ..., a+s*(m-1)` with `a ≥ 2`, `s ∈ {1, 2}`. -/
def HasAdmPaths {V : Type} (G : SimpleGraph V) (x y : V) (m : ℕ) : Prop :=
  ∃ a s : ℕ, 2 ≤ a ∧ (s = 1 ∨ s = 2) ∧ ∀ i < m, PathOfLength G x y (a + s * i)

lemma HasAdmPaths.symm {V : Type} {G : SimpleGraph V} {x y : V} {m : ℕ}
    (h : HasAdmPaths G x y m) : HasAdmPaths G y x m := by
  obtain ⟨a, s, ha, hs, hp⟩ := h
  refine ⟨a, s, ha, hs, fun i hi => ?_⟩
  obtain ⟨p, hpi, hlen⟩ := hp i hi
  exact ⟨p.reverse, hpi.reverse, by simpa using hlen⟩

lemma PathOfLength.mono {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) {x y : V} {n : ℕ}
    (h : PathOfLength G x y n) : PathOfLength H x y n := by
  obtain ⟨p, hp, hlen⟩ := h
  exact ⟨p.mapLe hle, hp.map Function.injective_id, by simpa using hlen⟩

lemma HasAdmPaths.mono {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) {x y : V} {m : ℕ}
    (h : HasAdmPaths G x y m) : HasAdmPaths H x y m := by
  obtain ⟨a, s, ha, hs, hp⟩ := h
  exact ⟨a, s, ha, hs, fun i hi => (hp i hi).mono hle⟩

lemma PathOfLength.of_embedding {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G ↪g H) {x y : U} {n : ℕ} (h : PathOfLength G x y n) :
    PathOfLength H (f x) (f y) n := by
  obtain ⟨p, hp, hlen⟩ := h
  exact ⟨p.map f.toHom, hp.map f.injective, by simpa using hlen⟩

lemma HasAdmPaths.of_embedding {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G ↪g H) {x y : U} {m : ℕ} (h : HasAdmPaths G x y m) :
    HasAdmPaths H (f x) (f y) m := by
  obtain ⟨a, s, ha, hs, hp⟩ := h
  exact ⟨a, s, ha, hs, fun i hi => (hp i hi).of_embedding f⟩

lemma le_addEdge {V : Type} (G : SimpleGraph V) (x y : V) : G ≤ addEdge G x y :=
  fun _ _ h => Or.inl h

lemma delEdge_le {V : Type} (G : SimpleGraph V) (x y : V) : delEdge G x y ≤ G :=
  fun _ _ h => h.1

lemma addEdge_adj_self {V : Type} (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    (addEdge G x y).Adj x y :=
  Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩

lemma addEdge_symm {V : Type} (G : SimpleGraph V) (x y : V) :
    addEdge G x y = addEdge G y x := by
  ext a b
  simp only [addEdge]
  constructor
  · rintro (h | ⟨hne, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne.symm, h.symm⟩
  · rintro (h | ⟨hne, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne.symm, h.symm⟩

lemma addEdge_delEdge_eq {V : Type} (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    addEdge (delEdge G x y) x y = addEdge G x y := by
  ext a b
  simp only [addEdge, delEdge]
  by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  · simp [h, hxy]
  · simp [h]

lemma twoConn.mono {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) (h : twoConn G) :
    twoConn H :=
  ⟨h.1.mono hle, fun v => (h.2 v).mono (fun _ _ hab => hle hab)⟩

lemma twoConn.iso {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) (h : twoConn G) : twoConn H := by
  refine ⟨h.1.map e.toHom e.surjective, fun v => ?_⟩
  have h1 := h.2 (e.symm v)
  let f : G.induce {w | w ≠ e.symm v} →g H.induce {w | w ≠ v} :=
    ⟨fun u => ⟨e u.1, fun he => u.2 (by rw [← e.symm_apply_apply u.1, he])⟩,
     fun hab => e.map_rel_iff.mpr hab⟩
  apply h1.map f
  rintro ⟨w, hw⟩
  refine ⟨⟨e.symm w, fun he => hw (by rw [← e.apply_symm_apply w, he, e.apply_symm_apply])⟩, ?_⟩
  exact Subtype.ext (e.apply_symm_apply w)

/-! #### Fact 1 (Gao-Huo-Liu-Ma Lemma 3.2): Combining semi-admissible paths -/

lemma combine_arith (s t aP dP aQ dQ : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (haP : 1 ≤ aP) (haQ : 1 ≤ aQ)
    (hdP : dP = 1 ∨ dP = 2) (hdQ : dQ = 1 ∨ dQ = 2) :
    ∃ a d : ℕ, 2 ≤ a ∧ (d = 1 ∨ d = 2) ∧
      ∀ r < s + t - 1, ∃ i < s, ∃ j < t, aP + dP * i + (aQ + dQ * j) = a + d * r := by
  rcases hdP with rfl | rfl <;> rcases hdQ with rfl | rfl
  · refine ⟨aP + aQ, 1, by omega, Or.inl rfl, fun r hr => ?_⟩
    by_cases h : r < s
    · exact ⟨r, h, 0, by omega, by omega⟩
    · exact ⟨s - 1, by omega, r - (s - 1), by omega, by omega⟩
  · by_cases hs1 : s = 1
    · refine ⟨aP + aQ, 2, by omega, Or.inr rfl, fun r hr => ?_⟩
      exact ⟨0, by omega, r, by omega, by omega⟩
    · refine ⟨aP + aQ, 1, by omega, Or.inl rfl, fun r hr => ?_⟩
      by_cases h : r < 2 * t
      · exact ⟨r % 2, by omega, r / 2, by omega, by omega⟩
      · exact ⟨r - 2 * (t - 1), by omega, t - 1, by omega, by omega⟩
  · by_cases ht1 : t = 1
    · refine ⟨aP + aQ, 2, by omega, Or.inr rfl, fun r hr => ?_⟩
      exact ⟨r, by omega, 0, by omega, by omega⟩
    · refine ⟨aP + aQ, 1, by omega, Or.inl rfl, fun r hr => ?_⟩
      by_cases h : r < 2 * s
      · exact ⟨r / 2, by omega, r % 2, by omega, by omega⟩
      · exact ⟨s - 1, by omega, r - 2 * (s - 1), by omega, by omega⟩
  · refine ⟨aP + aQ, 2, by omega, Or.inr rfl, fun r hr => ?_⟩
    by_cases h : r < s
    · exact ⟨r, h, 0, by omega, by omega⟩
    · exact ⟨s - 1, by omega, r - (s - 1), by omega, by omega⟩

lemma Walk.isPath_append_of_inter {V : Type} {G : SimpleGraph V} {x u y : V}
    {q : G.Walk x u} {p : G.Walk u y} (hq : q.IsPath) (hp : p.IsPath)
    (hinter : ∀ w ∈ q.support, w ∈ p.support → w = u) :
    (q.append p).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hndp : (u :: p.support.tail).Nodup := by
    simpa only [Walk.cons_tail_support] using hp.support_nodup
  rw [List.nodup_cons] at hndp
  refine ⟨hq.support_nodup, hndp.2, fun w hwq w' hwp heq => ?_⟩
  subst heq
  have hwu : w = u := hinter w hwq (List.mem_of_mem_tail hwp)
  exact hndp.1 (hwu ▸ hwp)

lemma combine_semiAdmPaths {V : Type} {G : SimpleGraph V} {x y : V}
    (s t aP dP aQ dQ : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (haP : 1 ≤ aP) (haQ : 1 ≤ aQ)
    (hdP : dP = 1 ∨ dP = 2) (hdQ : dQ = 1 ∨ dQ = 2)
    (hpaths : ∀ i < s, ∃ u : V, ∃ p : G.Walk u y,
      p.IsPath ∧ p.length = aP + dP * i ∧
      ∀ j < t, ∃ q : G.Walk x u, q.IsPath ∧ q.length = aQ + dQ * j ∧
        ∀ w ∈ q.support, w ∈ p.support → w = u) :
    HasAdmPaths G x y (s + t - 1) := by
  obtain ⟨a, d, ha, hd, harith⟩ := combine_arith s t aP dP aQ dQ hs ht haP haQ hdP hdQ
  refine ⟨a, d, ha, hd, fun r hr => ?_⟩
  obtain ⟨i, hi, j, hj, heq⟩ := harith r hr
  obtain ⟨u, p, hp, hplen, hqall⟩ := hpaths i hi
  obtain ⟨q, hq, hqlen, hinter⟩ := hqall j hj
  refine ⟨q.append p, Walk.isPath_append_of_inter hq hp hinter, ?_⟩
  rw [Walk.length_append, hqlen, hplen]
  omega

/-! #### Walk lifting/pushing for induced subgraphs -/

def liftWalk {V : Type} {G : SimpleGraph V} {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) : G.Walk a.1 b.1 :=
  p.map (Embedding.induce S).toHom

@[simp]
lemma length_liftWalk {V : Type} {G : SimpleGraph V} {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) : (liftWalk p).length = p.length :=
  Walk.length_map _ p

lemma support_liftWalk {V : Type} {G : SimpleGraph V} {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) : (liftWalk p).support = p.support.map Subtype.val :=
  Walk.support_map _ p

lemma isPath_liftWalk {V : Type} {G : SimpleGraph V} {S : Set V} {a b : S}
    {p : (G.induce S).Walk a b} (hp : p.IsPath) : (liftWalk p).IsPath := by
  rw [Walk.isPath_def, support_liftWalk]
  exact hp.support_nodup.map Subtype.val_injective

lemma mem_of_mem_support_liftWalk {V : Type} {G : SimpleGraph V} {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) {w : V} (hw : w ∈ (liftWalk p).support) : w ∈ S := by
  rw [support_liftWalk, List.mem_map] at hw
  obtain ⟨u, _, rfl⟩ := hw
  exact u.2

def pushWalk {V : Type} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S) (p : G.Walk a b),
      (∀ w ∈ p.support, w ∈ S) → (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, ha, hb, .cons (v := c) h rest, hmem =>
    let hc : c ∈ S := hmem c (by simp)
    let h' : (G.induce S).Adj ⟨_, ha⟩ ⟨c, hc⟩ := h
    .cons h' (pushWalk hc hb rest (fun w hw => hmem w (by simp [hw])))

lemma reachable_induce_of_walk {V : Type} {G : SimpleGraph V} {S : Set V}
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (p : G.Walk a b) (hmem : ∀ w ∈ p.support, w ∈ S) :
    (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨pushWalk ha hb p hmem⟩

/-! #### Core 2-connectivity operations -/

lemma exists_ne_pair {V : Type} [Fintype V] (hcard : 3 ≤ Fintype.card V) (x y : V) :
    ∃ w : V, w ≠ x ∧ w ≠ y := by
  classical
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset V) ⊆ {x, y} := by
    intro w _
    by_cases h : w = x
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hall w h))
  have hle := Finset.card_le_card hsub
  have hle2 := Finset.card_insert_le x {y}
  simp at hle hle2
  omega

lemma two_le_ncard_neighborSet_of_twoConn {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : twoConn G) (hcard : 3 ≤ Fintype.card V) (v : V) :
    2 ≤ (G.neighborSet v).ncard := by
  classical
  have : Nonempty V := ⟨v⟩
  by_contra hlt
  push Not at hlt
  have hle1 : (G.neighborSet v).toFinset.card ≤ 1 := by
    rw [← Set.ncard_eq_toFinset_card']
    omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨u, hu⟩
  obtain ⟨w, hwv, hwu⟩ := exists_ne_pair hcard v u
  by_cases hvu : v = u
  · subst hvu
    obtain ⟨p⟩ := hG.1 v w
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      have hb : b ∈ (G.neighborSet v).toFinset := Set.mem_toFinset.mpr hadj
      have hbv := Finset.mem_singleton.mp (hu hb)
      exact G.loopless.irrefl v (hbv ▸ hadj)
  · obtain ⟨p⟩ := (hG.2 u) ⟨v, hvu⟩ ⟨w, hwu⟩
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hadj _ =>
      have hb : b.1 ∈ (G.neighborSet v).toFinset := Set.mem_toFinset.mpr hadj
      exact b.2 (Finset.mem_singleton.mp (hu hb))

/-- In a 2-connected graph of order `≥ 3`, deleting any edge `xy` leaves the graph connected. -/
lemma connected_delEdge_of_twoConn {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : twoConn G) (hcard : 3 ≤ Fintype.card V) (x y : V) :
    (delEdge G x y).Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hxy_reach : (delEdge G x y).Reachable x y := by
    by_cases hxy : x = y
    · subst hxy; exact .rfl
    obtain ⟨w, hwx, hwy⟩ := exists_ne_pair hcard x y
    obtain ⟨p₁⟩ := (hG.2 y) ⟨x, hxy⟩ ⟨w, hwy⟩
    obtain ⟨p₂⟩ := (hG.2 x) ⟨w, hwx⟩ ⟨y, Ne.symm hxy⟩
    have hp₁ : ∀ {a b : {v : V | v ≠ y}}, (G.induce {v | v ≠ y}).Walk a b →
        (delEdge G x y).Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact .rfl
      | @cons u v _ hadj _ ih =>
        have hstep : (delEdge G x y).Adj u.1 v.1 := by
          refine ⟨hadj, ?_⟩
          rintro (⟨_, hv⟩ | ⟨hu, _⟩)
          · exact v.2 hv
          · exact u.2 hu
        exact hstep.reachable.trans ih
    have hp₂ : ∀ {a b : {v : V | v ≠ x}}, (G.induce {v | v ≠ x}).Walk a b →
        (delEdge G x y).Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact .rfl
      | @cons u v _ hadj _ ih =>
        have hstep : (delEdge G x y).Adj u.1 v.1 := by
          refine ⟨hadj, ?_⟩
          rintro (⟨hu, _⟩ | ⟨_, hv⟩)
          · exact u.2 hu
          · exact v.2 hv
        exact hstep.reachable.trans ih
    exact (hp₁ p₁).trans (hp₂ p₂)
  refine Connected.mk fun u v => ?_
  obtain ⟨p⟩ := hG.1 u v
  induction p with
  | nil => exact .rfl
  | @cons a b c hadj _ ih =>
    by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy_reach.trans ih
      · exact hxy_reach.symm.trans ih
    · exact (show (delEdge G x y).Adj a b from ⟨hadj, h⟩).reachable.trans ih

/-- General shortcut helper: if `G` is a graph, `S ⊆ Kᶜ`, `N_G(K) ⊆ {a, b}`, and `H` is a graph on `S`
containing all `G`-edges inside `S` plus the edge `{a, b}` (whenever both are in `S`), then any walk in `G`
between two vertices of `S` staying in `S ∪ K` yields reachability in `H`. -/
lemma shortcut_reachable {V : Type} {G : SimpleGraph V} {K S : Set V} {a b : V}
    (hSK : Disjoint S K)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ K → G.Adj u v → v ∈ K ∨ v = a ∨ v = b)
    (H : SimpleGraph S)
    (hG_in : ∀ ⦃u v : S⦄, G.Adj u.1 v.1 → H.Adj u v)
    (hab_in : ∀ ⦃u v : S⦄, u.1 ≠ v.1 → (u.1 = a ∨ u.1 = b) → (v.1 = a ∨ v.1 = b) → H.Adj u v)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v)
    (hstay : ∀ t ∈ p.support, t ∈ S ∨ t ∈ K) :
    H.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have first_exit : ∀ {r w : V} (hrK : r ∈ K) (hw : w ∈ S) (q : G.Walk r w),
      (∀ t ∈ q.support, t ∈ S ∨ t ∈ K) →
      ∃ (e : V) (he : e ∈ S) (q2 : G.Walk e w),
        (e = a ∨ e = b) ∧ q2.length < q.length ∧
        (∀ t ∈ q2.support, t ∈ S ∨ t ∈ K) := by
    intro r w hrK hw q
    induction q with
    | nil => exact (Set.disjoint_left.mp hSK hw hrK).elim
    | @cons r d w hdq qrest ihq =>
      intro hqstay
      have hqrest : ∀ t ∈ qrest.support, t ∈ S ∨ t ∈ K := fun t ht => hqstay t (by simp [ht])
      rcases hqstay d (by simp) with hdS | hdK
      · have hd_ab : d = a ∨ d = b := by
          rcases hclosed hrK hdq with h | h | h
          · exact (Set.disjoint_left.mp hSK hdS h).elim
          · exact Or.inl h
          · exact Or.inr h
        exact ⟨d, hdS, qrest, hd_ab, by simp, hqrest⟩
      · obtain ⟨e, he, q2, heab, hlen, h2stay⟩ := ihq hdK hw hqrest
        exact ⟨e, he, q2, heab, by simp; omega, h2stay⟩
  suffices hmain : ∀ n : ℕ, ∀ {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v),
      p.length = n → (∀ t ∈ p.support, t ∈ S ∨ t ∈ K) → H.Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
    hmain p.length hu hv p rfl hstay
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hu hv p hn hstay
    cases p with
    | nil => exact .rfl
    | @cons u c v hadj rest =>
      have hstay_rest : ∀ t ∈ rest.support, t ∈ S ∨ t ∈ K := fun t ht => hstay t (by simp [ht])
      rcases hstay c (by simp) with hcS | hcK
      · exact (hG_in (u := ⟨u, hu⟩) (v := ⟨c, hcS⟩) hadj).reachable.trans
          (ih rest.length (by simp [← hn]) hcS hv rest rfl hstay_rest)
      · have hu_ab : u = a ∨ u = b := by
          rcases hclosed hcK hadj.symm with h | h | h
          · exact (Set.disjoint_left.mp hSK hu h).elim
          · exact Or.inl h
          · exact Or.inr h
        obtain ⟨e, heS, q2, he_ab, hq2len, hq2stay⟩ := first_exit hcK hv rest hstay_rest
        have hq2 := ih q2.length (by simp [← hn]; omega) heS hv q2 rfl hq2stay
        by_cases hsame : u = e
        · subst hsame; exact hq2
        · exact (hab_in (u := ⟨u, hu⟩) (v := ⟨e, heS⟩) hsame hu_ab he_ab).reachable.trans hq2

/-- If `G` is 2-connected, `K ⊆ V` has `N_G(K) ⊆ {a, b}` (`a ≠ b`, `a, b ∉ K`), then
`(G.induce Kᶜ) + ab` is 2-connected. -/
lemma twoConn_delete_component {V : Type} {G : SimpleGraph V}
    (hG : twoConn G) {K : Set V} {a b : V} (hab : a ≠ b)
    (haK : a ∉ K) (hbK : b ∉ K)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ K → G.Adj u v → v ∈ K ∨ v = a ∨ v = b) :
    twoConn (addEdge (G.induce Kᶜ) ⟨a, haK⟩ ⟨b, hbK⟩) := by
  let S₀ : Set V := Kᶜ
  let H := addEdge (G.induce S₀) ⟨a, haK⟩ ⟨b, hbK⟩
  have hab' : (⟨a, haK⟩ : S₀) ≠ ⟨b, hbK⟩ := fun h => hab (congrArg Subtype.val h)
  have hH_ab : ∀ ⦃u v : S₀⦄, u.1 ≠ v.1 → (u.1 = a ∨ u.1 = b) → (v.1 = a ∨ v.1 = b) → H.Adj u v := by
    intro u v hne hu hv
    refine Or.inr ⟨hab', ?_⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩
    · exact Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩
    · exact (hne (hu.trans hv.symm)).elim
  refine ⟨?_, ?_⟩
  · have : Nonempty S₀ := ⟨⟨a, haK⟩⟩
    refine Connected.mk fun u v => ?_
    obtain ⟨p⟩ := hG.1 u.1 v.1
    exact shortcut_reachable disjoint_compl_left hclosed H (fun _ _ h => Or.inl h) hH_ab
      u.2 v.2 p (fun t _ => by by_cases ht : t ∈ K <;> simp [ht])
  · intro w0
    have : Nonempty {t : S₀ | t ≠ w0} := by
      by_cases h : (⟨a, haK⟩ : S₀) = w0
      · exact ⟨⟨⟨b, hbK⟩, fun he => hab' (h.trans he.symm)⟩⟩
      · exact ⟨⟨⟨a, haK⟩, h⟩⟩
    let S₁ : Set V := {t | t ∈ S₀ ∧ t ≠ w0.1}
    let H₁ : SimpleGraph S₁ := {
      Adj := fun u v => H.Adj ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩
    }
    have hconn1 : H₁.Connected := by
      have : Nonempty S₁ := by
        by_cases h : a = w0.1
        · exact ⟨⟨b, hbK, fun he => hab (h.trans he.symm)⟩⟩
        · exact ⟨⟨a, haK, h⟩⟩
      refine Connected.mk fun u v => ?_
      obtain ⟨p⟩ := (hG.2 w0.1) ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩
      exact shortcut_reachable
        (Set.disjoint_left.mpr fun t ht htK => ht.1 htK)
        hclosed H₁ (fun _ _ h => Or.inl h)
        (fun _ _ hne hu hv => hH_ab hne hu hv)
        u.2 v.2 (liftWalk (S := {w | w ≠ w0.1}) p) (fun t ht => by
          have htw : t ≠ w0.1 := mem_of_mem_support_liftWalk (S := {w | w ≠ w0.1}) p ht
          by_cases htK : t ∈ K
          · exact Or.inr htK
          · exact Or.inl ⟨htK, htw⟩)
    let f : H₁ →g H.induce {t : S₀ | t ≠ w0} :=
      ⟨fun u => ⟨⟨u.1, u.2.1⟩, fun he => u.2.2 (congrArg Subtype.val he)⟩, fun h => h⟩
    apply hconn1.map f
    rintro ⟨⟨t, ht⟩, htw⟩
    exact ⟨⟨t, ht, fun he => htw (Subtype.ext he)⟩, rfl⟩

/-- Adding a new vertex `none` to a 2-connected graph `G` with at least two neighbors keeps it 2-connected. -/
def addVertex {V : Type} (G : SimpleGraph V) (N : Set V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v ∈ N
    | some u, none => u ∈ N
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some u => exact G.loopless.irrefl u h⟩

lemma twoConn_addVertex {V : Type} {G : SimpleGraph V} {N : Set V}
    (hG : twoConn G) {u₁ u₂ : V} (hne : u₁ ≠ u₂) (h1 : u₁ ∈ N) (h2 : u₂ ∈ N) :
    twoConn (addVertex G N) := by
  let H := addVertex G N
  have hlift : ∀ {a b : V}, G.Reachable a b → H.Reachable (some a) (some b) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons x y _ hadj _ ih =>
      have hstep : H.Adj (some x) (some y) := hadj
      exact hstep.reachable.trans ih
  refine ⟨?_, ?_⟩
  · have : Nonempty (Option V) := ⟨none⟩
    refine Connected.mk fun a b => ?_
    cases a with
    | none =>
      cases b with
      | none => exact .rfl
      | some v => exact (show H.Adj none (some u₁) from h1).reachable.trans (hlift (hG.1 u₁ v))
    | some u =>
      cases b with
      | none => exact (hlift (hG.1 u u₁)).trans (show H.Adj (some u₁) none from h1).reachable
      | some v => exact hlift (hG.1 u v)
  · intro w
    cases w with
    | none =>
      have : Nonempty {t : Option V | t ≠ none} := ⟨⟨some u₁, by simp⟩⟩
      let f : G →g H.induce {t : Option V | t ≠ none} :=
        ⟨fun u => ⟨some u, by simp⟩, fun h => h⟩
      apply hG.1.map f
      rintro ⟨_ | v, hv⟩
      · exact (hv rfl).elim
      · exact ⟨v, rfl⟩
    | some w0 =>
      have hpick : ∃ u0 : V, u0 ≠ w0 ∧ u0 ∈ N := by
        by_cases h : u₁ = w0
        · exact ⟨u₂, fun he => hne (h.trans he.symm), h2⟩
        · exact ⟨u₁, h, h1⟩
      obtain ⟨u0, hu0, hu0N⟩ := hpick
      have : Nonempty {t : Option V | t ≠ some w0} := ⟨⟨none, by simp⟩⟩
      let f : G.induce {v | v ≠ w0} →g H.induce {t : Option V | t ≠ some w0} :=
        ⟨fun u => ⟨some u.1, fun he => u.2 (Option.some_injective _ he)⟩, fun h => h⟩
      have hnone : ∀ (x : {t : Option V | t ≠ some w0}),
          (H.induce {t | t ≠ some w0}).Reachable ⟨none, by simp⟩ x := by
        rintro ⟨_ | v, hv⟩
        · exact .rfl
        · have hv' : v ≠ w0 := fun he => hv (by simp [he])
          have h1step : (H.induce {t | t ≠ some w0}).Adj ⟨none, by simp⟩ (f ⟨u0, hu0⟩) := hu0N
          have h2step := ((hG.2 w0) ⟨u0, hu0⟩ ⟨v, hv'⟩).map f
          exact h1step.reachable.trans h2step
      exact Connected.mk fun a b => (hnone a).symm.trans (hnone b)

/-- Contracting a nonempty set `U ⊆ V` disjoint from `S ⊆ V` into a new vertex `none : Option S`:
an edge between `some a` and `some b` is `G.Adj a.1 b.1`; between `none` and `some a` is `∃ u ∈ U, G.Adj u a.1`. -/
def contractSet {V : Type} (G : SimpleGraph V) (S U : Set V) : SimpleGraph (Option S) :=
  addVertex (G.induce S) {a : S | ∃ u ∈ U, G.Adj u a.1}

lemma card_edgeFinset_contractSet_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Set V) [DecidablePred (· ∈ S)]
    (hdisj : Disjoint S U) :
    let H := contractSet G S U
    haveI : DecidableRel H.Adj := Classical.decRel _
    H.edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  intro H
  have hex : ∀ e : H.edgeSet, ∃ g : G.edgeSet,
      (∀ a b : S, e.1 = s(some a, some b) → g.1 = s(a.1, b.1)) ∧
      (∀ a : S, e.1 = s(none, some a) → ∃ u ∈ U, g.1 = s(u, a.1)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | none =>
        cases y with
        | none => exact (he).elim
        | some a =>
          obtain ⟨u, huU, hadj⟩ := he
          refine ⟨⟨s(u, a.1), hadj⟩, ?_, ?_⟩
          · intro b c h
            have : (none : Option S) = some b ∨ (none : Option S) = some c := by
              simp at h
            rcases this with h1 | h1 <;> simp at h1
          · intro b hb
            have hba : a = b := by
              have : ((none : Option S) = none ∧ some a = some b) ∨
                  ((none : Option S) = some b ∧ some a = none) := by
                simpa [Sym2.eq_iff] using hb
              rcases this with ⟨_, h⟩ | ⟨h, _⟩
              · exact Option.some_injective _ h
              · simp at h
            subst hba
            exact ⟨u, huU, rfl⟩
      | some a =>
        cases y with
        | none =>
          obtain ⟨u, huU, hadj⟩ := he
          refine ⟨⟨s(u, a.1), hadj⟩, ?_, ?_⟩
          · intro b c h
            have : (none : Option S) = some b ∨ (none : Option S) = some c := by
              have h' : s(none, some a) = s(some b, some c) := by rw [Sym2.eq_swap]; exact h
              simp at h'
            rcases this with h1 | h1 <;> simp at h1
          · intro b hb
            have hba : a = b := by
              have h' : s(none, some a) = s(none, some b) := by rw [Sym2.eq_swap]; exact hb
              have : ((none : Option S) = none ∧ some a = some b) ∨
                  ((none : Option S) = some b ∧ some a = none) := by
                simpa [Sym2.eq_iff] using h'
              rcases this with ⟨_, h⟩ | ⟨h, _⟩
              · exact Option.some_injective _ h
              · simp at h
            subst hba
            exact ⟨u, huU, rfl⟩
        | some b =>
          refine ⟨⟨s(a.1, b.1), he⟩, ?_, ?_⟩
          · intro c d h
            dsimp only
            have : (some a = some c ∧ some b = some d) ∨ (some a = some d ∧ some b = some c) := by
              simpa [Sym2.eq_iff] using h
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Option.some_injective _ h1, Option.some_injective _ h2]
            · rw [Option.some_injective _ h1, Option.some_injective _ h2, Sym2.eq_swap]
          · intro c hc
            simp at hc
  let f : H.edgeSet → G.edgeSet := fun e => (hex e).choose
  have hinj : Function.Injective f := by
    intro e₁ e₂ hfeq
    have h1 := (hex e₁).choose_spec
    have h2 := (hex e₂).choose_spec
    apply Subtype.ext
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    have hval : (f ⟨s(x₁, y₁), he₁⟩).1 = (f ⟨s(x₂, y₂), he₂⟩).1 := congrArg Subtype.val hfeq
    dsimp only
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂
    all_goals try exact he₁.elim
    all_goals try exact he₂.elim
    · rename_i a1 a2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 rfl
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨_, ha⟩ | ⟨hu1a2, _⟩
      · rw [Subtype.ext ha]
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
    · rename_i a1 a2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 rfl
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 (Sym2.eq_swap)
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨_, ha⟩ | ⟨hu1a2, _⟩
      · rw [Subtype.ext ha, Sym2.eq_swap]
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
    · rename_i a1 a2 b2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 rfl
      have hg2 := h2.1 a2 b2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨hu1a2, _⟩ | ⟨hu1b2, _⟩
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
      · exact (Set.disjoint_left.mp hdisj b2.2 (hu1b2 ▸ hu1)).elim
    · rename_i a1 a2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 (Sym2.eq_swap)
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨_, ha⟩ | ⟨hu1a2, _⟩
      · rw [Subtype.ext ha, Sym2.eq_swap]
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
    · rename_i a1 a2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 (Sym2.eq_swap)
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 (Sym2.eq_swap)
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨_, ha⟩ | ⟨hu1a2, _⟩
      · rw [Subtype.ext ha]
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
    · rename_i a1 a2 b2
      obtain ⟨u1, hu1, hg1⟩ := h1.2 a1 (Sym2.eq_swap)
      have hg2 := h2.1 a2 b2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨hu1a2, _⟩ | ⟨hu1b2, _⟩
      · exact (Set.disjoint_left.mp hdisj a2.2 (hu1a2 ▸ hu1)).elim
      · exact (Set.disjoint_left.mp hdisj b2.2 (hu1b2 ▸ hu1)).elim
    · rename_i a1 b1 a2
      have hg1 := h1.1 a1 b1 rfl
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨ha1u2, _⟩ | ⟨_, hb1u2⟩
      · exact (Set.disjoint_left.mp hdisj a1.2 (ha1u2.symm ▸ hu2)).elim
      · exact (Set.disjoint_left.mp hdisj b1.2 (hb1u2.symm ▸ hu2)).elim
    · rename_i a1 b1 a2
      have hg1 := h1.1 a1 b1 rfl
      obtain ⟨u2, hu2, hg2⟩ := h2.2 a2 (Sym2.eq_swap)
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨ha1u2, _⟩ | ⟨_, hb1u2⟩
      · exact (Set.disjoint_left.mp hdisj a1.2 (ha1u2.symm ▸ hu2)).elim
      · exact (Set.disjoint_left.mp hdisj b1.2 (hb1u2.symm ▸ hu2)).elim
    · rename_i a1 b1 a2 b2
      have hg1 := h1.1 a1 b1 rfl
      have hg2 := h2.1 a2 b2 rfl
      rw [hg1, hg2, Sym2.eq_iff] at hval
      rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using hcard

/-! ### Section 2: Contraction helpers and block-chain / cut-side decomposition -/

/-- Lifting a walk in `contractSet G S U` between `some a` and `some c` that avoids `none`. -/
lemma lift_contractSet_walk_some {V : Type} {G : SimpleGraph V} {S U : Set V} :
    ∀ {x y : Option S} (r : (contractSet G S U).Walk x y)
      (a c : S), x = some a → y = some c →
      (∀ w ∈ r.support, w ≠ none) →
      ∃ q : G.Walk a.1 c.1, q.length = r.length ∧
        (r.IsPath → q.IsPath) ∧
        (∀ w ∈ q.support, ∃ hw : w ∈ S, some (⟨w, hw⟩ : S) ∈ r.support) := by
  intro x y r
  induction r with
  | nil =>
    intro a c hx hy _
    have hac : a = c := Option.some_injective _ (hx.symm.trans hy)
    subst hac
    refine ⟨.nil, rfl, fun _ => .nil, fun w hw => ?_⟩
    simp at hw
    subst hw
    exact ⟨a.2, by simp [hx]⟩
  | @cons x y z hxy rrest ih =>
    intro a c hx hy hno
    subst hx
    cases y with
    | none => exact (hno none (by simp) rfl).elim
    | some y' =>
      have hxyG : G.Adj a.1 y'.1 := hxy
      obtain ⟨q', hqlen, hqpath, hqmem⟩ := ih y' c rfl hy (fun w hw => hno w (by simp [hw]))
      refine ⟨Walk.cons hxyG q', by simp [hqlen], ?_, ?_⟩
      · intro hr
        have hrnd := hr.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hrnd
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨fun ha => ?_, (hqpath hr.of_cons).support_nodup⟩
        obtain ⟨_, hmem⟩ := hqmem a.1 ha
        exact hrnd.1 hmem
      · intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ⟨a.2, by simp⟩
        · obtain ⟨hwS, hmem⟩ := hqmem w hw
          exact ⟨hwS, List.mem_cons_of_mem _ hmem⟩

/-- Lifting a path from `none` to `some b` in `contractSet G S U` to a `(U, b)`-path in `G`
of the same length whose vertices other than the start lie in `S`. -/
lemma lift_contractSet_path {V : Type} {G : SimpleGraph V} {S U : Set V}
    (hdisj : Disjoint S U) {b : S}
    (p : (contractSet G S U).Walk none (some b)) (hp : p.IsPath) :
    ∃ (u : V) (q : G.Walk u b.1), u ∈ U ∧ q.IsPath ∧ q.length = p.length ∧
      ∀ w ∈ q.support, w = u ∨ w ∈ S := by
  cases p with
  | @cons _ mid _ hadj rest =>
    have hnd : (Walk.cons hadj rest).support.Nodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hno_none : ∀ w ∈ rest.support, w ≠ none := fun w hw he => hnd.1 (he ▸ hw)
    cases mid with
    | none => exact hadj.elim
    | some v =>
      obtain ⟨u, huU, huv⟩ := hadj
      obtain ⟨q', hqlen, hqpath, hqmem⟩ := lift_contractSet_walk_some rest v b rfl rfl hno_none
      have hq' := hqpath hp.of_cons
      refine ⟨u, Walk.cons huv q', huU, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨fun huq => ?_, hq'.support_nodup⟩
        obtain ⟨huS, _⟩ := hqmem u huq
        exact Set.disjoint_left.mp hdisj huS huU
      · rw [Walk.length_cons, hqlen]; rfl
      · intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (hqmem w hw).1

/-- Degree of `some v` in `contractSet G S U`. -/
lemma ncard_neighborSet_contractSet {V : Type} [Fintype V] {G : SimpleGraph V} {S U : Set V}
    (v : S) [Decidable (∃ u ∈ U, G.Adj u v.1)] :
    ((contractSet G S U).neighborSet (some v)).ncard =
      (G.neighborSet v.1 ∩ S).ncard + if (∃ u ∈ U, G.Adj u v.1) then 1 else 0 := by
  classical
  let H := contractSet G S U
  let A : Set (Option S) := some '' {w : S | G.Adj v.1 w.1}
  let B : Set (Option S) := if ∃ u ∈ U, G.Adj u v.1 then {none} else ∅
  have hsplit : H.neighborSet (some v) = A ∪ B := by
    ext x
    cases x with
    | none =>
      by_cases h : ∃ u ∈ U, G.Adj u v.1 <;> simp [H, A, B, contractSet, addVertex, h]
    | some w =>
      by_cases h : ∃ u ∈ U, G.Adj u v.1 <;> simp [H, A, B, contractSet, addVertex, h]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨w, _, rfl⟩ hx2
    by_cases h : ∃ u ∈ U, G.Adj u v.1 <;> simp [B, h] at hx2
  rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  congr 1
  · rw [Set.ncard_image_of_injective _ (Option.some_injective S)]
    refine Set.ncard_congr (fun w _ => w.1) (fun w hw => ⟨hw, w.2⟩)
      (fun a b _ _ h => Subtype.ext h) (fun w ⟨hvw, hwS⟩ => ⟨⟨w, hwS⟩, hvw, rfl⟩)
  · by_cases h : ∃ u ∈ U, G.Adj u v.1 <;> simp [B, h]

/-- If `B` is 2-connected in `G`, `b ∈ B`, and `U` has a neighbor in `B \ {b}`, then
`(contractSet G B U) + (none, some b)` is 2-connected. -/
lemma twoConn_addEdge_contractSet_of_twoConn {V : Type} {G : SimpleGraph V} {B U : Set V}
    (hB : twoConn (G.induce B)) {b : B} {v : B} (hvb : v ≠ b)
    (hu : ∃ u ∈ U, G.Adj u v.1) :
    twoConn (addEdge (contractSet G B U) none (some b)) := by
  have heq : addEdge (contractSet G B U) none (some b) =
      addVertex (G.induce B) ({a : B | ∃ u ∈ U, G.Adj u a.1} ∪ {b}) := by
    ext x y
    cases x <;> cases y <;> simp [addEdge, contractSet, addVertex, Or.comm]
  rw [heq]
  exact twoConn_addVertex hB hvb (Or.inl hu) (Or.inr rfl)

/-- If `G` is 2-connected, `D` is connected and closed outside `N`, `t_cd ∈ N` has a neighbor in `D`,
and `U = N \ {t_cd}` has a neighbor in `D`, then `(contractSet G (D ∪ {t_cd}) U) + (none, some t_cd)`
is 2-connected. -/
lemma twoConn_addEdge_contractSet_of_component {V : Type} {G : SimpleGraph V}
    (hG : twoConn G) {D U : Set V} {t_cd : V}
    (hDconn : (G.induce D).Connected) (htD : t_cd ∉ D)
    (hclosed : ∀ ⦃d w : V⦄, d ∈ D → G.Adj d w → w ∈ D ∨ w = t_cd ∨ w ∈ U)
    {d₁ : V} (hd₁ : d₁ ∈ D) (hdt₁ : G.Adj d₁ t_cd)
    {d₂ : V} (hd₂ : d₂ ∈ D) (hdu₂ : ∃ u ∈ U, G.Adj u d₂) :
    let S : Set V := insert t_cd D
    twoConn (addEdge (contractSet G S U) none (some ⟨t_cd, Set.mem_insert _ _⟩)) := by
  intro S
  let t0 : S := ⟨t_cd, Set.mem_insert _ _⟩
  let H := addEdge (contractSet G S U) none (some t0)
  have hliftD : ∀ {a b : D}, (G.induce D).Reachable a b →
      H.Reachable (some ⟨a.1, Set.mem_insert_of_mem _ a.2⟩)
                  (some ⟨b.1, Set.mem_insert_of_mem _ b.2⟩) := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons x y _ hadj _ ih =>
      have hstep : H.Adj (some ⟨x.1, Set.mem_insert_of_mem _ x.2⟩)
          (some ⟨y.1, Set.mem_insert_of_mem _ y.2⟩) := Or.inl hadj
      exact hstep.reachable.trans ih
  have ht0_adj_none : H.Adj none (some t0) := addEdge_adj_self _ (by simp)
  have hd1_adj_t0 : H.Adj (some ⟨d₁, Set.mem_insert_of_mem _ hd₁⟩) (some t0) := Or.inl hdt₁
  have hd2_adj_none : H.Adj none (some ⟨d₂, Set.mem_insert_of_mem _ hd₂⟩) := Or.inl hdu₂
  refine ⟨?_, ?_⟩
  · have : Nonempty (Option S) := ⟨none⟩
    have hreach_none : ∀ x : Option S, H.Reachable none x := by
      intro x
      cases x with
      | none => exact .rfl
      | some w =>
        rcases w.2 with hwt | hwD
        · have : w = t0 := Subtype.ext hwt
          rw [this]; exact ht0_adj_none.reachable
        · exact hd2_adj_none.reachable.trans (hliftD (hDconn ⟨d₂, hd₂⟩ ⟨w.1, hwD⟩))
    exact Connected.mk fun a b => (hreach_none a).symm.trans (hreach_none b)
  · intro w
    cases w with
    | none =>
      have : Nonempty {x : Option S | x ≠ none} := ⟨⟨some t0, by simp⟩⟩
      have hreach : ∀ x : {x : Option S | x ≠ none},
          (H.induce {x | x ≠ none}).Reachable ⟨some t0, by simp⟩ x := by
        rintro ⟨_ | a, ha⟩
        · exact (ha rfl).elim
        · rcases a.2 with hat | haD
          · have : (⟨some a, ha⟩ : {x : Option S | x ≠ none}) = ⟨some t0, by simp⟩ :=
              Subtype.ext (congrArg some (Subtype.ext hat))
            rw [this]
          · have h1 : (H.induce {x | x ≠ none}).Adj ⟨some t0, by simp⟩
                ⟨some ⟨d₁, Set.mem_insert_of_mem _ hd₁⟩, by simp⟩ := Or.inl hdt₁.symm
            let f : G.induce D →g H.induce {x : Option S | x ≠ none} :=
              ⟨fun u => ⟨some ⟨u.1, Set.mem_insert_of_mem _ u.2⟩, by simp⟩, fun h => Or.inl h⟩
            exact h1.reachable.trans ((hDconn ⟨d₁, hd₁⟩ ⟨a.1, haD⟩).map f)
      exact Connected.mk fun a b => (hreach a).symm.trans (hreach b)
    | some w0 =>
      rcases w0.2 with hwt | hwD
      · have hw0eq : w0 = t0 := Subtype.ext hwt
        subst hw0eq
        have : Nonempty {x : Option S | x ≠ some t0} := ⟨⟨none, by simp⟩⟩
        have hreach : ∀ x : {x : Option S | x ≠ some t0},
            (H.induce {x | x ≠ some t0}).Reachable ⟨none, by simp⟩ x := by
          rintro ⟨_ | a, ha⟩
          · exact .rfl
          · have haD : a.1 ∈ D := by
              rcases a.2 with h | h
              · exact (ha (by congr 1; exact Subtype.ext h)).elim
              · exact h
            have h1 : (H.induce {x | x ≠ some t0}).Adj ⟨none, by simp⟩
                ⟨some ⟨d₂, Set.mem_insert_of_mem _ hd₂⟩,
                  fun h => htD ((show d₂ = t_cd from congrArg Subtype.val (Option.some_injective _ h)) ▸ hd₂)⟩ := Or.inl hdu₂
            let f : G.induce D →g H.induce {x : Option S | x ≠ some t0} :=
              ⟨fun u => ⟨some ⟨u.1, Set.mem_insert_of_mem _ u.2⟩,
                fun h => htD ((show u.1 = t_cd from congrArg Subtype.val (Option.some_injective _ h)) ▸ u.2)⟩,
                fun h => Or.inl h⟩
            exact h1.reachable.trans ((hDconn ⟨d₂, hd₂⟩ ⟨a.1, haD⟩).map f)
        exact Connected.mk fun a b => (hreach a).symm.trans (hreach b)
      · have hwne : some w0 ≠ (some t0 : Option S) := fun h =>
          htD ((show w0.1 = t_cd from congrArg Subtype.val (Option.some_injective _ h)) ▸ hwD)
        have : Nonempty {x : Option S | x ≠ some w0} := ⟨⟨none, by simp⟩⟩
        have ht0_reach_none : (H.induce {x | x ≠ some w0}).Reachable
            ⟨some t0, Ne.symm hwne⟩ ⟨none, by simp⟩ :=
          (show (H.induce {x | x ≠ some w0}).Adj ⟨some t0, Ne.symm hwne⟩ ⟨none, by simp⟩ from
            ht0_adj_none.symm).reachable
        have hreach : ∀ x : {x : Option S | x ≠ some w0},
            (H.induce {x | x ≠ some w0}).Reachable x ⟨none, by simp⟩ := by
          rintro ⟨_ | a, ha⟩
          · exact .rfl
          · rcases a.2 with h | haD
            · have : (⟨some a, ha⟩ : {x : Option S | x ≠ some w0}) = ⟨some t0, Ne.symm hwne⟩ :=
                Subtype.ext (congrArg some (Subtype.ext h))
              rw [this]; exact ht0_reach_none
            · have haw : a.1 ≠ w0.1 := fun h => ha (congrArg some (Subtype.ext h))
              have htw : t_cd ≠ w0.1 := fun h => htD (h ▸ hwD)
              obtain ⟨p⟩ := (hG.2 w0.1) ⟨a.1, haw⟩ ⟨t_cd, htw⟩
              have exit_reach : ∀ {r t : {v : V | v ≠ w0.1}} (hrD : r.1 ∈ D) (hteq : t.1 = t_cd)
                  (q : (G.induce {v | v ≠ w0.1}).Walk r t),
                  (H.induce {x | x ≠ some w0}).Reachable
                    ⟨some ⟨r.1, Set.mem_insert_of_mem _ hrD⟩,
                      fun h => r.2 (congrArg Subtype.val (Option.some_injective _ h))⟩
                    ⟨none, by simp⟩ := by
                intro r t hrD hteq q
                induction q with
                | nil => exact (htD (hteq ▸ hrD)).elim
                | @cons r d _ hadj qrest ihq =>
                  rcases hclosed hrD hadj with hdD | hdt | hdU
                  · have hstep : (H.induce {x | x ≠ some w0}).Adj
                        ⟨some ⟨r.1, Set.mem_insert_of_mem _ hrD⟩,
                          fun h => r.2 (congrArg Subtype.val (Option.some_injective _ h))⟩
                        ⟨some ⟨d.1, Set.mem_insert_of_mem _ hdD⟩,
                          fun h => d.2 (congrArg Subtype.val (Option.some_injective _ h))⟩ :=
                      Or.inl hadj
                    exact hstep.reachable.trans (ihq hdD hteq)
                  · have hadjG : G.Adj r.1 t_cd := hdt ▸ (show G.Adj r.1 d.1 from hadj)
                    have hstep : (H.induce {x | x ≠ some w0}).Adj
                        ⟨some ⟨r.1, Set.mem_insert_of_mem _ hrD⟩,
                          fun h => r.2 (congrArg Subtype.val (Option.some_injective _ h))⟩
                        ⟨some t0, Ne.symm hwne⟩ := Or.inl hadjG
                    exact hstep.reachable.trans ht0_reach_none
                  · have hstep : (H.induce {x | x ≠ some w0}).Adj
                        ⟨some ⟨r.1, Set.mem_insert_of_mem _ hrD⟩,
                          fun h => r.2 (congrArg Subtype.val (Option.some_injective _ h))⟩
                        ⟨none, by simp⟩ := Or.inl ⟨d.1, hdU, hadj.symm⟩
                    exact hstep.reachable
              exact exit_reach haD rfl p
        exact Connected.mk fun a b => (hreach a).trans (hreach b).symm

/-! #### Cut-vertex splitting and Block-Chain decomposition -/

/-- If `twoConn (addEdge G a b)` (`a ≠ b`), and `c` is a cut-vertex of `G` (meaning `G - c` is not
connected), then `c ≠ a`, `c ≠ b`, and `G - c` splits into exactly two nonempty connected components
`C₁` (containing `a`) and `C₂` (containing `b`), such that `(G[C₁ ∪ {c}] + ac)` and `(G[C₂ ∪ {c}] + cb)`
are both 2-connected! -/
lemma rooted_cut_split {V : Type} [Fintype V] {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hroot : twoConn (addEdge G a b))
    (hcut : ¬ (G.induce {v | v ≠ c}).Connected) :
    ∃ (C₁ C₂ : Set V) (ha1 : a ∈ C₁) (hb2 : b ∈ C₂),
      c ≠ a ∧ c ≠ b ∧
      Disjoint C₁ C₂ ∧ c ∉ C₁ ∧ c ∉ C₂ ∧
      (∀ v : V, v = c ∨ v ∈ C₁ ∨ v ∈ C₂) ∧
      (∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) ∧
      (G.induce C₁).Connected ∧ (G.induce C₂).Connected ∧
      twoConn (addEdge (G.induce (insert c C₁)) ⟨a, Set.mem_insert_of_mem _ ha1⟩
        ⟨c, Set.mem_insert _ _⟩) ∧
      twoConn (addEdge (G.induce (insert c C₂)) ⟨c, Set.mem_insert _ _⟩
        ⟨b, Set.mem_insert_of_mem _ hb2⟩) := by
  have hca : c ≠ a := by
    intro rfl
    apply hcut
    have h1 := hroot.2 c
    have heq : (addEdge G c b).induce {v | v ≠ c} = G.induce {v | v ≠ c} := by
      ext u v
      have hu : u.1 ≠ c := u.2
      have hv : v.1 ≠ c := v.2
      simp [addEdge, hu, hv]
    exact heq ▸ h1
  have hcb : c ≠ b := by
    intro rfl
    apply hcut
    have h1 := hroot.2 c
    have heq : (addEdge G a c).induce {v | v ≠ c} = G.induce {v | v ≠ c} := by
      ext u v
      have hu : u.1 ≠ c := u.2
      have hv : v.1 ≠ c := v.2
      simp [addEdge, hu, hv]
    exact heq ▸ h1
  let Dc := G.induce {v | v ≠ c}
  let a' : {v | v ≠ c} := ⟨a, Ne.symm hca⟩
  let b' : {v | v ≠ c} := ⟨b, Ne.symm hcb⟩
  have hreach_ab : ∀ u : {v | v ≠ c}, Dc.Reachable u a' ∨ Dc.Reachable u b' := by
    have step : ∀ {u v : {w | w ≠ c}} (p : ((addEdge G a b).induce {w | w ≠ c}).Walk u v),
        v = a' → Dc.Reachable u a' ∨ Dc.Reachable u b' := by
      intro u v p
      induction p with
      | nil => intro h; subst h; exact Or.inl .rfl
      | @cons x y _ hadj _ ih =>
        intro hv
        rcases hadj with hG | ⟨_, ⟨hxa, _⟩ | ⟨hxb, _⟩⟩
        · rcases ih hv with h1 | h2
          · exact Or.inl ((show Dc.Adj x y from hG).reachable.trans h1)
          · exact Or.inr ((show Dc.Adj x y from hG).reachable.trans h2)
        · exact Or.inl (by have : x = a' := Subtype.ext hxa; rw [this])
        · exact Or.inr (by have : x = b' := Subtype.ext hxb; rw [this])
    intro u
    obtain ⟨p⟩ := (hroot.2 c) u a'
    exact step p rfl
  have hnab : ¬ Dc.Reachable a' b' := by
    intro h
    apply hcut
    have : Nonempty {v | v ≠ c} := ⟨a'⟩
    refine Connected.mk fun u v => ?_
    have hu : Dc.Reachable u a' := (hreach_ab u).elim id (fun hb => hb.trans h.symm)
    have hv : Dc.Reachable v a' := (hreach_ab v).elim id (fun hb => hb.trans h.symm)
    exact hu.trans hv.symm
  let C₁ : Set V := {v | ∃ hv : v ≠ c, Dc.Reachable ⟨v, hv⟩ a'}
  let C₂ : Set V := {v | ∃ hv : v ≠ c, Dc.Reachable ⟨v, hv⟩ b'}
  have ha1 : a ∈ C₁ := ⟨Ne.symm hca, .rfl⟩
  have hb2 : b ∈ C₂ := ⟨Ne.symm hcb, .rfl⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    rintro v ⟨hv, h1⟩ ⟨_, h2⟩
    exact hnab (h1.symm.trans h2)
  have hc1 : c ∉ C₁ := fun ⟨h, _⟩ => h rfl
  have hc2 : c ∉ C₂ := fun ⟨h, _⟩ => h rfl
  have hpart : ∀ v : V, v = c ∨ v ∈ C₁ ∨ v ∈ C₂ := by
    intro v
    by_cases hv : v = c
    · exact Or.inl hv
    · rcases hreach_ab ⟨v, hv⟩ with h1 | h2
      · exact Or.inr (Or.inl ⟨hv, h1⟩)
      · exact Or.inr (Or.inr ⟨hv, h2⟩)
  have hnoedge : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
    rintro u ⟨hu, h1⟩ v ⟨hv, h2⟩ hadj
    exact hnab (h1.symm.trans ((show Dc.Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj).reachable.trans h2))
  have hconn1 : (G.induce C₁).Connected := by
    have : Nonempty C₁ := ⟨⟨a, ha1⟩⟩
    have lift : ∀ {x w : {v | v ≠ c}} (q : Dc.Walk x w) (hw : w = a'),
        (G.induce C₁).Reachable ⟨x.1, x.2, ⟨hw ▸ q⟩⟩ ⟨a, ha1⟩ := by
      intro x w q
      induction q with
      | nil => intro hw; subst hw; exact .rfl
      | @cons x y z hadj qrest ih =>
        intro hw
        have hy : y.1 ∈ C₁ := ⟨y.2, ⟨hw ▸ qrest⟩⟩
        have hstep : (G.induce C₁).Adj ⟨x.1, x.2, ⟨hw ▸ Walk.cons hadj qrest⟩⟩ ⟨y.1, hy⟩ := hadj
        exact hstep.reachable.trans (ih hw)
    have htoA : ∀ u : C₁, (G.induce C₁).Reachable u ⟨a, ha1⟩ := by
      rintro ⟨u, hu, ⟨p⟩⟩
      exact lift p rfl
    exact Connected.mk fun u v => (htoA u).trans (htoA v).symm
  have hconn2 : (G.induce C₂).Connected := by
    have : Nonempty C₂ := ⟨⟨b, hb2⟩⟩
    have lift : ∀ {x w : {v | v ≠ c}} (q : Dc.Walk x w) (hw : w = b'),
        (G.induce C₂).Reachable ⟨x.1, x.2, ⟨hw ▸ q⟩⟩ ⟨b, hb2⟩ := by
      intro x w q
      induction q with
      | nil => intro hw; subst hw; exact .rfl
      | @cons x y z hadj qrest ih =>
        intro hw
        have hy : y.1 ∈ C₂ := ⟨y.2, ⟨hw ▸ qrest⟩⟩
        have hstep : (G.induce C₂).Adj ⟨x.1, x.2, ⟨hw ▸ Walk.cons hadj qrest⟩⟩ ⟨y.1, hy⟩ := hadj
        exact hstep.reachable.trans (ih hw)
    have htoB : ∀ u : C₂, (G.induce C₂).Reachable u ⟨b, hb2⟩ := by
      rintro ⟨u, hu, ⟨p⟩⟩
      exact lift p rfl
    exact Connected.mk fun u v => (htoB u).trans (htoB v).symm
  have hS1_eq : (insert c C₁ : Set V) = C₂ᶜ := by
    ext v
    rcases hpart v with rfl | h1 | h2
    · simp [hc2]
    · simp [h1, Set.disjoint_left.mp hdisj h1]
    · simp [h2, (show v ≠ c from fun h => hc2 (h ▸ h2)), Set.disjoint_right.mp hdisj h2]
  have hS2_eq : (insert c C₂ : Set V) = C₁ᶜ := by
    ext v
    rcases hpart v with rfl | h1 | h2
    · simp [hc1]
    · simp [h1, (show v ≠ c from fun h => hc1 (h ▸ h1)), Set.disjoint_left.mp hdisj h1]
    · simp [h2, Set.disjoint_right.mp hdisj h2]
  have h2c1 : twoConn (addEdge (G.induce (insert c C₁)) ⟨a, Set.mem_insert_of_mem _ ha1⟩
      ⟨c, Set.mem_insert _ _⟩) := by
    have hclosed2 : ∀ ⦃u v : V⦄, u ∈ C₂ → (addEdge G a b).Adj u v → v ∈ C₂ ∨ v = a ∨ v = c := by
      intro u v hu hadj
      rcases hadj with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hpart v with rfl | hv1 | hv2
        · exact Or.inr (Or.inr rfl)
        · exact (hnoedge v hv1 u hu hG.symm).elim
        · exact Or.inl hv2
      · exact (Set.disjoint_left.mp hdisj ha1 hu).elim
      · exact Or.inr (Or.inl rfl)
    have haC2 : a ∉ C₂ := Set.disjoint_left.mp hdisj ha1
    have htc := twoConn_delete_component hroot (Ne.symm hca) haC2 hc2 hclosed2
    let e : (addEdge ((addEdge G a b).induce C₂ᶜ) ⟨a, haC2⟩ ⟨c, hc2⟩) ≃g
        (addEdge (G.induce (insert c C₁)) ⟨a, Set.mem_insert_of_mem _ ha1⟩ ⟨c, Set.mem_insert _ _⟩) :=
      { toFun := fun u => ⟨u.1, hS1_eq.symm ▸ u.2⟩
        invFun := fun u => ⟨u.1, hS1_eq ▸ u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro u v
          have hu_nb : u.1 ≠ b := fun h => u.2 (h ▸ hb2)
          have hv_nb : v.1 ≠ b := fun h => v.2 (h ▸ hb2)
          simp only [addEdge, induce_adj, Equiv.coe_fn_mk, Subtype.mk.injEq]
          constructor
          · rintro (h | ⟨hne, h⟩)
            · exact Or.inl (Or.inl h)
            · refine Or.inr ⟨fun h' => hca (congrArg Subtype.val h').symm, ?_⟩
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · rintro ((h | ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩) | ⟨hne, h⟩)
            · exact Or.inl h
            · exact (hv_nb h).elim
            · exact (hu_nb h).elim
            · refine Or.inr ⟨fun h' => hca (congrArg Subtype.val h').symm, ?_⟩
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩ }
    exact htc.iso e
  have h2c2 : twoConn (addEdge (G.induce (insert c C₂)) ⟨c, Set.mem_insert _ _⟩
      ⟨b, Set.mem_insert_of_mem _ hb2⟩) := by
    have hclosed1 : ∀ ⦃u v : V⦄, u ∈ C₁ → (addEdge G a b).Adj u v → v ∈ C₁ ∨ v = c ∨ v = b := by
      intro u v hu hadj
      rcases hadj with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rcases hpart v with rfl | hv1 | hv2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hv1
        · exact (hnoedge u hu v hv2 hG).elim
      · exact Or.inr (Or.inr rfl)
      · exact (Set.disjoint_left.mp hdisj hu hb2).elim
    have hbC1 : b ∉ C₁ := Set.disjoint_right.mp hdisj hb2
    have htc := twoConn_delete_component hroot hcb hc1 hbC1 hclosed1
    let e : (addEdge ((addEdge G a b).induce C₁ᶜ) ⟨c, hc1⟩ ⟨b, hbC1⟩) ≃g
        (addEdge (G.induce (insert c C₂)) ⟨c, Set.mem_insert _ _⟩ ⟨b, Set.mem_insert_of_mem _ hb2⟩) :=
      { toFun := fun u => ⟨u.1, hS2_eq.symm ▸ u.2⟩
        invFun := fun u => ⟨u.1, hS2_eq ▸ u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro u v
          have hu_na : u.1 ≠ a := fun h => u.2 (h ▸ ha1)
          have hv_na : v.1 ≠ a := fun h => v.2 (h ▸ ha1)
          simp only [addEdge, induce_adj, Equiv.coe_fn_mk, Subtype.mk.injEq]
          constructor
          · rintro (h | ⟨hne, h⟩)
            · exact Or.inl (Or.inl h)
            · refine Or.inr ⟨fun h' => hcb (congrArg Subtype.val h'), ?_⟩
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
          · rintro ((h | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩) | ⟨hne, h⟩)
            · exact Or.inl h
            · exact (hu_na h).elim
            · exact (hv_na h).elim
            · refine Or.inr ⟨fun h' => hcb (congrArg Subtype.val h'), ?_⟩
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩ }
    exact htc.iso e
  exact ⟨C₁, C₂, ha1, hb2, hca, hcb, hdisj, hc1, hc2, hpart, hnoedge, hconn1, hconn2, h2c1, h2c2⟩

/-- A block-chain decomposition of a 2-connected rooted graph `(G, a, b)`. -/
structure BlockChain {V : Type} (G : SimpleGraph V) (a b : V) where
  len : ℕ
  hlen : 1 ≤ len
  B : Fin len → Set V
  c : Fin (len + 1) → V
  hc0 : c ⟨0, by omega⟩ = a
  hclast : c ⟨len, by omega⟩ = b
  hmem_left : ∀ i : Fin len, c ⟨i.1, by omega⟩ ∈ B i
  hmem_right : ∀ i : Fin len, c ⟨i.1 + 1, by omega⟩ ∈ B i
  hne_ends : ∀ i : Fin len, c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩
  htwoConn : ∀ i : Fin len, twoConn (G.induce (B i))
  hcover : ∀ v : V, ∃ i : Fin len, v ∈ B i
  hinter : ∀ i j : Fin len, i.1 < j.1 → ∀ v, v ∈ B i → v ∈ B j →
    j.1 = i.1 + 1 ∧ v = c ⟨i.1 + 1, by omega⟩
  hedges : ∀ u v : V, G.Adj u v → ∃ i : Fin len, u ∈ B i ∧ v ∈ B i

/-- Every 2-connected rooted graph `(G, a, b)` (`a ≠ b`, `G` connected) admits a `BlockChain`. -/
lemma exists_blockChain_of_rooted :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (a b : V),
      Fintype.card V ≤ n → a ≠ b → G.Connected → twoConn (addEdge G a b) →
      Nonempty (BlockChain G a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G a b hcard hab hGconn hroot
    by_cases h2c : twoConn G
    · refine ⟨{
        len := 1
        hlen := le_rfl
        B := fun _ => Set.univ
        c := fun i => if i.1 = 0 then a else b
        hc0 := rfl
        hclast := rfl
        hmem_left := fun _ => Set.mem_univ _
        hmem_right := fun _ => Set.mem_univ _
        hne_ends := fun i => by fin_cases i; exact hab
        htwoConn := fun _ => by
          let e : G ≃g G.induce Set.univ :=
            ⟨⟨fun v => ⟨v, trivial⟩, fun v => v.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
          exact h2c.iso e
        hcover := fun v => ⟨⟨0, by omega⟩, trivial⟩
        hinter := fun i j hij => by omega
        hedges := fun _ _ _ => ⟨⟨0, by omega⟩, trivial, trivial⟩
      }⟩
    ·
      have hcut_ex : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected := by
        by_contra hall
        push Not at hall
        exact h2c ⟨hGconn, hall⟩
      obtain ⟨c, hcut⟩ := hcut_ex
      obtain ⟨C₁, C₂, ha1, hb2, hca, hcb, hdisj, hc1, hc2, hpart, hnoedge,
        hconn1, hconn2, h2c1, h2c2⟩ := rooted_cut_split hab hroot hcut
      have hG1conn : (G.induce (insert c C₁)).Connected := by
        have hc_adj : ∃ u ∈ C₁, G.Adj c u := by
          obtain ⟨p⟩ := hGconn c a
          have find : ∀ {x z : V} (hx : x ∉ C₁) (hz : z ∈ C₁) (q : G.Walk x z),
              ∃ u ∈ C₁, ∃ w, w ∉ C₁ ∧ G.Adj w u := by
            intro x z hx hz q
            induction q with
            | nil => exact (hx hz).elim
            | @cons x y _ hxy qrest ihq =>
              by_cases hy : y ∈ C₁
              · exact ⟨y, hy, x, hx, hxy⟩
              · exact ihq hy hz
          obtain ⟨u, hu1, w, hw1, hwu⟩ := find hc1 ha1 p
          rcases hpart w with rfl | hw1' | hw2
          · exact ⟨u, hu1, hwu⟩
          · exact (hw1 hw1').elim
          · exact (hnoedge u hu1 w hw2 hwu.symm).elim
        obtain ⟨u, hu1, hcu⟩ := hc_adj
        have : Nonempty (insert c C₁ : Set V) := ⟨⟨c, Set.mem_insert _ _⟩⟩
        have hreach : ∀ x : (insert c C₁ : Set V),
            (G.induce (insert c C₁)).Reachable ⟨c, Set.mem_insert _ _⟩ x := by
          rintro ⟨x, rfl | hx1⟩
          · exact .rfl
          · have h1 : (G.induce (insert c C₁)).Adj ⟨c, Set.mem_insert _ _⟩
                ⟨u, Set.mem_insert_of_mem _ hu1⟩ := hcu
            let f : G.induce C₁ →g G.induce (insert c C₁) :=
              ⟨fun t => ⟨t.1, Set.mem_insert_of_mem _ t.2⟩, fun h => h⟩
            exact h1.reachable.trans ((hconn1 ⟨u, hu1⟩ ⟨x, hx1⟩).map f)
        exact Connected.mk fun x y => (hreach x).symm.trans (hreach y)
      have hG2conn : (G.induce (insert c C₂)).Connected := by
        have hc_adj : ∃ u ∈ C₂, G.Adj c u := by
          obtain ⟨p⟩ := hGconn c b
          have find : ∀ {x z : V} (hx : x ∉ C₂) (hz : z ∈ C₂) (q : G.Walk x z),
              ∃ u ∈ C₂, ∃ w, w ∉ C₂ ∧ G.Adj w u := by
            intro x z hx hz q
            induction q with
            | nil => exact (hx hz).elim
            | @cons x y _ hxy qrest ihq =>
              by_cases hy : y ∈ C₂
              · exact ⟨y, hy, x, hx, hxy⟩
              · exact ihq hy hz
          obtain ⟨u, hu2, w, hw2, hwu⟩ := find hc2 hb2 p
          rcases hpart w with rfl | hw1 | hw2'
          · exact ⟨u, hu2, hwu⟩
          · exact (hnoedge w hw1 u hu2 hwu).elim
          · exact (hw2 hw2').elim
        obtain ⟨u, hu2, hcu⟩ := hc_adj
        have : Nonempty (insert c C₂ : Set V) := ⟨⟨c, Set.mem_insert _ _⟩⟩
        have hreach : ∀ x : (insert c C₂ : Set V),
            (G.induce (insert c C₂)).Reachable ⟨c, Set.mem_insert _ _⟩ x := by
          rintro ⟨x, rfl | hx2⟩
          · exact .rfl
          · have h1 : (G.induce (insert c C₂)).Adj ⟨c, Set.mem_insert _ _⟩
                ⟨u, Set.mem_insert_of_mem _ hu2⟩ := hcu
            let f : G.induce C₂ →g G.induce (insert c C₂) :=
              ⟨fun t => ⟨t.1, Set.mem_insert_of_mem _ t.2⟩, fun h => h⟩
            exact h1.reachable.trans ((hconn2 ⟨u, hu2⟩ ⟨x, hx2⟩).map f)
        exact Connected.mk fun x y => (hreach x).symm.trans (hreach y)
      classical
      have hcard1 : Fintype.card (insert c C₁ : Set V) < Fintype.card V := by
        rw [Set.fintypeCard_eq_ncard]
        have hbnot : b ∉ (insert c C₁ : Set V) := by
          rintro (h | h)
          · exact hcb h.symm
          · exact Set.disjoint_left.mp hdisj h hb2
        have hss : (insert c C₁ : Set V) ⊂ Set.univ := ⟨Set.subset_univ _, fun h => hbnot (h trivial)⟩
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
      have hcard2 : Fintype.card (insert c C₂ : Set V) < Fintype.card V := by
        rw [Set.fintypeCard_eq_ncard]
        have hanot : a ∉ (insert c C₂ : Set V) := by
          rintro (h | h)
          · exact hca h.symm
          · exact Set.disjoint_left.mp hdisj ha1 h
        have hss : (insert c C₂ : Set V) ⊂ Set.univ := ⟨Set.subset_univ _, fun h => hanot (h trivial)⟩
        simpa [Set.ncard_univ] using Set.ncard_lt_ncard hss (Set.toFinite _)
      obtain ⟨ch1⟩ := ih (Fintype.card (insert c C₁ : Set V)) (by omega)
        (G.induce (insert c C₁)) ⟨a, Set.mem_insert_of_mem _ ha1⟩ ⟨c, Set.mem_insert _ _⟩
        le_rfl (fun h => hca (congrArg Subtype.val h).symm) hG1conn h2c1
      obtain ⟨ch2⟩ := ih (Fintype.card (insert c C₂ : Set V)) (by omega)
        (G.induce (insert c C₂)) ⟨c, Set.mem_insert _ _⟩ ⟨b, Set.mem_insert_of_mem _ hb2⟩
        le_rfl (fun h => hcb (congrArg Subtype.val h)) hG2conn h2c2
      have hlen1 := ch1.hlen
      have hlen2 := ch2.hlen
      let Bcat : Fin (ch1.len + ch2.len) → Set V := fun i =>
        if h : i.1 < ch1.len then Subtype.val '' ch1.B ⟨i.1, h⟩
        else Subtype.val '' ch2.B ⟨i.1 - ch1.len, by omega⟩
      let ccat : Fin (ch1.len + ch2.len + 1) → V := fun i =>
        if h : i.1 ≤ ch1.len then (ch1.c ⟨i.1, by omega⟩).1
        else (ch2.c ⟨i.1 - ch1.len, by omega⟩).1
      have hccat_mid : ccat ⟨ch1.len, by omega⟩ = c := by
        simp [ccat, ch1.hclast]
      have hch2_c0 : (ch2.c ⟨0, by omega⟩).1 = c := congrArg Subtype.val ch2.hc0
      have hB1_sub : ∀ i : Fin ch1.len, ∀ v ∈ Subtype.val '' ch1.B i, v ∈ insert c C₁ := by
        rintro i v ⟨u, _, rfl⟩; exact u.2
      have hB2_sub : ∀ j : Fin ch2.len, ∀ v ∈ Subtype.val '' ch2.B j, v ∈ insert c C₂ := by
        rintro j v ⟨u, _, rfl⟩; exact u.2
      refine ⟨{
        len := ch1.len + ch2.len
        hlen := by omega
        B := Bcat
        c := ccat
        hc0 := by simp [ccat]; exact congrArg Subtype.val ch1.hc0
        hclast := by
          simp only [ccat, show ¬ (ch1.len + ch2.len ≤ ch1.len) by omega, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact congrArg Subtype.val ch2.hclast
        hmem_left := fun i => by
          dsimp only [Bcat, ccat]
          by_cases h : i.1 < ch1.len
          · simp only [h, ↓reduceDIte, show i.1 ≤ ch1.len by omega]
            exact ⟨ch1.c ⟨i.1, by omega⟩, ch1.hmem_left ⟨i.1, h⟩, rfl⟩
          · simp only [h, ↓reduceDIte]
            by_cases heq : i.1 = ch1.len
            · simp only [show i.1 ≤ ch1.len by omega, ↓reduceDIte]
              have hc1_eq : (ch1.c ⟨i.1, by omega⟩).1 = (ch2.c ⟨0, by omega⟩).1 := by
                have h1 : (⟨i.1, by omega⟩ : Fin (ch1.len + 1)) = ⟨ch1.len, by omega⟩ := Fin.ext heq
                rw [h1, ch1.hclast, hch2_c0]
              have h0 : (⟨i.1 - ch1.len, by omega⟩ : Fin (ch2.len + 1)) = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hc1_eq]
              exact ⟨ch2.c ⟨0, by omega⟩, h0 ▸ ch2.hmem_left ⟨i.1 - ch1.len, by omega⟩, rfl⟩
            · simp only [show ¬ (i.1 ≤ ch1.len) by omega, ↓reduceDIte]
              exact ⟨ch2.c ⟨i.1 - ch1.len, by omega⟩, ch2.hmem_left ⟨i.1 - ch1.len, by omega⟩, rfl⟩
        hmem_right := fun i => by
          dsimp only [Bcat, ccat]
          by_cases h : i.1 < ch1.len
          · simp only [h, ↓reduceDIte, show i.1 + 1 ≤ ch1.len by omega]
            exact ⟨ch1.c ⟨i.1 + 1, by omega⟩, ch1.hmem_right ⟨i.1, h⟩, rfl⟩
          · simp only [h, ↓reduceDIte, show ¬ (i.1 + 1 ≤ ch1.len) by omega]
            have hidx : i.1 + 1 - ch1.len = (i.1 - ch1.len) + 1 := by omega
            refine ⟨ch2.c ⟨i.1 + 1 - ch1.len, by omega⟩, ?_, rfl⟩
            convert ch2.hmem_right ⟨i.1 - ch1.len, by omega⟩ using 2
            exact Fin.ext hidx
        hne_ends := fun i => by
          dsimp only [ccat]
          by_cases h : i.1 < ch1.len
          · simp only [show i.1 ≤ ch1.len by omega, show i.1 + 1 ≤ ch1.len by omega, ↓reduceDIte]
            intro he
            exact ch1.hne_ends ⟨i.1, h⟩ (Subtype.ext he)
          · simp only [show ¬ (i.1 + 1 ≤ ch1.len) by omega, ↓reduceDIte]
            by_cases heq : i.1 = ch1.len
            · simp only [show i.1 ≤ ch1.len by omega, ↓reduceDIte]
              intro he
              have h1 : (ch1.c ⟨i.1, by omega⟩).1 = (ch2.c ⟨0, by omega⟩).1 := by
                have h' : (⟨i.1, by omega⟩ : Fin (ch1.len + 1)) = ⟨ch1.len, by omega⟩ := Fin.ext heq
                rw [h', ch1.hclast, hch2_c0]
              rw [h1] at he
              have hne2 := ch2.hne_ends ⟨0, by omega⟩
              apply hne2
              apply Subtype.ext
              have h2 : (⟨0 + 1, by omega⟩ : Fin (ch2.len + 1)) = ⟨i.1 + 1 - ch1.len, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [h2]; exact he
            · simp only [show ¬ (i.1 ≤ ch1.len) by omega, ↓reduceDIte]
              intro he
              apply ch2.hne_ends ⟨i.1 - ch1.len, by omega⟩
              apply Subtype.ext
              have h2 : (⟨i.1 - ch1.len + 1, by omega⟩ : Fin (ch2.len + 1)) =
                  ⟨i.1 + 1 - ch1.len, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h2]; exact he
        htwoConn := fun i => by
          by_cases h : i.1 < ch1.len
          · have hBeq : Bcat i = Subtype.val '' ch1.B ⟨i.1, h⟩ := by simp [Bcat, h]
            rw [hBeq]
            let e : ((G.induce (insert c C₁)).induce (ch1.B ⟨i.1, h⟩)) ≃g
                (G.induce (Subtype.val '' ch1.B ⟨i.1, h⟩)) :=
              { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
                invFun := fun u => ⟨⟨u.1, hB1_sub _ u.1 u.2⟩, by
                  obtain ⟨w, hw, hwe⟩ := u.2; convert hw using 1; exact Subtype.ext hwe.symm⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            exact (ch1.htwoConn ⟨i.1, h⟩).iso e
          · have hBeq : Bcat i = Subtype.val '' ch2.B ⟨i.1 - ch1.len, by omega⟩ := by simp [Bcat, h]
            rw [hBeq]
            let e : ((G.induce (insert c C₂)).induce (ch2.B ⟨i.1 - ch1.len, by omega⟩)) ≃g
                (G.induce (Subtype.val '' ch2.B ⟨i.1 - ch1.len, by omega⟩)) :=
              { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
                invFun := fun u => ⟨⟨u.1, hB2_sub _ u.1 u.2⟩, by
                  obtain ⟨w, hw, hwe⟩ := u.2; convert hw using 1; exact Subtype.ext hwe.symm⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            exact (ch2.htwoConn ⟨i.1 - ch1.len, by omega⟩).iso e
        hcover := fun v => by
          rcases hpart v with rfl | hv1 | hv2
          · obtain ⟨i, hi⟩ := ch1.hcover ⟨v, Set.mem_insert _ _⟩
            exact ⟨⟨i.1, by omega⟩, by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi, rfl⟩⟩
          · obtain ⟨i, hi⟩ := ch1.hcover ⟨v, Set.mem_insert_of_mem _ hv1⟩
            exact ⟨⟨i.1, by omega⟩, by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi, rfl⟩⟩
          · obtain ⟨j, hj⟩ := ch2.hcover ⟨v, Set.mem_insert_of_mem _ hv2⟩
            refine ⟨⟨ch1.len + j.1, by omega⟩, ?_⟩
            simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left]
            exact ⟨_, hj, rfl⟩
        hinter := fun i j hij v hvi hvj => by
          dsimp only [Bcat] at hvi hvj
          by_cases hi : i.1 < ch1.len
          · simp only [hi, ↓reduceDIte] at hvi
            by_cases hj : j.1 < ch1.len
            · simp only [hj, ↓reduceDIte] at hvj
              obtain ⟨u1, hu1, rfl⟩ := hvi
              obtain ⟨u2, hu2, hu2eq⟩ := hvj
              have hu12 : u1 = u2 := Subtype.ext hu2eq.symm
              subst hu12
              obtain ⟨hj_eq, hv_eq⟩ := ch1.hinter ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij u1 hu1 hu2
              refine ⟨hj_eq, ?_⟩
              simp [ccat, show i.1 + 1 ≤ ch1.len by omega, hv_eq]
            · simp only [hj, ↓reduceDIte] at hvj
              have hv1 := hB1_sub _ v hvi
              have hv2 := hB2_sub _ v hvj
              have hvc : v = c := by
                rcases hv1 with rfl | h1
                · rfl
                · rcases hv2 with rfl | h2
                  · rfl
                  · exact (Set.disjoint_left.mp hdisj h1 h2).elim
              subst v
              have hi_last : i.1 = ch1.len - 1 := by
                by_contra hne
                have hlt : i.1 < ch1.len - 1 := by omega
                obtain ⟨u1, hu1, hu1eq⟩ := hvi
                have hu1c : u1 = ⟨c, Set.mem_insert _ _⟩ := Subtype.ext hu1eq
                subst hu1c
                have hclast_mem : (⟨c, Set.mem_insert _ _⟩ : (insert c C₁ : Set V)) ∈
                    ch1.B ⟨ch1.len - 1, by omega⟩ := by
                  have := ch1.hmem_right ⟨ch1.len - 1, by omega⟩
                  have hidx : (⟨ch1.len - 1 + 1, by omega⟩ : Fin (ch1.len + 1)) =
                      ⟨ch1.len, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hidx, ch1.hclast] at this
                  exact this
                have ⟨heq1, hveq⟩ := ch1.hinter ⟨i.1, hi⟩ ⟨ch1.len - 1, by omega⟩
                  hlt _ hu1 hclast_mem
                have hne_end := ch1.hne_ends ⟨ch1.len - 1, by omega⟩
                apply hne_end
                have h1 : (⟨ch1.len - 1, by omega⟩ : Fin (ch1.len + 1)) =
                    ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp only at heq1 ⊢; omega)
                have h2 : (⟨ch1.len - 1 + 1, by omega⟩ : Fin (ch1.len + 1)) =
                    ⟨ch1.len, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [h1, h2, ch1.hclast, ← hveq]
              have hj_first : j.1 - ch1.len = 0 := by
                by_contra hne
                have hpos : 0 < j.1 - ch1.len := by omega
                obtain ⟨u2, hu2, hu2eq⟩ := hvj
                have hu2c : u2 = ⟨c, Set.mem_insert _ _⟩ := Subtype.ext hu2eq
                subst hu2c
                have hc0_mem : (⟨c, Set.mem_insert _ _⟩ : (insert c C₂ : Set V)) ∈
                    ch2.B ⟨0, by omega⟩ := by
                  have := ch2.hmem_left ⟨0, by omega⟩
                  rwa [ch2.hc0] at this
                have ⟨_, hveq⟩ := ch2.hinter ⟨0, by omega⟩
                  ⟨j.1 - ch1.len, by omega⟩ hpos _ hc0_mem hu2
                have hne_end := ch2.hne_ends ⟨0, by omega⟩
                apply hne_end
                rw [ch2.hc0, ← hveq]
              refine ⟨by omega, ?_⟩
              have h1 : (⟨i.1 + 1, by omega⟩ : Fin (ch1.len + ch2.len + 1)) =
                  ⟨ch1.len, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [h1, hccat_mid]
          · simp only [hi, ↓reduceDIte] at hvi
            have hj : ¬ j.1 < ch1.len := by omega
            simp only [hj, ↓reduceDIte] at hvj
            obtain ⟨u1, hu1, rfl⟩ := hvi
            obtain ⟨u2, hu2, hu2eq⟩ := hvj
            have hu12 : u1 = u2 := Subtype.ext hu2eq.symm
            subst hu12
            obtain ⟨hj_eq, hv_eq⟩ := ch2.hinter ⟨i.1 - ch1.len, by omega⟩
              ⟨j.1 - ch1.len, by omega⟩ (by dsimp only; omega) u1 hu1 hu2
            refine ⟨by dsimp only at hj_eq; omega, ?_⟩
            simp only [ccat, show ¬ (i.1 + 1 ≤ ch1.len) by omega, ↓reduceDIte]
            rw [hv_eq]
            congr 2
            ext; dsimp only; omega
        hedges := fun u v huv => by
          rcases hpart u with rfl | hu1 | hu2 <;> rcases hpart v with rfl | hv1 | hv2
          · exact (G.loopless.irrefl _ huv).elim
          · obtain ⟨i, hi1, hi2⟩ := ch1.hedges ⟨u, Set.mem_insert _ _⟩
              ⟨v, Set.mem_insert_of_mem _ hv1⟩ huv
            exact ⟨⟨i.1, by omega⟩, by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi1, rfl⟩,
              by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi2, rfl⟩⟩
          · obtain ⟨j, hj1, hj2⟩ := ch2.hedges ⟨u, Set.mem_insert _ _⟩
              ⟨v, Set.mem_insert_of_mem _ hv2⟩ huv
            refine ⟨⟨ch1.len + j.1, by omega⟩, ?_, ?_⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj1, rfl⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj2, rfl⟩
          · obtain ⟨i, hi1, hi2⟩ := ch1.hedges ⟨u, Set.mem_insert_of_mem _ hu1⟩
              ⟨v, Set.mem_insert _ _⟩ huv
            exact ⟨⟨i.1, by omega⟩, by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi1, rfl⟩,
              by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi2, rfl⟩⟩
          · obtain ⟨i, hi1, hi2⟩ := ch1.hedges ⟨u, Set.mem_insert_of_mem _ hu1⟩
              ⟨v, Set.mem_insert_of_mem _ hv1⟩ huv
            exact ⟨⟨i.1, by omega⟩, by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi1, rfl⟩,
              by simp only [Bcat, i.2, ↓reduceDIte]; exact ⟨_, hi2, rfl⟩⟩
          · exact (hnoedge u hu1 v hv2 huv).elim
          · obtain ⟨j, hj1, hj2⟩ := ch2.hedges ⟨u, Set.mem_insert_of_mem _ hu2⟩
              ⟨v, Set.mem_insert _ _⟩ huv
            refine ⟨⟨ch1.len + j.1, by omega⟩, ?_, ?_⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj1, rfl⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj2, rfl⟩
          · exact (hnoedge v hv1 u hu2 huv.symm).elim
          · obtain ⟨j, hj1, hj2⟩ := ch2.hedges ⟨u, Set.mem_insert_of_mem _ hu2⟩
              ⟨v, Set.mem_insert_of_mem _ hv2⟩ huv
            refine ⟨⟨ch1.len + j.1, by omega⟩, ?_, ?_⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj1, rfl⟩
            · simp only [Bcat, show ¬ (ch1.len + j.1 < ch1.len) by omega, ↓reduceDIte,
                Nat.add_sub_cancel_left]; exact ⟨_, hj2, rfl⟩
      }⟩

/-- Key 3-way trichotomy for any connected finite graph `C` with distinguished vertex `y` and
optional vertex `z`:
1. `C` is 2-connected, OR
2. `C` has an end-block `B` with cut-vertex `b'` such that `y ∉ B \ {b'}` and `z ∉ B \ {b'}`
   (and `B \ {b'}` is nonempty and closed under adjacency in `C` outside `b'`), OR
3. `z = some z0` with `z0 ≠ y` and `twoConn (addEdge C z0 y)`! -/
lemma connected_trichotomy {W : Type} [Fintype W] (C : SimpleGraph W)
    (hC : C.Connected) (hcard : 2 ≤ Fintype.card W) (y : W) (z : Option W) :
    twoConn C ∨
    (∃ (b' : W) (B : Set W), b' ∈ B ∧ (B \ {b'}).Nonempty ∧
      twoConn (C.induce B) ∧
      (∀ u ∈ B, u ≠ b' → ∀ v, C.Adj u v → v ∈ B) ∧
      (∀ u ∈ B, u ≠ b' → u ≠ y ∧ ∀ z0, z = some z0 → u ≠ z0)) ∨
    (∃ z0 : W, z = some z0 ∧ z0 ≠ y ∧ twoConn (addEdge C z0 y)) := by
  classical
  by_cases h2c : twoConn C
  · exact Or.inl h2c
  let GoodSide (K : Set W) : Prop :=
    ∃ c : W, c ∉ K ∧ K.Nonempty ∧ (C.induce K).Connected ∧
      (∀ u ∈ K, ∀ v, C.Adj u v → v ∈ K ∨ v = c) ∧
      (∃ w : W, w ≠ c ∧ w ∉ K) ∧
      y ∉ K ∧ (∀ z0, z = some z0 → z0 ∉ K)
  by_cases hgood : ∃ K : Set W, GoodSide K
  ·
    obtain ⟨K, hK, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT GoodSide Set.ncard hgood
    obtain ⟨c, hcK, hKne, hKconn, hKclosed, ⟨wout, hwoutc, hwoutK⟩, hyK, hzK⟩ := hK
    let B : Set W := insert c K
    have hc_adj : ∃ u ∈ K, C.Adj c u := by
      obtain ⟨k0, hk0⟩ := hKne
      obtain ⟨p⟩ := hC c k0
      have find : ∀ {x z : W} (hx : x ∉ K) (hz : z ∈ K) (q : C.Walk x z),
          ∃ u ∈ K, ∃ w, w ∉ K ∧ C.Adj w u := by
        intro x z hx hz q
        induction q with
        | nil => exact (hx hz).elim
        | @cons x v _ hxv qrest ih =>
          by_cases hv : v ∈ K
          · exact ⟨v, hv, x, hx, hxv⟩
          · exact ih hv hz
      obtain ⟨u, huK, w, hwK, hwu⟩ := find hcK hk0 p
      rcases hKclosed u huK w hwu.symm with hw | rfl
      · exact (hwK hw).elim
      · exact ⟨u, huK, hwu⟩
    have hBconn : (C.induce B).Connected := by
      obtain ⟨u, huK, hcu⟩ := hc_adj
      have : Nonempty B := ⟨⟨c, Set.mem_insert _ _⟩⟩
      have hreach : ∀ x : B, (C.induce B).Reachable ⟨c, Set.mem_insert _ _⟩ x := by
        rintro ⟨x, rfl | hxK⟩
        · exact .rfl
        · have h1 : (C.induce B).Adj ⟨c, Set.mem_insert _ _⟩ ⟨u, Set.mem_insert_of_mem _ huK⟩ := hcu
          let f : C.induce K →g C.induce B :=
            ⟨fun t => ⟨t.1, Set.mem_insert_of_mem _ t.2⟩, fun h => h⟩
          exact h1.reachable.trans ((hKconn ⟨u, huK⟩ ⟨x, hxK⟩).map f)
      exact Connected.mk fun a b => (hreach a).symm.trans (hreach b)
    have hB2c : twoConn (C.induce B) := by
      refine ⟨hBconn, fun w => ?_⟩
      rcases w.2 with hwc | hwK
      ·
        let f : C.induce K →g (C.induce B).induce {t : B | t ≠ w} :=
          ⟨fun u => ⟨⟨u.1, Set.mem_insert_of_mem _ u.2⟩, fun h =>
            hcK ((hwc ▸ congrArg Subtype.val h) ▸ u.2)⟩, fun h => h⟩
        apply hKconn.map f
        rintro ⟨⟨x, rfl | hxK⟩, hxw⟩
        · exact (hxw (Subtype.ext hwc.symm)).elim
        · exact ⟨⟨x, hxK⟩, rfl⟩
      ·
        by_contra hdisc
        let S' : Set W := {x | x ∈ B ∧ x ≠ w.1}
        have hcw : c ≠ w.1 := fun h => hcK (h ▸ hwK)
        have hex : ∃ u : S', ¬ (C.induce S').Reachable ⟨c, Set.mem_insert _ _, hcw⟩ u := by
          by_contra hall
          push Not at hall
          apply hdisc
          have : Nonempty S' := ⟨⟨c, Set.mem_insert _ _, hcw⟩⟩
          have hS'conn : (C.induce S').Connected :=
            Connected.mk fun a b => (hall a).symm.trans (hall b)
          let f : C.induce S' →g (C.induce B).induce {t : B | t ≠ w} :=
            ⟨fun t => ⟨⟨t.1, t.2.1⟩, fun h => t.2.2 (congrArg Subtype.val h)⟩, fun h => h⟩
          apply hS'conn.map f
          rintro ⟨⟨x, hxB⟩, hxw⟩
          exact ⟨⟨x, hxB, fun h => hxw (Subtype.ext h)⟩, rfl⟩
        obtain ⟨u0, hu0⟩ := hex
        let K' : Set W := {x | ∃ hx : x ∈ S', (C.induce S').Reachable ⟨x, hx⟩ u0}
        have hK'sub : K' ⊆ K := by
          rintro x ⟨⟨hxB, hxw⟩, hr⟩
          rcases hxB with rfl | hxK
          · exact (hu0 hr).elim
          · exact hxK
        have hwK' : w.1 ∉ K' := fun ⟨⟨_, h⟩, _⟩ => h rfl
        have hK'lt : K'.ncard < K.ncard :=
          Set.ncard_lt_ncard ⟨hK'sub, fun h => hwK' (h hwK)⟩ (Set.toFinite _)
        have hK'good : GoodSide K' := by
          refine ⟨w.1, hwK', ⟨u0.1, u0.2, .rfl⟩, ?_, ?_, ⟨c, hcw, fun h => hcK (hK'sub h)⟩,
            fun h => hyK (hK'sub h), fun z0 hz0 h => hzK z0 hz0 (hK'sub h)⟩
          · have : Nonempty K' := ⟨⟨u0.1, u0.2, .rfl⟩⟩
            have lift : ∀ {r t : S'} (q : (C.induce S').Walk r t) (ht : t = u0),
                (C.induce K').Reachable ⟨r.1, r.2, ⟨ht ▸ q⟩⟩ ⟨u0.1, u0.2, .rfl⟩ := by
              intro r t q
              induction q with
              | nil => intro ht; subst ht; exact .rfl
              | @cons r d _ hadj qrest ih =>
                intro ht
                have hstep : (C.induce K').Adj ⟨r.1, r.2, ⟨ht ▸ Walk.cons hadj qrest⟩⟩
                    ⟨d.1, d.2, ⟨ht ▸ qrest⟩⟩ := hadj
                exact hstep.reachable.trans (ih ht)
            have hto : ∀ a : K', (C.induce K').Reachable a ⟨u0.1, u0.2, .rfl⟩ := by
              rintro ⟨a, ha, ⟨p⟩⟩
              exact lift p rfl
            exact Connected.mk fun a b => (hto a).trans (hto b).symm
          · intro x hxK' v hxv
            by_cases hvw : v = w.1
            · exact Or.inr hvw
            · have hvB : v ∈ B := by
                rcases hKclosed x (hK'sub hxK') v hxv with hvK | rfl
                · exact Set.mem_insert_of_mem _ hvK
                · exact Set.mem_insert _ _
              obtain ⟨hxS', hrx⟩ := hxK'
              exact Or.inl ⟨⟨hvB, hvw⟩, (show (C.induce S').Adj ⟨v, hvB, hvw⟩ ⟨x, hxS'⟩ from
                hxv.symm).reachable.trans hrx⟩
        exact not_le_of_gt hK'lt (hmin hK'good hK'lt.le)
    refine Or.inr (Or.inl ⟨c, B, Set.mem_insert _ _, ?_, hB2c, ?_, ?_⟩)
    · obtain ⟨k0, hk0⟩ := hKne
      exact ⟨k0, Set.mem_insert_of_mem _ hk0, fun h => hcK (h ▸ hk0)⟩
    · intro u hu huc v huv
      rcases hu with rfl | huK
      · exact (huc rfl).elim
      · rcases hKclosed u huK v huv with hvK | rfl
        · exact Set.mem_insert_of_mem _ hvK
        · exact Set.mem_insert _ _
    · intro u hu huc
      rcases hu with rfl | huK
      · exact (huc rfl).elim
      · exact ⟨fun h => hyK (h ▸ huK), fun z0 hz0 h => hzK z0 hz0 (h ▸ huK)⟩
  ·
    push Not at hgood
    have hcomp_hits : ∀ (c : W) (u v : {w : W | w ≠ c}),
        ¬ (C.induce {w | w ≠ c}).Reachable u v →
        ∃ (r : W), (r = y ∨ z = some r) ∧ ∃ hr : r ≠ c,
          (C.induce {w | w ≠ c}).Reachable ⟨r, hr⟩ u := by
      intro c u v huv
      let Dc := C.induce {w | w ≠ c}
      let K : Set W := {x | ∃ hx : x ≠ c, Dc.Reachable ⟨x, hx⟩ u}
      have hcK : c ∉ K := fun ⟨h, _⟩ => h rfl
      have hKconn : (C.induce K).Connected := by
        have : Nonempty K := ⟨⟨u.1, u.2, .rfl⟩⟩
        have lift : ∀ {r t : {w | w ≠ c}} (q : Dc.Walk r t) (ht : t = u),
            (C.induce K).Reachable ⟨r.1, r.2, ⟨ht ▸ q⟩⟩ ⟨u.1, u.2, .rfl⟩ := by
          intro r t q
          induction q with
          | nil => intro ht; subst ht; exact .rfl
          | @cons r d _ hadj qrest ih =>
            intro ht
            have hstep : (C.induce K).Adj ⟨r.1, r.2, ⟨ht ▸ Walk.cons hadj qrest⟩⟩
                ⟨d.1, d.2, ⟨ht ▸ qrest⟩⟩ := hadj
            exact hstep.reachable.trans (ih ht)
        have hto : ∀ a : K, (C.induce K).Reachable a ⟨u.1, u.2, .rfl⟩ := by
          rintro ⟨a, ha, ⟨p⟩⟩
          exact lift p rfl
        exact Connected.mk fun a b => (hto a).trans (hto b).symm
      have hKclosed : ∀ x ∈ K, ∀ w, C.Adj x w → w ∈ K ∨ w = c := by
        rintro x ⟨hx, hrx⟩ w hxw
        by_cases hwc : w = c
        · exact Or.inr hwc
        · exact Or.inl ⟨hwc, (show Dc.Adj ⟨w, hwc⟩ ⟨x, hx⟩ from hxw.symm).reachable.trans hrx⟩
      have hvnotK : v.1 ∉ K := fun ⟨_, hrv⟩ => huv hrv.symm
      by_contra hno
      push Not at hno
      have hyK : y ∉ K := fun ⟨hyc, hry⟩ => hno y (Or.inl rfl) hyc hry
      have hzK : ∀ z0, z = some z0 → z0 ∉ K := fun z0 hz0 ⟨hzc, hrz⟩ =>
        hno z0 (Or.inr hz0) hzc hrz
      exact hgood K ⟨c, hcK, ⟨u.1, u.2, .rfl⟩, hKconn, hKclosed, ⟨v.1, v.2, hvnotK⟩, hyK, hzK⟩
    have hne_del : ∀ c : W, Nonempty {w : W | w ≠ c} := by
      intro c
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card W)
      by_cases h : a = c
      · exact ⟨⟨b, fun he => hab (h.trans he.symm)⟩⟩
      · exact ⟨⟨a, h⟩⟩
    have hcut0 : ∃ (c0 : W) (u0 v0 : {w | w ≠ c0}), ¬ (C.induce {w | w ≠ c0}).Reachable u0 v0 := by
      by_contra hall
      push Not at hall
      apply h2c
      refine ⟨hC, fun c => ?_⟩
      have := hne_del c
      exact Connected.mk fun u v => hall c u v
    obtain ⟨c0, u0, v0, huv0⟩ := hcut0
    obtain ⟨r1, hr1, hr1c, hr1u⟩ := hcomp_hits c0 u0 v0 huv0
    obtain ⟨r2, hr2, hr2c, hr2v⟩ := hcomp_hits c0 v0 u0 (fun h => huv0 h.symm)
    have hr12 : r1 ≠ r2 := fun he => huv0 (hr1u.symm.trans ((by subst he; exact hr2v)))
    have hz_some : ∃ z0 : W, z = some z0 ∧ z0 ≠ y := by
      rcases hr1 with rfl | h1 <;> rcases hr2 with rfl | h2
      · exact (hr12 rfl).elim
      · exact ⟨r2, h2, Ne.symm hr12⟩
      · exact ⟨r1, h1, hr12⟩
      · rw [h1] at h2; exact (hr12 (Option.some_injective _ h2)).elim
    obtain ⟨z0, hz0, hz0y⟩ := hz_some
    refine Or.inr (Or.inr ⟨z0, hz0, hz0y, hC.mono (le_addEdge C z0 y), fun c => ?_⟩)
    have := hne_del c
    refine Connected.mk fun u v => ?_
    by_cases hreach : (C.induce {w | w ≠ c}).Reachable u v
    · exact hreach.mono (fun _ _ h => Or.inl h)
    ·
      obtain ⟨ru, hru, hruc, hrur⟩ := hcomp_hits c u v hreach
      obtain ⟨rv, hrv, hrvc, hrvr⟩ := hcomp_hits c v u (fun h => hreach h.symm)
      have hru_rv : ru ≠ rv := fun he => hreach (hrur.symm.trans (by subst he; exact hrvr))
      have hru_yz : ru = y ∨ ru = z0 := hru.imp id (fun h => Option.some_injective _ (h.symm.trans hz0))
      have hrv_yz : rv = y ∨ rv = z0 := hrv.imp id (fun h => Option.some_injective _ (h.symm.trans hz0))
      have hadj_r : ((addEdge C z0 y).induce {w | w ≠ c}).Adj ⟨ru, hruc⟩ ⟨rv, hrvc⟩ := by
        refine Or.inr ⟨hz0y, ?_⟩
        rcases hru_yz with rfl | rfl <;> rcases hrv_yz with rfl | rfl
        · exact (hru_rv rfl).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hru_rv rfl).elim
      exact (hrur.symm.mono (fun _ _ h => Or.inl h)).trans
        (hadj_r.reachable.trans (hrvr.mono (fun _ _ h => Or.inl h)))

/-! ### Section 3: Cores of Types 1, 2, 3 and Facts 2 & 3 -/

/-- A path of length `j` inside a clique `K` ending at `t ∈ K`. -/
lemma exists_clique_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} (hclique : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    {t : V} (ht : t ∈ K) :
    ∀ j < K.card, ∃ a ∈ K, ∃ p : G.Walk a t, p.IsPath ∧ p.length = j ∧
      ∀ w ∈ p.support, w ∈ K := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨t, ht, .nil, .nil, rfl, fun w hw => by simp at hw; rwa [hw]⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, ha, p, hp, hplen, hpK⟩ := ih (by omega)
    have hcard_lt : p.support.toFinset.card < K.card := by
      have hle : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
      rw [Walk.length_support, hplen] at hle
      omega
    have hnot_sub : ¬ K ⊆ p.support.toFinset := fun h =>
      not_le_of_gt hcard_lt (Finset.card_le_card h)
    obtain ⟨w, hwK, hwnot⟩ := Finset.not_subset.mp hnot_sub
    rw [List.mem_toFinset] at hwnot
    have hwa : w ≠ a := fun h => hwnot (h ▸ Walk.start_mem_support p)
    refine ⟨w, hwK, Walk.cons (hclique w hwK a ha hwa) p, ?_, by simp [hplen], ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨hwnot, hp.support_nodup⟩
    · intro u hu
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hwK
      · exact hpK u hu

/-- A zigzag path of even length `2 * j` inside a complete bipartite pair `(T, S)`
starting at some `a ∈ T` and ending at `t ∈ T`. -/
lemma exists_biclique_even_path {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {T S : Finset V} (hdisj : Disjoint T S)
    (hbi : ∀ t ∈ T, ∀ s ∈ S, G.Adj t s) {t : V} (ht : t ∈ T) :
    ∀ j, j < T.card → j ≤ S.card →
      ∃ a ∈ T, ∃ p : G.Walk a t, p.IsPath ∧ p.length = 2 * j ∧
        (p.support.toFinset ∩ T).card = j + 1 ∧
        (p.support.toFinset ∩ S).card = j ∧
        ∀ w ∈ p.support, w ∈ T ∨ w ∈ S := by
  intro j
  induction j with
  | zero =>
    intro _ _
    refine ⟨t, ht, .nil, .nil, rfl, ?_, ?_, fun w hw => by simp at hw; exact Or.inl (hw ▸ ht)⟩
    · have : ({t} ∩ T : Finset V) = {t} := by ext w; simp [ht]
      simpa using congrArg Finset.card this
    · have : ({t} ∩ S : Finset V) = ∅ := by
        ext w; simp; rintro rfl hS; exact Finset.disjoint_left.mp hdisj ht hS
      simpa using congrArg Finset.card this
  | succ j ih =>
    intro hjT hjS
    obtain ⟨a, ha, p, hp, hplen, hcardT, hcardS, hpTS⟩ := ih (by omega) (by omega)
    have hnsS : ¬ S ⊆ p.support.toFinset := by
      intro hsub
      have : S ⊆ p.support.toFinset ∩ S := Finset.subset_inter hsub (Finset.Subset.refl _)
      have hle := Finset.card_le_card this
      omega
    obtain ⟨s, hsS, hsnot⟩ := Finset.not_subset.mp hnsS
    rw [List.mem_toFinset] at hsnot
    have hnsT : ¬ T ⊆ p.support.toFinset := by
      intro hsub
      have : T ⊆ p.support.toFinset ∩ T := Finset.subset_inter hsub (Finset.Subset.refl _)
      have hle := Finset.card_le_card this
      omega
    obtain ⟨t', ht'T, ht'not⟩ := Finset.not_subset.mp hnsT
    rw [List.mem_toFinset] at ht'not
    have ht's : t' ≠ s := fun h => Finset.disjoint_left.mp hdisj ht'T (h ▸ hsS)
    let p' : G.Walk t' t := Walk.cons (hbi t' ht'T s hsS) (Walk.cons (hbi a ha s hsS).symm p)
    have hp'_supp : p'.support = t' :: s :: p.support := rfl
    have hp'_path : p'.IsPath := by
      rw [Walk.isPath_def, hp'_supp, List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [ht's, ht'not], hsnot, hp.support_nodup⟩
    have ht'notS : t' ∉ S := Finset.disjoint_left.mp hdisj ht'T
    have hsnotT : s ∉ T := Finset.disjoint_right.mp hdisj hsS
    refine ⟨t', ht'T, p', hp'_path, by simp [p', hplen]; omega, ?_, ?_, ?_⟩
    · have hEq : p'.support.toFinset ∩ T = insert t' (p.support.toFinset ∩ T) := by
        ext w; simp [hp'_supp, hsnotT, ht'T]
      rw [hEq, Finset.card_insert_of_notMem (by simp [ht'not]), hcardT]
    · have hEq : p'.support.toFinset ∩ S = insert s (p.support.toFinset ∩ S) := by
        ext w; simp [hp'_supp, ht'notS, hsS]
      rw [hEq, Finset.card_insert_of_notMem (by simp [hsnot]), hcardS]
    · intro w hw
      rw [hp'_supp] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl ht'T
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inr hsS
        · exact hpTS w hw

/-- Definition of an `ℓ`-core of type `typ ∈ {1, 2, 3}` with respect to `(x, y)` in `G`. -/
structure Core {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y : V) where
  typ : ℕ
  l : ℕ
  T : Finset V
  S : Finset V
  htyp : typ = 1 ∨ typ = 2 ∨ typ = 3
  hxT : x ∉ T
  hxS : x ∉ S
  hyT : y ∉ T
  hyS : y ∉ S
  hdisjTS : Disjoint T S
  hspec :
    (typ = 1 ∧ 1 ≤ l ∧ S = ∅ ∧ T.card = l + 1 ∧
      (∀ t ∈ T, G.Adj x t) ∧ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)) ∨
    (typ = 2 ∧ 2 ≤ l ∧ S.card = 2 ∧ T.card = l ∧
      (∀ s ∈ S, G.Adj x s) ∧ (∀ s ∈ S, ∀ t ∈ T, G.Adj s t) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) ∧ (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)) ∨
    (typ = 3 ∧ S.card = l ∧ max (l + 1) 2 ≤ T.card ∧
      (∀ t ∈ T, G.Adj x t) ∧ (∀ t ∈ T, ∀ s ∈ S, G.Adj t s) ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v))

def Core.verts {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V} (H : Core G x y) :
    Finset V :=
  insert x (H.T ∪ H.S)

lemma Core.hy_notMem_verts {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (H : Core G x y) : y ∉ H.verts := by
  simp [Core.verts, hxy.symm, H.hyT, H.hyS]

/-- Fact 2(2): For any `t ∈ H.T`, `H` contains `H.l + 1` semi-admissible `(x, t)`-paths:
- Type 1: lengths `1, 2, ..., l + 1` (step 1)
- Type 2: lengths `2, 3, ..., l + 2` (step 1)
- Type 3: lengths `1, 3, ..., 2l + 1` (step 2)
All vertices of each path lie in `H.verts`. -/
lemma Core.paths_to_T {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (H : Core G x y) :
    ∃ aQ dQ : ℕ, 1 ≤ aQ ∧ (dQ = 1 ∨ dQ = 2) ∧
      (H.typ = 1 → aQ = 1 ∧ dQ = 1) ∧
      (H.typ = 2 → aQ = 2 ∧ dQ = 1) ∧
      (H.typ = 3 → aQ = 1 ∧ dQ = 2) ∧
      ∀ t ∈ H.T, ∀ j < H.l + 1, ∃ q : G.Walk x t, q.IsPath ∧ q.length = aQ + dQ * j ∧
        ∀ w ∈ q.support, w ∈ H.verts := by
  rcases H.hspec with ⟨htyp, hl, _, hTcard, hxT, hTcl⟩ |
      ⟨htyp, hl, hScard, hTcard, hxS, hST, hTcl, _⟩ |
      ⟨htyp, hScard, hTcard, hxT, hTS, _, _⟩
  ·
    refine ⟨1, 1, le_rfl, Or.inl rfl, fun _ => ⟨rfl, rfl⟩, by omega, by omega, fun t ht j hj => ?_⟩
    obtain ⟨a, ha, p, hp, hplen, hpT⟩ := exists_clique_path hTcl ht j (by omega)
    refine ⟨Walk.cons (hxT a ha) p, ?_, by simp [hplen]; omega, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨fun hx => H.hxT (hpT x hx), hp.support_nodup⟩
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpT w hw))
  ·
    refine ⟨2, 1, by omega, Or.inl rfl, by omega, fun _ => ⟨rfl, rfl⟩, by omega, fun t ht j hj => ?_⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, hs12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.S.card)
    by_cases hjl : j < H.l
    · obtain ⟨a, ha, p, hp, hplen, hpT⟩ := exists_clique_path hTcl ht j (by omega)
      have hs₁T : s₁ ∉ H.T := Finset.disjoint_right.mp H.hdisjTS hs₁
      have hxs₁ : x ≠ s₁ := fun h => H.hxS (h ▸ hs₁)
      refine ⟨Walk.cons (hxS s₁ hs₁) (Walk.cons (hST s₁ hs₁ a ha) p), ?_,
        by simp [hplen]; omega, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
        exact ⟨by simp only [List.mem_cons, not_or]; exact ⟨hxs₁, fun hx => H.hxT (hpT x hx)⟩,
          fun hs => hs₁T (hpT s₁ hs), hp.support_nodup⟩
      · intro w hw
        rw [Walk.support_cons, Walk.support_cons] at hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Finset.mem_insert_self _ _
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs₁)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpT w hw))
    ·
      have hjeq : j = H.l := by omega
      have hTerase_card : (H.T.erase t).card = H.l - 1 := by
        rw [Finset.card_erase_of_mem ht, hTcard]
      obtain ⟨t₁, ht₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (H.T.erase t).card)
      have ht₁_ne : t₁ ≠ t := (Finset.mem_erase.mp ht₁_er).1
      have ht₁T : t₁ ∈ H.T := (Finset.mem_erase.mp ht₁_er).2
      let T' := H.T.erase t₁
      have ht_T' : t ∈ T' := Finset.mem_erase.mpr ⟨ht₁_ne.symm, ht⟩
      have hT'_card : T'.card = H.l - 1 := by rw [Finset.card_erase_of_mem ht₁T, hTcard]
      have hT'cl : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → G.Adj u v :=
        fun u hu v hv => hTcl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      obtain ⟨a, haT', p, hp, hplen, hpT'⟩ := exists_clique_path hT'cl ht_T' (H.l - 2) (by omega)
      have haT : a ∈ H.T := Finset.mem_of_mem_erase haT'
      have hs₁T : s₁ ∉ H.T := Finset.disjoint_right.mp H.hdisjTS hs₁
      have hs₂T : s₂ ∉ H.T := Finset.disjoint_right.mp H.hdisjTS hs₂
      have hxs₁ : x ≠ s₁ := fun h => H.hxS (h ▸ hs₁)
      have hxs₂ : x ≠ s₂ := fun h => H.hxS (h ▸ hs₂)
      have hxt₁ : x ≠ t₁ := fun h => H.hxT (h ▸ ht₁T)
      have hs₁t₁ : s₁ ≠ t₁ := fun h => hs₁T (h ▸ ht₁T)
      have hs₂t₁ : s₂ ≠ t₁ := fun h => hs₂T (h ▸ ht₁T)
      have hpT : ∀ w ∈ p.support, w ∈ H.T := fun w hw => Finset.mem_of_mem_erase (hpT' w hw)
      have ht₁notp : t₁ ∉ p.support := fun h => (Finset.mem_erase.mp (hpT' t₁ h)).1 rfl
      refine ⟨Walk.cons (hxS s₁ hs₁) (Walk.cons (hST s₁ hs₁ t₁ ht₁T)
        (Walk.cons (hST s₂ hs₂ t₁ ht₁T).symm (Walk.cons (hST s₂ hs₂ a haT) p))), ?_,
        by simp [hplen, hjeq]; omega, ?_⟩
      · rw [Walk.isPath_def]
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
        refine ⟨⟨hxs₁, hxt₁, hxs₂, fun hx => H.hxT (hpT x hx)⟩,
          ⟨hs₁t₁, hs12, fun hs => hs₁T (hpT s₁ hs)⟩,
          ⟨hs₂t₁.symm, ht₁notp⟩,
          ⟨fun hs => hs₂T (hpT s₂ hs), hp.support_nodup⟩⟩
      · intro w hw
        simp only [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs₁)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ht₁T)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs₂)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpT w hw))
  ·
    refine ⟨1, 2, le_rfl, Or.inr rfl, by omega, by omega, fun _ => ⟨rfl, rfl⟩, fun t ht j hj => ?_⟩
    obtain ⟨a, ha, p, hp, hplen, _, _, hpTS⟩ :=
      exists_biclique_even_path H.hdisjTS hTS ht j (by omega) (by omega)
    refine ⟨Walk.cons (hxT a ha) p, ?_, by simp [hplen]; omega, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, hp.support_nodup⟩
      rcases hpTS x hx with hx' | hx'
      · exact H.hxT hx'
      · exact H.hxS hx'
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Finset.mem_insert_self _ _
      · rcases hpTS w hw with hw' | hw'
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw')
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw')

/-- Fact 2(2) avoiding one vertex `t' ∈ T \ {t}`:
- Type 1: `l` paths of lengths `1, 2, ..., l` in `H - t'`
- Type 3 with `|T| ≥ l + 2`: `l + 1` paths of lengths `1, 3, ..., 2l + 1` in `H - t'`
- Type 3 with `|T| = l + 1` (and `l ≥ 1`): `l` paths of lengths `1, 3, ..., 2l - 1` in `H - t'` -/
lemma Core.paths_to_T_avoiding {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (H : Core G x y) (h13 : H.typ = 1 ∨ H.typ = 3)
    {t' : V} (ht' : t' ∈ H.T) :
    let eps := if H.T.card = H.l + 1 then 1 else 0
    ∃ aQ dQ : ℕ, 1 ≤ aQ ∧ (dQ = 1 ∨ dQ = 2) ∧
      ∀ t ∈ H.T, t ≠ t' → ∀ j < H.l - eps + 1,
        ∃ q : G.Walk x t, q.IsPath ∧ q.length = aQ + dQ * j ∧
          (∀ w ∈ q.support, w ∈ H.verts ∧ w ≠ t') := by
  intro eps
  let T' := H.T.erase t'
  have hT'card : T'.card = H.T.card - 1 := Finset.card_erase_of_mem ht'
  rcases H.hspec with ⟨htyp, hl, _, hTcard, hxT, hTcl⟩ | ⟨htyp, _⟩ |
      ⟨htyp, hScard, hTcard, hxT, hTS, _, _⟩
  ·
    have heps : eps = 1 := by simp [eps, hTcard]
    refine ⟨1, 1, le_rfl, Or.inl rfl, fun t ht hne j hj => ?_⟩
    have htT' : t ∈ T' := Finset.mem_erase.mpr ⟨hne, ht⟩
    have hT'cl : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → G.Adj u v :=
      fun u hu v hv => hTcl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    obtain ⟨a, ha, p, hp, hplen, hpT'⟩ := exists_clique_path hT'cl htT' j (by omega)
    have haT : a ∈ H.T := Finset.mem_of_mem_erase ha
    refine ⟨Walk.cons (hxT a haT) p, ?_, by simp [hplen]; omega, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨fun hx => H.hxT (Finset.mem_of_mem_erase (hpT' x hx)), hp.support_nodup⟩
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨Finset.mem_insert_self _ _, fun h => H.hxT (h ▸ ht')⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_of_mem_erase (hpT' w hw))),
          (Finset.mem_erase.mp (hpT' w hw)).1⟩
  · omega
  ·
    have hdisj' : Disjoint T' H.S := H.hdisjTS.mono_left (Finset.erase_subset _ _)
    have hTS' : ∀ u ∈ T', ∀ s ∈ H.S, G.Adj u s := fun u hu => hTS u (Finset.mem_of_mem_erase hu)
    refine ⟨1, 2, le_rfl, Or.inr rfl, fun t ht hne j hj => ?_⟩
    have htT' : t ∈ T' := Finset.mem_erase.mpr ⟨hne, ht⟩
    have hjT' : j < T'.card := by
      dsimp only [eps] at hj; split_ifs at hj <;> omega
    have hjS : j ≤ H.S.card := by
      dsimp only [eps] at hj; split_ifs at hj <;> omega
    obtain ⟨a, ha, p, hp, hplen, _, _, hpTS⟩ := exists_biclique_even_path hdisj' hTS' htT' j hjT' hjS
    have haT : a ∈ H.T := Finset.mem_of_mem_erase ha
    refine ⟨Walk.cons (hxT a haT) p, ?_, by simp [hplen]; omega, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, hp.support_nodup⟩
      rcases hpTS x hx with hx' | hx'
      · exact H.hxT (Finset.mem_of_mem_erase hx')
      · exact H.hxS hx'
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨Finset.mem_insert_self _ _, fun h => H.hxT (h ▸ ht')⟩
      · rcases hpTS w hw with hw' | hw'
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_of_mem_erase hw')),
            (Finset.mem_erase.mp hw').1⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hw'),
            fun h => Finset.disjoint_left.mp H.hdisjTS ht' (h ▸ hw')⟩

/-- Fact 2(1) for type 2: for any `s ∈ S`, `H` contains `l` admissible `(x, s)`-paths
of lengths `3, 4, ..., l + 2`. -/
lemma Core.paths_to_S_type2 {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (H : Core G x y) (h2 : H.typ = 2) :
    ∀ s ∈ H.S, ∀ j < H.l, ∃ q : G.Walk x s, q.IsPath ∧ q.length = 3 + j ∧
      ∀ w ∈ q.support, w ∈ H.verts := by
  rcases H.hspec with ⟨htyp, _⟩ | ⟨_, hl, hScard, hTcard, hxS, hST, hTcl, _⟩ | ⟨htyp, _⟩
  · omega
  · intro s hs j hj
    have hSerase : (H.S.erase s).card = 1 := by rw [Finset.card_erase_of_mem hs, hScard]
    obtain ⟨s', hs'er⟩ := Finset.card_pos.mp (by omega : 0 < (H.S.erase s).card)
    have hs'ne : s' ≠ s := (Finset.mem_erase.mp hs'er).1
    have hs'S : s' ∈ H.S := (Finset.mem_erase.mp hs'er).2
    obtain ⟨t, htT⟩ := Finset.card_pos.mp (by omega : 0 < H.T.card)
    obtain ⟨a, haT, p, hp, hplen, hpT⟩ := exists_clique_path hTcl htT j (by omega)
    have hsT : s ∉ H.T := Finset.disjoint_right.mp H.hdisjTS hs
    have hs'T : s' ∉ H.T := Finset.disjoint_right.mp H.hdisjTS hs'S
    have hxs' : x ≠ s' := fun h => H.hxS (h ▸ hs'S)
    have hxs : x ≠ s := fun h => H.hxS (h ▸ hs)
    let p_ts : G.Walk a s := p.append (Walk.cons (hST s hs t htT).symm .nil)
    have hp_ts : p_ts.IsPath := by
      apply Walk.isPath_append_of_inter hp
      · rw [Walk.isPath_def]; simp [show t ≠ s from fun h => hsT (h ▸ htT)]
      · intro w hwp hws
        simp at hws
        rcases hws with rfl | h
        · rfl
        · exact (hsT (h ▸ hpT w hwp)).elim
    have hp_ts_supp : ∀ w ∈ p_ts.support, w ∈ H.T ∨ w = s := by
      intro w hw
      rw [Walk.support_append] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact Or.inl (hpT w hw)
      · simp at hw; exact Or.inr hw
    refine ⟨Walk.cons (hxS s' hs'S) (Walk.cons (hST s' hs'S a haT) p_ts), ?_,
      by simp [p_ts, hplen]; omega, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hp_ts.support_nodup⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨hxs', fun hx => ?_⟩
        rcases hp_ts_supp x hx with hxT | hxs'
        · exact H.hxT hxT
        · exact hxs hxs'
      · intro hs'm
        rcases hp_ts_supp s' hs'm with hs'mT | hs'ms
        · exact hs'T hs'mT
        · exact hs'ne hs'ms
    · intro w hw
      rw [Walk.support_cons, Walk.support_cons] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Finset.mem_insert_self _ _
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs'S)
        · rcases hp_ts_supp w hw with hwT | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hwT)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)
  · omega

/-- Fact 2(1) for type 3 (also generalizes to any biclique `x ∨ T' ∨ S'` with `|T'| ≥ |S'|`!):
Given `x ∉ T' ∪ S'`, disjoint `T', S'`, `x` adj to all of `T'`, `T'` complete to `S'`,
for any `s ∈ S'` and any `j < min T'.card S'.card`, there is an `(x, s)`-path of length `2 * j + 2`
inside `insert x (T' ∪ S')`. -/
lemma exists_biclique_paths_to_S {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x : V} {T' S' : Finset V} (hxT : x ∉ T') (hxS : x ∉ S') (hdisj : Disjoint T' S')
    (hxadj : ∀ t ∈ T', G.Adj x t) (hbi : ∀ t ∈ T', ∀ s ∈ S', G.Adj t s) :
    ∀ s ∈ S', ∀ j < min T'.card S'.card,
      ∃ q : G.Walk x s, q.IsPath ∧ q.length = 2 + 2 * j ∧
        ∀ w ∈ q.support, w ∈ insert x (T' ∪ S') := by
  intro s hs j hj
  have hTpos : 0 < T'.card := by omega
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hTpos
  let S₀ := S'.erase s
  have hS₀card : S₀.card = S'.card - 1 := Finset.card_erase_of_mem hs
  have hdisj₀ : Disjoint T' S₀ := hdisj.mono_right (Finset.erase_subset _ _)
  have hbi₀ : ∀ t ∈ T', ∀ u ∈ S₀, G.Adj t u := fun t ht u hu => hbi t ht u (Finset.mem_of_mem_erase hu)
  obtain ⟨a, haT, p, hp, hplen, _, _, hpTS₀⟩ :=
    exists_biclique_even_path hdisj₀ hbi₀ ht₀ j (by omega) (by omega)
  have hsnotp : s ∉ p.support := by
    intro hsp
    rcases hpTS₀ s hsp with hsT | hsS₀
    · exact Finset.disjoint_right.mp hdisj hs hsT
    · exact (Finset.mem_erase.mp hsS₀).1 rfl
  have hts : t₀ ≠ s := fun h => Finset.disjoint_left.mp hdisj ht₀ (h ▸ hs)
  let p_s : G.Walk a s := p.append (Walk.cons (hbi t₀ ht₀ s hs) .nil)
  have hp_s : p_s.IsPath := by
    apply Walk.isPath_append_of_inter hp
    · rw [Walk.isPath_def]; simp [hts]
    · intro w hwp hws
      simp at hws
      rcases hws with rfl | rfl
      · rfl
      · exact (hsnotp hwp).elim
  have hp_s_supp : ∀ w ∈ p_s.support, w ∈ T' ∨ w ∈ S' := by
    intro w hw
    rw [Walk.support_append] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases hpTS₀ w hw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_of_mem_erase h2)
    · simp at hw; exact Or.inr (hw ▸ hs)
  refine ⟨Walk.cons (hxadj a haT) p_s, ?_, by simp [p_s, hplen]; omega, ?_⟩
  · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, hp_s.support_nodup⟩
    rcases hp_s_supp x hx with h1 | h2
    · exact hxT h1
    · exact hxS h2
  · intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact Finset.mem_insert_self _ _
    · rcases hp_s_supp w hw with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)

/-- Connected component of `y` in `G - X` (when `y ∉ X`). -/
def compOf {V : Type} (G : SimpleGraph V) (X : Set V) (y : V) : Set V :=
  {v | ∃ (hv : v ∉ X) (hy : y ∉ X), (G.induce Xᶜ).Reachable ⟨v, hv⟩ ⟨y, hy⟩}

lemma mem_compOf_self {V : Type} {G : SimpleGraph V} {X : Set V} {y : V} (hy : y ∉ X) :
    y ∈ compOf G X y :=
  ⟨hy, hy, .rfl⟩

lemma compOf_disjoint {V : Type} {G : SimpleGraph V} {X : Set V} {y : V} :
    Disjoint (compOf G X y) X :=
  Set.disjoint_left.mpr fun _ ⟨hv, _, _⟩ hvX => hv hvX

lemma compOf_closed {V : Type} {G : SimpleGraph V} {X : Set V} {y : V}
    {u v : V} (hu : u ∈ compOf G X y) (huv : G.Adj u v) :
    v ∈ compOf G X y ∨ v ∈ X := by
  by_cases hv : v ∈ X
  · exact Or.inr hv
  · obtain ⟨huX, hyX, hru⟩ := hu
    exact Or.inl ⟨hv, hyX, (show (G.induce Xᶜ).Adj ⟨v, hv⟩ ⟨u, huX⟩ from huv.symm).reachable.trans hru⟩

lemma compOf_connected {V : Type} {G : SimpleGraph V} {X : Set V} {y : V} (hy : y ∉ X) :
    (G.induce (compOf G X y)).Connected := by
  have hyC : y ∈ compOf G X y := mem_compOf_self hy
  have : Nonempty (compOf G X y) := ⟨⟨y, hyC⟩⟩
  have lift : ∀ {a b : (Xᶜ : Set V)} (q : (G.induce Xᶜ).Walk a b) (hb : b = ⟨y, hy⟩),
      (G.induce (compOf G X y)).Reachable ⟨a.1, a.2, hy, ⟨hb ▸ q⟩⟩ ⟨y, hyC⟩ := by
    intro a b q
    induction q with
    | nil => intro hb; subst hb; exact .rfl
    | @cons a d _ hadj qrest ih =>
      intro hb
      have hstep : (G.induce (compOf G X y)).Adj
          ⟨a.1, a.2, hy, ⟨hb ▸ Walk.cons hadj qrest⟩⟩
          ⟨d.1, d.2, hy, ⟨hb ▸ qrest⟩⟩ := hadj
      exact hstep.reachable.trans (ih hb)
  have hto : ∀ u : compOf G X y, (G.induce (compOf G X y)).Reachable u ⟨y, hyC⟩ := by
    rintro ⟨u, huX, _, ⟨p⟩⟩
    exact lift p rfl
  exact Connected.mk fun a b => (hto a).trans (hto b).symm

/-- Every `u ∈ compOf G X y` has a simple `(u, y)`-path in `G` staying inside `compOf G X y`. -/
lemma compOf_exists_path {V : Type} {G : SimpleGraph V} {X : Set V} {y : V}
    {u : V} (hu : u ∈ compOf G X y) :
    ∃ p : G.Walk u y, p.IsPath ∧ ∀ w ∈ p.support, w ∈ compOf G X y := by
  classical
  have hy : y ∉ X := hu.2.1
  obtain ⟨q⟩ := (compOf_connected (G := G) hy) ⟨u, hu⟩ ⟨y, mem_compOf_self hy⟩
  let p0 := q.toPath
  exact ⟨liftWalk p0.1, isPath_liftWalk p0.2, fun w hw => mem_of_mem_support_liftWalk p0.1 hw⟩

/-- In a 2-connected graph `G`, if `y ∉ X` and `x ∈ X`, `x' ∈ X \ {x}`, then `compOf G X y`
has a neighbor in `X \ {x}`. -/
lemma compOf_has_neighbor_ne {V : Type} {G : SimpleGraph V} (hG : twoConn G)
    {X : Set V} {x y : V} (hxX : x ∈ X) (hy : y ∉ X) {x' : V} (hx'X : x' ∈ X) (hx'ne : x' ≠ x) :
    ∃ c ∈ compOf G X y, ∃ u ∈ X, u ≠ x ∧ G.Adj c u := by
  have hyx : y ≠ x := fun h => hy (h ▸ hxX)
  obtain ⟨p⟩ := (hG.2 x) ⟨y, hyx⟩ ⟨x', hx'ne⟩
  have find : ∀ {a b : {v : V | v ≠ x}} (ha : a.1 ∈ compOf G X y) (hb : b.1 ∈ X)
      (q : (G.induce {v | v ≠ x}).Walk a b),
      ∃ c ∈ compOf G X y, ∃ u ∈ X, u ≠ x ∧ G.Adj c u := by
    intro a b ha hb q
    induction q with
    | nil => exact (Set.disjoint_left.mp compOf_disjoint ha hb).elim
    | @cons a d _ hadj qrest ih =>
      rcases compOf_closed ha hadj with hdC | hdX
      · exact ih hdC hb
      · exact ⟨a.1, ha, d.1, hdX, d.2, hadj⟩
  exact find (mem_compOf_self hy) hx'X p

/-- Fact 3: If `G` is 2-connected, `H` is an `l`-core w.r.t. `(x, y)` (`x ≠ y`), and `G` has NO
`m` admissible `(x, y)`-paths (`1 ≤ m`), then:
(1) `H.l ≤ m - 1`
(2) if `∃ c ∈ compOf G H.verts y, ∃ t ∈ H.T, G.Adj c t`, then `H.l ≤ m - 2`. -/
lemma Core.l_bounds {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hG : twoConn G) (H : Core G x y) {m : ℕ} (hm : 1 ≤ m)
    (hno : ¬ HasAdmPaths G x y m) :
    H.l ≤ m - 1 ∧
    ((∃ c ∈ compOf G (H.verts : Set V) y, ∃ t ∈ H.T, G.Adj c t) → H.l ≤ m - 2) := by
  have hyH : y ∉ (H.verts : Set V) := by simpa using H.hy_notMem_verts hxy
  have h2 : (∃ c ∈ compOf G (H.verts : Set V) y, ∃ t ∈ H.T, G.Adj c t) → H.l ≤ m - 2 := by
    rintro ⟨c, hcC, t, htT, hct⟩
    by_contra hgt
    have hle : m ≤ H.l + 1 := by omega
    obtain ⟨pC, hpC, hpCsupp⟩ := compOf_exists_path hcC
    let p_ty : G.Walk t y := Walk.cons hct.symm pC
    have hp_ty : p_ty.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun htC => ?_, hpC.support_nodup⟩
      have htH : t ∈ (H.verts : Set V) := by
        simp [Core.verts, htT]
      exact Set.disjoint_left.mp compOf_disjoint (hpCsupp t htC) htH
    obtain ⟨aQ, dQ, haQ, hdQ, _, _, _, hpathsT⟩ := H.paths_to_T
    have hadm : HasAdmPaths G x y (1 + (H.l + 1) - 1) := by
      apply combine_semiAdmPaths 1 (H.l + 1) p_ty.length 1 aQ dQ le_rfl (by omega)
        (by simp [p_ty]) haQ (Or.inl rfl) hdQ
      intro i hi
      refine ⟨t, p_ty, hp_ty, by omega, fun j hj => ?_⟩
      obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t htT j hj
      refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
      simp only [p_ty, Walk.support_cons, List.mem_cons] at hwp
      rcases hwp with rfl | hwp
      · rfl
      · exact (Set.disjoint_left.mp compOf_disjoint (hpCsupp w hwp) (hqH w hwq)).elim
    obtain ⟨a, s, ha, hs, hlen⟩ := hadm
    exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩
  refine ⟨?_, h2⟩
  by_cases hl0 : H.l = 0
  · omega
  have hTne : H.T.Nonempty := by
    rcases H.hspec with ⟨_, _, _, hTcard, _, _⟩ | ⟨_, _, _, hTcard, _, _, _, _⟩ | ⟨_, _, hTcard, _, _, _, _⟩ <;>
      exact Finset.card_pos.mp (by omega)
  obtain ⟨t0, ht0⟩ := hTne
  have ht0H : t0 ∈ (H.verts : Set V) := by simp [Core.verts, ht0]
  have ht0x : t0 ≠ x := fun h => H.hxT (h ▸ ht0)
  have hC_meets : ∃ c ∈ compOf G (H.verts : Set V) y, ∃ u ∈ H.T ∪ H.S, G.Adj c u := by
    obtain ⟨p⟩ := (hG.2 x) ⟨y, hxy.symm⟩ ⟨t0, ht0x⟩
    have find : ∀ {a b : {v : V | v ≠ x}} (ha : a.1 ∈ compOf G (H.verts : Set V) y)
        (hb : b.1 ∈ (H.verts : Set V)) (q : (G.induce {v | v ≠ x}).Walk a b),
        ∃ c ∈ compOf G (H.verts : Set V) y, ∃ u ∈ H.T ∪ H.S, G.Adj c u := by
      intro a b ha hb q
      induction q with
      | nil => exact (Set.disjoint_left.mp compOf_disjoint ha hb).elim
      | @cons a d _ hadj qrest ih =>
        rcases compOf_closed ha hadj with hdC | hdH
        · exact ih hdC hb
        · have hdTS : d.1 ∈ H.T ∪ H.S := by
            have hdH' : d.1 ∈ insert x (H.T ∪ H.S) := hdH
            rcases Finset.mem_insert.mp hdH' with hdx | hdTS
            · exact (d.2 hdx).elim
            · exact hdTS
          exact ⟨a.1, ha, d.1, hdTS, hadj⟩
    exact find (mem_compOf_self hyH) ht0H p
  obtain ⟨c, hcC, u, huTS, hcu⟩ := hC_meets
  rcases Finset.mem_union.mp huTS with huT | huS
  · have := h2 ⟨c, hcC, u, huT, hcu⟩; omega
  ·
    by_contra hgt
    have hle : m ≤ H.l := by omega
    obtain ⟨pC, hpC, hpCsupp⟩ := compOf_exists_path hcC
    let p_uy : G.Walk u y := Walk.cons hcu.symm pC
    have hp_uy : p_uy.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun huC => ?_, hpC.support_nodup⟩
      have huH : u ∈ (H.verts : Set V) := by simp [Core.verts, huS]
      exact Set.disjoint_left.mp compOf_disjoint (hpCsupp u huC) huH
    rcases H.hspec with ⟨_, _, hSe, _, _, _⟩ | ⟨htyp, _, _, _, _, _, _, _⟩ |
        ⟨htyp, hScard, hTcard, hxT, hTS, _, _⟩
    · simp [hSe] at huS
    · have hpathsS := H.paths_to_S_type2 htyp u huS
      have hadm : HasAdmPaths G x y (1 + H.l - 1) := by
        apply combine_semiAdmPaths 1 H.l p_uy.length 1 3 1 le_rfl (by omega)
          (by simp [p_uy]) (by omega) (Or.inl rfl) (Or.inl rfl)
        intro i hi
        refine ⟨u, p_uy, hp_uy, by omega, fun j hj => ?_⟩
        obtain ⟨q, hq, hqlen, hqH⟩ := hpathsS j hj
        refine ⟨q, hq, by omega, fun w hwq hwp => ?_⟩
        simp only [p_uy, Walk.support_cons, List.mem_cons] at hwp
        rcases hwp with rfl | hwp
        · rfl
        · exact (Set.disjoint_left.mp compOf_disjoint (hpCsupp w hwp) (hqH w hwq)).elim
      obtain ⟨a, s, ha, hs, hlen⟩ := hadm
      exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩
    · have hpathsS := exists_biclique_paths_to_S H.hxT H.hxS H.hdisjTS hxT hTS u huS
      have hmin : H.l ≤ min H.T.card H.S.card := by omega
      have hadm : HasAdmPaths G x y (1 + H.l - 1) := by
        apply combine_semiAdmPaths 1 H.l p_uy.length 1 2 2 le_rfl (by omega)
          (by simp [p_uy]) (by omega) (Or.inl rfl) (Or.inr rfl)
        intro i hi
        refine ⟨u, p_uy, hp_uy, by omega, fun j hj => ?_⟩
        obtain ⟨q, hq, hqlen, hqH⟩ := hpathsS j (by omega)
        refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
        simp only [p_uy, Walk.support_cons, List.mem_cons] at hwp
        rcases hwp with rfl | hwp
        · rfl
        · exact (Set.disjoint_left.mp compOf_disjoint (hpCsupp w hwp) (hqH w hwq)).elim
      obtain ⟨a, s, ha, hs, hlen⟩ := hadm
      exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩

/-- Remark 1: If `deg_G(x) ≥ 2` and `¬ G.Adj x y` (`x ≠ y`), there exists a core (type 1 or type 3)
with respect to `(x, y)` in `G`. -/
lemma exists_core_of_deg_ge_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (_hxy : x ≠ y) (hnotadj : ¬ G.Adj x y) (hdeg : 2 ≤ (G.neighborSet x).ncard) :
    ∃ H : Core G x y, H.typ = 1 ∨ H.typ = 3 := by
  classical
  have hcard : 1 < (G.neighborSet x).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp hcard
  rw [Set.mem_toFinset] at ht₁ ht₂
  have hxt₁ : x ≠ t₁ := G.ne_of_adj ht₁
  have hxt₂ : x ≠ t₂ := G.ne_of_adj ht₂
  have hyt₁ : y ≠ t₁ := fun h => hnotadj (h ▸ ht₁)
  have hyt₂ : y ≠ t₂ := fun h => hnotadj (h ▸ ht₂)
  by_cases hadj12 : G.Adj t₁ t₂
  · refine ⟨{
      typ := 1, l := 1, T := {t₁, t₂}, S := ∅, htyp := Or.inl rfl
      hxT := by simp [hxt₁, hxt₂], hxS := by simp
      hyT := by simp [hyt₁, hyt₂], hyS := by simp
      hdisjTS := Finset.disjoint_empty_right _
      hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair ht12,
        fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption,
        fun u hu v hv huv => by
          simp at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · exact hadj12
          · exact hadj12.symm
          · exact (huv rfl).elim⟩
    }, Or.inl rfl⟩
  · refine ⟨{
      typ := 3, l := 0, T := {t₁, t₂}, S := ∅, htyp := Or.inr (Or.inr rfl)
      hxT := by simp [hxt₁, hxt₂], hxS := by simp
      hyT := by simp [hyt₁, hyt₂], hyS := by simp
      hdisjTS := Finset.disjoint_empty_right _
      hspec := Or.inr (Or.inr ⟨rfl, rfl, by rw [Finset.card_pair ht12]; simp,
        fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption,
        fun _ _ _ hs => (Finset.notMem_empty _ hs).elim,
        fun u hu v hv => by
          simp at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.loopless.irrefl _
          · exact hadj12
          · exact fun h => hadj12 h.symm
          · exact G.loopless.irrefl _,
        fun _ hs => (Finset.notMem_empty _ hs).elim⟩)
    }, Or.inr rfl⟩

/-! ### Section 4: Claims 1 & 2 (Base cases, 2-connectivity, `{x, y, z}` independent) -/

/-- Prefix vertex set `⋃_{i ≤ p} ch.B i` of a block-chain. -/
def BlockChain.prefixSet {V : Type} {G : SimpleGraph V} {a b : V}
    (ch : BlockChain G a b) (p : Fin ch.len) : Set V :=
  {v | ∃ i : Fin ch.len, i.1 ≤ p.1 ∧ v ∈ ch.B i}

/-- For a block-chain `ch` from `a` to `b`, any `y ∈ ch.B p` not in any earlier block `ch.B i` (`i < p`)
makes `(G[prefixSet ch p] + a y)` 2-connected! -/
lemma BlockChain.twoConn_prefix {V : Type} {G : SimpleGraph V} {a b : V}
    (ch : BlockChain G a b) (p : Fin ch.len) {y : V}
    (hyp : y ∈ ch.B p) (hmin : ∀ i : Fin ch.len, i.1 < p.1 → y ∉ ch.B i) (hay : a ≠ y) :
    let P := ch.prefixSet p
    have haP : a ∈ P := ⟨⟨0, by have := ch.hlen; omega⟩, Nat.zero_le _, by
      have h := ch.hmem_left ⟨0, by have := ch.hlen; omega⟩
      rwa [ch.hc0] at h⟩
    have hyP : y ∈ P := ⟨p, le_rfl, hyp⟩
    twoConn (addEdge (G.induce P) ⟨a, haP⟩ ⟨y, hyP⟩) := by
  intro P haP hyP
  let H := addEdge (G.induce P) ⟨a, haP⟩ ⟨y, hyP⟩
  have hlen := ch.hlen
  have hpLt := p.2
  have haB0 : a ∈ ch.B ⟨0, by omega⟩ := by
    have h := ch.hmem_left ⟨0, by omega⟩
    rwa [ch.hc0] at h
  have hblk_conn : ∀ (i : Fin ch.len) (hi : i.1 ≤ p.1) (w : P) (u v : P)
      (huB : u.1 ∈ ch.B i) (hvB : v.1 ∈ ch.B i) (huw : u ≠ w) (hvw : v ≠ w),
      (H.induce {t : P | t ≠ w}).Reachable ⟨u, huw⟩ ⟨v, hvw⟩ := by
    intro i hi w u v huB hvB huw hvw
    by_cases hwB : w.1 ∈ ch.B i
    · obtain ⟨q⟩ := ((ch.htwoConn i).2 ⟨w.1, hwB⟩)
        ⟨⟨u.1, huB⟩, fun h => huw (Subtype.ext (congrArg (fun x : ch.B i => x.1) h))⟩
        ⟨⟨v.1, hvB⟩, fun h => hvw (Subtype.ext (congrArg (fun x : ch.B i => x.1) h))⟩
      let f : (G.induce (ch.B i)).induce {t : ch.B i | t ≠ ⟨w.1, hwB⟩} →g H.induce {t : P | t ≠ w} :=
        ⟨fun t => ⟨⟨t.1.1, ⟨i, hi, t.1.2⟩⟩, fun h => t.2 (Subtype.ext (congrArg (fun x : P => x.1) h))⟩,
         fun hadj => Or.inl hadj⟩
      exact (Reachable.map f ⟨q⟩)
    · obtain ⟨q⟩ := (ch.htwoConn i).1 ⟨u.1, huB⟩ ⟨v.1, hvB⟩
      let f : G.induce (ch.B i) →g H.induce {t : P | t ≠ w} :=
        ⟨fun t => ⟨⟨t.1, ⟨i, hi, t.2⟩⟩, fun h => hwB ((congrArg Subtype.val h) ▸ t.2)⟩,
         fun hadj => Or.inl hadj⟩
      exact (Reachable.map f ⟨q⟩)
  have hreach_left : ∀ (r : ℕ) (hr : r ≤ p.1) (w : P) (haw : (⟨a, haP⟩ : P) ≠ w),
      (∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ r), ch.c ⟨k, by omega⟩ ≠ w.1) →
      ∀ (u : P) (huw : u ≠ w), u.1 ∈ ch.B ⟨r, by omega⟩ →
        (H.induce {t : P | t ≠ w}).Reachable ⟨⟨a, haP⟩, haw⟩ ⟨u, huw⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr w haw _ u huw huB
      exact hblk_conn ⟨0, by omega⟩ hr w ⟨a, haP⟩ u haB0 huB haw huw
    | succ r ih =>
      intro hr w haw hnocut u huw huB
      have hcr_ne : ch.c ⟨r + 1, by omega⟩ ≠ w.1 := hnocut (r + 1) (by omega) le_rfl
      have hcr_left : ch.c ⟨r + 1, by omega⟩ ∈ ch.B ⟨r, by omega⟩ := ch.hmem_right ⟨r, by omega⟩
      have hcr_right : ch.c ⟨r + 1, by omega⟩ ∈ ch.B ⟨r + 1, by omega⟩ := ch.hmem_left ⟨r + 1, by omega⟩
      let crP : P := ⟨ch.c ⟨r + 1, by omega⟩, ⟨⟨r, by omega⟩, by dsimp only; omega, hcr_left⟩⟩
      have hcrw : crP ≠ w := fun h => hcr_ne (congrArg Subtype.val h)
      have h1 := ih (by omega) w haw (fun k hk1 hkr => hnocut k hk1 (by omega)) crP hcrw hcr_left
      have h2 := hblk_conn ⟨r + 1, by omega⟩ hr w crP u hcr_right huB hcrw huw
      exact h1.trans h2
  have hreach_right : ∀ (d : ℕ) (hd : d ≤ p.1) (w : P) (hyw : (⟨y, hyP⟩ : P) ≠ w),
      (∀ (k : ℕ) (_ : p.1 - d + 1 ≤ k) (_ : k ≤ p.1), ch.c ⟨k, by omega⟩ ≠ w.1) →
      ∀ (u : P) (huw : u ≠ w), u.1 ∈ ch.B ⟨p.1 - d, by omega⟩ →
        (H.induce {t : P | t ≠ w}).Reachable ⟨u, huw⟩ ⟨⟨y, hyP⟩, hyw⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ w hyw _ u huw huB
      have hp_eq : (⟨p.1 - 0, by omega⟩ : Fin ch.len) = p := Fin.ext (by dsimp only; omega)
      rw [hp_eq] at huB
      exact hblk_conn p le_rfl w u ⟨y, hyP⟩ huB hyp huw hyw
    | succ d ih =>
      intro hd w hyw hnocut u huw huB
      have hcr_ne : ch.c ⟨p.1 - d, by omega⟩ ≠ w.1 := hnocut (p.1 - d) (by omega) (by omega)
      have hcr_left : ch.c ⟨p.1 - d, by omega⟩ ∈ ch.B ⟨p.1 - (d + 1), by omega⟩ := by
        have := ch.hmem_right ⟨p.1 - (d + 1), by omega⟩
        convert this using 2; exact Fin.ext (by dsimp only; omega)
      have hcr_right : ch.c ⟨p.1 - d, by omega⟩ ∈ ch.B ⟨p.1 - d, by omega⟩ := ch.hmem_left ⟨p.1 - d, by omega⟩
      let crP : P := ⟨ch.c ⟨p.1 - d, by omega⟩, ⟨⟨p.1 - d, by omega⟩, by dsimp only; omega, hcr_right⟩⟩
      have hcrw : crP ≠ w := fun h => hcr_ne (congrArg Subtype.val h)
      have h1 := hblk_conn ⟨p.1 - (d + 1), by omega⟩ (by dsimp only; omega) w u crP huB hcr_left huw hcrw
      have h2 := ih (by omega) w hyw (fun k hk1 hkp => hnocut k (by omega) hkp) crP hcrw hcr_right
      exact h1.trans h2
  have hHconn : H.Connected := by
    have : Nonempty P := ⟨⟨a, haP⟩⟩
    have htoA : ∀ (r : ℕ) (hr : r ≤ p.1) (u : P), u.1 ∈ ch.B ⟨r, by omega⟩ →
        H.Reachable ⟨a, haP⟩ u := by
      intro r
      induction r with
      | zero =>
        intro hr u huB
        obtain ⟨q⟩ := (ch.htwoConn ⟨0, by omega⟩).1 ⟨a, haB0⟩ ⟨u.1, huB⟩
        let f : G.induce (ch.B ⟨0, by omega⟩) →g H :=
          ⟨fun t => ⟨t.1, ⟨⟨0, by omega⟩, hr, t.2⟩⟩, fun hadj => Or.inl hadj⟩
        exact Reachable.map f ⟨q⟩
      | succ r ih =>
        intro hr u huB
        let crP : P := ⟨ch.c ⟨r + 1, by omega⟩, ⟨⟨r, by omega⟩, by dsimp only; omega, ch.hmem_right ⟨r, by omega⟩⟩⟩
        have h1 := ih (by omega) crP (ch.hmem_right ⟨r, by omega⟩)
        obtain ⟨q⟩ := (ch.htwoConn ⟨r + 1, by omega⟩).1
          ⟨crP.1, ch.hmem_left ⟨r + 1, by omega⟩⟩ ⟨u.1, huB⟩
        let f : G.induce (ch.B ⟨r + 1, by omega⟩) →g H :=
          ⟨fun t => ⟨t.1, ⟨⟨r + 1, by omega⟩, hr, t.2⟩⟩, fun hadj => Or.inl hadj⟩
        exact h1.trans (Reachable.map f ⟨q⟩)
    refine Connected.mk fun u v => ?_
    obtain ⟨iu, hiu, huB⟩ := u.2
    obtain ⟨iv, hiv, hvB⟩ := v.2
    exact (htoA iu.1 hiu u huB).symm.trans (htoA iv.1 hiv v hvB)
  refine ⟨hHconn, fun w => ?_⟩
  have hay' : (⟨a, haP⟩ : P) ≠ ⟨y, hyP⟩ := fun h => hay (congrArg Subtype.val h)
  have : Nonempty {t : P | t ≠ w} := by
    by_cases h : (⟨a, haP⟩ : P) = w
    · exact ⟨⟨⟨y, hyP⟩, fun he => hay' (h.trans he.symm)⟩⟩
    · exact ⟨⟨⟨a, haP⟩, h⟩⟩
  by_cases hcut : ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ p.1), ch.c ⟨k, by omega⟩ = w.1
  · obtain ⟨k, hk1, hkp, hck⟩ := hcut
    have haw : (⟨a, haP⟩ : P) ≠ w := by
      intro he
      have ha_eq : a = ch.c ⟨k, by omega⟩ := (congrArg Subtype.val he).trans hck.symm
      by_cases hk1' : k = 1
      · subst hk1'; exact ch.hne_ends ⟨0, by omega⟩ (ch.hc0.trans ha_eq)
      · have h0lt : (0 : ℕ) < k := by omega
        have hak : a ∈ ch.B ⟨k, by omega⟩ := by
          have h := ch.hmem_left ⟨k, by omega⟩
          rwa [← ha_eq] at h
        have ⟨heq, _⟩ := ch.hinter ⟨0, by omega⟩ ⟨k, by omega⟩ h0lt a haB0 hak
        dsimp only at heq; omega
    have hyw : (⟨y, hyP⟩ : P) ≠ w := by
      intro he
      have hy_eq : y = ch.c ⟨k, by omega⟩ := (congrArg Subtype.val he).trans hck.symm
      have hy_prev : y ∈ ch.B ⟨k - 1, by omega⟩ := by
        have := ch.hmem_right ⟨k - 1, by omega⟩
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx, ← hy_eq] at this; exact this
      exact hmin ⟨k - 1, by omega⟩ (by dsimp only; omega) hy_prev
    have huniq : ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ p.1) (_ : j ≠ k), ch.c ⟨j, by omega⟩ ≠ w.1 := by
      intro j hj1 hjp hjk he
      have hcj_eq : ch.c ⟨j, by omega⟩ = ch.c ⟨k, by omega⟩ := he.trans hck.symm
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h1 : ch.c ⟨k, by omega⟩ ∈ ch.B ⟨j - 1, by omega⟩ := by
          have := ch.hmem_right ⟨j - 1, by omega⟩
          have hidx : (⟨j - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, hcj_eq] at this; exact this
        have h2 : ch.c ⟨k, by omega⟩ ∈ ch.B ⟨k, by omega⟩ := ch.hmem_left ⟨k, by omega⟩
        have ⟨heq, _⟩ := ch.hinter ⟨j - 1, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega) _ h1 h2
        dsimp only at heq; omega
      · have h1 : ch.c ⟨j, by omega⟩ ∈ ch.B ⟨k - 1, by omega⟩ := by
          have := ch.hmem_right ⟨k - 1, by omega⟩
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx, ← hcj_eq] at this; exact this
        have h2 : ch.c ⟨j, by omega⟩ ∈ ch.B ⟨j, by omega⟩ := ch.hmem_left ⟨j, by omega⟩
        have ⟨heq, _⟩ := ch.hinter ⟨k - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp only; omega) _ h1 h2
        dsimp only at heq; omega
    have hay_adj : (H.induce {t : P | t ≠ w}).Adj ⟨⟨a, haP⟩, haw⟩ ⟨⟨y, hyP⟩, hyw⟩ :=
      addEdge_adj_self _ hay'
    have hreach_a : ∀ u : {t : P | t ≠ w},
        (H.induce {t : P | t ≠ w}).Reachable ⟨⟨a, haP⟩, haw⟩ u := by
      intro u
      obtain ⟨i, hip, huB⟩ := u.1.2
      by_cases hik : i.1 < k
      · exact hreach_left i.1 hip w haw (fun j hj1 hji => huniq j hj1 (by omega) (by omega)) u.1 u.2 huB
      · have h2 := hreach_right (p.1 - i.1) (by omega) w hyw
          (fun j hj1 hjp => huniq j (by omega) hjp (by omega)) u.1 u.2
          (by convert huB using 2; exact Fin.ext (by dsimp only; omega))
        exact hay_adj.reachable.trans h2.symm
    exact Connected.mk fun u v => (hreach_a u).symm.trans (hreach_a v)
  ·
    push Not at hcut
    by_cases haw : (⟨a, haP⟩ : P) = w
    · have hyw : (⟨y, hyP⟩ : P) ≠ w := fun he => hay' (haw.trans he.symm)
      have hreach_y : ∀ u : {t : P | t ≠ w},
          (H.induce {t : P | t ≠ w}).Reachable u ⟨⟨y, hyP⟩, hyw⟩ := by
        intro u
        obtain ⟨i, hip, huB⟩ := u.1.2
        exact hreach_right (p.1 - i.1) (by omega) w hyw
          (fun j hj1 hjp => hcut j (by omega) hjp) u.1 u.2
          (by convert huB using 2; exact Fin.ext (by dsimp only; omega))
      exact Connected.mk fun u v => (hreach_y u).trans (hreach_y v).symm
    · have hreach_a : ∀ u : {t : P | t ≠ w},
          (H.induce {t : P | t ≠ w}).Reachable ⟨⟨a, haP⟩, haw⟩ u := by
        intro u
        obtain ⟨i, hip, huB⟩ := u.1.2
        exact hreach_left i.1 hip w haw (fun j hj1 hji => hcut j hj1 (by omega)) u.1 u.2 huB
      exact Connected.mk fun u v => (hreach_a u).symm.trans (hreach_a v)

lemma ncard_edgeSet_contractSet_le {V : Type} [Fintype V] (G : SimpleGraph V) (S U : Set V)
    (hdisj : Disjoint S U) :
    (contractSet G S U).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have h := card_edgeFinset_contractSet_le G S U hdisj
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using h

lemma ncard_edgeSet_induce_le {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  let f : (G.induce S).edgeSet → G.edgeSet := fun e => ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind; exact he⟩
  have hinj : Function.Injective f := fun ⟨e1, _⟩ ⟨e2, _⟩ h =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using h

lemma ncard_edgeSet_delEdge_lt {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V}
    (hadj : G.Adj u v) :
    (delEdge G u v).edgeSet.ncard < G.edgeSet.ncard := by
  have hss : (delEdge G u v).edgeSet ⊂ G.edgeSet := by
    refine ⟨fun e he => ?_, fun hsub => ?_⟩
    · induction e using Sym2.ind; exact he.1
    · have : s(u, v) ∈ (delEdge G u v).edgeSet := hsub hadj
      exact this.2 (Or.inl ⟨rfl, rfl⟩)
  exact Set.ncard_lt_ncard hss (Set.toFinite _)

/-- The induction hypothesis for strong induction on `|V(G)| + |E(G)|`. -/
def IndHyp (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : ℕ) (x y z : V),
    Fintype.card V + G.edgeSet.ncard < N →
    1 ≤ m → x ≠ y → (∃ v : V, v ≠ x ∧ v ≠ y ∧ v ≠ z) →
    twoConn (addEdge G x y) →
    (∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard) →
    HasAdmPaths G x y m

/-- Claim 1: In any counterexample, `2 ≤ m` and `5 ≤ Fintype.card V`. -/
lemma claim1 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (hm : 1 ≤ m) (hxy : x ≠ y)
    (hgood : ∃ v : V, v ≠ x ∧ v ≠ y ∧ v ≠ z)
    (hroot : twoConn (addEdge G x y))
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m) :
    2 ≤ m ∧ 5 ≤ Fintype.card V := by
  classical
  obtain ⟨u0, hu0x, hu0y, hu0z⟩ := hgood
  have hdeg_u0 : m + 1 ≤ (G.neighborSet u0).ncard := hdeg u0 hu0x hu0y hu0z
  have hcard_ge : m + 2 ≤ Fintype.card V := by
    have hle : (G.neighborSet u0).toFinset.card ≤ (Finset.univ.erase u0).card :=
      Finset.card_le_card fun w hw => Finset.mem_erase.mpr
        ⟨(G.ne_of_adj (Set.mem_toFinset.mp hw)).symm, Finset.mem_univ _⟩
    rw [← Set.ncard_eq_toFinset_card', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    omega
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    have hconn := connected_delEdge_of_twoConn hroot (by omega) x y
    obtain ⟨p0⟩ := hconn x y
    let p := p0.toPath
    let hpG : G.Walk x y := p.1.mapLe (by
      intro a b hab
      rcases hab.1 with h | ⟨_, h⟩
      · exact h
      · exact (hab.2 h).elim)
    have hlen : 2 ≤ hpG.length := by
      have hlen_eq : hpG.length = p.1.length := Walk.length_mapLe _ _
      rw [hlen_eq]
      cases h : p.1 with
      | nil => exact (hxy rfl).elim
      | @cons _ b _ hadj rest =>
        cases rest with
        | nil => exact (hadj.2 (Or.inl ⟨rfl, rfl⟩)).elim
        | cons _ _ => simp
    exact hno ⟨hpG.length, 1, hlen, Or.inl rfl, fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨hpG, p.2.mapLe _, by omega⟩⟩
  refine ⟨hm2, ?_⟩
  by_contra hlt5
  have hcard4 : Fintype.card V = 4 := by omega
  have hm_eq2 : m = 2 := by omega
  have hex_w : ∃ w : V, w ≠ x ∧ w ≠ y ∧ w ≠ u0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {x, y, u0} := by
      intro w _
      by_cases h1 : w = x; · simp [h1]
      by_cases h2 : w = y; · simp [h2]
      simp [hall w h1 h2]
    have hle := Finset.card_le_card hsub
    have hle3 : ({x, y, u0} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    simp at hle
    omega
  obtain ⟨w, hwx, hwy, hwu0⟩ := hex_w
  have hu0_all : ∀ t : V, t ≠ u0 → G.Adj u0 t := by
    intro t ht
    by_contra hna
    have hsub : (G.neighborSet u0).toFinset ⊆ (Finset.univ.erase u0).erase t := by
      intro a ha
      have hadj : G.Adj u0 a := Set.mem_toFinset.mp ha
      exact Finset.mem_erase.mpr ⟨fun h => hna (h ▸ hadj),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ _⟩⟩
    have hle := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card',
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
    omega
  have hux : G.Adj x u0 := (hu0_all x hu0x.symm).symm
  have huy : G.Adj u0 y := hu0_all y hu0y.symm
  have huw : G.Adj w u0 := (hu0_all w hwu0).symm
  have hw_deg := two_le_ncard_neighborSet_of_twoConn hroot (by omega) w
  have hw_xy : G.Adj x w ∨ G.Adj w y := by
    by_contra hnoxy
    push Not at hnoxy
    have hsub : ((addEdge G x y).neighborSet w).toFinset ⊆ {u0} := by
      intro t ht
      have hadj : (addEdge G x y).Adj w t := by simpa [SimpleGraph.mem_neighborSet] using ht
      have hGadj : G.Adj w t := by
        rcases hadj with h | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact h
        · exact (hwx h1).elim
        · exact (hwy h1).elim
      by_contra htu0
      have ht_ne_w : t ≠ w := (G.ne_of_adj hGadj).symm
      have ht_ne_x : t ≠ x := fun h => hnoxy.1 (h ▸ hGadj.symm)
      have ht_ne_y : t ≠ y := fun h => hnoxy.2 (h ▸ hGadj)
      have htu0' : t ≠ u0 := by simpa using htu0
      have hsub5 : ({x, y, u0, w, t} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have h5 : ({x, y, u0, w, t} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hu0x.symm, hwx.symm, ht_ne_x.symm]),
            Finset.card_insert_of_notMem (by simp [hu0y.symm, hwy.symm, ht_ne_y.symm]),
            Finset.card_insert_of_notMem (by simp [hwu0.symm, htu0'.symm]),
            Finset.card_insert_of_notMem (by simp [ht_ne_w.symm]),
            Finset.card_singleton]
      have := Finset.card_le_card hsub5
      simp [h5, hcard4] at this
    have hle := Finset.card_le_card hsub
    rw [← Set.ncard_eq_toFinset_card', Finset.card_singleton] at hle
    omega
  have hp2 : PathOfLength G x y 2 :=
    ⟨Walk.cons hux (Walk.cons huy .nil), by rw [Walk.isPath_def]; simp [hxy, hu0x.symm, hu0y], rfl⟩
  have hp3 : PathOfLength G x y 3 := by
    rcases hw_xy with hxw | hwy_adj
    · exact ⟨Walk.cons hxw (Walk.cons huw (Walk.cons huy .nil)),
        by rw [Walk.isPath_def]; simp [hxy, hwx.symm, hwy, hu0x.symm, hu0y, hwu0], rfl⟩
    · exact ⟨Walk.cons hux (Walk.cons huw.symm (Walk.cons hwy_adj .nil)),
        by rw [Walk.isPath_def]; simp [hxy, hwx.symm, hwy, hu0x.symm, hu0y, hwu0.symm], rfl⟩
  exact hno ⟨2, 1, le_rfl, Or.inl rfl, fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa using hp2
    · simpa using hp3⟩

/-- Claim 2(1): In a minimal counterexample, `G` is 2-connected. -/
lemma claim2_twoConn {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hroot : twoConn (addEdge G x y))
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m) :
    twoConn G := by
  classical
  have hGconn : G.Connected := by
    have h1 := connected_delEdge_of_twoConn hroot (by omega) x y
    exact h1.mono (by
      intro a b hab
      rcases hab.1 with h | ⟨_, h⟩
      · exact h
      · exact (hab.2 h).elim)
  by_contra hnot2c
  have hcut_ex : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected := by
    by_contra hall; push Not at hall; exact hnot2c ⟨hGconn, hall⟩
  obtain ⟨c, hcut⟩ := hcut_ex
  obtain ⟨C₁, C₂, hx1, hy2, hcx, hcy, hdisj, hc1, hc2, hpart, hnoedge,
    hconn1, hconn2, h2c1, h2c2⟩ := rooted_cut_split hxy hroot hcut
  have hex_w : ∃ w : V, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ≠ c := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {x, y, z, c} := by
      intro w _
      by_cases h1 : w = x; · simp [h1]
      by_cases h2 : w = y; · simp [h2]
      by_cases h3 : w = z; · simp [h3]
      simp [hall w h1 h2 h3]
    have hle := Finset.card_le_card hsub
    have hle4 : ({x, y, z, c} : Finset V).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
    simp at hle; omega
  obtain ⟨w, hwx, hwy, hwz, hwc⟩ := hex_w
  have solve_side : ∀ {a b : V} {Ca Cb : Set V}
      (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
      (ha : a ∈ Ca) (hb : b ∈ Cb) (hdisj' : Disjoint Ca Cb) (hca_not : c ∉ Ca) (hcb_not : c ∉ Cb)
      (hpart' : ∀ v : V, v = c ∨ v ∈ Ca ∨ v ∈ Cb)
      (hnoedge' : ∀ u ∈ Ca, ∀ v ∈ Cb, ¬ G.Adj u v)
      (hconnB : (G.induce Cb).Connected)
      (h2cA : twoConn (addEdge (G.induce (insert c Ca)) ⟨a, Set.mem_insert_of_mem _ ha⟩
        ⟨c, Set.mem_insert _ _⟩))
      (hwCa : w ∈ Ca) (hwa : w ≠ a)
      (hdeg' : ∀ v : V, v ≠ a → v ≠ b → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard),
      HasAdmPaths G a b m := by
    intro a b Ca Cb hab hca hcb ha hb hdisj' hca_not hcb_not hpart' hnoedge' hconnB h2cA hwCa hwa hdeg'
    let S : Set V := insert c Ca
    let G1 := G.induce S
    let a1 : S := ⟨a, Set.mem_insert_of_mem _ ha⟩
    let c1 : S := ⟨c, Set.mem_insert _ _⟩
    let z1 : S := if hz : z ∈ S then ⟨z, hz⟩ else a1
    have hcard_lt : Fintype.card S < Fintype.card V := by
      rw [Set.fintypeCard_eq_ncard]
      have hbnot : b ∉ S := by
        rintro (h | h)
        · exact hcb h.symm
        · exact Set.disjoint_left.mp hdisj' h hb
      simpa [Set.ncard_univ] using Set.ncard_lt_ncard ⟨Set.subset_univ S, fun h => hbnot (h trivial)⟩ (Set.toFinite _)
    have hedge_le : G1.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_induce_le G S
    have hdeg1 : ∀ v : S, v ≠ a1 → v ≠ c1 → v ≠ z1 → m + 1 ≤ (G1.neighborSet v).ncard := by
      intro v hva hvc hvz
      have hvCa : v.1 ∈ Ca := by
        rcases v.2 with h | h
        · exact (hvc (Subtype.ext h)).elim
        · exact h
      have hv_na : v.1 ≠ a := fun h => hva (Subtype.ext h)
      have hv_nb : v.1 ≠ b := fun h => Set.disjoint_left.mp hdisj' hvCa (h ▸ hb)
      have hv_nz : v.1 ≠ z := by
        intro h
        have hzS : z ∈ S := h ▸ v.2
        apply hvz
        simp [z1, hzS]
        exact Subtype.ext h
      have hsub : G.neighborSet v.1 ⊆ S := by
        intro u hu
        rcases hpart' u with rfl | hu1 | hu2
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hu1
        · exact (hnoedge' v.1 hvCa u hu2 hu).elim
      have heq : (G1.neighborSet v).ncard = (G.neighborSet v.1).ncard :=
        Set.ncard_congr (fun u _ => u.1) (fun u hu => hu)
          (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hsub hu⟩, hu, rfl⟩)
      rw [heq]
      exact hdeg' v.1 hv_na hv_nb hv_nz
    have hgood1 : ∃ v : S, v ≠ a1 ∧ v ≠ c1 ∧ v ≠ z1 := by
      refine ⟨⟨w, Set.mem_insert_of_mem _ hwCa⟩, fun h => hwa (congrArg Subtype.val h),
        fun h => hwc (congrArg Subtype.val h), fun h => ?_⟩
      by_cases hz : z ∈ S
      · simp [z1, hz] at h; exact hwz h
      · simp [z1, hz] at h; exact hwa (congrArg Subtype.val h)
    obtain ⟨a0, s0, ha0, hs0, hpaths1⟩ :=
      ih G1 m a1 c1 z1 (by omega) (by omega) (fun h => hca (congrArg Subtype.val h).symm) hgood1 h2cA hdeg1
    have hcb_path : ∃ q : G.Walk c b, q.IsPath ∧ ∀ t ∈ q.support, t = c ∨ t ∈ Cb := by
      have hc_adj : ∃ u ∈ Cb, G.Adj c u := by
        obtain ⟨p⟩ := hGconn c b
        have find : ∀ {r t : V} (hr : r ∉ Cb) (ht : t ∈ Cb) (q : G.Walk r t),
            ∃ u ∈ Cb, ∃ r0, r0 ∉ Cb ∧ G.Adj r0 u := by
          intro r t hr ht q
          induction q with
          | nil => exact (hr ht).elim
          | @cons r d _ hrd qrest ihq =>
            by_cases hd : d ∈ Cb
            · exact ⟨d, hd, r, hr, hrd⟩
            · exact ihq hd ht
        obtain ⟨u, huB, r0, hr0B, hr0u⟩ := find hcb_not hb p
        rcases hpart' r0 with rfl | hr0A | hr0B'
        · exact ⟨u, huB, hr0u⟩
        · exact (hnoedge' r0 hr0A u huB hr0u).elim
        · exact (hr0B hr0B').elim
      obtain ⟨u, huB, hcu⟩ := hc_adj
      obtain ⟨q0⟩ := hconnB ⟨u, huB⟩ ⟨b, hb⟩
      let q1 := q0.toPath
      refine ⟨Walk.cons hcu (liftWalk q1.1), ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hc => hcb_not (mem_of_mem_support_liftWalk q1.1 hc), (isPath_liftWalk q1.2).support_nodup⟩
      · intro t ht
        rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (mem_of_mem_support_liftWalk q1.1 ht)
    obtain ⟨q, hq, hqsupp⟩ := hcb_path
    refine ⟨a0 + q.length, s0, by omega, hs0, fun i hi => ?_⟩
    obtain ⟨p, hp, hplen⟩ := hpaths1 i hi
    refine ⟨(liftWalk p).append q, Walk.isPath_append_of_inter (isPath_liftWalk hp) hq ?_,
      by rw [Walk.length_append, length_liftWalk, hplen]; omega⟩
    intro t htp htq
    rcases mem_of_mem_support_liftWalk p htp with rfl | htCa
    · rfl
    · rcases hqsupp t htq with rfl | htCb
      · rfl
      · exact (Set.disjoint_left.mp hdisj' htCa htCb).elim
  rcases hpart w with rfl | hw1 | hw2
  · exact (hwc rfl).elim
  · exact hno (solve_side hxy hcx hcy hx1 hy2 hdisj hc1 hc2 hpart hnoedge hconn2 h2c1 hw1 hwx hdeg)
  · have hnoedge_sym : ∀ u ∈ C₂, ∀ v ∈ C₁, ¬ G.Adj u v := fun u hu v hv h => hnoedge v hv u hu h.symm
    have h2c2' : twoConn (addEdge (G.induce (insert c C₂)) ⟨y, Set.mem_insert_of_mem _ hy2⟩
        ⟨c, Set.mem_insert _ _⟩) := by
      rwa [addEdge_symm]
    exact hno (solve_side hxy.symm hcy hcx hy2 hx1 hdisj.symm hc2 hc1
      (fun v => by rcases hpart v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      hnoedge_sym hconn1 h2c2' hw2 hwy (fun v hvy hvx hvz => hdeg v hvx hvy hvz)).symm

/-- Claim 2(2): In a minimal counterexample, `{x, y, z}` is an independent set. -/
lemma claim2_indep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m) :
    ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  classical
  have no_edge_x : ∀ {a b : V} (hab : a ≠ b)
      (hdeg' : ∀ v : V, v ≠ a → v ≠ b → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
      (hno' : ¬ HasAdmPaths G a b m),
      ¬ G.Adj a b ∧ ¬ G.Adj a z := by
    intro a b hab hdeg' hno'
    have hstep : ∀ (v : V), (v = b ∨ (v = z ∧ ¬ G.Adj a b)) → ¬ G.Adj a v := by
      intro v hv hadj
      have hav : a ≠ v := G.ne_of_adj hadj
      let G' := delEdge G a v
      have hcard_lt : Fintype.card V + G'.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
        dsimp only [G']; have := ncard_edgeSet_delEdge_lt G hadj; omega
      have hdegG' : ∀ w : V, w ≠ a → w ≠ b → w ≠ z → m + 1 ≤ (G'.neighborSet w).ncard := by
        intro w hwa hwb hwz
        have hwv : w ≠ v := by rcases hv with rfl | ⟨rfl, _⟩ <;> assumption
        have heq : G'.neighborSet w = G.neighborSet w := by
          ext u
          change (G.Adj w u ∧ ¬ ((w = a ∧ u = v) ∨ (w = v ∧ u = a))) ↔ G.Adj w u
          tauto
        rw [heq]; exact hdeg' w hwa hwb hwz
      have hgoodV : ∃ w : V, w ≠ a ∧ w ≠ b ∧ w ≠ z := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset V) ⊆ {a, b, z} := by
          intro w _
          by_cases h1 : w = a; · simp [h1]
          by_cases h2 : w = b; · simp [h2]
          simp [hall w h1 h2]
        have hle := Finset.card_le_card hsub
        have hle3 : ({a, b, z} : Finset V).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        simp at hle; omega
      by_cases hG'2c : twoConn G'
      · exact hno' ((ih G' m a b z hcard_lt (by omega) hab hgoodV
          (hG'2c.mono (le_addEdge G' a b)) hdegG').mono (delEdge_le G a v))
      have haddG' : addEdge G' a v = G := by
        ext u w
        simp only [addEdge, G', delEdge]
        by_cases h : (u = a ∧ w = v) ∨ (u = v ∧ w = a)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hadj, hadj.symm, hav]
        · simp [h]
      have hG'conn : G'.Connected := connected_delEdge_of_twoConn hG (by omega) a v
      have hG'root : twoConn (addEdge G' a v) := haddG'.symm ▸ hG
      obtain ⟨ch⟩ := exists_blockChain_of_rooted (Fintype.card V) G' a v le_rfl hav hG'conn hG'root
      have hex_b : ∃ i : ℕ, ∃ hi : i < ch.len, b ∈ ch.B ⟨i, hi⟩ := by
        obtain ⟨i, hi⟩ := ch.hcover b
        exact ⟨i.1, i.2, hi⟩
      let p_nat := Nat.find hex_b
      obtain ⟨hp_lt, hbBp⟩ := Nat.find_spec hex_b
      let p : Fin ch.len := ⟨p_nat, hp_lt⟩
      have hmin_b : ∀ i : Fin ch.len, i.1 < p.1 → b ∉ ch.B i :=
        fun i hi hbi => Nat.find_min hex_b hi ⟨i.2, hbi⟩
      by_cases hplast : p.1 + 1 = ch.len
      · have hpref_univ : ch.prefixSet p = Set.univ := by
          ext w
          simp only [BlockChain.prefixSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          obtain ⟨i, hi⟩ := ch.hcover w
          exact ⟨i, by omega, hi⟩
        have haP' : a ∈ ch.prefixSet p := ⟨⟨0, by have := ch.hlen; omega⟩, Nat.zero_le _, by
          have h := ch.hmem_left ⟨0, by have := ch.hlen; omega⟩; rwa [ch.hc0] at h⟩
        have hbP' : b ∈ ch.prefixSet p := ⟨p, le_rfl, hbBp⟩
        have h2c_pref : twoConn (addEdge (G'.induce (ch.prefixSet p)) ⟨a, haP'⟩ ⟨b, hbP'⟩) :=
          ch.twoConn_prefix p hbBp hmin_b hab
        let e : addEdge (G'.induce (ch.prefixSet p)) ⟨a, haP'⟩ ⟨b, hbP'⟩ ≃g addEdge G' a b :=
          { toFun := fun u => u.1
            invFun := fun u => ⟨u, hpref_univ.symm ▸ trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by
              intro u v
              simp only [addEdge, induce_adj, Equiv.coe_fn_mk]
              constructor
              · rintro (h | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
                · exact Or.inl h
                · exact Or.inr ⟨fun h' => hne (congrArg Subtype.val h'), Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
                · exact Or.inr ⟨fun h' => hne (congrArg Subtype.val h'), Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
              · rintro (h | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
                · exact Or.inl h
                · exact Or.inr ⟨fun h' => hne (Subtype.ext h'), Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
                · exact Or.inr ⟨fun h' => hne (Subtype.ext h'), Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩ }
        exact hno' ((ih G' m a b z hcard_lt (by omega) hab hgoodV
          (h2c_pref.iso e) hdegG').mono (delEdge_le G a v))
      ·
        have hplt : p.1 + 1 < ch.len := by omega
        have hvz : v = z ∧ ¬ G.Adj a b := by
          rcases hv with rfl | h
          ·
            have hvlast : v ∈ ch.B ⟨ch.len - 1, by have := ch.hlen; omega⟩ := by
              have := ch.hmem_right ⟨ch.len - 1, by have := ch.hlen; omega⟩
              have hidx : (⟨ch.len - 1 + 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) =
                  ⟨ch.len, by omega⟩ := Fin.ext (by dsimp only; have := ch.hlen; omega)
              rw [hidx, ch.hclast] at this; exact this
            have ⟨heq, hveq⟩ := ch.hinter p ⟨ch.len - 1, by have := ch.hlen; omega⟩ (by dsimp only; omega) v hbBp hvlast
            dsimp only at heq
            have hne_end := ch.hne_ends ⟨ch.len - 1, by have := ch.hlen; omega⟩
            exfalso; apply hne_end
            have h1 : (⟨ch.len - 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) = ⟨p.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have h2 : (⟨ch.len - 1 + 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) = ⟨ch.len, by omega⟩ :=
              Fin.ext (by dsimp only; have := ch.hlen; omega)
            rw [h1, h2, ch.hclast, ← hveq]
          · exact h
        obtain ⟨hv_eq_z, hnab⟩ := hvz
        let P := ch.prefixSet p
        have haB0 : a ∈ ch.B ⟨0, by have := ch.hlen; omega⟩ := by
          have h := ch.hmem_left ⟨0, by have := ch.hlen; omega⟩
          rwa [ch.hc0] at h
        have haP : a ∈ P := ⟨⟨0, by have := ch.hlen; omega⟩, Nat.zero_le _, haB0⟩
        have hbP : b ∈ P := ⟨p, le_rfl, hbBp⟩
        let z' : V := ch.c ⟨p.1 + 1, by omega⟩
        have hz'P : z' ∈ P := ⟨p, le_rfl, ch.hmem_right p⟩
        have hv_notP : v ∉ P := by
          rintro ⟨i, hip, hvi⟩
          have hvlast : v ∈ ch.B ⟨ch.len - 1, by have := ch.hlen; omega⟩ := by
            have := ch.hmem_right ⟨ch.len - 1, by have := ch.hlen; omega⟩
            have hidx : (⟨ch.len - 1 + 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) =
                ⟨ch.len, by omega⟩ := Fin.ext (by dsimp only; have := ch.hlen; omega)
            rw [hidx, ch.hclast] at this; exact this
          have ⟨heq, hveq⟩ := ch.hinter i ⟨ch.len - 1, by have := ch.hlen; omega⟩ (by dsimp only; omega) v hvi hvlast
          dsimp only at heq
          have hne_end := ch.hne_ends ⟨ch.len - 1, by have := ch.hlen; omega⟩
          apply hne_end
          have h1 : (⟨ch.len - 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) = ⟨i.1 + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have h2 : (⟨ch.len - 1 + 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) = ⟨ch.len, by omega⟩ :=
            Fin.ext (by dsimp only; have := ch.hlen; omega)
          rw [h1, h2, ch.hclast, ← hveq]
        have hPcard_lt : Fintype.card P < Fintype.card V := by
          rw [Set.fintypeCard_eq_ncard]
          simpa [Set.ncard_univ] using Set.ncard_lt_ncard ⟨Set.subset_univ P, fun h => hv_notP (h trivial)⟩ (Set.toFinite _)
        have hPedge_le : (G'.induce P).edgeSet.ncard ≤ G.edgeSet.ncard :=
          (ncard_edgeSet_induce_le G' P).trans (le_of_lt (ncard_edgeSet_delEdge_lt G hadj))
        have hdegP : ∀ w : P, w ≠ ⟨a, haP⟩ → w ≠ ⟨b, hbP⟩ → w ≠ ⟨z', hz'P⟩ →
            m + 1 ≤ ((G'.induce P).neighborSet w).ncard := by
          intro w hwa hwb hwz'
          have hw_na : w.1 ≠ a := fun h => hwa (Subtype.ext h)
          have hw_nb : w.1 ≠ b := fun h => hwb (Subtype.ext h)
          have hw_nv : w.1 ≠ v := fun h => hv_notP (h ▸ w.2)
          have hw_nz' : w.1 ≠ z' := fun h => hwz' (Subtype.ext h)
          have hsub : G.neighborSet w.1 ⊆ P := by
            intro u hu
            have huG' : G'.Adj w.1 u := ⟨hu, by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw_na h; exact hw_nv h⟩
            obtain ⟨j, hwj, huj⟩ := ch.hedges w.1 u huG'
            by_cases hjp : j.1 ≤ p.1
            · exact ⟨j, hjp, huj⟩
            · obtain ⟨i, hip, hwi⟩ := w.2
              have ⟨heq, hweq⟩ := ch.hinter i j (by omega) w.1 hwi hwj
              have hi_eq : i.1 = p.1 := by omega
              have : w.1 = z' := by
                rw [hweq]; congr 1; exact Fin.ext (by dsimp only; omega)
              exact (hw_nz' this).elim
          have heq : ((G'.induce P).neighborSet w).ncard = (G.neighborSet w.1).ncard := by
            refine Set.ncard_congr (fun u _ => u.1) (fun u hu => hu.1)
              (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
            refine ⟨⟨u, hsub hu⟩, ⟨hu, ?_⟩, rfl⟩
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hw_na h
            · exact hw_nv h
          rw [heq]; exact hdeg' w.1 hw_na hw_nb (hv_eq_z ▸ hw_nv)
        have hgoodP : ∃ w : P, w ≠ ⟨a, haP⟩ ∧ w ≠ ⟨b, hbP⟩ ∧ w ≠ ⟨z', hz'P⟩ := by
          by_cases hp0 : p.1 = 0
          ·
            have h0eq : (⟨0, by have := ch.hlen; omega⟩ : Fin ch.len) = p := Fin.ext hp0.symm
            have h2cB0 : twoConn (G'.induce (ch.B p)) := ch.htwoConn p
            have haBp : a ∈ ch.B p := h0eq ▸ haB0
            have hz'B0 : z' ∈ ch.B p := ch.hmem_right p
            by_cases hbz' : b = z'
            ·
              obtain ⟨q⟩ := h2cB0.1 ⟨a, haBp⟩ ⟨b, hbBp⟩
              cases q with
              | nil => exact (hab rfl).elim
              | @cons _ mid _ hadj rest =>
                cases rest with
                | nil => exact (hnab hadj.1).elim
                | cons _ _ =>
                  have hmid_a : mid.1 ≠ a := (G'.ne_of_adj hadj).symm
                  have hmid_b : mid.1 ≠ b := fun h => hnab (h ▸ hadj.1)
                  exact ⟨⟨mid.1, ⟨p, le_rfl, mid.2⟩⟩, fun h => hmid_a (congrArg Subtype.val h),
                    fun h => hmid_b (congrArg Subtype.val h), fun h => hmid_b ((congrArg Subtype.val h).trans hbz'.symm)⟩
            ·
              have haz' : a ≠ z' := by
                have := ch.hne_ends ⟨0, by have := ch.hlen; omega⟩
                rw [ch.hc0] at this
                convert this using 2; exact Fin.ext (by dsimp only; omega)
              obtain ⟨q⟩ := (h2cB0.2 ⟨z', hz'B0⟩)
                ⟨⟨a, haBp⟩, fun h => haz' (congrArg Subtype.val h)⟩
                ⟨⟨b, hbBp⟩, fun h => hbz' (congrArg Subtype.val h)⟩
              cases q with
              | nil => exact (hab rfl).elim
              | @cons _ mid _ hadj rest =>
                cases rest with
                | nil => exact (hnab hadj.1).elim
                | cons _ _ =>
                  have hmid_a : mid.1.1 ≠ a := (G'.ne_of_adj hadj).symm
                  have hmid_b : mid.1.1 ≠ b := fun h => hnab (h ▸ hadj.1)
                  have hmid_z' : mid.1.1 ≠ z' := fun h => mid.2 (Subtype.ext h)
                  exact ⟨⟨mid.1.1, ⟨p, le_rfl, mid.1.2⟩⟩, fun h => hmid_a (congrArg Subtype.val h),
                    fun h => hmid_b (congrArg Subtype.val h), fun h => hmid_z' (congrArg Subtype.val h)⟩
          ·
            have hp1 : 1 ≤ p.1 := by omega
            let c1 := ch.c ⟨1, by omega⟩
            have hc1B0 : c1 ∈ ch.B ⟨0, by have := ch.hlen; omega⟩ := ch.hmem_right ⟨0, by have := ch.hlen; omega⟩
            have hc1P : c1 ∈ P := ⟨⟨0, by have := ch.hlen; omega⟩, Nat.zero_le _, hc1B0⟩
            have hc1a : c1 ≠ a := fun h => ch.hne_ends ⟨0, by have := ch.hlen; omega⟩ (ch.hc0.trans h.symm)
            have hc1b : c1 ≠ b := fun h => hmin_b ⟨0, by have := ch.hlen; omega⟩ (by dsimp only; omega) (h ▸ hc1B0)
            have hc1z' : c1 ≠ z' := by
              intro h
              have h1 : c1 ∈ ch.B ⟨0, by have := ch.hlen; omega⟩ := hc1B0
              have h2 : c1 ∈ ch.B ⟨p.1 + 1, by omega⟩ := h ▸ ch.hmem_left ⟨p.1 + 1, by omega⟩
              have ⟨heq, _⟩ := ch.hinter ⟨0, by have := ch.hlen; omega⟩ ⟨p.1 + 1, by omega⟩ (by dsimp only; omega) c1 h1 h2
              dsimp only at heq; omega
            exact ⟨⟨c1, hc1P⟩, fun h => hc1a (congrArg Subtype.val h),
              fun h => hc1b (congrArg Subtype.val h), fun h => hc1z' (congrArg Subtype.val h)⟩
        have h2cP := ch.twoConn_prefix p hbBp hmin_b hab
        have hadmP := ih (G'.induce P) m ⟨a, haP⟩ ⟨b, hbP⟩ ⟨z', hz'P⟩
          (by omega) (by omega) (fun h => hab (congrArg Subtype.val h)) hgoodP h2cP hdegP
        exact hno' ((hadmP.of_embedding (Embedding.induce P)).mono (delEdge_le G a v))
    have hnab : ¬ G.Adj a b := hstep b (Or.inl rfl)
    exact ⟨hnab, hstep z (Or.inr ⟨rfl, hnab⟩)⟩
  have ⟨hxy_na, hxz_na⟩ := no_edge_x hxy hdeg hno
  have ⟨_, hyz_na⟩ := no_edge_x hxy.symm (fun v hvy hvx hvz => hdeg v hvx hvy hvz) (fun h => hno h.symm)
  exact ⟨hxy_na, hxz_na, hyz_na⟩

/-! ### Section 4B: Core Selection, Claims 3-7, and Case 1 -/

/-- Deleting two non-adjacent degree-2 vertices `x, y` with common neighborhood `{a, b}`
from a 2-connected graph leaves `G - {x, y} + ab` 2-connected (provided `|V| ≥ 5`). -/
lemma twoConn_delete_two_deg2 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hG : twoConn G) {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hNx : G.neighborSet x = {a, b}) (hNy : G.neighborSet y = {a, b}) :
    let S : Set V := {v | v ≠ x ∧ v ≠ y}
    have haS : a ∈ S := ⟨hax, hay⟩
    have hbS : b ∈ S := ⟨hbx, hby⟩
    twoConn (addEdge (G.induce S) ⟨a, haS⟩ ⟨b, hbS⟩) := by
  intro S haS hbS
  let H := addEdge (G.induce S) ⟨a, haS⟩ ⟨b, hbS⟩
  have habS : (⟨a, haS⟩ : S) ≠ ⟨b, hbS⟩ := fun h => hab (congrArg Subtype.val h)
  have hnab_xy : ∀ u, G.Adj x u → u = a ∨ u = b := by
    intro u hu; have : u ∈ ({a, b} : Set V) := hNx ▸ hu; simpa using this
  have hnab_yx : ∀ u, G.Adj y u → u = a ∨ u = b := by
    intro u hu; have : u ∈ ({a, b} : Set V) := hNy ▸ hu; simpa using this
  have shortcut : ∀ (w_opt : Option S) {u v : V} (huS : u ∈ S) (hvS : v ∈ S)
      (p : G.Walk u v), p.IsPath →
      (∀ w, w_opt = some w → w.1 ∉ p.support) →
      ∀ (huw : ∀ w, w_opt = some w → ⟨u, huS⟩ ≠ w) (hvw : ∀ w, w_opt = some w → ⟨v, hvS⟩ ≠ w),
      ∃ q : H.Walk ⟨u, huS⟩ ⟨v, hvS⟩, ∀ w, w_opt = some w → w ∉ q.support := by
    intro w_opt u v huS hvS p hp hno_w huw hvw
    suffices ∀ n : ℕ, ∀ {u v : V} (huS : u ∈ S) (hvS : v ∈ S) (p : G.Walk u v),
        p.length ≤ n → p.IsPath → (∀ w, w_opt = some w → w.1 ∉ p.support) →
        ∃ q : H.Walk ⟨u, huS⟩ ⟨v, hvS⟩, ∀ w, w_opt = some w → w ∉ q.support from
      this p.length huS hvS p le_rfl hp hno_w
    intro n
    induction n with
    | zero =>
      intro u v huS hvS p hlen _ hno_w
      cases p with
      | nil => exact ⟨.nil, fun w hw hmem => hno_w w hw (by simp at hmem; simp [hmem])⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v huS hvS p hlen hp hno_w
      cases p with
      | nil => exact ⟨.nil, fun w hw hmem => hno_w w hw (by simp at hmem; simp [hmem])⟩
      | @cons u d v hud rest =>
        have hnd := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        have hrest_path : rest.IsPath := Walk.IsPath.of_cons hp
        have hrest_no_w : ∀ w, w_opt = some w → w.1 ∉ rest.support :=
          fun w hw hm => hno_w w hw (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
        by_cases hdS : d ∈ S
        · obtain ⟨q, hq⟩ := ih hdS hvS rest (by simp at hlen; omega) hrest_path hrest_no_w
          refine ⟨Walk.cons (show H.Adj ⟨u, huS⟩ ⟨d, hdS⟩ from Or.inl hud) q, fun w hw hmem => ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hno_w ⟨u, huS⟩ hw (by simp)
          · exact hq w hw hmem
        ·
          have hd_xy : d = x ∨ d = y := by
            simp only [S, Set.mem_ofPred_eq, not_and_or, not_not] at hdS; exact hdS
          cases rest with
          | nil => exact (hdS hvS).elim
          | @cons _ e _ hde rest2 =>
            have hnd2 := hrest_path.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd2
            have hue : u ≠ e := fun h => hnd.1 (by rw [Walk.support_cons, h]; simp)
            have hu_ab : u = a ∨ u = b := by
              rcases hd_xy with rfl | rfl
              · exact hnab_xy u hud.symm
              · exact hnab_yx u hud.symm
            have he_ab : e = a ∨ e = b := by
              rcases hd_xy with rfl | rfl
              · exact hnab_xy e hde
              · exact hnab_yx e hde
            have heS : e ∈ S := by rcases he_ab with rfl | rfl; exact haS; exact hbS
            have hH_ue : H.Adj ⟨u, huS⟩ ⟨e, heS⟩ := by
              right
              refine ⟨habS, ?_⟩
              rcases hu_ab with rfl | rfl <;> rcases he_ab with rfl | rfl
              · exact (hue rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (hue rfl).elim
            have hrest2_path : rest2.IsPath := Walk.IsPath.of_cons hrest_path
            have hrest2_no_w : ∀ w, w_opt = some w → w.1 ∉ rest2.support :=
              fun w hw hm => hrest_no_w w hw (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
            obtain ⟨q, hq⟩ := ih heS hvS rest2 (by simp at hlen; omega) hrest2_path hrest2_no_w
            refine ⟨Walk.cons hH_ue q, fun w hw hmem => ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hno_w ⟨u, huS⟩ hw (by simp)
            · exact hq w hw hmem
  refine ⟨?_, ?_⟩
  · have : Nonempty S := ⟨⟨a, haS⟩⟩
    refine Connected.mk fun u v => ?_
    obtain ⟨p0⟩ := hG.1 u.1 v.1
    obtain ⟨q, _⟩ := shortcut none u.2 v.2 p0.toPath.1 p0.toPath.2 (by simp) (by simp) (by simp)
    exact ⟨q⟩
  · intro w
    have : Nonempty {t : S | t ≠ w} := by
      by_cases h : (⟨a, haS⟩ : S) = w
      · exact ⟨⟨⟨b, hbS⟩, fun he => habS (h.trans he.symm)⟩⟩
      · exact ⟨⟨⟨a, haS⟩, h⟩⟩
    refine Connected.mk fun u v => ?_
    obtain ⟨p0⟩ := (hG.2 w.1) ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩ ⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩
    let p := liftWalk p0.toPath.1
    have hp : p.IsPath := isPath_liftWalk p0.toPath.2
    have hnow : ∀ w0, some w = some w0 → w0.1 ∉ p.support := by
      intro w0 hw0 hmem
      have heq : w0 = w := Option.some_injective _ hw0.symm
      subst heq
      exact (mem_of_mem_support_liftWalk p0.toPath.1 hmem) rfl
    obtain ⟨q, hq⟩ := shortcut (some w) u.1.2 v.1.2 p hp hnow
      (fun w0 hw0 => by rw [← Option.some_injective _ hw0]; exact u.2)
      (fun w0 hw0 => by rw [← Option.some_injective _ hw0]; exact v.2)
    have hq_ind : (H.induce {t : S | t ≠ w}).Walk u v :=
      pushWalk u.2 v.2 q (fun t ht htw => hq w rfl (htw ▸ ht))
    exact ⟨hq_ind⟩

open scoped Classical in
/-- Minimum core type with respect to `(x, y)` in `G` (`1`, `2`, or `3`). -/
noncomputable def minCoreType {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y : V) : ℕ :=
  if ∃ H : Core G x y, H.typ = 1 then 1
  else if ∃ H : Core G x y, H.typ = 2 then 2
  else 3

lemma minCoreType_spec {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hex : Nonempty (Core G x y)) :
    (∃ H : Core G x y, H.typ = minCoreType G x y) ∧
    (∀ H : Core G x y, minCoreType G x y ≤ H.typ) := by
  unfold minCoreType
  split_ifs with h1 h2
  · exact ⟨h1, fun H => by rcases H.htyp with h | h | h <;> omega⟩
  · refine ⟨h2, fun H => ?_⟩
    rcases H.htyp with h | h | h
    · exact (h1 ⟨H, h⟩).elim
    · omega
    · omega
  · obtain ⟨H0⟩ := hex
    refine ⟨⟨H0, ?_⟩, fun H => ?_⟩
    · rcases H0.htyp with h | h | h
      · exact (h1 ⟨H0, h⟩).elim
      · exact (h2 ⟨H0, h⟩).elim
      · exact h
    · rcases H.htyp with h | h | h
      · exact (h1 ⟨H, h⟩).elim
      · exact (h2 ⟨H, h⟩).elim
      · omega

lemma minCoreType_le_three {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y : V) :
    minCoreType G x y ≤ 3 := by
  unfold minCoreType; split_ifs <;> omega

/-- Conditions `(XY1)-(XY3)` for choosing the ordered pair `(x, y)`. -/
def OptimalXY {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y z : V) : Prop :=
  minCoreType G x y ≤ minCoreType G y x ∧
  (minCoreType G x y = minCoreType G y x →
    (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard) ∧
  (minCoreType G x y = minCoreType G y x →
    (G.neighborSet x).ncard = (G.neighborSet y).ncard →
    (∃ w, G.Adj y w ∧ G.Adj w z) → (∃ w, G.Adj x w ∧ G.Adj w z))

lemma optimalXY_or_swap {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y z : V) :
    OptimalXY G x y z ∨ OptimalXY G y x z := by
  by_cases h1 : minCoreType G x y < minCoreType G y x
  · exact Or.inl ⟨by omega, fun h => by omega, fun h => by omega⟩
  by_cases h1' : minCoreType G y x < minCoreType G x y
  · exact Or.inr ⟨by omega, fun h => by omega, fun h => by omega⟩
  have h1eq : minCoreType G x y = minCoreType G y x := by omega
  by_cases h2 : (G.neighborSet x).ncard < (G.neighborSet y).ncard
  · exact Or.inl ⟨by omega, fun _ => by omega, fun _ h => by omega⟩
  by_cases h2' : (G.neighborSet y).ncard < (G.neighborSet x).ncard
  · exact Or.inr ⟨by omega, fun _ => by omega, fun _ h => by omega⟩
  have h2eq : (G.neighborSet x).ncard = (G.neighborSet y).ncard := by omega
  by_cases h3 : ∃ w, G.Adj x w ∧ G.Adj w z
  · exact Or.inl ⟨by omega, fun _ => by omega, fun _ _ _ => h3⟩
  · exact Or.inr ⟨by omega, fun _ => by omega, fun _ _ hx => (h3 hx).elim⟩

/-- Condition `(T)` triggering the type-`3^♭` modification `(M1)/(M2)`. -/
def CondT {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y z : V) (H : Core G x y) : Prop :=
  H.typ = 3 ∧ 3 ≤ H.T.card ∧
  compOf G (H.verts : Set V) y = {y} ∧
  G.neighborSet x = (H.T : Set V) ∧ G.neighborSet y = (H.T : Set V) ∧
  ∃ d0 : V, d0 ∉ (H.verts : Set V) ∧ d0 ≠ y ∧ d0 ≠ z ∧
    ∃ t0 ∈ H.T, ∃ u ∈ compOf G (H.verts : Set V) d0, G.Adj u t0

/-- An optimal core `H` (either unmodified or type-`3^♭` modified) satisfying `(H1)-(H2)`. -/
structure OptimalCore {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y z : V) where
  H : Core G x y
  hmin_typ : H.typ = minCoreType G x y
  isFlat : Bool
  t0 : V
  ht0_notFlat : isFlat = false → t0 = y
  hnotFlat : isFlat = false →
    ¬ CondT G x y z H ∧
    ((H.typ = 1 ∨ H.typ = 2) → ∀ H' : Core G x y, H'.typ = H.typ → H'.T.card ≤ H.T.card) ∧
    (H.typ = 3 → ∀ H' : Core G x y, H'.typ = 3 →
      H'.S.card ≤ H.S.card ∧ (H'.S.card = H.S.card → H'.T.card ≤ H.T.card))
  hFlat : isFlat = true →
    H.typ = 3 ∧ t0 ∉ (H.verts : Set V) ∧ t0 ≠ y ∧ t0 ≠ z ∧
    G.neighborSet x = insert t0 (H.T : Set V) ∧
    G.neighborSet y = insert t0 (H.T : Set V) ∧
    (H.T.card = H.l + 1 ∨ ∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H.l) ∧
    t0 ∈ compOf G (H.verts : Set V) y ∧
    ∃ d0 : V, d0 ∈ compOf G (H.verts : Set V) y ∧ d0 ≠ y ∧ d0 ≠ z ∧ d0 ≠ t0
  hFlat_extra : isFlat = true →
    3 ≤ (G.neighborSet t0 ∩ compOf G (H.verts : Set V) y).ncard ∨
    ((∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H.l) ∧
      (∀ s ∈ H.S, G.Adj t0 s) ∧ (∀ t ∈ H.T, ¬ G.Adj t0 t))

/-- Existence of an `OptimalCore` when `G` is 2-connected and `x, y, z` is independent. -/
lemma exists_optimalCore {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (hG : twoConn G) (hcard5 : 5 ≤ Fintype.card V)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y) (hnyz : ¬ G.Adj y z) :
    Nonempty (OptimalCore G x y z) := by
  classical
  have hdegx : 2 ≤ (G.neighborSet x).ncard := two_le_ncard_neighborSet_of_twoConn hG (by omega) x
  obtain ⟨H_init, _⟩ := exists_core_of_deg_ge_two hxy hnxy hdegx
  obtain ⟨⟨H_min, hHmin⟩, _⟩ := minCoreType_spec ⟨H_init⟩
  let tmin := minCoreType G x y
  have hex_H0 : ∃ H0 : Core G x y, H0.typ = tmin ∧
      ((H0.typ = 1 ∨ H0.typ = 2) → ∀ H' : Core G x y, H'.typ = H0.typ → H'.T.card ≤ H0.T.card) ∧
      (H0.typ = 3 → ∀ H' : Core G x y, H'.typ = 3 →
        H'.S.card ≤ H0.S.card ∧ (H'.S.card = H0.S.card → H'.T.card ≤ H0.T.card)) := by
    let score : Core G x y → ℕ := fun H =>
      if H.typ = 3 then H.S.card * (Fintype.card V + 1) + H.T.card else H.T.card
    have hbound : ∀ H : Core G x y, score H ≤ (Fintype.card V + 1) * (Fintype.card V + 1) := by
      intro H
      have hS : H.S.card ≤ Fintype.card V := Finset.card_le_univ _
      have hT : H.T.card ≤ Fintype.card V := Finset.card_le_univ _
      dsimp only [score]; split_ifs
      · nlinarith
      · nlinarith
    let P : ℕ → Prop := fun k => ∀ H : Core G x y, H.typ = tmin → score H ≤ k
    have hex_P : ∃ k, P k := ⟨(Fintype.card V + 1) * (Fintype.card V + 1), fun H _ => hbound H⟩
    let kmax := Nat.find hex_P
    have hkmax_le : ∀ H : Core G x y, H.typ = tmin → score H ≤ kmax := Nat.find_spec hex_P
    have hex_eq : ∃ H0 : Core G x y, H0.typ = tmin ∧ score H0 = kmax := by
      by_cases hk0 : kmax = 0
      · exact ⟨H_min, hHmin, by have := hkmax_le H_min hHmin; omega⟩
      · have hnot : ¬ P (kmax - 1) := Nat.find_min hex_P (by omega)
        simp only [P, not_forall, not_le] at hnot
        obtain ⟨H0, hH0t, hgt⟩ := hnot
        have hle := hkmax_le H0 hH0t
        exact ⟨H0, hH0t, by omega⟩
    obtain ⟨H0, hH0t, hH0s⟩ := hex_eq
    refine ⟨H0, hH0t, fun h12 H' hH't => ?_, fun h3 H' hH't => ?_⟩
    · have hle := hkmax_le H' (hH't.trans hH0t)
      rw [← hH0s] at hle
      have hne3 : H0.typ ≠ 3 := by omega
      have hne3' : H'.typ ≠ 3 := by omega
      simpa [score, hne3, hne3'] using hle
    · have hle := hkmax_le H' (hH't.trans (h3.symm.trans hH0t))
      rw [← hH0s] at hle
      simp only [score, h3, hH't, ↓reduceIte] at hle
      have hT' : H'.T.card ≤ Fintype.card V := Finset.card_le_univ _
      have hT0 : H0.T.card ≤ Fintype.card V := Finset.card_le_univ _
      constructor
      · by_contra hgt; push Not at hgt; nlinarith
      · intro hSeq; nlinarith
  obtain ⟨H0, hH0t, hH0_12, hH0_3⟩ := hex_H0
  by_cases hT : CondT G x y z H0
  ·
    obtain ⟨h3, hT3, hC0, hNx, hNy, d0, hd0H0, hd0y, hd0z, t0, ht0T, u0, hu0D, hu0t0⟩ := hT
    rcases H0.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, hTind, hSind⟩
    · omega
    · omega
    have ht0_ne_y : t0 ≠ y := fun h => H0.hyT (h ▸ ht0T)
    have ht0_ne_z : t0 ≠ z := by
      intro h; subst h
      have : G.Adj y t0 := by
        have : t0 ∈ G.neighborSet y := by rw [hNy]; exact ht0T
        exact this
      exact hnyz this
    have ht0_ne_d0 : d0 ≠ t0 := fun h => hd0H0 (by simp [Core.verts, h ▸ ht0T])
    have hex_H1 : ∃ H1 : Core G x y, H1.typ = 3 ∧
        H1.T = H0.T.erase t0 ∧ H1.S ⊆ H0.S ∧
        (H1.T.card = H1.l + 1 ∨ ∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H1.l) ∧
        ((∃ s0 ∈ H0.S, s0 ∉ H1.S) ∨
          ((∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H1.l) ∧
            (∀ s ∈ H1.S, G.Adj t0 s) ∧ (∀ t ∈ H1.T, ¬ G.Adj t0 t))) := by
      by_cases hM1 : H0.T.card = H0.S.card + 1
      · have hSpos : 2 ≤ H0.S.card := by omega
        obtain ⟨s0, hs0S⟩ := Finset.card_pos.mp (by omega : 0 < H0.S.card)
        let S1 := H0.S.erase s0
        let T1 := H0.T.erase t0
        refine ⟨{
          typ := 3, l := H0.l - 1, T := T1, S := S1
          htyp := Or.inr (Or.inr rfl)
          hdisjTS := H0.hdisjTS.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          hxT := fun h => H0.hxT (Finset.mem_of_mem_erase h)
          hxS := fun h => H0.hxS (Finset.mem_of_mem_erase h)
          hyT := fun h => H0.hyT (Finset.mem_of_mem_erase h)
          hyS := fun h => H0.hyS (Finset.mem_of_mem_erase h)
          hspec := Or.inr (Or.inr ⟨rfl,
            by dsimp only [S1]; rw [Finset.card_erase_of_mem hs0S]; omega,
            by dsimp only [T1]; rw [Finset.card_erase_of_mem ht0T]; omega,
            fun t ht => hxT t (Finset.mem_of_mem_erase ht),
            fun t ht s hs => hTS t (Finset.mem_of_mem_erase ht) s (Finset.mem_of_mem_erase hs),
            fun u hu v hv => hTind u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv),
            fun u hu v hv => hSind u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)⟩)
        }, rfl, rfl, Finset.erase_subset _ _,
          Or.inl (by dsimp only [T1]; rw [Finset.card_erase_of_mem ht0T]; omega),
          Or.inl ⟨s0, hs0S, Finset.notMem_erase _ _⟩⟩
      · let T1 := H0.T.erase t0
        refine ⟨{
          typ := 3, l := H0.l, T := T1, S := H0.S
          htyp := Or.inr (Or.inr rfl)
          hdisjTS := H0.hdisjTS.mono_left (Finset.erase_subset _ _)
          hxT := fun h => H0.hxT (Finset.mem_of_mem_erase h)
          hxS := H0.hxS
          hyT := fun h => H0.hyT (Finset.mem_of_mem_erase h)
          hyS := H0.hyS
          hspec := Or.inr (Or.inr ⟨rfl, hScard,
            by dsimp only [T1]; rw [Finset.card_erase_of_mem ht0T]; omega,
            fun t ht => hxT t (Finset.mem_of_mem_erase ht),
            fun t ht s hs => hTS t (Finset.mem_of_mem_erase ht) s hs,
            fun u hu v hv => hTind u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv),
            hSind⟩)
        }, rfl, rfl, Finset.Subset.refl _,
          Or.inr (fun H' hH' => by dsimp only; have := (hH0_3 h3 H' hH').1; omega),
          Or.inr ⟨fun H' hH' => by dsimp only; have := (hH0_3 h3 H' hH').1; omega,
            fun s hs => hTS t0 ht0T s hs,
            fun t ht => hTind t0 ht0T t (Finset.mem_of_mem_erase ht)⟩⟩
    obtain ⟨H1, hH1t, hH1T, hH1S, hH1_bound, hH1_extra⟩ := hex_H1
    have hH1_sub_H0 : (H1.verts : Set V) ⊆ (H0.verts : Set V) := by
      intro w hw
      simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe] at hw ⊢
      rcases hw with rfl | hwT | hwS
      · exact Or.inl rfl
      · rw [hH1T] at hwT; exact Or.inr (Or.inl (Finset.mem_of_mem_erase hwT))
      · exact Or.inr (Or.inr (hH1S hwS))
    have ht0_notH1 : t0 ∉ (H1.verts : Set V) := by
      simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe, not_or]
      refine ⟨fun h => H0.hxT (h ▸ ht0T), ?_, fun h => Finset.disjoint_left.mp H0.hdisjTS ht0T (hH1S h)⟩
      rw [hH1T]; exact Finset.notMem_erase _ _
    have hT0_eq : (H0.T : Set V) = insert t0 (H1.T : Set V) := by
      ext w
      simp only [hH1T, Finset.mem_coe, Set.mem_insert_iff, Finset.mem_erase]
      constructor
      · intro hw
        by_cases h : w = t0
        · exact Or.inl h
        · exact Or.inr ⟨h, hw⟩
      · rintro (rfl | ⟨_, hw⟩)
        · exact ht0T
        · exact hw
    have hy_notH1 : y ∉ (H1.verts : Set V) := fun h => (H0.hy_notMem_verts hxy) (by simpa using hH1_sub_H0 h)
    have hyt0 : G.Adj y t0 := by
      have : t0 ∈ G.neighborSet y := by rw [hNy]; exact ht0T
      exact this
    have ht0C1 : t0 ∈ compOf G (H1.verts : Set V) y := by
      refine ⟨ht0_notH1, hy_notH1, ?_⟩
      exact (show (G.induce (H1.verts : Set V)ᶜ).Adj ⟨t0, ht0_notH1⟩ ⟨y, hy_notH1⟩ from hyt0.symm).reachable
    have hd0C1 : d0 ∈ compOf G (H1.verts : Set V) y := by
      obtain ⟨hu0_notH0, hd0_notH0, hu0d0_reach⟩ := hu0D
      have hd0_notH1 : d0 ∉ (H1.verts : Set V) := fun h => hd0_notH0 (hH1_sub_H0 h)
      have hu0_notH1 : u0 ∉ (H1.verts : Set V) := fun h => hu0_notH0 (hH1_sub_H0 h)
      let f : G.induce (H0.verts : Set V)ᶜ →g G.induce (H1.verts : Set V)ᶜ :=
        ⟨fun v => ⟨v.1, fun h => v.2 (hH1_sub_H0 h)⟩, fun h => h⟩
      have hu0d0 : (G.induce (H1.verts : Set V)ᶜ).Reachable ⟨u0, hu0_notH1⟩ ⟨d0, hd0_notH1⟩ :=
        hu0d0_reach.map f
      have hu0t0' : (G.induce (H1.verts : Set V)ᶜ).Adj ⟨u0, hu0_notH1⟩ ⟨t0, ht0_notH1⟩ := hu0t0
      have ht0y' : (G.induce (H1.verts : Set V)ᶜ).Adj ⟨t0, ht0_notH1⟩ ⟨y, hy_notH1⟩ := hyt0.symm
      exact ⟨hd0_notH1, hy_notH1, hu0d0.symm.trans (hu0t0'.reachable.trans ht0y'.reachable)⟩
    have hFlat_ex : 3 ≤ (G.neighborSet t0 ∩ compOf G (H1.verts : Set V) y).ncard ∨
        ((∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H1.l) ∧
          (∀ s ∈ H1.S, G.Adj t0 s) ∧ (∀ t ∈ H1.T, ¬ G.Adj t0 t)) := by
      rcases hH1_extra with ⟨s0, hs0S0, hs0_notS1⟩ | hM2
      · left
        have hs0_notH1 : s0 ∉ (H1.verts : Set V) := by
          simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
            Set.mem_union, Finset.mem_coe, not_or]
          refine ⟨fun h => H0.hxS (h ▸ hs0S0), ?_, hs0_notS1⟩
          rw [hH1T]; exact fun h => Finset.disjoint_left.mp H0.hdisjTS (Finset.mem_of_mem_erase h) hs0S0
        have ht0s0 : G.Adj t0 s0 := hTS t0 ht0T s0 hs0S0
        have hs0C1 : s0 ∈ compOf G (H1.verts : Set V) y := by
          refine ⟨hs0_notH1, hy_notH1, ?_⟩
          have h1 : (G.induce (H1.verts : Set V)ᶜ).Adj ⟨s0, hs0_notH1⟩ ⟨t0, ht0_notH1⟩ := ht0s0.symm
          exact h1.reachable.trans ht0C1.2.2
        have hu0_notH1 : u0 ∉ (H1.verts : Set V) := fun h => hu0D.1 (hH1_sub_H0 h)
        have hu0C1 : u0 ∈ compOf G (H1.verts : Set V) y := by
          refine ⟨hu0_notH1, hy_notH1, ?_⟩
          have h1 : (G.induce (H1.verts : Set V)ᶜ).Adj ⟨u0, hu0_notH1⟩ ⟨t0, ht0_notH1⟩ := hu0t0
          exact h1.reachable.trans ht0C1.2.2
        have hy_ne_s0 : y ≠ s0 := fun h => H0.hyS (h ▸ hs0S0)
        have hy_ne_u0 : y ≠ u0 := by
          intro h; subst h
          have hd0C0 : d0 ∈ compOf G (H0.verts : Set V) y := ⟨hu0D.2.1, hu0D.1, hu0D.2.2.symm⟩
          rw [hC0] at hd0C0; exact hd0y (Set.mem_singleton_iff.mp hd0C0)
        have hs0_ne_u0 : s0 ≠ u0 := fun h => hu0D.1 (by simp [Core.verts, h ▸ hs0S0])
        have hsub : ({y, s0, u0} : Set V) ⊆ G.neighborSet t0 ∩ compOf G (H1.verts : Set V) y := by
          rintro w (rfl | rfl | rfl)
          · exact ⟨hyt0.symm, mem_compOf_self hy_notH1⟩
          · exact ⟨ht0s0, hs0C1⟩
          · exact ⟨hu0t0.symm, hu0C1⟩
        have h3card : ({y, s0, u0} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hy_ne_s0, hy_ne_u0]) (Set.toFinite _),
            Set.ncard_pair hs0_ne_u0]
        calc 3 = ({y, s0, u0} : Set V).ncard := h3card.symm
          _ ≤ (G.neighborSet t0 ∩ compOf G (H1.verts : Set V) y).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
      · exact Or.inr hM2
    exact ⟨{
      H := H1
      hmin_typ := by rw [hH1t, ← h3, hH0t]
      isFlat := true
      t0 := t0
      ht0_notFlat := by simp
      hnotFlat := by simp
      hFlat := fun _ => ⟨hH1t, ht0_notH1, ht0_ne_y, ht0_ne_z,
        hNx.trans hT0_eq, hNy.trans hT0_eq, hH1_bound, ht0C1,
        ⟨d0, hd0C1, hd0y, hd0z, ht0_ne_d0⟩⟩
      hFlat_extra := fun _ => hFlat_ex
    }⟩
  · exact ⟨{
      H := H0
      hmin_typ := hH0t
      isFlat := false
      t0 := y
      ht0_notFlat := fun _ => rfl
      hnotFlat := fun _ => ⟨hT, hH0_12, hH0_3⟩
      hFlat := by simp
      hFlat_extra := by simp
    }⟩

/-- Claim 3 (`claim:at most l+1`): For any `v ∉ V(H) ∪ {y, t₀}`,
`|N_G(v) ∩ V(H)| ≤ ℓ + 1`, and if equality holds then `N_G(v) ∩ T ≠ ∅`. -/
lemma claim3_deg_to_core {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (oc : OptimalCore G x y z) {v : V}
    (hvH : v ∉ (oc.H.verts : Set V)) (hvy : v ≠ y) (hvt0 : v ≠ oc.t0) :
    (G.neighborSet v ∩ (oc.H.verts : Set V)).ncard ≤ oc.H.l + 1 ∧
    ((G.neighborSet v ∩ (oc.H.verts : Set V)).ncard = oc.H.l + 1 →
      (G.neighborSet v ∩ (oc.H.T : Set V)).Nonempty) := by
  classical
  rcases oc with ⟨H, hmin_typ, isFlat, t0, ht0_notFlat, hnotFlat_prop, hFlat_prop, _⟩
  dsimp only at hvH hvt0 ⊢
  have hvx : v ≠ x := fun h => hvH (by simp [Core.verts, h])
  have hvT : v ∉ H.T := fun h => hvH (by simp [Core.verts, h])
  have hvS : v ∉ H.S := fun h => hvH (by simp [Core.verts, h])
  have hmin : ∀ H' : Core G x y, H.typ ≤ H'.typ := by
    intro H'
    rw [hmin_typ]
    exact (minCoreType_spec ⟨H⟩).2 H'
  let NH : Finset V := H.verts.filter (G.Adj v)
  let NT : Finset V := H.T.filter (G.Adj v)
  let NS : Finset V := H.S.filter (G.Adj v)
  have hNH_eq : (G.neighborSet v ∩ (H.verts : Set V)).ncard = NH.card := by
    rw [← Set.ncard_coe_finset NH]
    congr 1; ext w; simp [NH, SimpleGraph.mem_neighborSet, and_comm]
  have hNT_ne : (G.neighborSet v ∩ (H.T : Set V)).Nonempty ↔ NT.Nonempty := by
    constructor
    · rintro ⟨w, hvw, hwT⟩; exact ⟨w, Finset.mem_filter.mpr ⟨hwT, hvw⟩⟩
    · rintro ⟨w, hw⟩; rw [Finset.mem_filter] at hw; exact ⟨w, hw.2, hw.1⟩
  have hNH_card : NH.card = (if G.Adj v x then 1 else 0) + NT.card + NS.card := by
    have h1 : NH = (if G.Adj v x then {x} else ∅) ∪ (NT ∪ NS) := by
      ext w
      simp only [NH, NT, NS, Core.verts, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      split_ifs with h
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hwT | hwS, hadj⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hwT, hadj⟩)
          · exact Or.inr (Or.inr ⟨hwS, hadj⟩)
        · rintro (rfl | ⟨hwT, hadj⟩ | ⟨hwS, hadj⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr (Or.inl hwT), hadj⟩
          · exact ⟨Or.inr (Or.inr hwS), hadj⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨rfl | hwT | hwS, hadj⟩
          · exact (h hadj).elim
          · exact Or.inl ⟨hwT, hadj⟩
          · exact Or.inr ⟨hwS, hadj⟩
        · rintro (⟨hwT, hadj⟩ | ⟨hwS, hadj⟩)
          · exact ⟨Or.inr (Or.inl hwT), hadj⟩
          · exact ⟨Or.inr (Or.inr hwS), hadj⟩
    have hd1 : Disjoint (if G.Adj v x then ({x} : Finset V) else ∅) (NT ∪ NS) := by
      split_ifs
      · rw [Finset.disjoint_singleton_left, Finset.mem_union, not_or]
        exact ⟨fun hm => H.hxT (Finset.mem_filter.mp hm).1, fun hm => H.hxS (Finset.mem_filter.mp hm).1⟩
      · exact Finset.disjoint_empty_left _
    have hd2 : Disjoint NT NS := H.hdisjTS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    split_ifs <;> simp [add_assoc]
  rw [hNH_eq, hNT_ne]
  rcases H.hspec with ⟨ht1, hl1, hSe, hTcard, hxT, hTcl⟩ |
      ⟨ht2, hl2, hScard, hTcard, hxS, hST, hTcl, hSind⟩ |
      ⟨ht3, hScard, hTcard, hxT, hTS, hTind, hSind⟩
  ·
    have hnotFlat : isFlat = false := by
      cases hf : isFlat
      · rfl
      · have := (hFlat_prop hf).1; omega
    have hNS0 : NS.card = 0 := by simp [NS, hSe]
    have hNTle : NT.card ≤ H.l + 1 := (Finset.card_filter_le _ _).trans (by omega)
    have hle : NH.card ≤ H.l + 1 := by
      by_contra hgt
      have hge : H.l + 2 ≤ NH.card := by omega
      have hxv : G.Adj v x := by by_contra h; simp [h, hNS0] at hNH_card; omega
      have hNTfull : NT.card = H.T.card := by simp [hxv, hNS0] at hNH_card; omega
      have hNTeq : NT = H.T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hv_allT : ∀ t ∈ H.T, G.Adj v t := fun t ht => (Finset.mem_filter.mp (hNTeq ▸ ht)).2
      let H' : Core G x y := {
        typ := 1, l := H.l + 1, T := insert v H.T, S := ∅
        htyp := Or.inl rfl
        hdisjTS := Finset.disjoint_empty_right _
        hxT := by simp [hvx.symm, H.hxT]
        hxS := by simp
        hyT := by simp [hvy.symm, H.hyT]
        hyS := by simp
        hspec := Or.inl ⟨rfl, by omega, rfl,
          by rw [Finset.card_insert_of_notMem hvT]; omega,
          fun t ht => by
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hxv.symm
            · exact hxT t ht,
          fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with ha | ha <;>
            rcases Finset.mem_insert.mp hb with hb | hb
            · exact (hab (ha.trans hb.symm)).elim
            · rw [ha]; exact hv_allT b hb
            · rw [hb]; exact (hv_allT a ha).symm
            · exact hTcl a ha b hb hab⟩
      }
      have hcard_le := (hnotFlat_prop hnotFlat).2.1 (Or.inl ht1) H' (by simp [H', ht1])
      simp only [H', Finset.card_insert_of_notMem hvT] at hcard_le
      omega
    refine ⟨hle, fun heq => Finset.card_pos.mp ?_⟩
    rw [hNH_card, hNS0] at heq
    split_ifs at heq <;> omega
  ·
    have hnotFlat : isFlat = false := by
      cases hf : isFlat
      · rfl
      · have := (hFlat_prop hf).1; omega
    have hno1 : ¬ (G.Adj v x ∧ NS.Nonempty) := by
      rintro ⟨hvx_adj, s, hs⟩
      rw [Finset.mem_filter] at hs
      have hsx : s ≠ x := fun h => H.hxS (h ▸ hs.1)
      have hsy : s ≠ y := fun h => H.hyS (h ▸ hs.1)
      have hvs : v ≠ s := G.ne_of_adj hs.2
      let H' : Core G x y := {
        typ := 1, l := 1, T := {v, s}, S := ∅
        htyp := Or.inl rfl
        hdisjTS := Finset.disjoint_empty_right _
        hxT := by simp [hvx.symm, hsx.symm]
        hxS := by simp
        hyT := by simp [hvy.symm, hsy.symm]
        hyS := by simp
        hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hvs,
          fun t ht => by
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hvx_adj.symm
            · rw [Finset.mem_singleton.mp ht]; exact hxS s hs.1,
          fun a ha b hb hab => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hs.2
            · exact hs.2.symm
            · exact (hab rfl).elim⟩
      }
      have := hmin H'; simp [H', ht2] at this
    have hNTle : NT.card ≤ H.l := (Finset.card_filter_le _ _).trans (by omega)
    have hNSle : NS.card ≤ 2 := (Finset.card_filter_le _ _).trans (by omega)
    have hXSle : (if G.Adj v x then 1 else 0) + NS.card ≤ 2 := by
      split_ifs with h
      · have : NS.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne => hno1 ⟨h, hne⟩)
        omega
      · omega
    have hle : NH.card ≤ H.l + 1 := by
      by_contra hgt
      have hge : H.l + 2 ≤ NH.card := by omega
      have hNTfull : NT.card = H.T.card := by omega
      have hNSfull : NS.card = H.S.card := by
        split_ifs at hNH_card with h
        · have : NS.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne => hno1 ⟨h, hne⟩)
          omega
        · omega
      have hNTeq : NT = H.T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hNSeq : NS = H.S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hv_allT : ∀ t ∈ H.T, G.Adj v t := fun t ht => (Finset.mem_filter.mp (hNTeq ▸ ht)).2
      have hv_allS : ∀ s ∈ H.S, G.Adj v s := fun s hs => (Finset.mem_filter.mp (hNSeq ▸ hs)).2
      let H' : Core G x y := {
        typ := 2, l := H.l + 1, T := insert v H.T, S := H.S
        htyp := Or.inr (Or.inl rfl)
        hdisjTS := Finset.disjoint_insert_left.mpr ⟨hvS, H.hdisjTS⟩
        hxT := by simp [hvx.symm, H.hxT]
        hxS := H.hxS
        hyT := by simp [hvy.symm, H.hyT]
        hyS := H.hyS
        hspec := Or.inr (Or.inl ⟨rfl, by omega, hScard,
          by rw [Finset.card_insert_of_notMem hvT]; omega, hxS,
          fun s hs t ht => by
            rcases Finset.mem_insert.mp ht with rfl | ht
            · exact (hv_allS s hs).symm
            · exact hST s hs t ht,
          fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with ha | ha <;>
            rcases Finset.mem_insert.mp hb with hb | hb
            · exact (hab (ha.trans hb.symm)).elim
            · rw [ha]; exact hv_allT b hb
            · rw [hb]; exact (hv_allT a ha).symm
            · exact hTcl a ha b hb hab,
          hSind⟩)
      }
      have hcard_le := (hnotFlat_prop hnotFlat).2.1 (Or.inr ht2) H' (by simp [H', ht2])
      simp only [H', Finset.card_insert_of_notMem hvT] at hcard_le
      omega
    refine ⟨hle, fun heq => Finset.card_pos.mp ?_⟩
    omega
  ·
    have hno1 : ¬ (G.Adj v x ∧ NT.Nonempty) := by
      rintro ⟨hvx_adj, t, ht⟩
      rw [Finset.mem_filter] at ht
      have htx : t ≠ x := fun h => H.hxT (h ▸ ht.1)
      have hty : t ≠ y := fun h => H.hyT (h ▸ ht.1)
      have hvt : v ≠ t := G.ne_of_adj ht.2
      let H' : Core G x y := {
        typ := 1, l := 1, T := {v, t}, S := ∅
        htyp := Or.inl rfl
        hdisjTS := Finset.disjoint_empty_right _
        hxT := by simp [hvx.symm, htx.symm]
        hxS := by simp
        hyT := by simp [hvy.symm, hty.symm]
        hyS := by simp
        hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hvt,
          fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hvx_adj.symm
            · rw [Finset.mem_singleton.mp hw]; exact hxT t ht.1,
          fun a ha b hb hab => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact ht.2
            · exact ht.2.symm
            · exact (hab rfl).elim⟩
      }
      have := hmin H'; simp [H', ht3] at this
    have hno2 : ¬ (2 ≤ NT.card ∧ NS.Nonempty) := by
      rintro ⟨hNT2, s, hs⟩
      rw [Finset.mem_filter] at hs
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < NT.card)
      rw [Finset.mem_filter] at ht1 ht2
      have hvs : v ≠ s := G.ne_of_adj hs.2
      have hxs : x ≠ s := fun h => H.hxS (h ▸ hs.1)
      have hxt1 : x ≠ t1 := fun h => H.hxT (h ▸ ht1.1)
      have hxt2 : x ≠ t2 := fun h => H.hxT (h ▸ ht2.1)
      have hys : y ≠ s := fun h => H.hyS (h ▸ hs.1)
      have hyt1 : y ≠ t1 := fun h => H.hyT (h ▸ ht1.1)
      have hyt2 : y ≠ t2 := fun h => H.hyT (h ▸ ht2.1)
      have hdisj : Disjoint ({v, s} : Finset V) ({t1, t2} : Finset V) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · exact hvT ht1.1
        · exact hvT ht2.1
        · exact Finset.disjoint_left.mp H.hdisjTS ht1.1 hs.1
        · exact Finset.disjoint_left.mp H.hdisjTS ht2.1 hs.1
      let H' : Core G x y := {
        typ := 2, l := 2, T := {v, s}, S := {t1, t2}
        htyp := Or.inr (Or.inl rfl)
        hdisjTS := hdisj
        hxT := by simp [hvx.symm, hxs]
        hxS := by simp [hxt1, hxt2]
        hyT := by simp [hvy.symm, hys]
        hyS := by simp [hyt1, hyt2]
        hspec := Or.inr (Or.inl ⟨rfl, le_rfl, Finset.card_pair ht12, Finset.card_pair hvs,
          fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw <;> rw [hw]; exact hxT t1 ht1.1; exact hxT t2 ht2.1,
          fun a ha b hb => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
            · exact ht1.2.symm
            · exact hTS t1 ht1.1 s hs.1
            · exact ht2.2.symm
            · exact hTS t2 ht2.1 s hs.1,
          fun a ha b hb hab => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
            · exact (hab rfl).elim
            · exact hs.2
            · exact hs.2.symm
            · exact (hab rfl).elim,
          fun a ha b hb => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
            · exact G.loopless.irrefl t1
            · exact hTind t1 ht1.1 t2 ht2.1
            · exact hTind t2 ht2.1 t1 ht1.1
            · exact G.loopless.irrefl t2⟩)
      }
      have := hmin H'; simp [H', ht3] at this
    have hNTle : NT.card ≤ H.l + 1 := by
      by_contra hgt
      have hge : H.l + 2 ≤ NT.card := by omega
      have hNS0 : ∀ s ∈ H.S, ¬ G.Adj v s := fun s hs hvs =>
        hno2 ⟨by omega, ⟨s, Finset.mem_filter.mpr ⟨hs, hvs⟩⟩⟩
      have hSmax : ∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ H.l := by
        cases hf : isFlat
        · intro H' hH'
          have := (hnotFlat_prop hf).2.2 ht3 H' hH'
          omega
        · rcases (hFlat_prop hf).2.2.2.2.2.2.1 with hM1 | hM2
          · have : NT.card ≤ H.T.card := Finset.card_filter_le _ _
            omega
          · exact hM2
      let H' : Core G x y := {
        typ := 3, l := H.l + 1, T := NT, S := insert v H.S
        htyp := Or.inr (Or.inr rfl)
        hdisjTS := Finset.disjoint_insert_right.mpr ⟨fun h => hvT (Finset.mem_filter.mp h).1,
          H.hdisjTS.mono_left (Finset.filter_subset _ _)⟩
        hxT := fun h => H.hxT (Finset.mem_filter.mp h).1
        hxS := by simp [hvx.symm, H.hxS]
        hyT := fun h => H.hyT (Finset.mem_filter.mp h).1
        hyS := by simp [hvy.symm, H.hyS]
        hspec := Or.inr (Or.inr ⟨rfl,
          by rw [Finset.card_insert_of_notMem hvS]; omega,
          by omega,
          fun t ht => hxT t (Finset.mem_filter.mp ht).1,
          fun t ht s hs => by
            rcases Finset.mem_insert.mp hs with rfl | hs
            · exact (Finset.mem_filter.mp ht).2.symm
            · exact hTS t (Finset.mem_filter.mp ht).1 s hs,
          fun a ha b hb => hTind a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1,
          fun a ha b hb => by
            rcases Finset.mem_insert.mp ha with ha | ha <;>
            rcases Finset.mem_insert.mp hb with hb | hb
            · rw [ha, hb]; exact G.loopless.irrefl v
            · rw [ha]; exact hNS0 b hb
            · rw [hb]; exact fun h => hNS0 a ha h.symm
            · exact hSind a ha b hb⟩)
      }
      have := hSmax H' rfl
      simp only [H', Finset.card_insert_of_notMem hvS] at this
      omega
    have hNSle : NS.card ≤ H.l := (Finset.card_filter_le _ _).trans (by omega)
    by_cases hNT0 : NT.card = 0
    · have hNT_none : ∀ t ∈ H.T, ¬ G.Adj v t := fun t ht hvt => by
        have hpos : 0 < NT.card := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hvt⟩⟩
        omega
      have hnoXS : ¬ (G.Adj v x ∧ NS.card = H.l) := by
        rintro ⟨hvx_adj, hNSfull⟩
        cases hf : isFlat
        · have hNSeq : NS = H.S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hv_allS : ∀ s ∈ H.S, G.Adj v s := fun s hs => (Finset.mem_filter.mp (hNSeq ▸ hs)).2
          let H' : Core G x y := {
            typ := 3, l := H.l, T := insert v H.T, S := H.S
            htyp := Or.inr (Or.inr rfl)
            hdisjTS := Finset.disjoint_insert_left.mpr ⟨hvS, H.hdisjTS⟩
            hxT := by simp [hvx.symm, H.hxT]
            hxS := H.hxS
            hyT := by simp [hvy.symm, H.hyT]
            hyS := H.hyS
            hspec := Or.inr (Or.inr ⟨rfl, hScard,
              by rw [Finset.card_insert_of_notMem hvT]; omega,
              fun t ht => by
                rcases Finset.mem_insert.mp ht with rfl | ht
                · exact hvx_adj.symm
                · exact hxT t ht,
              fun t ht s hs => by
                rcases Finset.mem_insert.mp ht with rfl | ht
                · exact hv_allS s hs
                · exact hTS t ht s hs,
              fun a ha b hb => by
                rcases Finset.mem_insert.mp ha with ha | ha <;>
                rcases Finset.mem_insert.mp hb with hb | hb
                · rw [ha, hb]; exact G.loopless.irrefl v
                · rw [ha]; exact hNT_none b hb
                · rw [hb]; exact fun h => hNT_none a ha h.symm
                · exact hTind a ha b hb,
              hSind⟩)
          }
          have := ((hnotFlat_prop hf).2.2 ht3 H' rfl).2 rfl
          simp only [H', Finset.card_insert_of_notMem hvT] at this
          omega
        · have hNx := (hFlat_prop hf).2.2.2.2.1
          have hvNx : v ∈ G.neighborSet x := hvx_adj.symm
          rw [hNx] at hvNx
          rcases hvNx with rfl | hvT'
          · exact hvt0 rfl
          · exact hvT hvT'
      have hlt : NH.card < H.l + 1 := by
        rw [hNH_card, hNT0]
        split_ifs with h
        · have : NS.card < H.l := by
            by_contra hge; exact hnoXS ⟨h, by omega⟩
          omega
        · omega
      exact ⟨by omega, fun heq => by omega⟩
    · have hNTpos : NT.Nonempty := Finset.card_pos.mp (by omega)
      have hnx : ¬ G.Adj v x := fun h => hno1 ⟨h, hNTpos⟩
      by_cases hNT1 : NT.card = 1
      · refine ⟨?_, fun _ => hNTpos⟩
        rw [hNH_card, if_neg hnx, hNT1]; omega
      · have hNT2 : 2 ≤ NT.card := by omega
        have hNS0 : NS.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne => hno2 ⟨hNT2, hne⟩)
        refine ⟨?_, fun _ => hNTpos⟩
        rw [hNH_card, if_neg hnx, hNS0]; omega

/-- Claim 4 (`claim:transformed core`): If `H` is of type `3^♭`, then `|V(C) \ {y, z}| ≥ 2`. -/
lemma claim4_flat {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (oc : OptimalCore G x y z) (hflat : oc.isFlat = true) :
    2 ≤ (compOf G (oc.H.verts : Set V) y \ {y, z}).ncard := by
  obtain ⟨_, _, ht0y, ht0z, _, _, _, ht0C, d0, hd0C, hd0y, hd0z, hd0t0⟩ := oc.hFlat hflat
  have ht0_mem : oc.t0 ∈ compOf G (oc.H.verts : Set V) y \ {y, z} :=
    ⟨ht0C, by simp [ht0y, ht0z]⟩
  have hd0_mem : d0 ∈ compOf G (oc.H.verts : Set V) y \ {y, z} :=
    ⟨hd0C, by simp [hd0y, hd0z]⟩
  have hsub : ({oc.t0, d0} : Set V) ⊆ compOf G (oc.H.verts : Set V) y \ {y, z} := by
    rintro w (rfl | rfl); exact ht0_mem; exact hd0_mem
  calc 2 = ({oc.t0, d0} : Set V).ncard := (Set.ncard_pair hd0t0.symm).symm
    _ ≤ (compOf G (oc.H.verts : Set V) y \ {y, z}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Claim 5 (`claim:neighbor of x and y`): In Case 1 (`V(C) = {y}`), `H` is not of type `3^♭`,
and `N_G(x) = N_G(y) = T` (types 1, 3) or `N_G(x) = N_G(y) = S` (type 2). -/
lemma claim5_neighbors_xy {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (hG : twoConn G) (hcard5 : 5 ≤ Fintype.card V)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y}) :
    oc.isFlat = false ∧
    ((oc.H.typ = 1 ∨ oc.H.typ = 3) →
      G.neighborSet x = (oc.H.T : Set V) ∧ G.neighborSet y = (oc.H.T : Set V)) ∧
    (oc.H.typ = 2 →
      G.neighborSet x = (oc.H.S : Set V) ∧ G.neighborSet y = (oc.H.S : Set V)) := by
  classical
  have hnotFlat : oc.isFlat = false := by
    cases hf : oc.isFlat
    · rfl
    · have h2 := claim4_flat oc hf
      have hsub : compOf G (oc.H.verts : Set V) y \ {y, z} = ∅ := by
        rw [hC1]; ext w; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]; intro h; exact Or.inl h
      rw [hsub, Set.ncard_empty] at h2; omega
  rcases oc with ⟨H, hmin_typ, isFlat, t0, ht0_notFlat, hnotFlat_prop, hFlat_prop, _⟩
  dsimp only at hC1 hnotFlat ⊢
  have hy_sub_TS : G.neighborSet y ⊆ (H.T : Set V) ∪ (H.S : Set V) := by
    intro w hwy
    have hyC : y ∈ compOf G (H.verts : Set V) y :=
      mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
    rcases compOf_closed hyC hwy with hwC | hwH
    · rw [hC1] at hwC
      exact (G.ne_of_adj hwy (Set.mem_singleton_iff.mp hwC).symm).elim
    · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union] at hwH
      rcases hwH with rfl | hwTS
      · exact (hnxy hwy.symm).elim
      · exact hwTS
  have hdegy : 2 ≤ (G.neighborSet y).ncard := two_le_ncard_neighborSet_of_twoConn hG (by omega) y
  have hdegx_init : 2 ≤ (G.neighborSet x).ncard := two_le_ncard_neighborSet_of_twoConn hG (by omega) x
  have hex_yx : Nonempty (Core G y x) := by
    obtain ⟨Hyx, _⟩ := exists_core_of_deg_ge_two hxy.symm (fun h => hnxy h.symm) hdegy
    exact ⟨Hyx⟩
  have hmin_yx : ∀ H' : Core G y x, H.typ ≤ H'.typ := by
    intro H'
    have h1 := hXY.1
    rw [← hmin_typ] at h1
    exact h1.trans ((minCoreType_spec hex_yx).2 H')
  refine ⟨hnotFlat, ?_, ?_⟩
  · intro h13
    rcases H.hspec with ⟨ht1, hl1, hSe, hTcard, hxT, hTcl⟩ | ⟨ht2, _⟩ |
        ⟨ht3, hScard, hTcard, hxT, hTS, hTind, hSind⟩
    ·
      have hy_sub_T : G.neighborSet y ⊆ (H.T : Set V) := by
        intro w hw; rcases hy_sub_TS hw with h | h; exact h; simp [hSe] at h
      have hT_sub_x : (H.T : Set V) ⊆ G.neighborSet x := fun t ht => hxT t ht
      let Ty : Finset V := (G.neighborSet y).toFinset
      have hTy_card : 2 ≤ Ty.card := by
        rw [← Set.ncard_eq_toFinset_card']; exact hdegy
      let Hyx : Core G y x := {
        typ := 1, l := Ty.card - 1, T := Ty, S := ∅
        htyp := Or.inl rfl
        hdisjTS := Finset.disjoint_empty_right _
        hxT := fun h => G.loopless.irrefl y (Set.mem_toFinset.mp h)
        hxS := by simp
        hyT := fun h => hnxy (Set.mem_toFinset.mp h).symm
        hyS := by simp
        hspec := Or.inl ⟨rfl, by omega, rfl, by omega,
          fun t ht => Set.mem_toFinset.mp ht,
          fun a ha b hb hab => hTcl a (hy_sub_T (Set.mem_toFinset.mp ha))
            b (hy_sub_T (Set.mem_toFinset.mp hb)) hab⟩
      }
      have hty_eq : minCoreType G x y = minCoreType G y x := by
        have h1 : minCoreType G x y = 1 := by rw [← hmin_typ, ht1]
        have h2 : minCoreType G y x ≤ 1 := (minCoreType_spec hex_yx).2 Hyx
        have h3 := hXY.1
        omega
      have hdeg_le : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := hXY.2.1 hty_eq
      have hxy_sub : G.neighborSet y ⊆ G.neighborSet x := hy_sub_T.trans hT_sub_x
      have hxy_eq : G.neighborSet y = G.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hxy_sub hdeg_le (Set.toFinite _)
      exact ⟨Set.Subset.antisymm (hxy_eq ▸ hy_sub_T) hT_sub_x,
        Set.Subset.antisymm hy_sub_T (hxy_eq.symm ▸ hT_sub_x)⟩
    · omega
    ·
      have hty_eq : minCoreType G x y = minCoreType G y x := by
        have h1 : minCoreType G x y = 3 := by rw [← hmin_typ, ht3]
        have h2 := hXY.1
        have h3 := minCoreType_le_three G y x
        omega
      have hdeg_le : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := hXY.2.1 hty_eq
      have hnot_both : ¬ ((G.neighborSet y ∩ (H.T : Set V)).Nonempty ∧
          (G.neighborSet y ∩ (H.S : Set V)).Nonempty) := by
        rintro ⟨⟨t, hyt, htT⟩, ⟨s, hys, hsS⟩⟩
        have hts : t ≠ s := fun h => Finset.disjoint_left.mp H.hdisjTS htT (h ▸ hsS)
        have hyt_ne : y ≠ t := fun h => H.hyT (h ▸ htT)
        have hys_ne : y ≠ s := fun h => H.hyS (h ▸ hsS)
        have hxt_ne : x ≠ t := fun h => H.hxT (h ▸ htT)
        have hxs_ne : x ≠ s := fun h => H.hxS (h ▸ hsS)
        let Hyx : Core G y x := {
          typ := 1, l := 1, T := {t, s}, S := ∅
          htyp := Or.inl rfl
          hdisjTS := Finset.disjoint_empty_right _
          hxT := by simp [hyt_ne, hys_ne]
          hxS := by simp
          hyT := by simp [hxt_ne, hxs_ne]
          hyS := by simp
          hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hts,
            fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hw | hw <;> rw [hw]; exact hyt; exact hys,
            fun a ha b hb hab => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
              · exact (hab rfl).elim
              · exact hTS t htT s hsS
              · exact (hTS t htT s hsS).symm
              · exact (hab rfl).elim⟩
        }
        have := hmin_yx Hyx; simp [Hyx, ht3] at this
      have hT_sub_x : (H.T : Set V) ⊆ G.neighborSet x := fun t ht => hxT t ht
      have hy_sub_T : G.neighborSet y ⊆ (H.T : Set V) := by
        by_cases hmeetT : (G.neighborSet y ∩ (H.T : Set V)).Nonempty
        · intro w hw
          rcases hy_sub_TS hw with hwT | hwS
          · exact hwT
          · exact (hnot_both ⟨hmeetT, ⟨w, hw, hwS⟩⟩).elim
        ·
          have hy_sub_S : G.neighborSet y ⊆ (H.S : Set V) := by
            intro w hw
            rcases hy_sub_TS hw with hwT | hwS
            · exact (hmeetT ⟨w, hw, hwT⟩).elim
            · exact hwS
          have h1 : H.T.card ≤ (G.neighborSet x).ncard := by
            rw [← Set.ncard_coe_finset H.T]; exact Set.ncard_le_ncard hT_sub_x (Set.toFinite _)
          have h2 : (G.neighborSet y).ncard ≤ H.S.card := by
            rw [← Set.ncard_coe_finset H.S]; exact Set.ncard_le_ncard hy_sub_S (Set.toFinite _)
          omega
      have hxy_sub : G.neighborSet y ⊆ G.neighborSet x := hy_sub_T.trans hT_sub_x
      have hxy_eq : G.neighborSet y = G.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hxy_sub hdeg_le (Set.toFinite _)
      exact ⟨Set.Subset.antisymm (hxy_eq ▸ hy_sub_T) hT_sub_x,
        Set.Subset.antisymm hy_sub_T (hxy_eq.symm ▸ hT_sub_x)⟩
  · intro ht2'
    rcases H.hspec with ⟨ht1, _⟩ | ⟨ht2, hl2, hScard, hTcard, hxS, hST, hTcl, hSind⟩ | ⟨ht3, _⟩
    · omega
    ·
      have hy_sub_S : G.neighborSet y ⊆ (H.S : Set V) := by
        intro w hwy
        rcases hy_sub_TS hwy with hwT | hwS
        ·
          have h1lt : 1 < (G.neighborSet y).toFinset.card := by
            rw [← Set.ncard_eq_toFinset_card']; omega
          obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne h1lt w
          have huy : G.Adj y u := Set.mem_toFinset.mp hu
          have hadj_uw : G.Adj u w := by
            rcases hy_sub_TS huy with huT | huS
            · exact hTcl u huT w hwT huw
            · exact hST u huS w hwT
          have hux : u ≠ x := fun h => hnxy (h ▸ huy).symm
          have hwx : w ≠ x := fun h => hnxy (h ▸ hwy).symm
          let Hyx : Core G y x := {
            typ := 1, l := 1, T := {u, w}, S := ∅
            htyp := Or.inl rfl
            hdisjTS := Finset.disjoint_empty_right _
            hxT := by simp [G.ne_of_adj huy, G.ne_of_adj hwy]
            hxS := by simp
            hyT := by simp [hux.symm, hwx.symm]
            hyS := by simp
            hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair huw,
              fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with ht | ht <;> rw [ht]; exact huy; exact hwy,
              fun a ha b hb hab => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
                · exact (hab rfl).elim
                · exact hadj_uw
                · exact hadj_uw.symm
                · exact (hab rfl).elim⟩
          }
          have := hmin_yx Hyx; simp [Hyx, ht2] at this
        · exact hwS
      have hy_eq_S : G.neighborSet y = (H.S : Set V) :=
        Set.eq_of_subset_of_ncard_le hy_sub_S (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
      let Hyx : Core G y x := {
        typ := 2, l := H.l, T := H.T, S := H.S
        htyp := Or.inr (Or.inl rfl)
        hdisjTS := H.hdisjTS
        hxT := H.hyT
        hxS := H.hyS
        hyT := H.hxT
        hyS := H.hxS
        hspec := Or.inr (Or.inl ⟨rfl, hl2, hScard, hTcard,
          fun s hs => by have : s ∈ G.neighborSet y := hy_eq_S ▸ hs; exact this,
          hST, hTcl, hSind⟩)
      }
      have hty_eq : minCoreType G x y = minCoreType G y x := by
        have h1 : minCoreType G x y = 2 := by rw [← hmin_typ, ht2]
        have h2 : minCoreType G y x ≤ 2 := (minCoreType_spec hex_yx).2 Hyx
        have h3 := hXY.1
        omega
      have hdeg_le : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := hXY.2.1 hty_eq
      have hS_sub_x : (H.S : Set V) ⊆ G.neighborSet x := fun s hs => hxS s hs
      have hx_eq_S : G.neighborSet x = (H.S : Set V) :=
        (Set.eq_of_subset_of_ncard_le hS_sub_x (by rw [Set.ncard_coe_finset]; rw [hy_eq_S, Set.ncard_coe_finset] at hdeg_le; omega) (Set.toFinite _)).symm
      exact ⟨hx_eq_S, hy_eq_S⟩
    · omega

/-- Helper: in a 2-connected graph `G`, if `D = compOf G B d0` (`d0 ∉ B`) and `a ∈ B` has no
neighbor in `D`, then `N_G(D) = {u ∈ B | ∃ d ∈ D, G.Adj d u}` has size `≥ 2`. -/
lemma two_le_ncard_boundary_compOf {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : twoConn G) {B : Set V} {d0 a : V} (hd0 : d0 ∉ B) (ha : a ∈ B)
    (hano : ∀ d ∈ compOf G B d0, ¬ G.Adj d a) :
    2 ≤ ({u ∈ B | ∃ d ∈ compOf G B d0, G.Adj d u}).ncard := by
  classical
  let D := compOf G B d0
  let N := {u ∈ B | ∃ d ∈ D, G.Adj d u}
  have hd0D : d0 ∈ D := mem_compOf_self hd0
  have hNne : N.Nonempty := by
    obtain ⟨p⟩ := hG.1 d0 a
    have find : ∀ {r t : V} (hr : r ∈ D) (ht : t ∈ B) (q : G.Walk r t), N.Nonempty := by
      intro r t hr ht q
      induction q with
      | nil => exact (Set.disjoint_left.mp compOf_disjoint hr ht).elim
      | @cons r w _ hrw rest ih =>
        rcases compOf_closed hr hrw with hwD | hwB
        · exact ih hwD ht
        · exact ⟨w, hwB, r, hr, hrw⟩
    exact find hd0D ha p
  obtain ⟨u1, hu1N⟩ := hNne
  have hu1_ne_d0 : u1 ≠ d0 := fun h => hd0 (h ▸ hu1N.1)
  have hu1_ne_a : u1 ≠ a := fun h => by
    obtain ⟨_, d, hdD, hdu⟩ := hu1N; exact hano d hdD (h ▸ hdu)
  obtain ⟨p⟩ := (hG.2 u1) ⟨d0, hu1_ne_d0.symm⟩ ⟨a, hu1_ne_a.symm⟩
  have find2 : ∀ {r t : {v : V | v ≠ u1}} (hr : r.1 ∈ D) (ht : t.1 ∈ B)
      (q : (G.induce {v | v ≠ u1}).Walk r t), ∃ u2 ∈ N, u2 ≠ u1 := by
    intro r t hr ht q
    induction q with
    | nil => exact (Set.disjoint_left.mp compOf_disjoint hr ht).elim
    | @cons r w _ hrw rest ih =>
      rcases compOf_closed hr hrw with hwD | hwB
      · exact ih hwD ht
      · exact ⟨w.1, ⟨hwB, r.1, hr, hrw⟩, w.2⟩
  obtain ⟨u2, hu2N, hu21⟩ := find2 hd0D ha p
  have hsub : ({u1, u2} : Set V) ⊆ N := by rintro w (rfl | rfl); exact hu1N; exact hu2N
  calc 2 = ({u1, u2} : Set V).ncard := (Set.ncard_pair hu21.symm).symm
    _ ≤ N.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

open scoped Classical in
/-- Helper for Claim 6: degree lower bound in the contracted graph `D*`. -/
lemma claim6_deg_Dstar {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z t_cd : V}
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (oc : OptimalCore G x y z) (ht0_eq : oc.t0 = y)
    {D U : Set V} (ht_cdT : t_cd ∈ oc.H.T)
    (hDdisj : Disjoint D (oc.H.verts : Set V)) (hy_notD : y ∉ D)
    (hU_sub_T : U ⊆ (oc.H.T : Set V)) (hU_not_t : t_cd ∉ U)
    (hdisj_SD_U : Disjoint (insert t_cd D) U)
    (hDclosed : ∀ ⦃d w : V⦄, d ∈ D → G.Adj d w → w ∈ D ∨ w = t_cd ∨ w ∈ U)
    (hl_le : oc.H.l ≤ m - 2)
    (eps : ℕ) (heps : eps = if oc.H.T.card = oc.H.l + 1 then 1 else 0) (heps_le : eps ≤ oc.H.l)
    (zstar : Option (insert t_cd D : Set V))
    (hzstar : ∀ (u : (insert t_cd D : Set V)), u.1 = z → some u = zstar) :
    ∀ v : Option (insert t_cd D : Set V), v ≠ none → v ≠ some ⟨t_cd, Set.mem_insert _ _⟩ → v ≠ zstar →
      (m - oc.H.l + eps) + 1 ≤ ((contractSet G (insert t_cd D) U).neighborSet v).ncard := by
  intro v hv0 hvt hvz
  let S_D : Set V := insert t_cd D
  cases v with
  | none => exact (hv0 rfl).elim
  | some u =>
    have huD : u.1 ∈ D := by
      rcases u.2 with h | h
      · exact (hvt (congrArg some (Subtype.ext h))).elim
      · exact h
    have hu_notH : u.1 ∉ (oc.H.verts : Set V) := Set.disjoint_left.mp hDdisj huD
    have hu_ne_x : u.1 ≠ x := fun h => hu_notH (by simp [Core.verts, h])
    have hu_ne_y : u.1 ≠ y := fun h => hy_notD (h ▸ huD)
    have hu_ne_z : u.1 ≠ z := fun h => hvz (hzstar u h)
    have hu_deg : m + 1 ≤ (G.neighborSet u.1).ncard := hdeg u.1 hu_ne_x hu_ne_y hu_ne_z
    have hu_to_H : (G.neighborSet u.1 ∩ (oc.H.verts : Set V)).ncard ≤ oc.H.l + 1 :=
      (claim3_deg_to_core oc hu_notH hu_ne_y (by rw [ht0_eq]; exact hu_ne_y)).1
    have hNu_sub : G.neighborSet u.1 ⊆ S_D ∪ U := by
      intro w hw
      rcases hDclosed huD hw with hwD | rfl | hwU
      · exact Or.inl (Set.mem_insert_of_mem _ hwD)
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inr hwU
    have hsplit : (G.neighborSet u.1).ncard =
        (G.neighborSet u.1 ∩ S_D).ncard + (G.neighborSet u.1 ∩ U).ncard := by
      rw [← Set.ncard_union_eq (hdisj_SD_U.mono Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left,
        Set.inter_eq_left.mpr hNu_sub]
    dsimp only [S_D] at hsplit
    rw [ncard_neighborSet_contractSet]
    have hNuU_le_T : (G.neighborSet u.1 ∩ U).ncard ≤ (G.neighborSet u.1 ∩ (oc.H.T : Set V)).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ hU_sub_T) (Set.toFinite _)
    have hNuT_le_H : (G.neighborSet u.1 ∩ (oc.H.T : Set V)).ncard ≤
        (G.neighborSet u.1 ∩ (oc.H.verts : Set V)).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_right _ (fun w hw => by simp [Core.verts, hw])) (Set.toFinite _)
    split_ifs with hUem
    · have hNuU_bound : (G.neighborSet u.1 ∩ U).ncard ≤ oc.H.l + 1 - eps := by
        rw [heps]
        split_ifs with hTcard
        · have hsub : G.neighborSet u.1 ∩ U ⊆ (oc.H.T.erase t_cd : Set V) := by
            intro w ⟨_, hwU⟩
            simp only [Finset.mem_coe, Finset.mem_erase]
            exact ⟨fun h => hU_not_t (h ▸ hwU), hU_sub_T hwU⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_coe_finset, Finset.card_erase_of_mem ht_cdT] at hle
          omega
        · omega
      omega
    · have hNuU0 : (G.neighborSet u.1 ∩ U).ncard = 0 := by
        have : G.neighborSet u.1 ∩ U = ∅ := by
          ext w; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hadj hwU; exact hUem ⟨w, hwU, hadj.symm⟩
        rw [this, Set.ncard_empty]
      omega

/-- Claim 6 (`claim:notsubsetT`): In Case 1 (`V(C) = {y}`), if `H` is of type 1 or 3 and
`D` is a component of `G - V(H)` other than `C` with `D \ {z} ≠ ∅`, then `N_G(D) ∩ S ≠ ∅`. -/
lemma claim6_notsubsetT {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y})
    (h13 : oc.H.typ = 1 ∨ oc.H.typ = 3)
    {d0 : V} (hd0H : d0 ∉ (oc.H.verts : Set V)) (hd0y : d0 ≠ y) (hd0z : d0 ≠ z) :
    ∃ u ∈ compOf G (oc.H.verts : Set V) d0, ∃ s ∈ oc.H.S, G.Adj u s := by
  classical
  have ⟨hnotFlat, hN13, _⟩ := claim5_neighbors_xy hG hcard5 hxy hnxy hXY oc hC1
  have ⟨hNx, hNy⟩ := hN13 h13
  have ht0_eq : oc.t0 = y := oc.ht0_notFlat hnotFlat
  let H := oc.H
  let D := compOf G (H.verts : Set V) d0
  have hd0D : d0 ∈ D := mem_compOf_self hd0H
  have hy_notD : y ∉ D := by
    intro hyD
    have hd0C : d0 ∈ compOf G (H.verts : Set V) y := ⟨hd0H, hyD.1, hyD.2.2.symm⟩
    rw [hC1] at hd0C
    exact hd0y (Set.mem_singleton_iff.mp hd0C)
  by_contra hnoS
  push Not at hnoS
  have hD_closed_T : ∀ d ∈ D, ∀ w, G.Adj d w → w ∈ D ∨ w ∈ (H.T : Set V) := by
    intro d hd w hdw
    rcases compOf_closed hd hdw with hwD | hwH
    · exact Or.inl hwD
    · right
      simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union] at hwH
      rcases hwH with hwx | hwT | hwS
      · have hdNx : d ∈ G.neighborSet x := (hwx ▸ hdw).symm
        have hdT : d ∈ H.T := by rw [hNx] at hdNx; exact hdNx
        exact (Set.disjoint_left.mp compOf_disjoint hd (by simp [Core.verts, hdT])).elim
      · exact hwT
      · exact (hnoS d hd w hwS hdw).elim
  let ND : Set V := {u ∈ (H.verts : Set V) | ∃ d ∈ D, G.Adj d u}
  have hND_sub_T : ND ⊆ (H.T : Set V) := by
    rintro u ⟨huH, d, hdD, hdu⟩
    rcases hD_closed_T d hdD u hdu with huD | huT
    · exact (Set.disjoint_left.mp compOf_disjoint huD huH).elim
    · exact huT
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have hxnoD : ∀ d ∈ D, ¬ G.Adj d x := fun d hd hdx => by
    have hdNx : d ∈ G.neighborSet x := hdx.symm
    have hdT : d ∈ H.T := by rw [hNx] at hdNx; exact hdNx
    exact Set.disjoint_left.mp compOf_disjoint hd (by simp [Core.verts, hdT])
  have hND2 : 2 ≤ ND.ncard := two_le_ncard_boundary_compOf hG hd0H hxH hxnoD
  have hND_lt : 1 < ND.toFinset.card := by rw [← Set.ncard_eq_toFinset_card']; omega
  obtain ⟨t_cd, ht_cd_f, t2, ht2_f, hne12⟩ := Finset.one_lt_card.mp hND_lt
  have ht_cdND : t_cd ∈ ND := Set.mem_toFinset.mp ht_cd_f
  have ht2ND : t2 ∈ ND := Set.mem_toFinset.mp ht2_f
  have ht_cdT : t_cd ∈ H.T := hND_sub_T ht_cdND
  let U : Set V := ND \ {t_cd}
  have ht2U : t2 ∈ U := ⟨ht2ND, hne12.symm⟩
  obtain ⟨_, d1, hd1D, hd1t⟩ := ht_cdND
  obtain ⟨_, d2, hd2D, hd2t⟩ := ht2ND
  have hU_sub_T : U ⊆ (H.T : Set V) := fun u hu => hND_sub_T hu.1
  let S_D : Set V := insert t_cd D
  have ht_cd_notD : t_cd ∉ D := fun h => Set.disjoint_left.mp compOf_disjoint h (by simp [Core.verts, ht_cdT])
  have hdisj_SD_U : Disjoint S_D U := by
    rw [Set.disjoint_left]
    rintro w (rfl | hwD) hwU
    · exact hwU.2 rfl
    · exact Set.disjoint_left.mp compOf_disjoint hwD hwU.1.1
  have hDclosed : ∀ ⦃d w : V⦄, d ∈ D → G.Adj d w → w ∈ D ∨ w = t_cd ∨ w ∈ U := by
    intro d w hd hdw
    rcases compOf_closed hd hdw with hwD | hwH
    · exact Or.inl hwD
    · by_cases hwt : w = t_cd
      · exact Or.inr (Or.inl hwt)
      · exact Or.inr (Or.inr ⟨⟨hwH, d, hd, hdw⟩, hwt⟩)
  let Dstar := contractSet G S_D U
  have h2cD : twoConn (addEdge Dstar none (some ⟨t_cd, Set.mem_insert _ _⟩)) :=
    twoConn_addEdge_contractSet_of_component hG (compOf_connected hd0H) ht_cd_notD hDclosed
      hd1D hd1t hd2D ⟨t2, ht2U, hd2t.symm⟩
  have hx_notSD : x ∉ S_D := by
    rintro (h | h)
    · exact H.hxT (h ▸ ht_cdT)
    · exact Set.disjoint_left.mp compOf_disjoint h hxH
  have hy_notSD : y ∉ S_D := by
    rintro (h | h)
    · exact H.hyT (h ▸ ht_cdT)
    · exact hy_notD h
  have hSD_card_lt : Fintype.card (Option S_D) < Fintype.card V := by
    rw [Fintype.card_option, Set.fintypeCard_eq_ncard]
    have hsub : S_D ⊆ Set.univ \ {x, y} := by
      intro w hw; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, not_or]
      exact ⟨fun h => hx_notSD (h ▸ hw), fun h => hy_notSD (h ▸ hw)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_pair hxy] at hle
    omega
  have hedge_le : Dstar.edgeSet.ncard ≤ G.edgeSet.ncard :=
    ncard_edgeSet_contractSet_le G S_D U hdisj_SD_U
  let eps : ℕ := if H.T.card = H.l + 1 then 1 else 0
  have hl_le : H.l ≤ m - 2 := by
    have hyt : G.Adj y t_cd := by
      have : t_cd ∈ G.neighborSet y := by rw [hNy]; exact ht_cdT
      exact this
    have hyC : y ∈ compOf G (H.verts : Set V) y := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
    exact (H.l_bounds hxy hG (by omega) hno).2 ⟨y, hyC, t_cd, ht_cdT, hyt⟩
  have heps_le_l : eps ≤ H.l := by
    dsimp only [eps]
    split_ifs with h
    · rcases H.hspec with ⟨_, hl1, _⟩ | ⟨ht2, _⟩ | ⟨_, _, hTcard, _⟩ <;> omega
    · omega
  let m' : ℕ := m - H.l + eps
  have hm'1 : 1 ≤ m' := by omega
  let zstar : Option S_D := if hz : z ∈ S_D then some ⟨z, hz⟩ else none
  have hzstar_eq : ∀ u : S_D, u.1 = z → some u = zstar := fun u hu => by
    have hzSD : z ∈ S_D := hu ▸ u.2
    simp only [zstar, hzSD, ↓reduceDIte]
    exact congrArg some (Subtype.ext hu)
  have hgoodD : ∃ w : Option S_D, w ≠ none ∧ w ≠ some ⟨t_cd, Set.mem_insert _ _⟩ ∧ w ≠ zstar := by
    refine ⟨some ⟨d0, Set.mem_insert_of_mem _ hd0D⟩, by simp, ?_, ?_⟩
    · intro h; exact ht_cd_notD ((show d0 = t_cd from congrArg Subtype.val (Option.some_injective _ h)) ▸ hd0D)
    · intro h
      by_cases hz : z ∈ S_D
      · simp only [zstar, hz, ↓reduceDIte] at h
        exact hd0z (congrArg Subtype.val (Option.some_injective _ h))
      · simp [zstar, hz] at h
  have hdegD := claim6_deg_Dstar hdeg oc ht0_eq ht_cdT compOf_disjoint hy_notD hU_sub_T
    (fun h => h.2 rfl) hdisj_SD_U hDclosed hl_le eps rfl heps_le_l zstar hzstar_eq
  obtain ⟨aP, dP, haP, hdP, hpathsD⟩ :=
    ih Dstar m' none (some ⟨t_cd, Set.mem_insert _ _⟩) zstar
      (by omega) hm'1 (by simp) hgoodD h2cD hdegD
  obtain ⟨aQ, dQ, haQ, hdQ, hpathsH⟩ := H.paths_to_T_avoiding h13 ht_cdT
  have hyt_cd : G.Adj t_cd y := by
    have : t_cd ∈ G.neighborSet y := by rw [hNy]; exact ht_cdT
    exact this.symm
  have hadm : HasAdmPaths G x y (m' + (H.l - eps + 1) - 1) := by
    apply combine_semiAdmPaths m' (H.l - eps + 1) (aP + 1) dP aQ dQ hm'1 (by omega)
      (by omega) haQ hdP hdQ
    intro i hi
    obtain ⟨p, hp, hplen⟩ := hpathsD i hi
    obtain ⟨u, q, huU, hq, hqlen, hqsupp⟩ := lift_contractSet_path hdisj_SD_U p hp
    have huT : u ∈ H.T := hU_sub_T huU
    have hut : u ≠ t_cd := huU.2
    have hy_notq : y ∉ q.support := by
      intro hyq
      rcases hqsupp y hyq with rfl | hySD
      · exact H.hyT huT
      · exact hy_notSD hySD
    let qy : G.Walk u y := q.append (Walk.cons hyt_cd .nil)
    have hqy : qy.IsPath := by
      apply Walk.isPath_append_of_inter hq
      · rw [Walk.isPath_def]; simp [show t_cd ≠ y from fun h => H.hyT (h ▸ ht_cdT)]
      · intro w hwq hwy
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwy
        rcases hwy with hwt | hwy
        · exact hwt
        · exact (hy_notq (hwy ▸ hwq)).elim
    refine ⟨u, qy, hqy, by simp [qy, hqlen, hplen]; omega, fun j hj => ?_⟩
    obtain ⟨r, hr, hrlen, hrH⟩ := hpathsH u huT hut j hj
    refine ⟨r, hr, hrlen, fun w hwr hwqy => ?_⟩
    have ⟨hwH, hwt⟩ := hrH w hwr
    rw [Walk.support_append] at hwqy
    rcases List.mem_append.mp hwqy with hwq | hwy
    · rcases hqsupp w hwq with rfl | hwSD
      · rfl
      · rcases hwSD with rfl | hwD
        · exact (hwt rfl).elim
        · exact (Set.disjoint_left.mp compOf_disjoint hwD hwH).elim
    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hwy
      subst hwy
      exact (H.hy_notMem_verts hxy hwH).elim
  have hm_eq : m' + (H.l - eps + 1) - 1 = m := by omega
  rw [hm_eq] at hadm
  exact hno hadm

/-- Case 1.1: `V(C) = {y}` and `H` is of type 1 yields a contradiction. -/
lemma case1_1_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y}) (ht1 : oc.H.typ = 1) :
    False := by
  classical
  have ⟨_, hN13, _⟩ := claim5_neighbors_xy hG hcard5 hxy hnxy hXY oc hC1
  have ⟨hNx, hNy⟩ := hN13 (Or.inl ht1)
  let H := oc.H
  have ht1H : H.typ = 1 := ht1
  rcases H.hspec with ⟨_, hl1, hSe, hTcard, hxT, hTcl⟩ | ⟨ht2, _⟩ | ⟨ht3, _⟩
  ·
    have hVsub : ∀ v : V, v ∈ H.T ∨ v = x ∨ v = y ∨ v = z := by
      intro v
      by_cases hvH : v ∈ (H.verts : Set V)
      · simp only [Core.verts, hSe, Finset.union_empty, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe] at hvH
        rcases hvH with rfl | hvT
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hvT
      · by_cases hvy : v = y; · exact Or.inr (Or.inr (Or.inl hvy))
        by_cases hvz : v = z; · exact Or.inr (Or.inr (Or.inr hvz))
        obtain ⟨_, _, s, hsS, _⟩ :=
          claim6_notsubsetT ih hm hcard5 hxy hnxy hG hdeg hno hXY oc hC1 (Or.inl ht1) hvH hvy hvz
        simp [H, hSe] at hsS
    obtain ⟨t_any, ht_any⟩ := Finset.card_pos.mp (by omega : 0 < H.T.card)
    have hyt_any : G.Adj y t_any := by
      have : t_any ∈ G.neighborSet y := by rw [hNy]; exact ht_any
      exact this
    have hl_le : H.l ≤ m - 2 :=
      (H.l_bounds hxy hG (by omega) hno).2 ⟨y, mem_compOf_self (by simpa using H.hy_notMem_verts hxy), t_any, ht_any, hyt_any⟩
    obtain ⟨t0, ht0T, ht0z⟩ := Finset.exists_mem_ne (by omega : 1 < H.T.card) z
    have ht0x : t0 ≠ x := fun h => H.hxT (h ▸ ht0T)
    have ht0y : t0 ≠ y := fun h => H.hyT (h ▸ ht0T)
    have hdegt0 : m + 1 ≤ (G.neighborSet t0).ncard := hdeg t0 ht0x ht0y ht0z
    let B : Finset V := insert z (insert y (insert x (H.T.erase t0)))
    have hsub_t0 : G.neighborSet t0 ⊆ (B : Set V) := by
      intro w htw
      have hwt0 : w ≠ t0 := (G.ne_of_adj htw).symm
      rcases hVsub w with hwT | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwt0, hwT⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
    have hBcard : B.card ≤ H.T.card + 2 := by
      dsimp only [B]
      have h1 := Finset.card_insert_le z (insert y (insert x (H.T.erase t0)))
      have h2 := Finset.card_insert_le y (insert x (H.T.erase t0))
      have h3 := Finset.card_insert_le x (H.T.erase t0)
      have h4 := Finset.card_erase_of_mem ht0T
      omega
    have hle_t0 : (G.neighborSet t0).ncard ≤ B.card := by
      rw [← Set.ncard_coe_finset B]; exact Set.ncard_le_ncard hsub_t0 (Set.toFinite _)
    have hTcard_eq : H.T.card = m - 1 := by omega
    have hz_not_in : z ∉ insert y (insert x (H.T.erase t0)) := by
      intro hzmem
      have hBeq : B = insert y (insert x (H.T.erase t0)) := Finset.insert_eq_of_mem hzmem
      have h2 := Finset.card_insert_le y (insert x (H.T.erase t0))
      have h3 := Finset.card_insert_le x (H.T.erase t0)
      have h4 := Finset.card_erase_of_mem ht0T
      rw [hBeq] at hle_t0
      omega
    have hz_notT : z ∉ H.T := by
      intro hzT
      exact hz_not_in (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht0z.symm, hzT⟩)))
    have hzx : z ≠ x := fun h => hz_not_in (by simp [h])
    have hzy : z ≠ y := fun h => hz_not_in (by simp [h])
    have hall_z : ∀ t ∈ H.T, G.Adj t z := by
      intro t htT
      have htx : t ≠ x := fun h => H.hxT (h ▸ htT)
      have hty : t ≠ y := fun h => H.hyT (h ▸ htT)
      have htz : t ≠ z := fun h => hz_notT (h ▸ htT)
      have hdegt : m + 1 ≤ (G.neighborSet t).ncard := hdeg t htx hty htz
      let Bt : Finset V := insert z (insert y (insert x (H.T.erase t)))
      have hsubt : G.neighborSet t ⊆ (Bt : Set V) := by
        intro w htw
        have hwt : w ≠ t := (G.ne_of_adj htw).symm
        rcases hVsub w with hwT | rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwt, hwT⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_self _ _
      have hBtcard : Bt.card ≤ m + 1 := by
        dsimp only [Bt]
        have h1 := Finset.card_insert_le z (insert y (insert x (H.T.erase t)))
        have h2 := Finset.card_insert_le y (insert x (H.T.erase t))
        have h3 := Finset.card_insert_le x (H.T.erase t)
        have h4 := Finset.card_erase_of_mem htT
        omega
      have heq : G.neighborSet t = (Bt : Set V) :=
        Set.eq_of_subset_of_ncard_le hsubt (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
      have hzmem : z ∈ (Bt : Set V) := by simp [Bt]
      rw [← heq] at hzmem; exact hzmem
    refine hno ⟨2, 1, le_rfl, Or.inl rfl, fun i hi => ?_⟩
    by_cases hilt : i < m - 1
    ·
      obtain ⟨a, haT, p, hp, hplen, hpT⟩ := exists_clique_path hTcl ht0T i (by omega)
      have hty0 : G.Adj t0 y := by
        have : t0 ∈ G.neighborSet y := by rw [hNy]; exact ht0T
        exact this.symm
      let q : G.Walk x y := Walk.cons (hxT a haT) (p.append (Walk.cons hty0 .nil))
      have hqy : (p.append (Walk.cons hty0 .nil)).IsPath := by
        apply Walk.isPath_append_of_inter hp
        · rw [Walk.isPath_def]; simp [ht0y]
        · intro w hwp hwy
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwy
          rcases hwy with hwt | hwy
          · exact hwt
          · exact (H.hyT (hwy ▸ hpT w hwp)).elim
      refine ⟨q, ?_, by simp [q, hplen]; omega⟩
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, hqy.support_nodup⟩
      rw [Walk.support_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact H.hxT (hpT x hx)
      · simp at hx; exact hxy hx
    ·
      have hieq : i = m - 1 := by omega
      let T0 := H.T.erase t0
      have hT0card : T0.card = m - 2 := by rw [Finset.card_erase_of_mem ht0T]; omega
      obtain ⟨t_mid, ht_mid0⟩ := Finset.card_pos.mp (by omega : 0 < T0.card)
      have hT0cl : ∀ u ∈ T0, ∀ v ∈ T0, u ≠ v → G.Adj u v :=
        fun u hu v hv => hTcl u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
      obtain ⟨a, ha0, p, hp, hplen, hp0⟩ := exists_clique_path hT0cl ht_mid0 (m - 3) (by omega)
      have haT : a ∈ H.T := Finset.mem_of_mem_erase ha0
      have ht_midT : t_mid ∈ H.T := Finset.mem_of_mem_erase ht_mid0
      have hty0 : G.Adj t0 y := by
        have : t0 ∈ G.neighborSet y := by rw [hNy]; exact ht0T
        exact this.symm
      let tail : G.Walk t_mid y :=
        Walk.cons (hall_z t_mid ht_midT) (Walk.cons (hall_z t0 ht0T).symm (Walk.cons hty0 .nil))
      have htail : tail.IsPath := by
        rw [Walk.isPath_def]
        have htm_z : t_mid ≠ z := fun h => hz_notT (h ▸ ht_midT)
        have htm_t0 : t_mid ≠ t0 := (Finset.mem_erase.mp ht_mid0).1
        have htm_y : t_mid ≠ y := fun h => H.hyT (h ▸ ht_midT)
        simp [tail, htm_z, htm_t0, htm_y, ht0z.symm, hzy, ht0y]
      let py : G.Walk a y := p.append tail
      have hpy : py.IsPath := by
        apply Walk.isPath_append_of_inter hp htail
        intro w hwp hwt
        have hw0 : w ∈ T0 := hp0 w hwp
        have hwT : w ∈ H.T := Finset.mem_of_mem_erase hw0
        simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwt
        rcases hwt with rfl | rfl | rfl | rfl
        · rfl
        · exact (hz_notT hwT).elim
        · exact ((Finset.mem_erase.mp hw0).1 rfl).elim
        · exact (H.hyT hwT).elim
      let q : G.Walk x y := Walk.cons (hxT a haT) py
      refine ⟨q, ?_, by simp [q, py, tail, hplen, hieq]; omega⟩
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, hpy.support_nodup⟩
      rw [Walk.support_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact H.hxT (Finset.mem_of_mem_erase (hp0 x hx))
      · simp only [tail, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h
        · exact hzx h.symm
        · exact ht0x h.symm
        · exact hxy h
  · omega
  · omega

/-- Case 1.2: `V(C) = {y}` and `H` is of type 2 yields a contradiction. -/
lemma case1_2_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y}) (ht2 : oc.H.typ = 2) :
    False := by
  classical
  have ⟨_, _, hN2⟩ := claim5_neighbors_xy hG hcard5 hxy hnxy hXY oc hC1
  have ⟨hNx, hNy⟩ := hN2 ht2
  let H := oc.H
  have ht2H : H.typ = 2 := ht2
  rcases H.hspec with ⟨ht1, _⟩ | ⟨_, hl2, hScard, hTcard, hxS, hST, hTcl, hSind⟩ | ⟨ht3, _⟩
  · omega
  ·
    obtain ⟨s1, s2, hs12, hSeq⟩ := Finset.card_eq_two.mp hScard
    have hs1S : s1 ∈ H.S := by rw [hSeq]; simp
    have hs2S : s2 ∈ H.S := by rw [hSeq]; simp
    have hs1x : s1 ≠ x := fun h => H.hxS (h ▸ hs1S)
    have hs1y : s1 ≠ y := fun h => H.hyS (h ▸ hs1S)
    have hs2x : s2 ≠ x := fun h => H.hxS (h ▸ hs2S)
    have hs2y : s2 ≠ y := fun h => H.hyS (h ▸ hs2S)
    have hNx' : G.neighborSet x = {s1, s2} := by rw [hNx, hSeq]; simp
    have hNy' : G.neighborSet y = {s1, s2} := by rw [hNy, hSeq]; simp
    let S' : Set V := {v | v ≠ x ∧ v ≠ y}
    let G' := G.induce S'
    have hs1S' : s1 ∈ S' := ⟨hs1x, hs1y⟩
    have hs2S' : s2 ∈ S' := ⟨hs2x, hs2y⟩
    have h2cG' : twoConn (addEdge G' ⟨s1, hs1S'⟩ ⟨s2, hs2S'⟩) :=
      twoConn_delete_two_deg2 hG hxy hs12 hs1x hs1y hs2x hs2y hNx' hNy'
    have hcard_lt : Fintype.card S' < Fintype.card V := by
      rw [Set.fintypeCard_eq_ncard]
      simpa [Set.ncard_univ] using Set.ncard_lt_ncard
        ⟨Set.subset_univ S', fun h => (h trivial).1 rfl⟩ (Set.toFinite _)
    have hedge_le : G'.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_induce_le G S'
    let z' : S' := if hz : z ∈ S' then ⟨z, hz⟩ else ⟨s1, hs1S'⟩
    obtain ⟨t0, ht0T, ht0z⟩ := Finset.exists_mem_ne (by omega : 1 < H.T.card) z
    have ht0S' : t0 ∈ S' := ⟨fun h => H.hxT (h ▸ ht0T), fun h => H.hyT (h ▸ ht0T)⟩
    have ht0_ne_s1 : t0 ≠ s1 := fun h => Finset.disjoint_left.mp H.hdisjTS ht0T (h ▸ hs1S)
    have ht0_ne_s2 : t0 ≠ s2 := fun h => Finset.disjoint_left.mp H.hdisjTS ht0T (h ▸ hs2S)
    have hgoodG' : ∃ w : S', w ≠ ⟨s1, hs1S'⟩ ∧ w ≠ ⟨s2, hs2S'⟩ ∧ w ≠ z' := by
      refine ⟨⟨t0, ht0S'⟩, fun h => ht0_ne_s1 (congrArg Subtype.val h),
        fun h => ht0_ne_s2 (congrArg Subtype.val h), fun h => ?_⟩
      by_cases hz : z ∈ S'
      · simp only [z', hz, ↓reduceDIte] at h; exact ht0z (congrArg Subtype.val h)
      · simp only [z', hz, ↓reduceDIte] at h; exact ht0_ne_s1 (congrArg Subtype.val h)
    have hdegG' : ∀ w : S', w ≠ ⟨s1, hs1S'⟩ → w ≠ ⟨s2, hs2S'⟩ → w ≠ z' →
        m + 1 ≤ (G'.neighborSet w).ncard := by
      intro w hws1 hws2 hwz'
      have hws1' : w.1 ≠ s1 := fun h => hws1 (Subtype.ext h)
      have hws2' : w.1 ≠ s2 := fun h => hws2 (Subtype.ext h)
      have hwz : w.1 ≠ z := by
        intro h; have hzS' : z ∈ S' := h ▸ w.2
        apply hwz'; simp only [z', hzS', ↓reduceDIte]; exact Subtype.ext h
      have hsub : G.neighborSet w.1 ⊆ S' := by
        intro u hu
        refine ⟨?_, ?_⟩
        · rintro rfl
          have : w.1 ∈ ({s1, s2} : Set V) := hNx' ▸ hu.symm
          rcases this with h | h; exact hws1' h; exact hws2' h
        · rintro rfl
          have : w.1 ∈ ({s1, s2} : Set V) := hNy' ▸ hu.symm
          rcases this with h | h; exact hws1' h; exact hws2' h
      have heq : (G'.neighborSet w).ncard = (G.neighborSet w.1).ncard :=
        Set.ncard_congr (fun u _ => u.1) (fun u hu => hu)
          (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hsub hu⟩, hu, rfl⟩)
      rw [heq]; exact hdeg w.1 w.2.1 w.2.2 hwz
    obtain ⟨a0, s0, ha0, hs0, hpaths⟩ :=
      ih G' m ⟨s1, hs1S'⟩ ⟨s2, hs2S'⟩ z' (by omega) (by omega)
        (fun h => hs12 (congrArg Subtype.val h)) hgoodG' h2cG' hdegG'
    have hxs1 : G.Adj x s1 := hxS s1 hs1S
    have hs2y_adj : G.Adj s2 y := by
      have : s2 ∈ G.neighborSet y := by rw [hNy]; exact hs2S
      exact this.symm
    refine hno ⟨a0 + 2, s0, by omega, hs0, fun i hi => ?_⟩
    obtain ⟨p, hp, hplen⟩ := hpaths i hi
    let pG : G.Walk s1 s2 := liftWalk p
    have hpG : pG.IsPath := isPath_liftWalk hp
    have hx_notp : x ∉ pG.support := fun hx => (mem_of_mem_support_liftWalk p hx).1 rfl
    have hy_notp : y ∉ pG.support := fun hy => (mem_of_mem_support_liftWalk p hy).2 rfl
    let py : G.Walk s1 y := pG.append (Walk.cons hs2y_adj .nil)
    have hpy : py.IsPath := by
      apply Walk.isPath_append_of_inter hpG
      · rw [Walk.isPath_def]; simp [hs2y]
      · intro w hwp hwy
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwy
        rcases hwy with rfl | rfl; rfl; exact (hy_notp hwp).elim
    refine ⟨Walk.cons hxs1 py, ?_, by simp [py, pG, length_liftWalk, hplen]; omega⟩
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, hpy.support_nodup⟩
    rw [Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx_notp hx
    · simp at hx; exact hxy hx
  · omega

/-- Helper for Claim 7: given the tight configuration `|S| = m - 2`, `|T| = m - 1`,
`N(x) = N(y) = N(z) = T`, and a component `D` with `N(D) ⊆ S`, derive a contradiction. -/
lemma claim7_contract_S_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z t0 d0 : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 3 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y) (hzy : z ≠ y) (hzx : z ≠ x)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (H : Core G x y) (hScard : H.S.card = m - 2) (hTcard : H.T.card = m - 1)
    (hxT : ∀ t ∈ H.T, G.Adj x t) (hTS : ∀ t ∈ H.T, ∀ s ∈ H.S, G.Adj t s)
    (hNx : G.neighborSet x = (H.T : Set V)) (hNy : G.neighborSet y = (H.T : Set V))
    (ht0T : t0 ∈ H.T) (hzT : z ∉ H.T) (hzS : z ∉ H.S) (hall_z : ∀ t ∈ H.T, G.Adj t z)
    (hd0H : d0 ∉ (H.verts : Set V)) (hy_notD : y ∉ compOf G (H.verts : Set V) d0)
    (hz_notD : z ∉ compOf G (H.verts : Set V) d0)
    (hD_closed_S : ∀ d ∈ compOf G (H.verts : Set V) d0, ∀ w, G.Adj d w →
      w ∈ compOf G (H.verts : Set V) d0 ∨ w ∈ (H.S : Set V)) :
    False := by
  classical
  let D := compOf G (H.verts : Set V) d0
  have hd0D : d0 ∈ D := mem_compOf_self hd0H
  let ND : Set V := {u ∈ (H.verts : Set V) | ∃ d ∈ D, G.Adj d u}
  have hND_sub_S : ND ⊆ (H.S : Set V) := by
    rintro u ⟨huH, d, hdD, hdu⟩
    rcases hD_closed_S d hdD u hdu with huD | huS
    · exact (Set.disjoint_left.mp compOf_disjoint huD huH).elim
    · exact huS
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have hxnoD : ∀ d ∈ D, ¬ G.Adj d x := fun d hd hdx => by
    have hdNx : d ∈ G.neighborSet x := hdx.symm
    have hdT : d ∈ H.T := by rw [hNx] at hdNx; exact hdNx
    exact Set.disjoint_left.mp compOf_disjoint hd (by simp [Core.verts, hdT])
  have hND2 : 2 ≤ ND.ncard := two_le_ncard_boundary_compOf hG hd0H hxH hxnoD
  have hND_lt : 1 < ND.toFinset.card := by rw [← Set.ncard_eq_toFinset_card']; omega
  obtain ⟨s0, hs0_f, s2, hs2_f, hne12⟩ := Finset.one_lt_card.mp hND_lt
  have hs0ND : s0 ∈ ND := Set.mem_toFinset.mp hs0_f
  have hs2ND : s2 ∈ ND := Set.mem_toFinset.mp hs2_f
  have hs0S : s0 ∈ H.S := hND_sub_S hs0ND
  let U : Set V := ND \ {s0}
  have hs2U : s2 ∈ U := ⟨hs2ND, hne12.symm⟩
  obtain ⟨_, d1, hd1D, hd1s⟩ := hs0ND
  obtain ⟨_, d2, hd2D, hd2s⟩ := hs2ND
  have hU_sub_S : U ⊆ (H.S.erase s0 : Set V) := fun u hu => by
    simp only [Finset.mem_coe, Finset.mem_erase]; exact ⟨hu.2, hND_sub_S hu.1⟩
  let S_D : Set V := insert s0 D
  have hs0_notD : s0 ∉ D := fun h => Set.disjoint_left.mp compOf_disjoint h (by simp [Core.verts, hs0S])
  have hdisj_SD_U : Disjoint S_D U := by
    rw [Set.disjoint_left]
    rintro w (rfl | hwD) hwU; exact hwU.2 rfl
    exact Set.disjoint_left.mp compOf_disjoint hwD hwU.1.1
  have hDclosed : ∀ ⦃d w : V⦄, d ∈ D → G.Adj d w → w ∈ D ∨ w = s0 ∨ w ∈ U := by
    intro d w hd hdw
    rcases compOf_closed hd hdw with hwD | hwH
    · exact Or.inl hwD
    · by_cases hws : w = s0; · exact Or.inr (Or.inl hws)
      exact Or.inr (Or.inr ⟨⟨hwH, d, hd, hdw⟩, hws⟩)
  let Dstar := contractSet G S_D U
  have h2cD : twoConn (addEdge Dstar none (some ⟨s0, Set.mem_insert _ _⟩)) :=
    twoConn_addEdge_contractSet_of_component hG (compOf_connected hd0H) hs0_notD hDclosed
      hd1D hd1s hd2D ⟨s2, hs2U, hd2s.symm⟩
  have hx_notSD : x ∉ S_D := by
    rintro (h | h); exact H.hxS (h ▸ hs0S); exact Set.disjoint_left.mp compOf_disjoint h hxH
  have hy_notSD : y ∉ S_D := by
    rintro (h | h); exact H.hyS (h ▸ hs0S); exact hy_notD h
  have hSD_card_lt : Fintype.card (Option S_D) < Fintype.card V := by
    rw [Fintype.card_option, Set.fintypeCard_eq_ncard]
    have hsub : S_D ⊆ Set.univ \ {x, y} := by
      intro w hw; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_and, not_or]
      exact ⟨fun h => hx_notSD (h ▸ hw), fun h => hy_notSD (h ▸ hw)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card,
      Set.ncard_pair hxy] at hle
    omega
  have hedge_le : Dstar.edgeSet.ncard ≤ G.edgeSet.ncard :=
    ncard_edgeSet_contractSet_le G S_D U hdisj_SD_U
  have hgoodD : ∃ w : Option S_D, w ≠ none ∧ w ≠ some ⟨s0, Set.mem_insert _ _⟩ ∧ w ≠ none := by
    refine ⟨some ⟨d0, Set.mem_insert_of_mem _ hd0D⟩, by simp, ?_, by simp⟩
    intro h; exact hs0_notD ((show d0 = s0 from congrArg Subtype.val (Option.some_injective _ h)) ▸ hd0D)
  have hdegD : ∀ v : Option S_D, v ≠ none → v ≠ some ⟨s0, Set.mem_insert _ _⟩ → v ≠ none →
      3 + 1 ≤ (Dstar.neighborSet v).ncard := by
    intro v hv0 hvs _
    cases v with
    | none => exact (hv0 rfl).elim
    | some u =>
      have huD : u.1 ∈ D := by
        rcases u.2 with h | h; exact (hvs (congrArg some (Subtype.ext h))).elim; exact h
      have hu_deg : m + 1 ≤ (G.neighborSet u.1).ncard :=
        hdeg u.1 (fun h => Set.disjoint_left.mp compOf_disjoint (by rwa [h] at huD) hxH)
          (fun h => hy_notD (by rwa [h] at huD)) (fun h => hz_notD (by rwa [h] at huD))
      have hNu_sub : G.neighborSet u.1 ⊆ S_D ∪ U := by
        intro w hw
        rcases hDclosed huD hw with hwD | rfl | hwU
        · exact Or.inl (Set.mem_insert_of_mem _ hwD)
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr hwU
      have hsplit : (G.neighborSet u.1).ncard =
          (G.neighborSet u.1 ∩ S_D).ncard + (G.neighborSet u.1 ∩ U).ncard := by
        rw [← Set.ncard_union_eq (hdisj_SD_U.mono Set.inter_subset_right Set.inter_subset_right)
          (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left,
          Set.inter_eq_left.mpr hNu_sub]
      rw [ncard_neighborSet_contractSet]
      have hUcard : (G.neighborSet u.1 ∩ U).ncard ≤ m - 3 := by
        have hle : (G.neighborSet u.1 ∩ U).ncard ≤ (H.S.erase s0 : Set V).ncard :=
          Set.ncard_le_ncard (Set.inter_subset_right.trans hU_sub_S) (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hs0S] at hle
        omega
      split_ifs <;> omega
  obtain ⟨aP, dP, haP, hdP, hpathsD⟩ :=
    ih Dstar 3 none (some ⟨s0, Set.mem_insert _ _⟩) none
      (by omega) (by omega) (by simp) hgoodD h2cD hdegD
  let T' : Finset V := H.T.erase t0
  let S' : Finset V := insert z (H.S.erase s0)
  have hT'card : T'.card = m - 2 := by rw [Finset.card_erase_of_mem ht0T]; omega
  have hS'card : S'.card = m - 2 := by
    rw [Finset.card_insert_of_notMem (fun h => hzS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hs0S]
    omega
  have hdisjT'S' : Disjoint T' S' := by
    rw [Finset.disjoint_insert_right]
    exact ⟨fun h => hzT (Finset.mem_of_mem_erase h),
      H.hdisjTS.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)⟩
  have hT'S' : ∀ t ∈ T', ∀ s ∈ S', G.Adj t s := by
    intro t ht s hs
    have htT : t ∈ H.T := Finset.mem_of_mem_erase ht
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hall_z t htT
    · exact hTS t htT s (Finset.mem_of_mem_erase hs)
  have hyt0 : G.Adj t0 y := by
    have : t0 ∈ G.neighborSet y := by rw [hNy]; exact ht0T
    exact this.symm
  have hs0t0 : G.Adj s0 t0 := (hTS t0 ht0T s0 hs0S).symm
  have hx_notS' : x ∉ S' := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hzx h.symm
    · exact H.hxS (Finset.mem_of_mem_erase h)
  have hpaths_bi := fun s (hs : s ∈ S') =>
    exists_biclique_paths_to_S (fun h => H.hxT (Finset.mem_of_mem_erase h)) hx_notS'
      hdisjT'S' (fun t ht => hxT t (Finset.mem_of_mem_erase ht)) hT'S' s hs
  have hadm : HasAdmPaths G x y (3 + (m - 2) - 1) := by
    apply combine_semiAdmPaths 3 (m - 2) (aP + 2) dP 2 2 (by omega) (by omega)
      (by omega) (by omega) hdP (Or.inr rfl)
    intro i hi
    obtain ⟨p, hp, hplen⟩ := hpathsD i hi
    obtain ⟨u, q, huU, hq, hqlen, hqsupp⟩ := lift_contractSet_path hdisj_SD_U p hp
    have huS' : u ∈ S' := Finset.mem_insert_of_mem (hU_sub_S huU)
    have huS : u ∈ H.S := Finset.mem_of_mem_erase (hU_sub_S huU)
    have ht0_notq : t0 ∉ q.support := by
      intro ht0q
      rcases hqsupp t0 ht0q with rfl | ht0SD
      · exact Finset.disjoint_left.mp H.hdisjTS ht0T huS
      · rcases ht0SD with h | ht0D
        · exact Finset.disjoint_left.mp H.hdisjTS ht0T (h ▸ hs0S)
        · exact Set.disjoint_left.mp compOf_disjoint ht0D (by simp [Core.verts, ht0T])
    have hy_notq : y ∉ q.support := by
      intro hyq
      rcases hqsupp y hyq with rfl | hySD
      · exact H.hyS huS
      · exact hy_notSD hySD
    let tail : G.Walk s0 y := Walk.cons hs0t0 (Walk.cons hyt0 .nil)
    have htail : tail.IsPath := by
      rw [Walk.isPath_def]
      have hs0t0_ne : s0 ≠ t0 := G.ne_of_adj hs0t0
      have hs0y_ne : s0 ≠ y := fun h => H.hyS (h ▸ hs0S)
      have ht0y_ne : t0 ≠ y := fun h => H.hyT (h ▸ ht0T)
      simp [tail, hs0t0_ne, hs0y_ne, ht0y_ne]
    let qy : G.Walk u y := q.append tail
    have hqy : qy.IsPath := by
      apply Walk.isPath_append_of_inter hq htail
      intro w hwq hwt
      simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwt
      rcases hwt with hws | hwt0 | hwy
      · exact hws
      · exact (ht0_notq (hwt0 ▸ hwq)).elim
      · exact (hy_notq (hwy ▸ hwq)).elim
    refine ⟨u, qy, hqy, by simp [qy, tail, hqlen, hplen]; omega, fun j hj => ?_⟩
    obtain ⟨r, hr, hrlen, hr_supp⟩ := hpaths_bi u huS' j (by dsimp only [T'] at hT'card; omega)
    refine ⟨r, hr, hrlen, fun w hwr hwqy => ?_⟩
    have hw_in := hr_supp w hwr
    simp only [Finset.mem_insert, Finset.mem_union] at hw_in
    rw [Walk.support_append] at hwqy
    rcases List.mem_append.mp hwqy with hwq | hwt
    · rcases hqsupp w hwq with rfl | hwSD
      · rfl
      · rcases hwSD with rfl | hwD
        · rcases hw_in with h | hwT' | hwS'
          · exact (H.hxS (h ▸ hs0S)).elim
          · exact (Finset.disjoint_left.mp H.hdisjTS (Finset.mem_of_mem_erase hwT') hs0S).elim
          · rcases Finset.mem_insert.mp hwS' with h | h
            · exact (hzS (h ▸ hs0S)).elim
            · exact ((Finset.mem_erase.mp h).1 rfl).elim
        · rcases hw_in with rfl | hwT' | hwS'
          · exact (Set.disjoint_left.mp compOf_disjoint hwD hxH).elim
          · exact (Set.disjoint_left.mp compOf_disjoint hwD (by simp [Core.verts, Finset.mem_of_mem_erase hwT'])).elim
          · rcases Finset.mem_insert.mp hwS' with rfl | hwS'
            · exact (hz_notD hwD).elim
            · exact (Set.disjoint_left.mp compOf_disjoint hwD (by simp [Core.verts, Finset.mem_of_mem_erase hwS'])).elim
    · simp only [tail, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hwt
      rcases hwt with hwt0 | hwy
      · rcases hw_in with h | hwT' | hwS'
        · have hx_eq_t0 : x = t0 := h.symm.trans hwt0
          exact (H.hxT (by have := ht0T; rwa [← hx_eq_t0] at this)).elim
        · exact ((Finset.mem_erase.mp hwT').1 hwt0).elim
        · rcases Finset.mem_insert.mp hwS' with h | h
          · exact (hzT (by have := ht0T; rwa [← hwt0, h] at this)).elim
          · exact (Finset.disjoint_left.mp H.hdisjTS ht0T (by have := Finset.mem_of_mem_erase h; rwa [hwt0] at this)).elim
      · rcases hw_in with h | hwT' | hwS'
        · exact (hxy (h.symm.trans hwy)).elim
        · exact (H.hyT (by have := Finset.mem_of_mem_erase hwT'; rwa [hwy] at this)).elim
        · rcases Finset.mem_insert.mp hwS' with h | h
          · exact (hzy (h.symm.trans hwy)).elim
          · exact (H.hyS (by have := Finset.mem_of_mem_erase h; rwa [hwy] at this)).elim
  have hm_eq : 3 + (m - 2) - 1 = m := by omega
  rw [hm_eq] at hadm
  exact hno hadm

/-- Claim 7 (`claim:D`): In Case 1.3 (`V(C) = {y}`, `H` of type 3), there exists a component
`D ≠ C` of `G - V(H)` with `V(D) \ {z} ≠ ∅` and `N_G(D) ∩ T ≠ ∅`. -/
lemma claim7_exists_D {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y}) (ht3 : oc.H.typ = 3) :
    ∃ d0 : V, d0 ∉ (oc.H.verts : Set V) ∧ d0 ≠ y ∧ d0 ≠ z ∧
      ∃ t0 ∈ oc.H.T, ∃ u ∈ compOf G (oc.H.verts : Set V) d0, G.Adj u t0 := by
  classical
  have ⟨hnotFlat, hN13, _⟩ := claim5_neighbors_xy hG hcard5 hxy hnxy hXY oc hC1
  have ⟨hNx, hNy⟩ := hN13 (Or.inr ht3)
  let H := oc.H
  have ht3H : H.typ = 3 := ht3
  have hmin : ∀ H' : Core G x y, 3 ≤ H'.typ := by
    intro H'; have := (minCoreType_spec ⟨H⟩).2 H'; rw [← oc.hmin_typ, ht3] at this; exact this
  rcases H.hspec with ⟨ht1, _⟩ | ⟨ht2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, hTind, hSind⟩
  · omega
  · omega
  by_contra hnoD
  have ht_nb_sub : ∀ t ∈ H.T, G.neighborSet t ⊆ (insert z (insert y (insert x H.S)) : Finset V) := by
    intro t htT w htw
    by_cases hwH : w ∈ (H.verts : Set V)
    · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe] at hwH
      rcases hwH with rfl | hwT | hwS
      · simp
      · exact (hTind t htT w hwT htw).elim
      · simp [hwS]
    · by_cases hwy : w = y; · simp [hwy]
      by_cases hwz : w = z; · simp [hwz]
      exact (hnoD ⟨w, hwH, hwy, hwz, t, htT, w, mem_compOf_self hwH, htw.symm⟩).elim
  obtain ⟨t_any, ht_any⟩ := Finset.card_pos.mp (by omega : 0 < H.T.card)
  have hyt_any : G.Adj y t_any := by
    have : t_any ∈ G.neighborSet y := by rw [hNy]; exact ht_any
    exact this
  have hl_le : H.l ≤ m - 2 :=
    (H.l_bounds hxy hG (by omega) hno).2 ⟨y, mem_compOf_self (by simpa using H.hy_notMem_verts hxy), t_any, ht_any, hyt_any⟩
  obtain ⟨t0, ht0T, ht0z⟩ := Finset.exists_mem_ne (by omega : 1 < H.T.card) z
  have hdegt0 : m + 1 ≤ (G.neighborSet t0).ncard :=
    hdeg t0 (fun h => H.hxT (h ▸ ht0T)) (fun h => H.hyT (h ▸ ht0T)) ht0z
  let B : Finset V := insert z (insert y (insert x H.S))
  have hBcard : B.card ≤ H.S.card + 3 := by
    dsimp only [B]
    have h1 := Finset.card_insert_le z (insert y (insert x H.S))
    have h2 := Finset.card_insert_le y (insert x H.S)
    have h3 := Finset.card_insert_le x H.S
    omega
  have hle_t0 : (G.neighborSet t0).ncard ≤ B.card := by
    rw [← Set.ncard_coe_finset B]; exact Set.ncard_le_ncard (ht_nb_sub t0 ht0T) (Set.toFinite _)
  have hl_eq : H.l = m - 2 := by omega
  have hBeq_card : B.card = H.S.card + 3 := by omega
  have hz_not_in : z ∉ insert y (insert x H.S) := by
    intro h
    have h1 : B = insert y (insert x H.S) := Finset.insert_eq_of_mem h
    have h2 := Finset.card_insert_le y (insert x H.S)
    have h3 := Finset.card_insert_le x H.S
    rw [h1] at hBeq_card
    omega
  have hzy : z ≠ y := fun h => hz_not_in (by simp [h])
  have hzx : z ≠ x := fun h => hz_not_in (by simp [h])
  have hzS : z ∉ H.S := fun h => hz_not_in (by simp [h])
  have ht0_eq_B : G.neighborSet t0 = (B : Set V) :=
    Set.eq_of_subset_of_ncard_le (ht_nb_sub t0 ht0T) (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
  have ht0z_adj : G.Adj t0 z := by
    have : z ∈ (B : Set V) := by simp [B]
    rw [← ht0_eq_B] at this; exact this
  have hzT : z ∉ H.T := fun hzT => hTind t0 ht0T z hzT ht0z_adj
  have hz_notH : z ∉ (H.verts : Set V) := by simp [Core.verts, hzx, hzT, hzS]
  have hall_z : ∀ t ∈ H.T, G.Adj t z := by
    intro t htT
    have hdegt : m + 1 ≤ (G.neighborSet t).ncard :=
      hdeg t (fun h => H.hxT (h ▸ htT)) (fun h => H.hyT (h ▸ htT)) (fun h => hzT (h ▸ htT))
    have ht_eq_B : G.neighborSet t = (B : Set V) :=
      Set.eq_of_subset_of_ncard_le (ht_nb_sub t htT) (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
    have : z ∈ (B : Set V) := by simp [B]
    rw [← ht_eq_B] at this; exact this
  have hz_noS : ∀ s ∈ H.S, ¬ G.Adj z s := by
    intro s hsS hzs
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.T.card)
    have hsz : z ≠ s := G.ne_of_adj hzs
    have hdisj : Disjoint ({z, s} : Finset V) ({t1, t2} : Finset V) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact hzT ht1
      · exact hzT ht2
      · exact Finset.disjoint_left.mp H.hdisjTS ht1 hsS
      · exact Finset.disjoint_left.mp H.hdisjTS ht2 hsS
    have hxs : x ≠ s := fun h => H.hxS (h ▸ hsS)
    have hxt1 : x ≠ t1 := fun h => H.hxT (h ▸ ht1)
    have hxt2 : x ≠ t2 := fun h => H.hxT (h ▸ ht2)
    have hys : y ≠ s := fun h => H.hyS (h ▸ hsS)
    have hyt1 : y ≠ t1 := fun h => H.hyT (h ▸ ht1)
    have hyt2 : y ≠ t2 := fun h => H.hyT (h ▸ ht2)
    let H' : Core G x y := {
      typ := 2, l := 2, T := {z, s}, S := {t1, t2}
      htyp := Or.inr (Or.inl rfl)
      hdisjTS := hdisj
      hxT := by simp [hzx.symm, hxs]
      hxS := by simp [hxt1, hxt2]
      hyT := by simp [hzy.symm, hys]
      hyS := by simp [hyt1, hyt2]
      hspec := Or.inr (Or.inl ⟨rfl, le_rfl, Finset.card_pair ht12, Finset.card_pair hsz,
        fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]; exact hxT t1 ht1; exact hxT t2 ht2,
        fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
          · exact hall_z t1 ht1
          · exact hTS t1 ht1 s hsS
          · exact hall_z t2 ht2
          · exact hTS t2 ht2 s hsS,
        fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
          · exact (hab rfl).elim
          · exact hzs
          · exact hzs.symm
          · exact (hab rfl).elim,
        fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
          · exact G.loopless.irrefl t1
          · exact hTind t1 ht1 t2 ht2
          · exact hTind t2 ht2 t1 ht1
          · exact G.loopless.irrefl t2⟩)
    }
    have := hmin H'; simp [H'] at this
  have hz_sub_H : G.neighborSet z ⊆ (H.verts : Set V) := by
    intro w hzw
    by_contra hwH
    have hwy : w ≠ y := fun h => hnyz (h ▸ hzw).symm
    have hwz : w ≠ z := (G.ne_of_adj hzw).symm
    have hzCw : z ∈ compOf G (H.verts : Set V) w :=
      ⟨hz_notH, hwH, (show (G.induce (H.verts : Set V)ᶜ).Adj ⟨z, hz_notH⟩ ⟨w, hwH⟩ from hzw).reachable⟩
    exact hnoD ⟨w, hwH, hwy, hwz, t0, ht0T, z, hzCw, ht0z_adj.symm⟩
  have hTcard_eq : H.T.card = H.l + 1 := by
    by_contra hne
    have hge : H.l + 2 ≤ H.T.card := by omega
    let H' : Core G x y := {
      typ := 3, l := H.l + 1, T := H.T, S := insert z H.S
      htyp := Or.inr (Or.inr rfl)
      hdisjTS := Finset.disjoint_insert_right.mpr ⟨hzT, H.hdisjTS⟩
      hxT := H.hxT
      hxS := by simp [hzx.symm, H.hxS]
      hyT := H.hyT
      hyS := by simp [hzy.symm, H.hyS]
      hspec := Or.inr (Or.inr ⟨rfl, by rw [Finset.card_insert_of_notMem hzS]; omega,
        by omega, hxT,
        fun t ht s hs => by
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact hall_z t ht
          · exact hTS t ht s hs,
        hTind,
        fun a ha b hb => by
          rcases Finset.mem_insert.mp ha with ha | ha <;>
          rcases Finset.mem_insert.mp hb with hb | hb
          · rw [ha, hb]; exact G.loopless.irrefl z
          · rw [ha]; exact hz_noS b hb
          · rw [hb]; exact fun h => hz_noS a ha h.symm
          · exact hSind a ha b hb⟩)
    }
    have hleS := ((oc.hnotFlat hnotFlat).2.2 ht3 H' rfl).1
    change H'.S.card ≤ H.S.card at hleS
    simp only [H', Finset.card_insert_of_notMem hzS] at hleS
    omega
  have hSpos : 1 ≤ H.S.card := by omega
  obtain ⟨s_any, hs_any⟩ := Finset.card_pos.mp (by omega : 0 < H.S.card)
  have hdegs : m + 1 ≤ (G.neighborSet s_any).ncard :=
    hdeg s_any (fun h => H.hxS (h ▸ hs_any)) (fun h => H.hyS (h ▸ hs_any)) (fun h => hzS (h ▸ hs_any))
  have hex_d0 : ∃ d0 : V, G.Adj s_any d0 ∧ d0 ∉ (H.verts : Set V) ∧ d0 ≠ y ∧ d0 ≠ z := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborSet s_any ⊆ (H.T : Set V) := by
      intro w hsw
      by_cases hwH : w ∈ (H.verts : Set V)
      · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
          Set.mem_union, Finset.mem_coe] at hwH
        rcases hwH with hwx | hwT | hwS
        · have hsNx : s_any ∈ G.neighborSet x := (hwx ▸ hsw).symm
          have hsT : s_any ∈ H.T := by rw [hNx] at hsNx; exact hsNx
          exact (Finset.disjoint_left.mp H.hdisjTS hsT hs_any).elim
        · exact hwT
        · exact (hSind s_any hs_any w hwS hsw).elim
      · rcases eq_or_ne w y with hwy | hwy
        · have hsNy : s_any ∈ G.neighborSet y := (hwy ▸ hsw).symm
          have hsT : s_any ∈ H.T := by rw [hNy] at hsNy; exact hsNy
          exact (Finset.disjoint_left.mp H.hdisjTS hsT hs_any).elim
        · rcases eq_or_ne w z with hwz | hwz
          · exact (hz_noS s_any hs_any (hwz ▸ hsw).symm).elim
          · exact (hwz (hnone w hsw hwH hwy)).elim
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle
    omega
  obtain ⟨d0, _, hd0H, hd0y, hd0z⟩ := hex_d0
  let D := compOf G (H.verts : Set V) d0
  have hD_closed_S : ∀ d ∈ D, ∀ w, G.Adj d w → w ∈ D ∨ w ∈ (H.S : Set V) := by
    intro d hd w hdw
    rcases compOf_closed hd hdw with hwD | hwH
    · exact Or.inl hwD
    · right
      simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe] at hwH
      rcases hwH with hwx | hwT | hwS
      · have hdNx : d ∈ G.neighborSet x := (hwx ▸ hdw).symm
        have hdT : d ∈ H.T := by rw [hNx] at hdNx; exact hdNx
        exact (Set.disjoint_left.mp compOf_disjoint hd (by simp [Core.verts, hdT])).elim
      · exact (hnoD ⟨d0, hd0H, hd0y, hd0z, w, hwT, d, hd, hdw⟩).elim
      · exact hwS
  have hy_notD : y ∉ D := fun hyD => by
    have hd0C : d0 ∈ compOf G (H.verts : Set V) y := ⟨hd0H, hyD.1, hyD.2.2.symm⟩
    rw [hC1] at hd0C; exact hd0y (Set.mem_singleton_iff.mp hd0C)
  have hz_notD : z ∉ D := fun hzD =>
    hnoD ⟨d0, hd0H, hd0y, hd0z, t0, ht0T, z, hzD, ht0z_adj.symm⟩
  exact claim7_contract_S_contra ih (by omega) hcard5 hxy hzy hzx hG hdeg hno H (by omega) (by omega)
    hxT hTS hNx hNy ht0T hzT hzS hall_z hd0H hy_notD hz_notD hD_closed_S

/-- Case 1.3: `V(C) = {y}` and `H` is of type 3 yields a contradiction. -/
lemma case1_3_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC1 : compOf G (oc.H.verts : Set V) y = {y}) (ht3 : oc.H.typ = 3) :
    False := by
  classical
  have ⟨hnotFlat, hN13, _⟩ := claim5_neighbors_xy hG hcard5 hxy hnxy hXY oc hC1
  have ⟨hNx, hNy⟩ := hN13 (Or.inr ht3)
  obtain ⟨d0, hd0H, hd0y, hd0z, t0, ht0T, u0, hu0D, hu0t0⟩ :=
    claim7_exists_D ih hm hcard5 hxy hnxy hnxz hnyz hG hdeg hno hXY oc hC1 ht3
  let H := oc.H
  have ht3H : H.typ = 3 := ht3
  have hnotT : ¬ CondT G x y z H := (oc.hnotFlat hnotFlat).1
  rcases H.hspec with ⟨ht1, _⟩ | ⟨ht2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, hTind, hSind⟩
  · omega
  · omega
  have hTcard2 : H.T.card = 2 := by
    by_contra hne
    exact hnotT ⟨ht3, by omega, hC1, hNx, hNy, d0, hd0H, hd0y, hd0z, t0, ht0T, u0, hu0D, hu0t0⟩
  obtain ⟨t1, t2, ht12, hTeq⟩ := Finset.card_eq_two.mp hTcard2
  have ht1T : t1 ∈ H.T := by rw [hTeq]; simp
  have ht2T : t2 ∈ H.T := by rw [hTeq]; simp
  have ht1x : t1 ≠ x := fun h => H.hxT (h ▸ ht1T)
  have ht1y : t1 ≠ y := fun h => H.hyT (h ▸ ht1T)
  have ht2x : t2 ≠ x := fun h => H.hxT (h ▸ ht2T)
  have ht2y : t2 ≠ y := fun h => H.hyT (h ▸ ht2T)
  have hNx' : G.neighborSet x = {t1, t2} := by rw [hNx, hTeq]; simp
  have hNy' : G.neighborSet y = {t1, t2} := by rw [hNy, hTeq]; simp
  let S' : Set V := {v | v ≠ x ∧ v ≠ y}
  let G' := G.induce S'
  have ht1S' : t1 ∈ S' := ⟨ht1x, ht1y⟩
  have ht2S' : t2 ∈ S' := ⟨ht2x, ht2y⟩
  have h2cG' : twoConn (addEdge G' ⟨t1, ht1S'⟩ ⟨t2, ht2S'⟩) :=
    twoConn_delete_two_deg2 hG hxy ht12 ht1x ht1y ht2x ht2y hNx' hNy'
  have hcard_lt : Fintype.card S' < Fintype.card V := by
    rw [Set.fintypeCard_eq_ncard]
    simpa [Set.ncard_univ] using Set.ncard_lt_ncard
      ⟨Set.subset_univ S', fun h => (h trivial).1 rfl⟩ (Set.toFinite _)
  have hedge_le : G'.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_induce_le G S'
  let z' : S' := if hz : z ∈ S' then ⟨z, hz⟩ else ⟨t1, ht1S'⟩
  have hd0x : d0 ≠ x := fun h => hd0H (by simp [Core.verts, h])
  have hd0S' : d0 ∈ S' := ⟨hd0x, hd0y⟩
  have hd0_ne_t1 : d0 ≠ t1 := fun h => hd0H (by change d0 ∈ (H.verts : Set V); simp [Core.verts, h ▸ ht1T])
  have hd0_ne_t2 : d0 ≠ t2 := fun h => hd0H (by change d0 ∈ (H.verts : Set V); simp [Core.verts, h ▸ ht2T])
  have hgoodG' : ∃ w : S', w ≠ ⟨t1, ht1S'⟩ ∧ w ≠ ⟨t2, ht2S'⟩ ∧ w ≠ z' := by
    refine ⟨⟨d0, hd0S'⟩, fun h => hd0_ne_t1 (congrArg Subtype.val h),
      fun h => hd0_ne_t2 (congrArg Subtype.val h), fun h => ?_⟩
    by_cases hz : z ∈ S'
    · simp only [z', hz, ↓reduceDIte] at h; exact hd0z (congrArg Subtype.val h)
    · simp only [z', hz, ↓reduceDIte] at h; exact hd0_ne_t1 (congrArg Subtype.val h)
  have hdegG' : ∀ w : S', w ≠ ⟨t1, ht1S'⟩ → w ≠ ⟨t2, ht2S'⟩ → w ≠ z' →
      m + 1 ≤ (G'.neighborSet w).ncard := by
    intro w hwt1 hwt2 hwz'
    have hwt1' : w.1 ≠ t1 := fun h => hwt1 (Subtype.ext h)
    have hwt2' : w.1 ≠ t2 := fun h => hwt2 (Subtype.ext h)
    have hwz : w.1 ≠ z := by
      intro h; have hzS' : z ∈ S' := h ▸ w.2
      apply hwz'; simp only [z', hzS', ↓reduceDIte]; exact Subtype.ext h
    have hsub : G.neighborSet w.1 ⊆ S' := by
      intro u hu
      refine ⟨?_, ?_⟩
      · rintro rfl
        have : w.1 ∈ ({t1, t2} : Set V) := hNx' ▸ hu.symm
        rcases this with h | h; exact hwt1' h; exact hwt2' h
      · rintro rfl
        have : w.1 ∈ ({t1, t2} : Set V) := hNy' ▸ hu.symm
        rcases this with h | h; exact hwt1' h; exact hwt2' h
    have heq : (G'.neighborSet w).ncard = (G.neighborSet w.1).ncard :=
      Set.ncard_congr (fun u _ => u.1) (fun u hu => hu)
        (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hsub hu⟩, hu, rfl⟩)
    rw [heq]; exact hdeg w.1 w.2.1 w.2.2 hwz
  obtain ⟨a0, s0, ha0, hs0, hpaths⟩ :=
    ih G' m ⟨t1, ht1S'⟩ ⟨t2, ht2S'⟩ z' (by omega) (by omega)
      (fun h => ht12 (congrArg Subtype.val h)) hgoodG' h2cG' hdegG'
  have hxt1 : G.Adj x t1 := hxT t1 ht1T
  have ht2y_adj : G.Adj t2 y := by
    have : t2 ∈ G.neighborSet y := by rw [hNy]; exact ht2T
    exact this.symm
  refine hno ⟨a0 + 2, s0, by omega, hs0, fun i hi => ?_⟩
  obtain ⟨p, hp, hplen⟩ := hpaths i hi
  let pG : G.Walk t1 t2 := liftWalk p
  have hpG : pG.IsPath := isPath_liftWalk hp
  have hx_notp : x ∉ pG.support := fun hx => (mem_of_mem_support_liftWalk p hx).1 rfl
  have hy_notp : y ∉ pG.support := fun hy => (mem_of_mem_support_liftWalk p hy).2 rfl
  let py : G.Walk t1 y := pG.append (Walk.cons ht2y_adj .nil)
  have hpy : py.IsPath := by
    apply Walk.isPath_append_of_inter hpG
    · rw [Walk.isPath_def]; simp [ht2y]
    · intro w hwp hwy
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwy
      rcases hwy with rfl | rfl; rfl; exact (hy_notp hwp).elim
  refine ⟨Walk.cons hxt1 py, ?_, by simp [py, pG, length_liftWalk, hplen]; omega⟩
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  refine ⟨fun hx => ?_, hpy.support_nodup⟩
  rw [Walk.support_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hx_notp hx
  · simp at hx; exact hxy hx

/-- Summary of Case 1: In a minimal counterexample with `OptimalXY` and `OptimalCore`,
`V(C) ≠ {y}`! -/
lemma case1_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z) :
    compOf G (oc.H.verts : Set V) y ≠ {y} := by
  intro hC1
  rcases oc.H.htyp with h1 | h2 | h3
  · exact case1_1_contra ih hm hcard5 hxy hnxy hG hdeg hno hXY oc hC1 h1
  · exact case1_2_contra ih hm hcard5 hxy hnxy hG hdeg hno hXY oc hC1 h2
  · exact case1_3_contra ih hm hcard5 hxy hnxy hnxz hnyz hG hdeg hno hXY oc hC1 h3

/-! ### Section 5: Case 2 (`V(C) ≠ {y}`) -/

/-- If `oc` is of type `3^♭`, then `oc.t0` is a cut-vertex of `C = compOf G H.verts y`. -/
lemma OptimalCore.t0_cut_of_flat {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (oc : OptimalCore G x y z) (hxy : x ≠ y) (hflat : oc.isFlat = true) :
    ¬ (G.induce (compOf G (oc.H.verts : Set V) y \ {oc.t0})).Connected := by
  obtain ⟨_, _, ht0y, _, _, hNy, _, _, d0, hd0C, hd0y, _, hd0t0⟩ := oc.hFlat hflat
  intro hconn
  have hyC : y ∈ compOf G (oc.H.verts : Set V) y :=
    mem_compOf_self (by simpa using oc.H.hy_notMem_verts hxy)
  have hy_mem : y ∈ compOf G (oc.H.verts : Set V) y \ {oc.t0} := ⟨hyC, ht0y.symm⟩
  have hd0_mem : d0 ∈ compOf G (oc.H.verts : Set V) y \ {oc.t0} := ⟨hd0C, hd0t0⟩
  obtain ⟨p⟩ := hconn ⟨y, hy_mem⟩ ⟨d0, hd0_mem⟩
  cases p with
  | nil => exact hd0y rfl
  | @cons _ w _ hadj _ =>
    have hwNy : w.1 ∈ G.neighborSet y := hadj
    rw [hNy] at hwNy
    rcases hwNy with h | hwT
    · exact w.2.2 h
    · exact Set.disjoint_left.mp compOf_disjoint w.2.1 (by simp [Core.verts, hwT])

/-- Deleting a vertex subset `D` from a 2-connected graph `G`: if `H' ≥ G.induce Dᶜ` has a
2-connected induced subgraph on `K ⊆ Dᶜ` (`|K| ≥ 2`) containing all `Dᶜ`-neighbors of `D`,
then `H'` is 2-connected! -/
lemma twoConn_delete_set_of_sub {V : Type} {G : SimpleGraph V}
    (hG : twoConn G) {D : Set V} {H' : SimpleGraph (Dᶜ : Set V)}
    (hle : G.induce (Dᶜ : Set V) ≤ H')
    {K : Set (Dᶜ : Set V)} (hK2c : twoConn (H'.induce K))
    {k1 k2 : (Dᶜ : Set V)} (hk1 : k1 ∈ K) (hk2 : k2 ∈ K) (hk12 : k1 ≠ k2)
    (hbdry : ∀ d ∈ D, ∀ u : (Dᶜ : Set V), G.Adj d u.1 → u ∈ K) :
    twoConn H' := by
  have reach_K_in : ∀ (w_opt : Option (Dᶜ : Set V)) {a b : V} (p : G.Walk a b)
      (ha : a ∈ (Dᶜ : Set V)) (hb : b ∈ (Dᶜ : Set V)) (hkb : (⟨b, hb⟩ : (Dᶜ : Set V)) ∈ K),
      (∀ w, w_opt = some w → w.1 ∉ p.support) →
      ∃ k ∈ K, ∃ q : H'.Walk ⟨a, ha⟩ k, ∀ w, w_opt = some w → w ∉ q.support := by
    intro w_opt a b p
    induction p with
    | @nil a =>
      intro ha _ hkb hnow
      refine ⟨⟨a, ha⟩, hkb, .nil, fun w hw hm => ?_⟩
      rw [Walk.support_nil, List.mem_singleton] at hm
      exact hnow w hw (by rw [Walk.support_nil, List.mem_singleton]; exact congrArg Subtype.val hm)
    | @cons a d b had rest ih =>
      intro ha hb hkb hnow
      by_cases hd : d ∈ (Dᶜ : Set V)
      · have hrest_now : ∀ w, w_opt = some w → w.1 ∉ rest.support :=
          fun w hw hm => hnow w hw (by simp [hm])
        obtain ⟨k, hk, q, hq⟩ := ih hd hb hkb hrest_now
        refine ⟨k, hk, Walk.cons (hle (show (G.induce (Dᶜ : Set V)).Adj ⟨a, ha⟩ ⟨d, hd⟩ from had)) q, fun w hw hm => ?_⟩
        rw [Walk.support_cons, List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hnow ⟨a, ha⟩ hw (by simp)
        · exact hq w hw hm
      · have hdD : d ∈ D := by simpa using hd
        refine ⟨⟨a, ha⟩, hbdry d hdD ⟨a, ha⟩ had.symm, .nil, fun w hw hm => ?_⟩
        rw [Walk.support_nil, List.mem_singleton] at hm
        exact hnow w hw (by rw [Walk.support_cons, List.mem_cons]; exact Or.inl (congrArg Subtype.val hm))
  refine ⟨?_, ?_⟩
  · have : Nonempty (Dᶜ : Set V) := ⟨k1⟩
    have htoK : ∀ u : (Dᶜ : Set V), H'.Reachable u k1 := by
      intro u
      obtain ⟨p⟩ := hG.1 u.1 k1.1
      obtain ⟨k, hk, q, _⟩ := reach_K_in none p u.2 k1.2 hk1 (by simp)
      have hk_k1 : (H'.induce K).Reachable ⟨k, hk⟩ ⟨k1, hk1⟩ := hK2c.1 ⟨k, hk⟩ ⟨k1, hk1⟩
      exact (show H'.Reachable u k from ⟨q⟩).trans (hk_k1.map ⟨Subtype.val, fun h => h⟩)
    exact Connected.mk fun u v => (htoK u).trans (htoK v).symm
  · intro w
    have hex_k : ∃ k0 ∈ K, k0 ≠ w := by
      by_cases h : k1 = w
      · exact ⟨k2, hk2, fun h2 => hk12 (h.trans h2.symm)⟩
      · exact ⟨k1, hk1, h⟩
    obtain ⟨k0, hk0K, hk0w⟩ := hex_k
    have : Nonempty {u : (Dᶜ : Set V) | u ≠ w} := ⟨⟨k0, hk0w⟩⟩
    have hK_conn : ∀ k ∈ K, (hkw : k ≠ w) →
        (H'.induce {u | u ≠ w}).Reachable ⟨k, hkw⟩ ⟨k0, hk0w⟩ := by
      intro k hk hkw
      by_cases hwK : w ∈ K
      · obtain ⟨r⟩ := (hK2c.2 ⟨w, hwK⟩) ⟨⟨k, hk⟩, fun h => hkw (congrArg Subtype.val h)⟩
          ⟨⟨k0, hk0K⟩, fun h => hk0w (congrArg Subtype.val h)⟩
        let f : (H'.induce K).induce {t : K | t ≠ ⟨w, hwK⟩} →g H'.induce {u | u ≠ w} :=
          ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
        exact Reachable.map f ⟨r⟩
      · obtain ⟨r⟩ := hK2c.1 ⟨k, hk⟩ ⟨k0, hk0K⟩
        let f : H'.induce K →g H'.induce {u | u ≠ w} :=
          ⟨fun t => ⟨t.1, fun h => hwK (h ▸ t.2)⟩, fun h => h⟩
        exact Reachable.map f ⟨r⟩
    have htoK0 : ∀ u : {t : (Dᶜ : Set V) | t ≠ w},
        (H'.induce {t | t ≠ w}).Reachable u ⟨k0, hk0w⟩ := by
      intro u
      obtain ⟨p0⟩ := (hG.2 w.1) ⟨u.1.1, fun h => u.2 (Subtype.ext h)⟩ ⟨k0.1, fun h => hk0w (Subtype.ext h)⟩
      let p := liftWalk p0
      have hnow : ∀ w0, some w = some w0 → w0.1 ∉ p.support := by
        intro w0 hw0 hm
        have heq := Option.some_injective _ hw0.symm
        subst heq
        exact (mem_of_mem_support_liftWalk p0 hm) rfl
      obtain ⟨k, hk, q, hq⟩ := reach_K_in (some w) p u.1.2 k0.2 hk0K hnow
      have hkw : k ≠ w := fun h => hq w rfl (h ▸ Walk.end_mem_support q)
      have hq' : (H'.induce {t | t ≠ w}).Walk u ⟨k, hkw⟩ :=
        pushWalk u.2 hkw q (fun t ht htw => hq w rfl (htw ▸ ht))
      exact (show (H'.induce {t | t ≠ w}).Reachable u ⟨k, hkw⟩ from ⟨hq'⟩).trans (hK_conn k hk hkw)
    exact Connected.mk fun u v => (htoK0 u).trans (htoK0 v).symm

/-- Helper: a type-3 core `H` with `|S| = 1` (`S = {s}`) is 2-connected! -/
lemma twoConn_core_type3_S1 {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y s : V}
    (H : Core G x y) (ht3 : H.typ = 3) (hS : H.S = {s}) :
    twoConn (G.induce (H.verts : Set V)) := by
  rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, _, _⟩
  · omega
  · omega
  have hsS : s ∈ H.S := by rw [hS]; simp
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have hsH : s ∈ (H.verts : Set V) := by simp [Core.verts, hsS]
  have hT2 : 2 ≤ H.T.card := by omega
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.T.card)
  have ht1H : t1 ∈ (H.verts : Set V) := by simp [Core.verts, ht1]
  have ht2H : t2 ∈ (H.verts : Set V) := by simp [Core.verts, ht2]
  have hxs : x ≠ s := fun h => H.hxS (h ▸ hsS)
  have hHconn : (G.induce (H.verts : Set V)).Connected := by
    have : Nonempty (H.verts : Set V) := ⟨⟨x, hxH⟩⟩
    have htoX : ∀ u : (H.verts : Set V), (G.induce (H.verts : Set V)).Reachable ⟨x, hxH⟩ u := by
      rintro ⟨u, hu⟩
      simp only [Core.verts, hS, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hu
      rcases hu with hux | huT | hus
      · have heq : (⟨u, hu⟩ : (H.verts : Set V)) = ⟨x, hxH⟩ := Subtype.ext hux
        rw [heq]
      · exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨u, by simp [Core.verts, huT]⟩ from hxT u huT).reachable
      · have heq : (⟨u, hu⟩ : (H.verts : Set V)) = ⟨s, hsH⟩ := Subtype.ext hus
        rw [heq]
        exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨t1, ht1H⟩ from hxT t1 ht1).reachable.trans
          (show (G.induce (H.verts : Set V)).Adj ⟨t1, ht1H⟩ ⟨s, hsH⟩ from hTS t1 ht1 s hsS).reachable
    exact Connected.mk fun u v => (htoX u).symm.trans (htoX v)
  refine ⟨hHconn, fun w => ?_⟩
  by_cases hwx : w.1 = x
  · have hsw : (⟨s, hsH⟩ : (H.verts : Set V)) ≠ w := fun h => hxs (hwx.symm.trans (congrArg Subtype.val h).symm)
    have : Nonempty {u : (H.verts : Set V) | u ≠ w} := ⟨⟨⟨s, hsH⟩, hsw⟩⟩
    have htoS : ∀ u : {v : (H.verts : Set V) | v ≠ w},
        ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Reachable ⟨⟨s, hsH⟩, hsw⟩ u := by
      rintro ⟨⟨u, hu⟩, huw⟩
      have hux : u ≠ x := fun h => huw (Subtype.ext (h.trans hwx.symm))
      simp only [Core.verts, hS, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hu
      rcases hu with h | huT | hus
      · exact (hux h).elim
      · exact (show ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Adj ⟨⟨s, hsH⟩, hsw⟩
          ⟨⟨u, by simp [Core.verts, huT]⟩, huw⟩ from (hTS u huT s hsS).symm).reachable
      · have heq : (⟨⟨u, hu⟩, huw⟩ : {v : (H.verts : Set V) | v ≠ w}) = ⟨⟨s, hsH⟩, hsw⟩ :=
          Subtype.ext (Subtype.ext hus)
        rw [heq]
    exact Connected.mk fun u v => (htoS u).symm.trans (htoS v)
  · have hxw : (⟨x, hxH⟩ : (H.verts : Set V)) ≠ w := fun h => hwx (congrArg Subtype.val h).symm
    have : Nonempty {u : (H.verts : Set V) | u ≠ w} := ⟨⟨⟨x, hxH⟩, hxw⟩⟩
    have hex_t0 : ∃ t0 ∈ H.T, t0 ≠ w.1 := by
      by_cases h : t1 = w.1
      · exact ⟨t2, ht2, fun h2 => ht12 (h.trans h2.symm)⟩
      · exact ⟨t1, ht1, h⟩
    obtain ⟨t0, ht0T, ht0w⟩ := hex_t0
    have ht0H : t0 ∈ (H.verts : Set V) := by simp [Core.verts, ht0T]
    have ht0w' : (⟨t0, ht0H⟩ : (H.verts : Set V)) ≠ w := fun h => ht0w (congrArg Subtype.val h)
    have htoX : ∀ u : {v : (H.verts : Set V) | v ≠ w},
        ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Reachable ⟨⟨x, hxH⟩, hxw⟩ u := by
      rintro ⟨⟨u, hu⟩, huw⟩
      simp only [Core.verts, hS, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hu
      rcases hu with hux | huT | hus
      · have heq : (⟨⟨u, hu⟩, huw⟩ : {v : (H.verts : Set V) | v ≠ w}) = ⟨⟨x, hxH⟩, hxw⟩ :=
          Subtype.ext (Subtype.ext hux)
        rw [heq]
      · exact (show ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Adj ⟨⟨x, hxH⟩, hxw⟩
          ⟨⟨u, by simp [Core.verts, huT]⟩, huw⟩ from hxT u huT).reachable
      · have hsw : (⟨s, hsH⟩ : (H.verts : Set V)) ≠ w := fun h =>
          huw (Subtype.ext (hus.trans (congrArg Subtype.val h)))
        have heq : (⟨⟨u, hu⟩, huw⟩ : {v : (H.verts : Set V) | v ≠ w}) = ⟨⟨s, hsH⟩, hsw⟩ :=
          Subtype.ext (Subtype.ext hus)
        rw [heq]
        exact (show ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Adj ⟨⟨x, hxH⟩, hxw⟩
          ⟨⟨t0, ht0H⟩, ht0w'⟩ from hxT t0 ht0T).reachable.trans
          (show ((G.induce (H.verts : Set V)).induce {v | v ≠ w}).Adj ⟨⟨t0, ht0H⟩, ht0w'⟩
          ⟨⟨s, hsH⟩, hsw⟩ from hTS t0 ht0T s hsS).reachable
    exact Connected.mk fun u v => (htoX u).symm.trans (htoX v)

/-- Claim 8 (`claim:S=1NCT`): In Case 2, if `H` is of type 3 and `|S| = 1`, then `N_G(C) ∩ T ≠ ∅`. -/
lemma claim8_S1_meets_T {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (H : Core G x y) (ht3 : H.typ = 3) (hS1 : H.S.card = 1) :
    ∃ c ∈ compOf G (H.verts : Set V) y, ∃ t ∈ H.T, G.Adj c t := by
  classical
  obtain ⟨s, hSeq⟩ := Finset.card_eq_one.mp hS1
  have hsS : s ∈ H.S := by rw [hSeq]; simp
  let C := compOf G (H.verts : Set V) y
  have hyH : y ∉ (H.verts : Set V) := by simpa using H.hy_notMem_verts hxy
  have hyC : y ∈ C := mem_compOf_self hyH
  by_contra hnoT
  push Not at hnoT
  let G' := G.induce (Cᶜ : Set V)
  have hH_sub : (H.verts : Set V) ⊆ Cᶜ := Set.disjoint_right.mp compOf_disjoint
  have hxG' : x ∈ (Cᶜ : Set V) := hH_sub (by simp [Core.verts])
  have hsG' : s ∈ (Cᶜ : Set V) := hH_sub (by simp [Core.verts, hsS])
  have hxs : x ≠ s := fun h => H.hxS (h ▸ hsS)
  let K : Set (Cᶜ : Set V) := {u | u.1 ∈ (H.verts : Set V)}
  have hK2c : twoConn (G'.induce K) := by
    let e : G.induce (H.verts : Set V) ≃g G'.induce K :=
      ⟨⟨fun u => ⟨⟨u.1, hH_sub u.2⟩, u.2⟩, fun u => ⟨u.1.1, u.2⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    exact (twoConn_core_type3_S1 H ht3 hSeq).iso e
  have hG'2c : twoConn G' :=
    twoConn_delete_set_of_sub hG le_rfl hK2c (k1 := ⟨x, hxG'⟩) (k2 := ⟨s, hsG'⟩)
      (by simp [K, Core.verts]) (by simp [K, Core.verts, hsS])
      (fun h => hxs (congrArg Subtype.val h))
      (fun d hd u hdu => by
        rcases compOf_closed hd hdu with huC | huH
        · exact (u.2 huC).elim
        · exact huH)
  have hcard_lt : Fintype.card (Cᶜ : Set V) < Fintype.card V := by
    rw [Set.fintypeCard_eq_ncard]
    simpa [Set.ncard_univ] using Set.ncard_lt_ncard
      ⟨Set.subset_univ (Cᶜ : Set V), fun h => (h trivial) hyC⟩ (Set.toFinite _)
  have hedge_le : G'.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_induce_le G Cᶜ
  let z' : (Cᶜ : Set V) := if hz : z ∈ (Cᶜ : Set V) then ⟨z, hz⟩ else ⟨x, hxG'⟩
  rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, hTcard, _, _, _, _⟩
  · omega
  · omega
  obtain ⟨t0, ht0T, ht0z⟩ := Finset.exists_mem_ne (by omega : 1 < H.T.card) z
  have ht0G' : t0 ∈ (Cᶜ : Set V) := hH_sub (by simp [Core.verts, ht0T])
  have ht0x : t0 ≠ x := fun h => H.hxT (h ▸ ht0T)
  have ht0s : t0 ≠ s := fun h => Finset.disjoint_left.mp H.hdisjTS ht0T (h ▸ hsS)
  have hgoodG' : ∃ w : (Cᶜ : Set V), w ≠ ⟨x, hxG'⟩ ∧ w ≠ ⟨s, hsG'⟩ ∧ w ≠ z' := by
    refine ⟨⟨t0, ht0G'⟩, fun h => ht0x (congrArg Subtype.val h),
      fun h => ht0s (congrArg Subtype.val h), fun h => ?_⟩
    by_cases hz : z ∈ (Cᶜ : Set V)
    · simp only [z', hz, ↓reduceDIte] at h; exact ht0z (congrArg Subtype.val h)
    · simp only [z', hz, ↓reduceDIte] at h; exact ht0x (congrArg Subtype.val h)
  have hdegG' : ∀ w : (Cᶜ : Set V), w ≠ ⟨x, hxG'⟩ → w ≠ ⟨s, hsG'⟩ → w ≠ z' →
      m + 1 ≤ (G'.neighborSet w).ncard := by
    intro w hwx hws hwz'
    have hwx' : w.1 ≠ x := fun h => hwx (Subtype.ext h)
    have hws' : w.1 ≠ s := fun h => hws (Subtype.ext h)
    have hwy' : w.1 ≠ y := fun h => w.2 (h ▸ hyC)
    have hwz : w.1 ≠ z := by
      intro h; have hzC : z ∈ (Cᶜ : Set V) := h ▸ w.2
      apply hwz'; simp only [z', hzC, ↓reduceDIte]; exact Subtype.ext h
    have hsub : G.neighborSet w.1 ⊆ Cᶜ := by
      intro u hu huC
      rcases compOf_closed huC hu.symm with hwC | hwH
      · exact w.2 hwC
      · simp only [Core.verts, hSeq, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hwH
        rcases hwH with hwx2 | hwT | hws2
        · exact hwx' hwx2
        · exact hnoT u huC w.1 hwT hu.symm
        · exact hws' hws2
    have heq : (G'.neighborSet w).ncard = (G.neighborSet w.1).ncard :=
      Set.ncard_congr (fun u _ => u.1) (fun u hu => hu)
        (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hsub hu⟩, hu, rfl⟩)
    rw [heq]; exact hdeg w.1 hwx' hwy' hwz
  obtain ⟨a0, s0, ha0, hs0, hpaths⟩ :=
    ih G' m ⟨x, hxG'⟩ ⟨s, hsG'⟩ z' (by omega) (by omega)
      (fun h => hxs (congrArg Subtype.val h)) hgoodG' (hG'2c.mono (le_addEdge _ _ _)) hdegG'
  have hs_adj_C : ∃ c ∈ C, G.Adj s c := by
    have hsy : s ≠ y := fun h => H.hyS (h ▸ hsS)
    obtain ⟨p⟩ := (hG.2 x) ⟨y, hxy.symm⟩ ⟨s, hxs.symm⟩
    have find : ∀ {a b : {v : V | v ≠ x}} (ha : a.1 ∈ C) (hb : b.1 ∈ (H.verts : Set V))
        (q : (G.induce {v | v ≠ x}).Walk a b), ∃ c ∈ C, G.Adj s c := by
      intro a b ha hb q
      induction q with
      | nil => exact (Set.disjoint_left.mp compOf_disjoint ha hb).elim
      | @cons a d _ had rest ih =>
        rcases compOf_closed ha had with hdC | hdH
        · exact ih hdC hb
        · simp only [Core.verts, hSeq, Finset.coe_insert, Finset.coe_union, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hdH
          rcases hdH with hdx | hdT | hds
          · exact (d.2 hdx).elim
          · exact (hnoT a.1 ha d.1 hdT had).elim
          · have hds' : d.1 = s := hds
            exact ⟨a.1, ha, (hds' ▸ (show G.Adj a.1 d.1 from had)).symm⟩
    exact find hyC (by simp [Core.verts, hsS]) p
  obtain ⟨c, hcC, hsc⟩ := hs_adj_C
  obtain ⟨qC, hqC, hqCsupp⟩ := compOf_exists_path hcC
  let q : G.Walk s y := Walk.cons hsc qC
  have hq : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨fun hs => hsG' (hqCsupp s hs), hqC.support_nodup⟩
  refine hno ⟨a0 + q.length, s0, by omega, hs0, fun i hi => ?_⟩
  obtain ⟨p, hp, hplen⟩ := hpaths i hi
  refine ⟨(liftWalk p).append q, Walk.isPath_append_of_inter (isPath_liftWalk hp) hq ?_,
    by rw [Walk.length_append, length_liftWalk, hplen]; omega⟩
  intro w hwp hwq
  rw [Walk.support_cons, List.mem_cons] at hwq
  rcases hwq with rfl | hwq
  · rfl
  · exact ((mem_of_mem_support_liftWalk p hwp) (hqCsupp w hwq)).elim

/-- Helper for Claim 9(4): in type `3^♭` under modification `(M2)`, `b_z' ≠ oc.t0`. -/
lemma claim9_flat_M2_ne_t0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z b_z t_b : V} (oc : OptimalCore G x y z) (hf : oc.isFlat = true)
    (hbz_notH : b_z ∉ (oc.H.verts : Set V)) (hbz_y : b_z ≠ y) (hbz_t0 : b_z ≠ oc.t0)
    (hbz_tb : G.Adj b_z t_b) (ht_bT : t_b ∈ oc.H.T)
    (hbzH_eq : (G.neighborSet b_z ∩ (oc.H.verts : Set V)).ncard = oc.H.l + 1)
    (hbz_t0_adj : G.Adj b_z oc.t0)
    (hSmax : ∀ H' : Core G x y, H'.typ = 3 → H'.S.card ≤ oc.H.l)
    (ht0S : ∀ s ∈ oc.H.S, G.Adj oc.t0 s) (ht0T_no : ∀ t ∈ oc.H.T, ¬ G.Adj oc.t0 t) :
    False := by
  classical
  let H := oc.H
  have ht_bT' : t_b ∈ H.T := ht_bT
  have ht3 : H.typ = 3 := (oc.hFlat hf).1
  have hNx := (oc.hFlat hf).2.2.2.2.1
  have hxt0 : G.Adj x oc.t0 := by
    have h1 : oc.t0 ∈ G.neighborSet x := by rw [hNx]; simp
    exact h1
  have hbz_x : b_z ≠ x := fun h => hbz_notH (by simp [Core.verts, h])
  rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, hTind, hSind⟩
  · omega
  · omega
  have hmin : ∀ H' : Core G x y, 3 ≤ H'.typ := by
    intro H'; have := (minCoreType_spec ⟨H⟩).2 H'; rw [← oc.hmin_typ, ht3] at this; exact this
  have hbz_nx : ¬ G.Adj b_z x := by
    intro hbx
    have hbz_tb_ne : b_z ≠ t_b := G.ne_of_adj hbz_tb
    have ht_bx : t_b ≠ x := fun h => H.hxT (h ▸ ht_bT)
    have ht_by : t_b ≠ y := fun h => H.hyT (h ▸ ht_bT)
    let H' : Core G x y := {
      typ := 1, l := 1, T := {b_z, t_b}, S := ∅
      htyp := Or.inl rfl, hdisjTS := Finset.disjoint_empty_right _
      hxT := by simp [hbz_x.symm, ht_bx.symm], hxS := by simp
      hyT := by simp [hbz_y.symm, ht_by.symm], hyS := by simp
      hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hbz_tb_ne,
        fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]; exact hbx.symm; exact hxT t_b ht_bT,
        fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
          · exact (hab rfl).elim
          · exact hbz_tb
          · exact hbz_tb.symm
          · exact (hab rfl).elim⟩
    }
    have := hmin H'; simp [H'] at this
  have hbz_noS : ∀ s ∈ H.S, ¬ G.Adj b_z s := by
    intro s hsS hbzs
    have ht0_ne_tb : oc.t0 ≠ t_b := fun h => (oc.hFlat hf).2.1 (by change oc.t0 ∈ (H.verts : Set V); rw [h]; simp [Core.verts, ht_bT'])
    have hbz_s_ne : b_z ≠ s := G.ne_of_adj hbzs
    have hdisj : Disjoint ({b_z, s} : Finset V) ({oc.t0, t_b} : Finset V) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
      · exact hbz_t0 (h1.symm.trans h2)
      · exact hbz_notH (by change b_z ∈ (H.verts : Set V); rw [← h1, h2]; simp [Core.verts, ht_bT'])
      · exact (oc.hFlat hf).2.1 (by change oc.t0 ∈ (H.verts : Set V); rw [← h2, h1]; simp [Core.verts, hsS])
      · exact Finset.disjoint_left.mp H.hdisjTS (h2.symm ▸ ht_bT') (h1.symm ▸ hsS)
    have hxs : x ≠ s := fun h => H.hxS (h ▸ hsS)
    have hys : y ≠ s := fun h => H.hyS (h ▸ hsS)
    have hxt0_ne : x ≠ oc.t0 := G.ne_of_adj hxt0
    have hyt0_ne : y ≠ oc.t0 := (oc.hFlat hf).2.2.1.symm
    have hxtb_ne : x ≠ t_b := fun h => H.hxT (h ▸ ht_bT)
    have hytb_ne : y ≠ t_b := fun h => H.hyT (h ▸ ht_bT)
    let H' : Core G x y := {
      typ := 2, l := 2, T := {b_z, s}, S := {oc.t0, t_b}
      htyp := Or.inr (Or.inl rfl), hdisjTS := hdisj
      hxT := by simp [hbz_x.symm, hxs], hxS := by simp [hxt0_ne, hxtb_ne]
      hyT := by simp [hbz_y.symm, hys], hyS := by simp [hyt0_ne, hytb_ne]
      hspec := Or.inr (Or.inl ⟨rfl, le_rfl, Finset.card_pair ht0_ne_tb, Finset.card_pair hbz_s_ne,
        fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw <;> rw [hw]; exact hxt0; exact hxT t_b ht_bT,
        fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
          · exact hbz_t0_adj.symm
          · exact ht0S s hsS
          · exact hbz_tb.symm
          · exact hTS t_b ht_bT s hsS,
        fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
          · exact (hab rfl).elim
          · exact hbzs
          · exact hbzs.symm
          · exact (hab rfl).elim,
        fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
          · exact G.loopless.irrefl oc.t0
          · exact ht0T_no t_b ht_bT
          · exact fun h => ht0T_no t_b ht_bT h.symm
          · exact G.loopless.irrefl t_b⟩)
    }
    have := hmin H'; simp [H'] at this
  let NT : Finset V := H.T.filter (G.Adj b_z)
  have hNT_card : NT.card = H.l + 1 := by
    have heq_set : G.neighborSet b_z ∩ (H.verts : Set V) = (NT : Set V) := by
      ext w; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
        NT, Finset.mem_filter, Core.verts, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hadj, hwx | hwT | hwS⟩
        · exact (hbz_nx (hwx ▸ hadj)).elim
        · exact ⟨hwT, hadj⟩
        · exact (hbz_noS w hwS hadj).elim
      · rintro ⟨hwT, hadj⟩; exact ⟨hadj, Or.inr (Or.inl hwT)⟩
    change (G.neighborSet b_z ∩ (H.verts : Set V)).ncard = H.l + 1 at hbzH_eq
    rw [heq_set, Set.ncard_coe_finset] at hbzH_eq; exact hbzH_eq
  have ht0_notNT : oc.t0 ∉ NT := fun h => (oc.hFlat hf).2.1 (by change oc.t0 ∈ (H.verts : Set V); simp [Core.verts, (Finset.mem_filter.mp h).1])
  have hbz_notS : b_z ∉ H.S := fun h => hbz_notH (by change b_z ∈ (H.verts : Set V); simp [Core.verts, h])
  have ht0_notS : oc.t0 ∉ H.S := fun h => (oc.hFlat hf).2.1 (by change oc.t0 ∈ (H.verts : Set V); simp [Core.verts, h])
  have hbz_notNT : b_z ∉ NT := fun h => hbz_notH (by change b_z ∈ (H.verts : Set V); simp [Core.verts, (Finset.mem_filter.mp h).1])
  have hdisj : Disjoint (insert oc.t0 NT) (insert b_z H.S) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    exact ⟨by simp [hbz_t0.symm, ht0_notS], hbz_notNT, H.hdisjTS.mono_left (Finset.filter_subset _ _)⟩
  have hx_notNT : x ∉ NT := fun h => H.hxT (Finset.mem_filter.mp h).1
  have hy_notNT : y ∉ NT := fun h => H.hyT (Finset.mem_filter.mp h).1
  let H' : Core G x y := {
    typ := 3, l := H.l + 1, T := insert oc.t0 NT, S := insert b_z H.S
    htyp := Or.inr (Or.inr rfl), hdisjTS := hdisj
    hxT := by simp [G.ne_of_adj hxt0, hx_notNT]
    hxS := by simp [hbz_x.symm, H.hxS]
    hyT := by simp [(oc.hFlat hf).2.2.1.symm, hy_notNT]
    hyS := by simp [hbz_y.symm, H.hyS]
    hspec := Or.inr (Or.inr ⟨rfl,
      by rw [Finset.card_insert_of_notMem hbz_notS]; omega,
      by rw [Finset.card_insert_of_notMem ht0_notNT]; omega,
      fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht; exact hxt0
        exact hxT t (Finset.mem_filter.mp ht).1,
      fun t ht s hs => by
        rcases Finset.mem_insert.mp ht with rfl | ht <;> rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hbz_t0_adj.symm
        · exact ht0S s hs
        · exact (Finset.mem_filter.mp ht).2.symm
        · exact hTS t (Finset.mem_filter.mp ht).1 s hs,
      fun a ha b hb => by
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · rw [ha, hb]; exact G.loopless.irrefl oc.t0
        · rw [ha]; exact ht0T_no b (Finset.mem_filter.mp hb).1
        · rw [hb]; exact fun h => ht0T_no a (Finset.mem_filter.mp ha).1 h.symm
        · exact hTind a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1,
      fun a ha b hb => by
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · rw [ha, hb]; exact G.loopless.irrefl b_z
        · rw [ha]; exact hbz_noS b hb
        · rw [hb]; exact fun h => hbz_noS a ha h.symm
        · exact hSind a ha b hb⟩)
  }
  have hle := hSmax H' rfl
  change H'.S.card ≤ H.l at hle
  simp only [H', Finset.card_insert_of_notMem hbz_notS] at hle
  omega

/-- Claim 9 (`claim:notK2`): Suppose `z ∈ C`, `y ≠ z`, `b_z ∈ C \ {y, z}`, `b_z' ∈ C \ {z, b_z}`,
`N_C(z) = {b_z}`, and `N_C(b_z) = {z, b_z'}`. Then:
(1) `H.l = m - 2`,
(2) `|N_G(b_z) ∩ V(H)| = H.l + 1`,
(3) `(N_G(z) ∪ N_G(b_z')) ∩ H.T = ∅`,
(4) if `b_z' ≠ y`, then `3 ≤ |N_G(b_z') ∩ C|`. -/
lemma claim9_z_endblock {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z b_z b_z' : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (_hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (_hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z)
    (hzC : z ∈ compOf G (oc.H.verts : Set V) y) (hyz : y ≠ z)
    (hbzC : b_z ∈ compOf G (oc.H.verts : Set V) y) (hbz_y : b_z ≠ y) (hbz_z : b_z ≠ z)
    (hbz'C : b_z' ∈ compOf G (oc.H.verts : Set V) y) (hbz'_z : b_z' ≠ z) (hbz'_bz : b_z' ≠ b_z)
    (hNzC : G.neighborSet z ∩ compOf G (oc.H.verts : Set V) y = {b_z})
    (hNbzC : G.neighborSet b_z ∩ compOf G (oc.H.verts : Set V) y = {z, b_z'}) :
    oc.H.l = m - 2 ∧
    (G.neighborSet b_z ∩ (oc.H.verts : Set V)).ncard = oc.H.l + 1 ∧
    (∀ t ∈ oc.H.T, ¬ G.Adj z t ∧ ¬ G.Adj b_z' t) ∧
    (b_z' ≠ y → 3 ≤ (G.neighborSet b_z' ∩ compOf G (oc.H.verts : Set V) y).ncard) := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hbz_notH : b_z ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hbzC
  have hz_notH : z ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hzC
  have hbz'_notH : b_z' ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hbz'C
  have hbz_x : b_z ≠ x := fun h => hbz_notH (by simp [Core.verts, h])
  have hbz'_x : b_z' ≠ x := fun h => hbz'_notH (by simp [Core.verts, h])
  have hz_bz : G.Adj z b_z := by
    have h1 : b_z ∈ G.neighborSet z ∩ C := by rw [hNzC]; simp
    exact h1.1
  have hbz_bz' : G.Adj b_z b_z' := by
    have h1 : b_z' ∈ G.neighborSet b_z ∩ C := by rw [hNbzC]; simp
    exact h1.1
  have hpath_no_z : ∀ {a b : V} (q : G.Walk a b), q.IsPath → (∀ u ∈ q.support, u ∈ C) →
      z ≠ a → z ≠ b → z ∉ q.support := by
    intro a b q
    induction q with
    | nil => intro _ _ hza _ hmem; rw [Walk.support_nil, List.mem_singleton] at hmem; exact hza hmem
    | @cons a d b had rest ih =>
      intro hq hqC hza hzb hmem
      rw [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hza' | hmem
      · exact hza hza'
      · by_cases hzd : z = d
        · cases rest with
          | nil => exact hzb hzd
          | @cons _ e _ hde rest2 =>
            have hnd := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hae : a ≠ e := fun h => hnd.1 (by rw [Walk.support_cons, h]; simp)
            have ha_in : a ∈ G.neighborSet z ∩ C := ⟨hzd ▸ had.symm, hqC a (by simp)⟩
            have he_in : e ∈ G.neighborSet z ∩ C := ⟨hzd ▸ hde, hqC e (by simp)⟩
            rw [hNzC] at ha_in he_in
            exact hae ((Set.mem_singleton_iff.mp ha_in).trans (Set.mem_singleton_iff.mp he_in).symm)
        · exact ih hq.of_cons (fun u hu => hqC u (by simp [hu])) hzd hzb hmem
  have hpath_no_bz : ∀ {a b : V} (q : G.Walk a b), q.IsPath → (∀ u ∈ q.support, u ∈ C) →
      z ∉ q.support → b_z ≠ a → b_z ≠ b → b_z ∉ q.support := by
    intro a b q
    induction q with
    | nil => intro _ _ _ hba _ hmem; rw [Walk.support_nil, List.mem_singleton] at hmem; exact hba hmem
    | @cons a d b had rest ih =>
      intro hq hqC hnoz hba hbb hmem
      rw [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hba' | hmem
      · exact hba hba'
      · by_cases hbd : b_z = d
        · cases rest with
          | nil => exact hbb hbd
          | @cons _ e _ hde rest2 =>
            have hnd := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hae : a ≠ e := fun h => hnd.1 (by rw [Walk.support_cons, h]; simp)
            have ha_in : a ∈ G.neighborSet b_z ∩ C := ⟨hbd ▸ had.symm, hqC a (by simp)⟩
            have he_in : e ∈ G.neighborSet b_z ∩ C := ⟨hbd ▸ hde, hqC e (by simp)⟩
            rw [hNbzC] at ha_in he_in
            have ha_nz : a ≠ z := fun h => hnoz (by rw [← h]; simp)
            have he_nz : e ≠ z := fun h => hnoz (by rw [← h]; simp)
            rcases ha_in with ha_z | ha_bz'
            · exact ha_nz ha_z
            · rcases he_in with he_z | he_bz'
              · exact he_nz he_z
              · exact hae (ha_bz'.trans he_bz'.symm)
        · exact ih hq.of_cons (fun u hu => hqC u (by simp [hu])) (fun h => hnoz (by simp [h])) hbd hbb hmem
  obtain ⟨R0, hR0, hR0C⟩ := compOf_exists_path hbz'C
  have hR0_noz : z ∉ R0.support := hpath_no_z R0 hR0 hR0C hbz'_z.symm hyz.symm
  have hR0_nobz : b_z ∉ R0.support := hpath_no_bz R0 hR0 hR0C hR0_noz hbz'_bz.symm hbz_y
  have hR0supp : ∀ w ∈ R0.support, w ∈ C ∧ w ≠ z ∧ w ≠ b_z := fun w hw =>
    ⟨hR0C w hw, fun h => hR0_noz (h ▸ hw), fun h => hR0_nobz (h ▸ hw)⟩
  have hbz_t0 : b_z ≠ oc.t0 := by
    cases hf : oc.isFlat
    · rw [oc.ht0_notFlat hf]; exact hbz_y
    · intro heq
      have ⟨_, _, ht0y, _, _, hNy, _, _, d0, hd0C, hd0y, hd0z, hd0t0⟩ := oc.hFlat hf
      have hyt0 : G.Adj y oc.t0 := by
        have h1 : oc.t0 ∈ G.neighborSet y := by rw [hNy]; simp
        exact h1
      have hy_in : y ∈ G.neighborSet b_z ∩ C := ⟨heq ▸ hyt0.symm, mem_compOf_self (by simpa using H.hy_notMem_verts hxy)⟩
      rw [hNbzC] at hy_in
      have hbz'_eq_y : b_z' = y := by rcases hy_in with h | h; exact (hyz h).elim; exact h.symm
      obtain ⟨p, _, hpC⟩ := compOf_exists_path hd0C
      have hclosed : ∀ {a b : V} (q : G.Walk a b), (∀ u ∈ q.support, u ∈ C) →
          b ∈ ({y, b_z, z} : Set V) → a ∈ ({y, b_z, z} : Set V) := by
        intro a b q
        induction q with
        | nil => intro _ hb; exact hb
        | @cons a d b had rest ih =>
          intro hqC hb
          have hd_in := ih (fun u hu => hqC u (by simp [hu])) hb
          have haC : a ∈ C := hqC a (by simp)
          rcases hd_in with hdy | hdbz | hdz
          · have haNy : a ∈ G.neighborSet y := (hdy ▸ had).symm
            rw [hNy] at haNy
            rcases haNy with hat0 | haT
            · exact Or.inr (Or.inl (hat0.trans heq.symm))
            · have haT' : a ∈ H.T := haT
              exact (Set.disjoint_left.mp compOf_disjoint haC (by simp [Core.verts, haT'])).elim
          · have ha_in : a ∈ G.neighborSet b_z ∩ C := ⟨(hdbz ▸ had).symm, haC⟩
            rw [hNbzC, hbz'_eq_y] at ha_in
            rcases ha_in with haz | hay
            · exact Or.inr (Or.inr haz)
            · exact Or.inl hay
          · have ha_in : a ∈ G.neighborSet z ∩ C := ⟨(hdz ▸ had).symm, haC⟩
            rw [hNzC] at ha_in
            exact Or.inr (Or.inl (Set.mem_singleton_iff.mp ha_in))
      have hd0_in := hclosed p hpC (Or.inl rfl)
      rcases hd0_in with h1 | h2 | h3
      · exact hd0y h1
      · exact hd0t0 (h2.trans heq)
      · exact hd0z h3
  have hl_le : H.l ≤ m - 2 := by
    have hl1 := (H.l_bounds hxy hG (by omega) hno).1
    by_contra hgt
    have hl_eq : H.l = m - 1 := by omega
    have hnoCT : ∀ c ∈ C, ∀ t ∈ H.T, ¬ G.Adj c t := fun c hc t ht hct => by
      have := (H.l_bounds hxy hG (by omega) hno).2 ⟨c, hc, t, ht, hct⟩; omega
    have hdegz : 2 ≤ (G.neighborSet z).ncard := two_le_ncard_neighborSet_of_twoConn hG (by omega) z
    have hex_sz : ∃ s_z ∈ H.S, G.Adj z s_z := by
      by_contra hnone; push Not at hnone
      have hsub : G.neighborSet z ⊆ {b_z} := by
        intro w hzw
        rcases compOf_closed hzC hzw with hwC | hwH
        · have : w ∈ G.neighborSet z ∩ C := ⟨hzw, hwC⟩
          rwa [hNzC] at this
        · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
            Set.mem_union, Finset.mem_coe] at hwH
          rcases hwH with hwx | hwT | hwS
          · exact (hnxz (hwx ▸ hzw).symm).elim
          · exact (hnoCT z hzC w hwT hzw).elim
          · exact (hnone w hwS hzw).elim
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at hle; omega
    obtain ⟨s_z, hs_zS, hzs_z⟩ := hex_sz
    have hbz_noS : ∀ s_b ∈ H.S, ¬ G.Adj b_z s_b := by
      intro s_b hs_bS hbz_sb
      let R : G.Walk b_z y := Walk.cons hbz_bz' R0
      have hR : R.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hR0_nobz, hR0.support_nodup⟩
      have hRsupp : ∀ w ∈ R.support, w ∈ C ∧ w ≠ z := by
        intro w hw; rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw; exact ⟨hbzC, hbz_z⟩; exact ⟨(hR0supp w hw).1, (hR0supp w hw).2.1⟩
      let P0 : G.Walk s_b y := Walk.cons hbz_sb.symm R
      let P1 : G.Walk s_z y := Walk.cons hzs_z.symm (Walk.cons hz_bz R)
      have hP0 : P0.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun h => Set.disjoint_left.mp compOf_disjoint (hRsupp s_b h).1 (by simp [Core.verts, hs_bS]), hR.support_nodup⟩
      have hP1 : P1.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨fun h => ?_, fun h => (hRsupp z h).2 rfl, hR.support_nodup⟩
        rw [List.mem_cons] at h
        rcases h with hsz_eq | h
        · exact hz_notH (by rw [← hsz_eq]; simp [Core.verts, hs_zS])
        · exact Set.disjoint_left.mp compOf_disjoint (hRsupp s_z h).1 (by simp [Core.verts, hs_zS])
      have hpathsS : ∃ aQ dQ : ℕ, 1 ≤ aQ ∧ (dQ = 1 ∨ dQ = 2) ∧
          ∀ s ∈ H.S, ∀ j < H.l, ∃ q : G.Walk x s, q.IsPath ∧ q.length = aQ + dQ * j ∧
            ∀ w ∈ q.support, w ∈ H.verts := by
        rcases H.hspec with ⟨_, _, hSe, _⟩ | ⟨ht2, _, _, _, _, _, _, _⟩ |
            ⟨ht3, hScard, hTcard, hxT, hTS, _, _⟩
        · simp [hSe] at hs_zS
        · exact ⟨3, 1, by omega, Or.inl rfl, fun s hs j hj => by
            obtain ⟨q, hq, hqlen, hqH⟩ := H.paths_to_S_type2 ht2 s hs j hj
            exact ⟨q, hq, by omega, hqH⟩⟩
        · exact ⟨2, 2, by omega, Or.inr rfl, fun s hs j hj =>
            exists_biclique_paths_to_S H.hxT H.hxS H.hdisjTS hxT hTS s hs j (by omega)⟩
      obtain ⟨aQ, dQ, haQ, hdQ, hpathsS'⟩ := hpathsS
      have hadm : HasAdmPaths G x y (2 + H.l - 1) := by
        apply combine_semiAdmPaths 2 H.l P0.length 1 aQ dQ (by omega) (by omega)
          (by simp [P0]) haQ (Or.inl rfl) hdQ
        intro i hi
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · refine ⟨s_b, P0, hP0, by omega, fun j hj => ?_⟩
          obtain ⟨q, hq, hqlen, hqH⟩ := hpathsS' s_b hs_bS j hj
          refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
          simp only [P0, Walk.support_cons, List.mem_cons] at hwp
          rcases hwp with hwsb | hwp
          · exact hwsb
          · exact (Set.disjoint_left.mp compOf_disjoint (hRsupp w hwp).1 (hqH w hwq)).elim
        · refine ⟨s_z, P1, hP1, by simp [P0, P1], fun j hj => ?_⟩
          obtain ⟨q, hq, hqlen, hqH⟩ := hpathsS' s_z hs_zS j hj
          refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
          simp only [P1, Walk.support_cons, List.mem_cons] at hwp
          rcases hwp with hwsz | hwz | hwp
          · exact hwsz
          · exact (hz_notH (hwz ▸ hqH w hwq)).elim
          · exact (Set.disjoint_left.mp compOf_disjoint (hRsupp w hwp).1 (hqH w hwq)).elim
      have : 2 + H.l - 1 = m := by omega
      rw [this] at hadm; exact hno hadm
    have hbz_H_sub : G.neighborSet b_z ∩ (H.verts : Set V) ⊆ {x} := by
      intro w ⟨hw_adj, hwH⟩
      simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe] at hwH
      rcases hwH with hwx | hwT | hwS
      · exact hwx
      · exact (hnoCT b_z hbzC w hwT hw_adj).elim
      · exact (hbz_noS w hwS hw_adj).elim
    have hbz_deg : m + 1 ≤ (G.neighborSet b_z).ncard := hdeg b_z hbz_x hbz_y hbz_z
    have hbz_split : (G.neighborSet b_z).ncard =
        (G.neighborSet b_z ∩ C).ncard + (G.neighborSet b_z ∩ (H.verts : Set V)).ncard := by
      have hsub : G.neighborSet b_z ⊆ C ∪ (H.verts : Set V) := fun w hw => compOf_closed hbzC hw
      rw [← Set.ncard_union_eq (compOf_disjoint.mono Set.inter_subset_right Set.inter_subset_right)
        (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
    have hbzC_card : (G.neighborSet b_z ∩ C).ncard = 2 := by
      rw [hNbzC, Set.ncard_pair hbz'_z.symm]
    have hbzH_le1 : (G.neighborSet b_z ∩ (H.verts : Set V)).ncard ≤ 1 :=
      (Set.ncard_le_ncard hbz_H_sub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
    rcases H.hspec with ⟨_, _, hSe, _⟩ | ⟨_, hl2, _⟩ | ⟨ht3, hScard, _⟩
    · simp [hSe] at hs_zS
    · omega
    · obtain ⟨c, hcC, t, htT, hct⟩ := claim8_S1_meets_T ih hm hxy hG hdeg hno H ht3 (by omega)
      exact hnoCT c hcC t htT hct
  have hbz_deg : m + 1 ≤ (G.neighborSet b_z).ncard := hdeg b_z hbz_x hbz_y hbz_z
  have hbz_split : (G.neighborSet b_z).ncard =
      (G.neighborSet b_z ∩ C).ncard + (G.neighborSet b_z ∩ (H.verts : Set V)).ncard := by
    have hsub : G.neighborSet b_z ⊆ C ∪ (H.verts : Set V) := fun w hw => compOf_closed hbzC hw
    rw [← Set.ncard_union_eq (compOf_disjoint.mono Set.inter_subset_right Set.inter_subset_right)
      (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
  have hbzC_card : (G.neighborSet b_z ∩ C).ncard = 2 := by rw [hNbzC, Set.ncard_pair hbz'_z.symm]
  have hbz_c3 := claim3_deg_to_core oc hbz_notH hbz_y hbz_t0
  have hbz_c3_le : (G.neighborSet b_z ∩ (H.verts : Set V)).ncard ≤ H.l + 1 := hbz_c3.1
  have hl_eq : H.l = m - 2 := by omega
  have hbzH_eq : (G.neighborSet b_z ∩ (H.verts : Set V)).ncard = H.l + 1 := by omega
  obtain ⟨t_b, hbz_tb, ht_bT'⟩ := hbz_c3.2 hbzH_eq
  have ht_bT : t_b ∈ H.T := ht_bT'
  have hnoT_zbz' : ∀ t ∈ H.T, ¬ G.Adj z t ∧ ¬ G.Adj b_z' t := by
    intro t htT
    obtain ⟨aQ, dQ, haQ, hdQ, _, _, _, hpathsT⟩ := H.paths_to_T
    have hcontra_len : ∀ (P : G.Walk t b_z'), P.IsPath → (P.length = 1 ∨ P.length = 3) →
        (∀ w ∈ P.support, w = t ∨ w = z ∨ w = b_z ∨ w = b_z') → False := by
      intro P hP hPlen hPsupp
      let P1 : G.Walk t y := P.append R0
      let P2 : G.Walk t_b y := Walk.cons hbz_tb.symm (Walk.cons hbz_bz' R0)
      have hP1 : P1.IsPath := by
        apply Walk.isPath_append_of_inter hP hR0
        intro w hwP hwR
        rcases hPsupp w hwP with hwt | hwz | hwbz | hwbz'
        · exact (Set.disjoint_left.mp compOf_disjoint (hR0supp w hwR).1 (by rw [hwt]; simp [Core.verts, htT])).elim
        · exact ((hR0supp w hwR).2.1 hwz).elim
        · exact ((hR0supp w hwR).2.2 hwbz).elim
        · exact hwbz'
      have hP2 : P2.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨fun h => ?_, hR0_nobz, hR0.support_nodup⟩
        rw [List.mem_cons] at h
        rcases h with htb_bz | h
        · exact hbz_notH (by rw [← htb_bz]; simp [Core.verts, ht_bT])
        · exact Set.disjoint_left.mp compOf_disjoint (hR0supp t_b h).1 (by simp [Core.verts, ht_bT])
      have hP1_supp : ∀ w ∈ P1.support, w = t ∨ w ∈ C := by
        intro w hw; rw [Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw | hw
        · rcases hPsupp w hw with hwt | hwz | hwbz | hwbz'
          · exact Or.inl hwt
          · exact Or.inr (hwz ▸ hzC)
          · exact Or.inr (hwbz ▸ hbzC)
          · exact Or.inr (hwbz' ▸ hbz'C)
        · exact Or.inr (hR0supp w (List.mem_of_mem_tail hw)).1
      have hP2_supp : ∀ w ∈ P2.support, w = t_b ∨ w ∈ C := by
        intro w hw; simp only [P2, Walk.support_cons, List.mem_cons] at hw
        rcases hw with hwtb | hwbz | hw
        · exact Or.inl hwtb
        · exact Or.inr (hwbz ▸ hbzC)
        · exact Or.inr (hR0supp w hw).1
      have hadm : HasAdmPaths G x y (2 + (H.l + 1) - 1) := by
        rcases hPlen with h1 | h3
        · apply combine_semiAdmPaths 2 (H.l + 1) (R0.length + 1) 1 aQ dQ (by omega) (by omega)
            (by omega) haQ (Or.inl rfl) hdQ
          intro i hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · refine ⟨t, P1, hP1, by simp [P1, h1]; omega, fun j hj => ?_⟩
            obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t htT j hj
            refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
            rcases hP1_supp w hwp with hwt | hwC
            · exact hwt
            · exact (Set.disjoint_left.mp compOf_disjoint hwC (hqH w hwq)).elim
          · refine ⟨t_b, P2, hP2, by simp [P2], fun j hj => ?_⟩
            obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t_b ht_bT j hj
            refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
            rcases hP2_supp w hwp with hwtb | hwC
            · exact hwtb
            · exact (Set.disjoint_left.mp compOf_disjoint hwC (hqH w hwq)).elim
        · apply combine_semiAdmPaths 2 (H.l + 1) (R0.length + 2) 1 aQ dQ (by omega) (by omega)
            (by omega) haQ (Or.inl rfl) hdQ
          intro i hi
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · refine ⟨t_b, P2, hP2, by simp [P2], fun j hj => ?_⟩
            obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t_b ht_bT j hj
            refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
            rcases hP2_supp w hwp with hwtb | hwC
            · exact hwtb
            · exact (Set.disjoint_left.mp compOf_disjoint hwC (hqH w hwq)).elim
          · refine ⟨t, P1, hP1, by simp [P1, h3]; omega, fun j hj => ?_⟩
            obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t htT j hj
            refine ⟨q, hq, hqlen, fun w hwq hwp => ?_⟩
            rcases hP1_supp w hwp with hwt | hwC
            · exact hwt
            · exact (Set.disjoint_left.mp compOf_disjoint hwC (hqH w hwq)).elim
      have : 2 + (H.l + 1) - 1 = m := by omega
      rw [this] at hadm; exact hno hadm
    refine ⟨fun hzt => ?_, fun hbz't => ?_⟩
    · refine hcontra_len (Walk.cons hzt.symm (Walk.cons hz_bz (Walk.cons hbz_bz' .nil))) ?_ (Or.inr rfl) ?_
      · rw [Walk.isPath_def]
        have htz : t ≠ z := (G.ne_of_adj hzt).symm
        have htbz : t ≠ b_z := fun h => hbz_notH (by rw [← h]; simp [Core.verts, htT])
        have htbz' : t ≠ b_z' := fun h => hbz'_notH (by rw [← h]; simp [Core.verts, htT])
        simp [htz, htbz, htbz', hbz_z.symm, hbz'_z.symm, hbz'_bz.symm]
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · refine hcontra_len (Walk.cons hbz't.symm .nil) ?_ (Or.inl rfl) ?_
      · rw [Walk.isPath_def]; simp [(G.ne_of_adj hbz't).symm]
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨hl_eq, hbzH_eq, hnoT_zbz', ?_⟩
  intro hbz'_y
  by_contra hle2
  change ¬ 3 ≤ (G.neighborSet b_z' ∩ C).ncard at hle2
  have hbz'_degC : (G.neighborSet b_z' ∩ C).ncard ≤ 2 := by omega
  have hbz'_t0 : b_z' ≠ oc.t0 := by
    cases hf : oc.isFlat
    · rw [oc.ht0_notFlat hf]; exact hbz'_y
    · intro heq
      rcases oc.hFlat_extra hf with hM1 | ⟨hSmax, ht0S, ht0T_no⟩
      · change 3 ≤ (G.neighborSet oc.t0 ∩ C).ncard at hM1
        rw [← heq] at hM1; omega
      · exact claim9_flat_M2_ne_t0 oc hf hbz_notH hbz_y hbz_t0 hbz_tb ht_bT hbzH_eq
          (heq ▸ hbz_bz') hSmax ht0S ht0T_no
  have hbz'_c3 := claim3_deg_to_core oc hbz'_notH hbz'_y hbz'_t0
  have hbz'_c3_le : (G.neighborSet b_z' ∩ (H.verts : Set V)).ncard ≤ H.l + 1 := hbz'_c3.1
  have hbz'_H_le : (G.neighborSet b_z' ∩ (H.verts : Set V)).ncard ≤ H.l := by
    by_contra hgt
    have heq : (G.neighborSet b_z' ∩ (H.verts : Set V)).ncard = H.l + 1 := by omega
    obtain ⟨t, hbz't, htT⟩ := hbz'_c3.2 heq
    exact (hnoT_zbz' t htT).2 hbz't
  have hbz'_deg : m + 1 ≤ (G.neighborSet b_z').ncard := hdeg b_z' hbz'_x hbz'_y hbz'_z
  have hbz'_split : (G.neighborSet b_z').ncard =
      (G.neighborSet b_z' ∩ C).ncard + (G.neighborSet b_z' ∩ (H.verts : Set V)).ncard := by
    have hsub : G.neighborSet b_z' ⊆ C ∪ (H.verts : Set V) := fun w hw => compOf_closed hbz'C hw
    rw [← Set.ncard_union_eq (compOf_disjoint.mono Set.inter_subset_right Set.inter_subset_right)
      (Set.toFinite _) (Set.toFinite _), ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
  omega

/-- Claim 10 (`claim:notYZ`): `C` is not a `(y, z)`-path of order 3 (`{y, b_z, z}`). -/
lemma claim10_not_path3 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z b_z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hzC : z ∈ compOf G (oc.H.verts : Set V) y) (hyz : y ≠ z)
    (hbzC : b_z ∈ compOf G (oc.H.verts : Set V) y) (hbz_y : b_z ≠ y) (hbz_z : b_z ≠ z)
    (hNzC : G.neighborSet z ∩ compOf G (oc.H.verts : Set V) y = {b_z})
    (hNbzC : G.neighborSet b_z ∩ compOf G (oc.H.verts : Set V) y = {z, y})
    (hNyC : G.neighborSet y ∩ compOf G (oc.H.verts : Set V) y = {b_z}) :
    False := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  have hbz_notH : b_z ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hbzC
  have hz_notH : z ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hzC
  have ⟨hl_eq, hbzH_eq, hnoT, _⟩ :=
    claim9_z_endblock ih hm hcard5 hxy hnxy hnxz hnyz hG hdeg hno oc hzC hyz hbzC hbz_y hbz_z
      hyC hyz hbz_y.symm hNzC hNbzC
  have hl_eq' : H.l = m - 2 := hl_eq
  have hdegz : 2 ≤ (G.neighborSet z).ncard := two_le_ncard_neighborSet_of_twoConn hG (by omega) z
  have hex_sz : ∃ s_z ∈ H.S, G.Adj z s_z := by
    by_contra hnone; push Not at hnone
    have hsub : G.neighborSet z ⊆ {b_z} := by
      intro w hzw
      rcases compOf_closed hzC hzw with hwC | hwH
      · have : w ∈ G.neighborSet z ∩ C := ⟨hzw, hwC⟩; rwa [hNzC] at this
      · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
          Set.mem_union, Finset.mem_coe] at hwH
        rcases hwH with hwx | hwT | hwS
        · exact (hnxz (hwx ▸ hzw).symm).elim
        · exact ((hnoT w hwT).1 hzw).elim
        · exact (hnone w hwS hzw).elim
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _); rw [Set.ncard_singleton] at hle; omega
  obtain ⟨s_z, hs_zS, hzs_z⟩ := hex_sz
  have hz_bz : G.Adj z b_z := by
    have h1 : b_z ∈ G.neighborSet z ∩ C := by rw [hNzC]; simp
    exact h1.1
  have hbz_y_adj : G.Adj b_z y := by
    have h1 : y ∈ G.neighborSet b_z ∩ C := by rw [hNbzC]; simp
    exact h1.1
  rcases H.hspec with ⟨_, _, hSe, _⟩ | ⟨ht2, hl2, hScard, hTcard, hxS, hST, hTcl, hSind⟩ |
      ⟨ht3, hScard, hTcard, hxT, hTS, hTind, hSind⟩
  · simp [hSe] at hs_zS
  · have hnotFlat : oc.isFlat = false := by
      cases hf : oc.isFlat
      · rfl
      · have h3 : H.typ = 3 := (oc.hFlat hf).1; omega
    obtain ⟨t_b, hbz_tb, ht_bT'⟩ :=
      (claim3_deg_to_core oc hbz_notH hbz_y (by rw [oc.ht0_notFlat hnotFlat]; exact hbz_y)).2 hbzH_eq
    have ht_bT : t_b ∈ H.T := ht_bT'
    obtain ⟨aQ, dQ, haQ, hdQ, _, h2eq, _, hpathsT⟩ := H.paths_to_T
    obtain ⟨rfl, rfl⟩ := h2eq ht2
    obtain ⟨qS, hqS, hqSlen, hqSH⟩ := H.paths_to_S_type2 ht2 s_z hs_zS (H.l - 1) (by omega)
    refine hno ⟨4, 1, by omega, Or.inl rfl, fun i hi => ?_⟩
    by_cases hilt : i < H.l + 1
    · obtain ⟨q, hq, hqlen, hqH⟩ := hpathsT t_b ht_bT i hilt
      let tail : G.Walk t_b y := Walk.cons hbz_tb.symm (Walk.cons hbz_y_adj .nil)
      have htail : tail.IsPath := by
        rw [Walk.isPath_def]
        have ht_bz : t_b ≠ b_z := fun h => hbz_notH (by rw [← h]; simp [Core.verts, ht_bT])
        have ht_y : t_b ≠ y := fun h => H.hyT (h ▸ ht_bT)
        simp [tail, ht_bz, ht_y, hbz_y]
      refine ⟨q.append tail, Walk.isPath_append_of_inter hq htail ?_, by simp [tail, hqlen]; omega⟩
      intro w hwq hwt
      simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwt
      rcases hwt with hwtb | hwbz | hwy
      · exact hwtb
      · exact (hbz_notH (hwbz ▸ hqH w hwq)).elim
      · exact (H.hy_notMem_verts hxy (hwy ▸ hqH w hwq)).elim
    · let tail : G.Walk s_z y := Walk.cons hzs_z.symm (Walk.cons hz_bz (Walk.cons hbz_y_adj .nil))
      have htail : tail.IsPath := by
        rw [Walk.isPath_def]
        have hsz_z : s_z ≠ z := fun h => hz_notH (by rw [← h]; simp [Core.verts, hs_zS])
        have hsz_bz : s_z ≠ b_z := fun h => hbz_notH (by rw [← h]; simp [Core.verts, hs_zS])
        have hsz_y : s_z ≠ y := fun h => H.hyS (h ▸ hs_zS)
        simp [tail, hsz_z, hsz_bz, hsz_y, hbz_z.symm, hyz.symm, hbz_y]
      refine ⟨qS.append tail, Walk.isPath_append_of_inter hqS htail ?_, by simp [tail, hqSlen]; omega⟩
      intro w hwq hwt
      simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwt
      rcases hwt with hwsz | hwz | hwbz | hwy
      · exact hwsz
      · exact (hz_notH (hwz ▸ hqSH w hwq)).elim
      · exact (hbz_notH (hwbz ▸ hqSH w hwq)).elim
      · exact (H.hy_notMem_verts hxy (hwy ▸ hqSH w hwq)).elim
  · have hy_sub : G.neighborSet y ⊆ (insert b_z H.S : Finset V) := by
      intro w hwy
      rcases compOf_closed hyC hwy with hwC | hwH
      · have : w ∈ G.neighborSet y ∩ C := ⟨hwy, hwC⟩
        rw [hNyC] at this; simp [Set.mem_singleton_iff.mp this]
      · simp only [Core.verts, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
          Set.mem_union, Finset.mem_coe] at hwH
        rcases hwH with hwx | hwT | hwS
        · exact (hnxy (hwx ▸ hwy).symm).elim
        · exact ((hnoT w hwT).2 hwy).elim
        · simp [hwS]
    have hty_eq : minCoreType G x y = minCoreType G y x := by
      have h1 : minCoreType G x y = 3 := by rw [← oc.hmin_typ, ht3]
      have h2 := hXY.1
      have h3 := minCoreType_le_three G y x
      omega
    have hdeg_le : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := hXY.2.1 hty_eq
    have hT_sub_x : (H.T : Set V) ⊆ G.neighborSet x := fun t ht => hxT t ht
    have hT_le_x : H.T.card ≤ (G.neighborSet x).ncard := by
      rw [← Set.ncard_coe_finset H.T]; exact Set.ncard_le_ncard hT_sub_x (Set.toFinite _)
    have hy_le_S : (G.neighborSet y).ncard ≤ H.l + 1 := by
      have h1 := Set.ncard_le_ncard hy_sub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (fun h => hbz_notH (by simp [Core.verts, h]))] at h1
      omega
    have hSpos : 1 ≤ H.S.card := Finset.card_pos.mpr ⟨s_z, hs_zS⟩
    have hdeg_eq : (G.neighborSet x).ncard = (G.neighborSet y).ncard := by omega
    have hNx_eq : G.neighborSet x = (H.T : Set V) :=
      (Set.eq_of_subset_of_ncard_le hT_sub_x (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)).symm
    obtain ⟨w, hxw, hwz⟩ := hXY.2.2 hty_eq hdeg_eq ⟨b_z, hbz_y_adj.symm, hz_bz.symm⟩
    have hwT : w ∈ H.T := by
      have : w ∈ G.neighborSet x := hxw
      rwa [hNx_eq] at this
    exact (hnoT w hwT).1 hwz.symm

/-! ### Section 5A Part 2: Feasible Blocks, Claims 11–12, Cases 2.1–2.2 -/

/-- Every core `H` has at least 3 vertices (`|H.verts| ≥ 3`). -/
lemma Core.three_le_card_verts {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (H : Core G x y) : 3 ≤ H.verts.card := by
  have hxTS : x ∉ H.T ∪ H.S := by simp [H.hxT, H.hxS]
  have hcard : H.verts.card = 1 + H.T.card + H.S.card := by
    rw [Core.verts, Finset.card_insert_of_notMem hxTS, Finset.card_union_of_disjoint H.hdisjTS]
    omega
  rcases H.hspec with ⟨_, _, _, hT, _, _⟩ | ⟨_, _, hS, hT, _, _, _, _⟩ | ⟨_, hS, hT, _, _, _, _⟩ <;> omega

/-- Every core `H` induces a connected subgraph of `G`. -/
lemma Core.connected {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (H : Core G x y) : (G.induce (H.verts : Set V)).Connected := by
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have : Nonempty (H.verts : Set V) := ⟨⟨x, hxH⟩⟩
  have htoX : ∀ u : (H.verts : Set V), (G.induce (H.verts : Set V)).Reachable ⟨x, hxH⟩ u := by
    rintro ⟨u, hu⟩
    have hu' : u = x ∨ u ∈ H.T ∨ u ∈ H.S := by
      simpa [Core.verts] using hu
    rcases H.hspec with ⟨_, _, hS0, _, hxT, _⟩ | ⟨_, _, hS2, _, hxS, hST, _, _⟩ | ⟨_, _, hT2, hxT, hTS, _, _⟩
    · rcases hu' with rfl | huT | huS
      · exact .rfl
      · exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨u, hu⟩ from hxT u huT).reachable
      · rw [hS0] at huS; simp at huS
    · rcases hu' with rfl | huT | huS
      · exact .rfl
      · obtain ⟨s0, hs0S⟩ := Finset.card_pos.mp (by omega : 0 < H.S.card)
        have hs0H : s0 ∈ (H.verts : Set V) := by simp [Core.verts, hs0S]
        exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨s0, hs0H⟩ from hxS s0 hs0S).reachable.trans
          (show (G.induce (H.verts : Set V)).Adj ⟨s0, hs0H⟩ ⟨u, hu⟩ from hST s0 hs0S u huT).reachable
      · exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨u, hu⟩ from hxS u huS).reachable
    · rcases hu' with rfl | huT | huS
      · exact .rfl
      · exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨u, hu⟩ from hxT u huT).reachable
      · obtain ⟨t0, ht0T⟩ := Finset.card_pos.mp (by omega : 0 < H.T.card)
        have ht0H : t0 ∈ (H.verts : Set V) := by simp [Core.verts, ht0T]
        exact (show (G.induce (H.verts : Set V)).Adj ⟨x, hxH⟩ ⟨t0, ht0H⟩ from hxT t0 ht0T).reachable.trans
          (show (G.induce (H.verts : Set V)).Adj ⟨t0, ht0H⟩ ⟨u, hu⟩ from hTS t0 ht0T u huS).reachable
  exact Connected.mk fun u v => (htoX u).symm.trans (htoX v)

/-- In a connected graph `C`, any vertex `v ∈ B \ {b'}` of an end-block `B` with cut-vertex `b'`
is a non-cut-vertex of `C`. -/
lemma endBlock_noncut {W : Type} {C : SimpleGraph W} (hC : C.Connected)
    {b' : W} {B : Set W} (hb' : b' ∈ B) (hB2c : twoConn (C.induce B))
    (hclosed : ∀ u ∈ B, u ≠ b' → ∀ w, C.Adj u w → w ∈ B)
    {v : W} (hvB : v ∈ B) (hvb' : v ≠ b') :
    (C.induce {u : W | u ≠ v}).Connected := by
  have hb'v : b' ≠ v := hvb'.symm
  have : Nonempty {u : W | u ≠ v} := ⟨⟨b', hb'v⟩⟩
  have htoB' : ∀ u : {u : W | u ≠ v}, (C.induce {u : W | u ≠ v}).Reachable u ⟨b', hb'v⟩ := by
    rintro ⟨u, huv⟩
    by_cases huB : u ∈ B
    · obtain ⟨q⟩ := (hB2c.2 ⟨v, hvB⟩) ⟨⟨u, huB⟩, fun h => huv (congrArg Subtype.val h)⟩
        ⟨⟨b', hb'⟩, fun h => hb'v (congrArg Subtype.val h)⟩
      let f : (C.induce B).induce {t : B | t ≠ ⟨v, hvB⟩} →g C.induce {t : W | t ≠ v} :=
        ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
      exact Reachable.map f ⟨q⟩
    · obtain ⟨p⟩ := hC u b'
      have hex : ∀ {a c : W} (ha : a ∉ B) (hc : c = b') (q : C.Walk a c),
          (C.induce {t : W | t ≠ v}).Reachable ⟨a, fun h => ha (h ▸ hvB)⟩ ⟨b', hb'v⟩ := by
        intro a c ha hc q
        induction q with
        | @nil a => exact (ha (hc ▸ hb')).elim
        | @cons a d _ hadj qrest ih =>
          by_cases hdB : d ∈ B
          · have hdb' : d = b' := by
              by_contra hne
              exact ha (hclosed d hdB hne a hadj.symm)
            have hadj' : (C.induce {t : W | t ≠ v}).Adj ⟨a, fun h => ha (h ▸ hvB)⟩ ⟨b', hb'v⟩ := by
              change C.Adj a b'; rwa [← hdb']
            exact hadj'.reachable
          · have hstep : (C.induce {t : W | t ≠ v}).Adj
                ⟨a, fun h => ha (h ▸ hvB)⟩ ⟨d, fun h => hdB (h ▸ hvB)⟩ := hadj
            exact hstep.reachable.trans (ih hdB hc)
      exact hex huB rfl p
  exact Connected.mk fun u w => (htoB' u).trans (htoB' w).symm

/-- Every internal vertex `v ∈ ch.B p \ {ch.c p, ch.c (p+1)}` of a `BlockChain` is a non-cut-vertex. -/
lemma BlockChain.noncut_of_mem_interior {W : Type} {C : SimpleGraph W} {a b : W}
    (ch : BlockChain C a b) (p : Fin ch.len) {v : W}
    (hvB : v ∈ ch.B p) (hvL : v ≠ ch.c ⟨p.1, by omega⟩) (hvR : v ≠ ch.c ⟨p.1 + 1, by omega⟩) :
    (C.induce {u : W | u ≠ v}).Connected := by
  have hv_only : ∀ i : Fin ch.len, v ∈ ch.B i → i = p := by
    intro i hvi
    rcases lt_trichotomy i.1 p.1 with hlt | heq | hgt
    · obtain ⟨h1, h2⟩ := ch.hinter i p hlt v hvi hvB
      exact (hvL (by rw [h2]; congr 1; exact Fin.ext (by dsimp only; omega))).elim
    · exact Fin.ext heq
    · obtain ⟨h1, h2⟩ := ch.hinter p i hgt v hvB hvi
      exact (hvR (by rw [h2])).elim
  have hc_ne : ∀ j : Fin (ch.len + 1), ch.c j ≠ v := by
    intro j hj
    by_cases hj0 : j.1 < ch.len
    · have hmem : v ∈ ch.B ⟨j.1, hj0⟩ := hj ▸ ch.hmem_left ⟨j.1, hj0⟩
      have heq : (⟨j.1, hj0⟩ : Fin ch.len) = p := hv_only _ hmem
      have hjeq : j = ⟨p.1, by omega⟩ := Fin.ext (by have := congrArg Fin.val heq; dsimp only at this ⊢; exact this)
      exact hvL (by rw [← hjeq]; exact hj.symm)
    · have hjlen : j.1 = ch.len := by omega
      have hjeq : j = ⟨ch.len, by omega⟩ := Fin.ext hjlen
      have hmem : v ∈ ch.B ⟨ch.len - 1, by have := ch.hlen; omega⟩ := by
        have h := ch.hmem_right ⟨ch.len - 1, by have := ch.hlen; omega⟩
        have h1 : (⟨ch.len - 1 + 1, by have := ch.hlen; omega⟩ : Fin (ch.len + 1)) = j :=
          Fin.ext (by dsimp only; have := ch.hlen; omega)
        rwa [h1, hj] at h
      have heq := hv_only _ hmem
      have hjeq' : j = ⟨p.1 + 1, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; dsimp only at this ⊢; have := ch.hlen; omega)
      exact hvR (by rw [← hjeq']; exact hj.symm)
  have hblk_reach : ∀ (i : Fin ch.len) (u w : {t : W | t ≠ v}), u.1 ∈ ch.B i → w.1 ∈ ch.B i →
      (C.induce {t : W | t ≠ v}).Reachable u w := by
    intro i u w huB hwB
    by_cases hip : i = p
    · subst hip
      obtain ⟨q⟩ := ((ch.htwoConn i).2 ⟨v, hvB⟩)
        ⟨⟨u.1, huB⟩, fun h => u.2 (congrArg Subtype.val h)⟩
        ⟨⟨w.1, hwB⟩, fun h => w.2 (congrArg Subtype.val h)⟩
      let f : (C.induce (ch.B i)).induce {t : ch.B i | t ≠ ⟨v, hvB⟩} →g C.induce {t : W | t ≠ v} :=
        ⟨fun t => ⟨t.1.1, fun h => t.2 (Subtype.ext h)⟩, fun h => h⟩
      exact Reachable.map f ⟨q⟩
    · have hvni : v ∉ ch.B i := fun h => hip (hv_only i h)
      obtain ⟨q⟩ := (ch.htwoConn i).1 ⟨u.1, huB⟩ ⟨w.1, hwB⟩
      let f : C.induce (ch.B i) →g C.induce {t : W | t ≠ v} :=
        ⟨fun t => ⟨t.1, fun h => hvni (h ▸ t.2)⟩, fun h => h⟩
      exact Reachable.map f ⟨q⟩
  have h0_ne : ch.c ⟨0, by omega⟩ ≠ v := hc_ne ⟨0, by omega⟩
  have : Nonempty {t : W | t ≠ v} := ⟨⟨ch.c ⟨0, by omega⟩, h0_ne⟩⟩
  have hto0 : ∀ (k : ℕ) (hk : k < ch.len) (u : {t : W | t ≠ v}), u.1 ∈ ch.B ⟨k, hk⟩ →
      (C.induce {t : W | t ≠ v}).Reachable ⟨ch.c ⟨0, by omega⟩, h0_ne⟩ u := by
    intro k
    induction k with
    | zero =>
      intro hk u huB
      exact hblk_reach ⟨0, hk⟩ ⟨ch.c ⟨0, by omega⟩, h0_ne⟩ u (ch.hmem_left ⟨0, hk⟩) huB
    | succ k ih =>
      intro hk u huB
      let ck : {t : W | t ≠ v} := ⟨ch.c ⟨k + 1, by omega⟩, hc_ne ⟨k + 1, by omega⟩⟩
      exact (ih (by omega) ck (ch.hmem_right ⟨k, by omega⟩)).trans
        (hblk_reach ⟨k + 1, hk⟩ ck u (ch.hmem_left ⟨k + 1, hk⟩) huB)
  exact Connected.mk fun u w => by
    obtain ⟨iu, hiu⟩ := ch.hcover u.1
    obtain ⟨iw, hiw⟩ := ch.hcover w.1
    exact (hto0 iu.1 iu.2 u hiu).symm.trans (hto0 iw.1 iw.2 w hiw)

/-- Every internal cut-vertex `ch.c j` (`1 ≤ j < ch.len`) of a `BlockChain` is a cut-vertex. -/
lemma BlockChain.cut_of_mem_internal {W : Type} {C : SimpleGraph W} {a b : W}
    (ch : BlockChain C a b) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < ch.len) :
    ¬ (C.induce {u : W | u ≠ ch.c ⟨j, by omega⟩}).Connected := by
  intro hconn
  let cj := ch.c ⟨j, by omega⟩
  have ha0 : a ∈ ch.B ⟨0, by omega⟩ := by
    have h := ch.hmem_left ⟨0, by omega⟩; rwa [ch.hc0] at h
  have hbl : b ∈ ch.B ⟨ch.len - 1, by omega⟩ := by
    have h := ch.hmem_right ⟨ch.len - 1, by omega⟩
    have h1 : (⟨ch.len - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨ch.len, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [h1, ch.hclast] at h
  have ha_ne : a ≠ cj := by
    intro heq
    have haj : a ∈ ch.B ⟨j, hj2⟩ := by
      have h := ch.hmem_left ⟨j, hj2⟩; change cj ∈ ch.B ⟨j, hj2⟩ at h; rwa [← heq] at h
    obtain ⟨_, h2⟩ := ch.hinter ⟨0, by omega⟩ ⟨j, hj2⟩ (by dsimp only; omega) a ha0 haj
    have h01 : ch.c ⟨0, by omega⟩ = ch.c ⟨1, by omega⟩ := by rw [ch.hc0]; exact h2
    exact ch.hne_ends ⟨0, by omega⟩ h01
  have hb_ne : b ≠ cj := by
    intro heq
    have hbj : b ∈ ch.B ⟨j - 1, by omega⟩ := by
      have h := ch.hmem_right ⟨j - 1, by omega⟩
      have h1 : (⟨j - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1] at h; change cj ∈ ch.B ⟨j - 1, by omega⟩ at h; rwa [← heq] at h
    have hjm : j - 1 < ch.len - 1 := by omega
    obtain ⟨_, h2⟩ := ch.hinter ⟨j - 1, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) b hbj hbl
    have hlast : ch.c ⟨ch.len - 1, by omega⟩ = ch.c ⟨ch.len, by omega⟩ := by
      have h1 := ch.hinter ⟨j - 1, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) b hbj hbl
      have hidx : (⟨ch.len - 1, by omega⟩ : Fin (ch.len + 1)) = ⟨j - 1 + 1, by omega⟩ :=
        Fin.ext (by have := h1.1; dsimp only at this ⊢; omega)
      rw [hidx, ← h2, ch.hclast]
    exact ch.hne_ends ⟨ch.len - 1, by omega⟩ (by
      convert hlast using 2; exact Fin.ext (by dsimp only; omega))
  obtain ⟨q⟩ := hconn ⟨a, ha_ne⟩ ⟨b, hb_ne⟩
  let Left : Set W := {u : W | ∃ i : Fin ch.len, i.1 < j ∧ u ∈ ch.B i}
  have haL : a ∈ Left := ⟨⟨0, by omega⟩, by dsimp only; omega, ha0⟩
  have hbL : b ∉ Left := by
    rintro ⟨i, hij, hbi⟩
    have hilt : i.1 < ch.len - 1 := by omega
    obtain ⟨h1, h2⟩ := ch.hinter i ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) b hbi hbl
    have h1' : ch.len - 1 = i.1 + 1 := by dsimp only at h1; exact h1
    have : b = cj := by
      rw [h2]; dsimp only [cj]; congr 1; exact Fin.ext (by dsimp only; omega)
    exact hb_ne this
  have hwalk : ∀ {u w : {t : W | t ≠ cj}} (p : (C.induce {t : W | t ≠ cj}).Walk u w),
      u.1 ∈ Left → w.1 ∈ Left := by
    intro u w p huL
    induction p with
    | nil => exact huL
    | @cons u d _ hadj _ ih =>
      apply ih
      obtain ⟨i, hij, hui⟩ := huL
      obtain ⟨k, huk, hdk⟩ := ch.hedges u.1 d.1 hadj
      by_cases hkj : k.1 < j
      · exact ⟨k, hkj, hdk⟩
      · have hik : i.1 < k.1 := by omega
        obtain ⟨h1, h2⟩ := ch.hinter i k hik u.1 hui huk
        have hucj : u.1 = cj := by rw [h2]; dsimp only [cj]; congr 1; exact Fin.ext (by dsimp only; omega)
        exact (u.2 hucj).elim
  exact hbL (hwalk q haL)

/-- In a `BlockChain`, given `p : Fin ch.len` and an optional vertex `avoid` disjoint from all
`ch.c j` (`j ≥ p + 1`), there is a simple path from `ch.c (p + 1)` to `b` staying in
`⋃_{i > p} ch.B i ∪ {ch.c (p + 1)}` and avoiding `avoid`. -/
lemma BlockChain.exists_suffix_path_avoiding {W : Type} {C : SimpleGraph W} {a b : W}
    (ch : BlockChain C a b) (p : Fin ch.len) (avoid : Option W)
    (havoid : ∀ v0, avoid = some v0 → ∀ j : Fin (ch.len + 1), p.1 + 1 ≤ j.1 → ch.c j ≠ v0) :
    ∃ R : C.Walk (ch.c ⟨p.1 + 1, by omega⟩) b, R.IsPath ∧
      (∀ w ∈ R.support, (∃ i : Fin ch.len, p.1 < i.1 ∧ w ∈ ch.B i) ∨ w = ch.c ⟨p.1 + 1, by omega⟩) ∧
      (∀ v0, avoid = some v0 → v0 ∉ R.support) := by
  classical
  suffices h : ∀ (d : ℕ) (hd : d ≤ ch.len - (p.1 + 1)),
      let k := ch.len - d
      ∃ R : C.Walk (ch.c ⟨k, by omega⟩) b, R.IsPath ∧
        (∀ w ∈ R.support, (∃ i : Fin ch.len, k ≤ i.1 ∧ w ∈ ch.B i) ∨ w = ch.c ⟨k, by omega⟩) ∧
        (∀ v0, avoid = some v0 → v0 ∉ R.support) by
    obtain ⟨R, hRp, hRsupp, hRav⟩ := h (ch.len - (p.1 + 1)) le_rfl
    have hk : ch.len - (ch.len - (p.1 + 1)) = p.1 + 1 := by omega
    have hceq : ch.c ⟨ch.len - (ch.len - (p.1 + 1)), by omega⟩ = ch.c ⟨p.1 + 1, by omega⟩ := by
      congr 1; exact Fin.ext hk
    refine ⟨R.copy hceq rfl, (Walk.isPath_copy _ _ _).mpr hRp, ?_, ?_⟩
    · intro w hw
      rw [Walk.support_copy] at hw
      rcases hRsupp w hw with ⟨i, hi, hwi⟩ | hw_eq
      · exact Or.inl ⟨i, by omega, hwi⟩
      · exact Or.inr (by rw [hw_eq, hceq])
    · intro v0 hv0 hv0R
      rw [Walk.support_copy] at hv0R
      exact hRav v0 hv0 hv0R
  intro d
  induction d with
  | zero =>
    intro hd
    dsimp only
    have hcl : ch.c ⟨ch.len - 0, by omega⟩ = b := by
      convert ch.hclast using 2; exact Fin.ext (by dsimp only; omega)
    refine ⟨Walk.copy Walk.nil hcl.symm rfl, by simp, ?_, ?_⟩
    · intro w hw
      rw [Walk.support_copy] at hw
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact Or.inr (hw.trans hcl.symm)
    · intro v0 hv0 hv0R
      rw [Walk.support_copy] at hv0R
      simp only [Walk.support_nil, List.mem_singleton] at hv0R
      exact havoid v0 hv0 ⟨ch.len, by omega⟩ (by dsimp only; omega) (by rw [ch.hclast, hv0R])
  | succ d ih =>
    intro hd
    dsimp only
    let k := ch.len - (d + 1)
    have hk_lt : k < ch.len := by omega
    have hk1 : k + 1 = ch.len - d := by omega
    obtain ⟨Rrest, hRp, hRsupp, hRav⟩ := ih (by omega)
    have hck1 : ch.c ⟨k + 1, by omega⟩ = ch.c ⟨ch.len - d, by omega⟩ := by
      congr 1; exact Fin.ext hk1
    let Rrest' : C.Walk (ch.c ⟨k + 1, by omega⟩) b := Rrest.copy hck1.symm rfl
    have hRp' : Rrest'.IsPath := (Walk.isPath_copy _ _ _).mpr hRp
    have hstep : ∃ q : C.Walk (ch.c ⟨k, by omega⟩) (ch.c ⟨k + 1, by omega⟩),
        q.IsPath ∧ (∀ w ∈ q.support, w ∈ ch.B ⟨k, hk_lt⟩) ∧
        (∀ v0, avoid = some v0 → v0 ∉ q.support) := by
      cases hav : avoid with
      | none =>
        obtain ⟨q0⟩ := (ch.htwoConn ⟨k, hk_lt⟩).1
          ⟨ch.c ⟨k, by omega⟩, ch.hmem_left ⟨k, hk_lt⟩⟩
          ⟨ch.c ⟨k + 1, by omega⟩, ch.hmem_right ⟨k, hk_lt⟩⟩
        let emb := Embedding.induce (G := C) (ch.B ⟨k, hk_lt⟩)
        have hq_mem : ∀ w ∈ (q0.toPath.1.map emb.toHom).support, w ∈ ch.B ⟨k, hk_lt⟩ := by
          intro w hw; rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨u, _, rfl⟩ := hw; exact u.2
        exact ⟨q0.toPath.1.map emb.toHom, q0.toPath.2.map emb.injective, hq_mem, fun _ h => by cases h⟩
      | some v0 =>
        by_cases hv0B : v0 ∈ ch.B ⟨k, hk_lt⟩
        · have hv0L : ch.c ⟨k, by omega⟩ ≠ v0 := havoid v0 hav ⟨k, by omega⟩ (by dsimp only; omega)
          have hv0R : ch.c ⟨k + 1, by omega⟩ ≠ v0 := havoid v0 hav ⟨k + 1, by omega⟩ (by dsimp only; omega)
          obtain ⟨q0⟩ := ((ch.htwoConn ⟨k, hk_lt⟩).2 ⟨v0, hv0B⟩)
            ⟨⟨ch.c ⟨k, by omega⟩, ch.hmem_left ⟨k, hk_lt⟩⟩, fun h => hv0L (congrArg Subtype.val h)⟩
            ⟨⟨ch.c ⟨k + 1, by omega⟩, ch.hmem_right ⟨k, hk_lt⟩⟩, fun h => hv0R (congrArg Subtype.val h)⟩
          let emb : ((C.induce (ch.B ⟨k, hk_lt⟩)).induce {t : ch.B ⟨k, hk_lt⟩ | t ≠ ⟨v0, hv0B⟩}) ↪g C :=
            (Embedding.induce (G := C) _).comp (Embedding.induce (G := C.induce (ch.B ⟨k, hk_lt⟩)) _)
          have hq_mem : ∀ w ∈ (q0.toPath.1.map emb.toHom).support, w ∈ ch.B ⟨k, hk_lt⟩ := by
            intro w hw; rw [Walk.support_map, List.mem_map] at hw
            obtain ⟨u, _, rfl⟩ := hw; exact u.1.2
          have hq_av : ∀ v1, some v0 = some v1 → v1 ∉ (q0.toPath.1.map emb.toHom).support := by
            intro v1 hv1 hv1q
            have hv1eq : v1 = v0 := Option.some.inj hv1.symm
            rw [hv1eq, Walk.support_map, List.mem_map] at hv1q
            obtain ⟨u, _, hu⟩ := hv1q
            exact u.2 (Subtype.ext hu)
          exact ⟨q0.toPath.1.map emb.toHom, q0.toPath.2.map emb.injective, hq_mem, hq_av⟩
        · obtain ⟨q0⟩ := (ch.htwoConn ⟨k, hk_lt⟩).1
            ⟨ch.c ⟨k, by omega⟩, ch.hmem_left ⟨k, hk_lt⟩⟩
            ⟨ch.c ⟨k + 1, by omega⟩, ch.hmem_right ⟨k, hk_lt⟩⟩
          let emb := Embedding.induce (G := C) (ch.B ⟨k, hk_lt⟩)
          have hq_mem : ∀ w ∈ (q0.toPath.1.map emb.toHom).support, w ∈ ch.B ⟨k, hk_lt⟩ := by
            intro w hw; rw [Walk.support_map, List.mem_map] at hw
            obtain ⟨u, _, rfl⟩ := hw; exact u.2
          have hq_av : ∀ v1, some v0 = some v1 → v1 ∉ (q0.toPath.1.map emb.toHom).support := by
            intro v1 hv1 hv1q
            have hv1eq : v1 = v0 := Option.some.inj hv1.symm
            rw [hv1eq, Walk.support_map, List.mem_map] at hv1q
            obtain ⟨u, _, hu⟩ := hv1q
            exact hv0B (hu ▸ u.2)
          exact ⟨q0.toPath.1.map emb.toHom, q0.toPath.2.map emb.injective, hq_mem, hq_av⟩
    obtain ⟨q, hqp, hqB, hqav⟩ := hstep
    refine ⟨q.append Rrest', Walk.isPath_append_of_inter hqp hRp' ?_, ?_, ?_⟩
    · intro w hwq hwR
      rw [Walk.support_copy] at hwR
      rcases hRsupp w hwR with ⟨i, hi, hwi⟩ | hw_eq
      · have hki : k < i.1 := by omega
        exact (ch.hinter ⟨k, hk_lt⟩ i hki w (hqB w hwq) hwi).2
      · exact hw_eq.trans hck1.symm
    · intro w hw
      rw [Walk.support_append] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact Or.inl ⟨⟨k, hk_lt⟩, le_rfl, hqB w hw⟩
      · have hw' : w ∈ Rrest.support := by
          have := List.mem_of_mem_tail hw; rwa [Walk.support_copy] at this
        rcases hRsupp w hw' with ⟨i, hi, hwi⟩ | hw_eq
        · exact Or.inl ⟨i, by omega, hwi⟩
        · exact Or.inl ⟨⟨k, hk_lt⟩, le_rfl, by rw [hw_eq, ← hck1]; exact ch.hmem_right ⟨k, hk_lt⟩⟩
    · intro v0 hv0 hv0mem
      rw [Walk.support_append] at hv0mem
      rcases List.mem_append.mp hv0mem with h1 | h2
      · exact hqav v0 hv0 h1
      · have h2' : v0 ∈ Rrest.support := by
          have := List.mem_of_mem_tail h2; rwa [Walk.support_copy] at this
        exact hRav v0 hv0 h2'

/-- A feasible block tuple `(B, b, z')` of `C = compOf G H.verts y`, capturing all properties
of COY's `(B1)`, `(B2)(i)-(ii)`, and `(B3)` uniformly without needing a full block-cut-tree. -/
structure FeasibleBlock {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {x y z : V} (oc : OptimalCore G x y z) where
  B : Set V
  b : V
  z' : V
  hB_sub : B ⊆ compOf G (oc.H.verts : Set V) y
  hb_mem : b ∈ B
  hB_2c : twoConn (G.induce B)
  hB_good : ∃ v ∈ B, v ≠ b ∧ v ≠ z'
  hB_no_yz : ∀ v ∈ B, v ≠ b → v ≠ z' → v ≠ y ∧ v ≠ z ∧ v ≠ oc.t0
  hB_closed : ∀ v ∈ B, v ≠ b → v ≠ z' → ∀ w, G.Adj v w → w ∈ B ∨ w ∈ (oc.H.verts : Set V)
  hb_cut_or_y : b = y ∨ ¬ (G.induce (compOf G (oc.H.verts : Set V) y \ {b})).Connected
  R : G.Walk b y
  hR_path : R.IsPath
  hR_sub : ∀ w ∈ R.support, w ∈ compOf G (oc.H.verts : Set V) y ∧ (w ∈ B → w = b)
  hEscape : (∃ v ∈ B, v ≠ b ∧ ∃ h ∈ (oc.H.verts : Set V), G.Adj v h) ∨
    (z' ∈ B ∧ z' ≠ b ∧ ∃ Q : G.Walk x z', Q.IsPath ∧
      ∀ w ∈ Q.support, (w ∈ (oc.H.verts : Set V) ∨ w ∈ compOf G (oc.H.verts : Set V) y) ∧
        (w ∈ B → w = z') ∧ w ∉ R.support)
  hR_avoid_noncut : ∀ v0 ∈ compOf G (oc.H.verts : Set V) y, v0 ∉ B → v0 ≠ y →
    (G.induce (compOf G (oc.H.verts : Set V) y \ {v0})).Connected →
    ∃ R' : G.Walk b y, R'.IsPath ∧
      ∀ w ∈ R'.support, w ∈ compOf G (oc.H.verts : Set V) y ∧ w ≠ v0 ∧ (w ∈ B → w = b)

/-- Helper: `compOf G H.verts y \ {v}` induces a graph isomorphic to `(G.induce C).induce {u | u.1 ≠ v}`. -/
lemma connected_sdiff_singleton_iff {V : Type} {G : SimpleGraph V} {C : Set V} {v : V} (hv : v ∈ C) :
    (G.induce (C \ {v})).Connected ↔ ((G.induce C).induce {u : C | u ≠ ⟨v, hv⟩}).Connected := by
  let e : G.induce (C \ {v}) ≃g (G.induce C).induce {u : C | u ≠ ⟨v, hv⟩} :=
    ⟨⟨fun u => ⟨⟨u.1, u.2.1⟩, fun h => u.2.2 (congrArg Subtype.val h)⟩,
      fun u => ⟨u.1.1, u.1.2, fun h => u.2 (Subtype.ext h)⟩,
      fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact ⟨fun h => h.map e.toHom e.surjective, fun h => h.map e.symm.toHom e.symm.surjective⟩

/-- Constructor (B1): if `G.induce C` is 2-connected and `C ≠ {y}`, then `(C, y, z)` is feasible. -/
lemma feasibleBlock_of_twoConn {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (hxy : x ≠ y) (hnyz : ¬ G.Adj y z) (hG : twoConn G)
    (oc : OptimalCore G x y z) (hC_ne : compOf G (oc.H.verts : Set V) y ≠ {y})
    (hC2c : twoConn (G.induce (compOf G (oc.H.verts : Set V) y))) :
    ∃ fb : FeasibleBlock G oc, fb.B = compOf G (oc.H.verts : Set V) y ∧ fb.b = y ∧ fb.z' = z := by
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have hC_ge3 : ∃ v ∈ C, v ≠ y ∧ v ≠ z := by
    have hex : ∃ u ∈ C, u ≠ y := by
      by_contra hall; push Not at hall
      exact hC_ne (Set.Subset.antisymm (fun u hu => Set.mem_singleton_iff.mpr (hall u hu))
        (Set.singleton_subset_iff.mpr hyC))
    obtain ⟨u, huC, huy⟩ := hex
    by_cases huz : u = z
    · subst huz
      obtain ⟨q⟩ := (hC2c.1) ⟨y, hyC⟩ ⟨u, huC⟩
      have hyu : y ≠ u := huy.symm
      cases q with
      | nil => exact (hyu rfl).elim
      | @cons _ w _ hadj _ =>
        have hwy : w.1 ≠ y := (G.ne_of_adj hadj).symm
        have hwu : w.1 ≠ u := fun h => hnyz (by change G.Adj y w.1 at hadj; rwa [h] at hadj)
        exact ⟨w.1, w.2, hwy, hwu⟩
    · exact ⟨u, huC, huy, huz⟩
  have hnotFlat : oc.isFlat = false := by
    cases hf : oc.isFlat
    · rfl
    · obtain ⟨_, _, _, _, _, _, _, ht0C, _⟩ := oc.hFlat hf
      exact (oc.t0_cut_of_flat hxy hf ((connected_sdiff_singleton_iff ht0C).mpr
        (hC2c.2 ⟨oc.t0, ht0C⟩))).elim
  have hEsc : ∃ v ∈ C, v ≠ y ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h := by
    obtain ⟨v0, hv0C, hv0y, _⟩ := hC_ge3
    obtain ⟨p⟩ := (hG.2 y) ⟨v0, hv0y⟩ ⟨x, hxy⟩
    have find : ∀ {a b : {t : V | t ≠ y}} (ha : a.1 ∈ C) (hb : b.1 ∈ (H.verts : Set V))
        (q : (G.induce {t : V | t ≠ y}).Walk a b),
        ∃ v ∈ C, v ≠ y ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h := by
      intro a b ha hb q
      induction q with
      | nil => exact (Set.disjoint_left.mp compOf_disjoint ha hb).elim
      | @cons a d _ hadj qrest ih =>
        rcases compOf_closed ha hadj with hdC | hdH
        · exact ih hdC hb
        · exact ⟨a.1, ha, a.2, d.1, hdH, hadj⟩
    exact find hv0C hxH p
  exact ⟨{
    B := C, b := y, z' := z
    hB_sub := Set.Subset.rfl, hb_mem := hyC, hB_2c := hC2c, hB_good := hC_ge3
    hB_no_yz := fun v _ hvy hvz => ⟨hvy, hvz, by rw [oc.ht0_notFlat hnotFlat]; exact hvy⟩
    hB_closed := fun v hv _ _ w hadj => compOf_closed hv hadj
    hb_cut_or_y := Or.inl rfl
    R := Walk.nil, hR_path := Walk.IsPath.nil
    hR_sub := fun w hw => by
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact ⟨by rw [hw]; exact hyC, fun _ => hw⟩
    hEscape := Or.inl hEsc
    hR_avoid_noncut := fun v0 hv0C hv0notC => (hv0notC hv0C).elim
  }, rfl, rfl, rfl⟩

/-- Constructor (B2)(ii): an end-block `B` of `C` with cut-vertex `b'` avoiding `y, z` on `B \ {b'}`. -/
lemma feasibleBlock_of_endBlock {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (hxy : x ≠ y) (hG : twoConn G) (oc : OptimalCore G x y z)
    {b' : compOf G (oc.H.verts : Set V) y} {B0 : Set (compOf G (oc.H.verts : Set V) y)}
    (hb' : b' ∈ B0) (hB0ne : (B0 \ {b'}).Nonempty)
    (hB02c : twoConn ((G.induce (compOf G (oc.H.verts : Set V) y)).induce B0))
    (hB0closed : ∀ u ∈ B0, u ≠ b' → ∀ w, (G.induce (compOf G (oc.H.verts : Set V) y)).Adj u w → w ∈ B0)
    (hB0noyz : ∀ u ∈ B0, u ≠ b' → u.1 ≠ y ∧ u.1 ≠ z) :
    ∃ fb : FeasibleBlock G oc, fb.B = Subtype.val '' B0 ∧ fb.b = b'.1 ∧ fb.z' = z := by
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  have hCconn : (G.induce C).Connected := compOf_connected (by simpa using H.hy_notMem_verts hxy)
  let B : Set V := Subtype.val '' B0
  have hB_sub : B ⊆ C := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hb'_mem : b'.1 ∈ B := ⟨b', hb', rfl⟩
  have hB_2c : twoConn (G.induce B) := by
    let e : (G.induce C).induce B0 ≃g G.induce B :=
      ⟨⟨fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩,
        fun u => ⟨⟨u.1, hB_sub u.2⟩, by
          rcases u.2 with ⟨w, hw, heq⟩
          have : w = ⟨u.1, hB_sub u.2⟩ := Subtype.ext heq
          exact this ▸ hw⟩,
        fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    exact hB02c.iso e
  have hB_closed : ∀ v ∈ B, v ≠ b'.1 → ∀ w, G.Adj v w → w ∈ B ∨ w ∈ (H.verts : Set V) := by
    rintro v ⟨u, huB0, rfl⟩ hub' w hadj
    rcases compOf_closed u.2 hadj with hwC | hwH
    · exact Or.inl ⟨⟨w, hwC⟩, hB0closed u huB0 (fun h => hub' (congrArg Subtype.val h)) ⟨w, hwC⟩ hadj, rfl⟩
    · exact Or.inr hwH
  have hB_good : ∃ v ∈ B, v ≠ b'.1 ∧ v ≠ z := by
    obtain ⟨u, huB0, hub'⟩ := hB0ne
    have hne : u.1 ≠ b'.1 := fun h => hub' (Subtype.ext h)
    exact ⟨u.1, ⟨u, huB0, rfl⟩, hne, (hB0noyz u huB0 hub').2⟩
  have hB_no_yz : ∀ v ∈ B, v ≠ b'.1 → v ≠ z → v ≠ y ∧ v ≠ z ∧ v ≠ oc.t0 := by
    rintro v ⟨u, huB0, rfl⟩ hub' huz
    have hub'0 : u ≠ b' := fun h => hub' (congrArg Subtype.val h)
    refine ⟨(hB0noyz u huB0 hub'0).1, huz, ?_⟩
    cases hf : oc.isFlat
    · rw [oc.ht0_notFlat hf]; exact (hB0noyz u huB0 hub'0).1
    · intro heq
      have hnc : ((G.induce C).induce {t : C | t ≠ u}).Connected :=
        endBlock_noncut hCconn hb' hB02c hB0closed huB0 hub'0
      have hnc' : (G.induce (C \ {u.1})).Connected := (connected_sdiff_singleton_iff u.2).mpr hnc
      rw [heq] at hnc'
      exact oc.t0_cut_of_flat hxy hf hnc'
  have hb_cut_or_y : b'.1 = y ∨ ¬ (G.induce (C \ {b'.1})).Connected := by
    by_cases hby : b'.1 = y
    · exact Or.inl hby
    · refine Or.inr fun hconn => ?_
      obtain ⟨u0, hu0B0, hu0b'⟩ := hB0ne
      have hy_notB : y ∉ B := by
        rintro ⟨w, hwB0, hwy⟩
        by_cases hwb' : w = b'
        · exact hby (hwb' ▸ hwy)
        · exact (hB0noyz w hwB0 hwb').1 hwy
      obtain ⟨p⟩ := hconn ⟨u0.1, u0.2, fun h => hu0b' (Subtype.ext h)⟩ ⟨y, hyC, fun h => hby h.symm⟩
      have hstay : ∀ {a d : (C \ {b'.1} : Set V)} (q : (G.induce (C \ {b'.1})).Walk a d),
          a.1 ∈ B → d.1 ∈ B := by
        intro a d q haB
        induction q with
        | nil => exact haB
        | @cons a e _ hadj _ ih =>
          apply ih
          rcases hB_closed a.1 haB a.2.2 e.1 hadj with heB | heH
          · exact heB
          · exact (Set.disjoint_left.mp compOf_disjoint e.2.1 heH).elim
      exact hy_notB (hstay p ⟨u0, hu0B0, rfl⟩)
  have hpath_out : ∀ {q : G.Walk b'.1 y}, q.IsPath → (∀ w ∈ q.support, w ∈ C) →
      ∀ w ∈ q.support, w ∈ B → w = b'.1 := by
    intro q hqp hqC
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwq, hwB, hwb'⟩ := hnot
    have hy_notin : y ∉ B \ {b'.1} := by
      rintro ⟨⟨u, huB0, hwy⟩, hyb'⟩
      exact (hB0noyz u huB0 (fun h => hyb' (hwy.symm.trans (congrArg Subtype.val h)))).1 hwy
    let q2 := q.dropUntil w hwq
    have hb'_notq2 : b'.1 ∉ q2.support := by
      have hsp : q.support = (q.takeUntil w hwq).support ++ q2.support.tail := by
        have := Walk.support_append (q.takeUntil w hwq) q2
        rwa [Walk.take_spec q hwq] at this
      have hnodup := hqp.support_nodup
      rw [hsp] at hnodup
      have hnot_tail : b'.1 ∉ q2.support.tail := fun hmem =>
        (List.nodup_append.mp hnodup).2.2 b'.1 (Walk.start_mem_support _) b'.1 hmem rfl
      intro hmem
      cases hq2 : q2.support with
      | nil => exact Walk.support_ne_nil _ hq2
      | cons hd tl =>
        rw [hq2, List.mem_cons] at hmem
        rcases hmem with hhd | htl
        · have hhd_eq : hd = w := by
            have := Walk.head_support q2
            simp [hq2] at this; exact this
          exact hwb' (hhd_eq.symm.trans hhd.symm)
        · exact hnot_tail (by rw [hq2]; exact htl)
    have hstay : ∀ {a d : V} (p : G.Walk a d), (∀ u ∈ p.support, u ∈ C) →
        a ∈ B → b'.1 ∉ p.support → d ∈ B \ {b'.1} := by
      intro a d p hpC haB hnb'
      induction p with
      | @nil a => exact ⟨haB, fun h => hnb' (by rw [Set.mem_singleton_iff.mp h]; exact Walk.start_mem_support _)⟩
      | @cons a e _ hadj prest ih =>
        have hab' : a ≠ b'.1 := fun h => hnb' (by simp [h])
        have heC : e ∈ C := hpC e (by simp)
        have heB : e ∈ B := by
          rcases hB_closed a haB hab' e hadj with h1 | h2
          · exact h1
          · exact (Set.disjoint_left.mp compOf_disjoint heC h2).elim
        exact ih (fun u hu => hpC u (by simp [hu])) heB (fun h => hnb' (by simp [h]))
    exact hy_notin (hstay q2 (fun u hu => hqC u (Walk.support_dropUntil_subset_support q hwq hu)) hwB hb'_notq2)
  obtain ⟨q0⟩ := hCconn b' ⟨y, hyC⟩
  let R := q0.toPath.1.map (Embedding.induce (G := G) C).toHom
  have hRp : R.IsPath := q0.toPath.2.map (Embedding.induce (G := G) C).injective
  have hRC : ∀ w ∈ R.support, w ∈ C := fun w hw => by
    rw [Walk.support_map, List.mem_map] at hw; obtain ⟨u, _, rfl⟩ := hw; exact u.2
  have hRsub : ∀ w ∈ R.support, w ∈ C ∧ (w ∈ B → w = b'.1) :=
    fun w hw => ⟨hRC w hw, hpath_out hRp hRC w hw⟩
  have hEsc : ∃ v ∈ B, v ≠ b'.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h := by
    obtain ⟨v0, hv0B, hv0b', _⟩ := hB_good
    have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
    have hxb' : x ≠ b'.1 := fun h => Set.disjoint_left.mp compOf_disjoint b'.2 (h ▸ hxH)
    obtain ⟨p⟩ := (hG.2 b'.1) ⟨v0, hv0b'⟩ ⟨x, hxb'⟩
    have find : ∀ {a d : {t : V | t ≠ b'.1}} (ha : a.1 ∈ B) (hd : d.1 ∈ (H.verts : Set V))
        (q : (G.induce {t : V | t ≠ b'.1}).Walk a d),
        ∃ v ∈ B, v ≠ b'.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h := by
      intro a d ha hd q
      induction q with
      | nil => exact (Set.disjoint_left.mp compOf_disjoint (hB_sub ha) hd).elim
      | @cons a e _ hadj qrest ih =>
        rcases hB_closed a.1 ha a.2 e.1 hadj with heB | heH
        · exact ih heB hd
        · exact ⟨a.1, ha, a.2, e.1, heH, hadj⟩
    exact find hv0B hxH p
  exact ⟨{
    B := B, b := b'.1, z' := z
    hB_sub := hB_sub, hb_mem := hb'_mem, hB_2c := hB_2c
    hB_good := hB_good, hB_no_yz := hB_no_yz
    hB_closed := fun v hv hvb' _ w hadj => hB_closed v hv hvb' w hadj
    hb_cut_or_y := hb_cut_or_y
    R := R, hR_path := hRp, hR_sub := hRsub
    hEscape := Or.inl hEsc
    hR_avoid_noncut := fun v0 hv0C hv0notB hv0y hconn => by
      have hb'v0 : b'.1 ≠ v0 := fun h => hv0notB (h ▸ hb'_mem)
      obtain ⟨q0⟩ := hconn ⟨b'.1, b'.2, hb'v0⟩ ⟨y, hyC, hv0y.symm⟩
      let emb := Embedding.induce (G := G) (C \ {v0})
      let R' := q0.toPath.1.map emb.toHom
      have hR'p : R'.IsPath := q0.toPath.2.map emb.injective
      have hR'C : ∀ w ∈ (q0.toPath.1.map emb.toHom).support, w ∈ C ∧ w ≠ v0 := fun w hw => by
        rw [Walk.support_map, List.mem_map] at hw; obtain ⟨u, _, rfl⟩ := hw; exact u.2
      exact ⟨R', hR'p, fun w hw => ⟨(hR'C w hw).1, (hR'C w hw).2,
        hpath_out hR'p (fun u hu => (hR'C u hu).1) w hw⟩⟩
  }, rfl, rfl, rfl⟩

/-- Constructor (B2)/(B3) from a `BlockChain` of `(G.induce C, z, y)`:
every block `ch.B p` of order `≥ 3` gives a `FeasibleBlock` with `b = ch.c (p+1), z' = ch.c p`. -/
lemma BlockChain.toFeasibleBlock {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y z : V} (hxy : x ≠ y) (hG : twoConn G) (oc : OptimalCore G x y z)
    (hzC : z ∈ compOf G (oc.H.verts : Set V) y)
    (ch : BlockChain (G.induce (compOf G (oc.H.verts : Set V) y))
      ⟨z, hzC⟩ ⟨y, mem_compOf_self (by simpa using oc.H.hy_notMem_verts hxy)⟩)
    (p : Fin ch.len) (hge3 : 3 ≤ (ch.B p).ncard) :
    ∃ fb : FeasibleBlock G oc, fb.B = Subtype.val '' (ch.B p) ∧
      fb.b = (ch.c ⟨p.1 + 1, by omega⟩).1 ∧ fb.z' = (ch.c ⟨p.1, by omega⟩).1 := by
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  let B : Set V := Subtype.val '' (ch.B p)
  let bC : C := ch.c ⟨p.1 + 1, by omega⟩
  let z'C : C := ch.c ⟨p.1, by omega⟩
  have hB_sub : B ⊆ C := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hb_mem : bC.1 ∈ B := ⟨bC, ch.hmem_right p, rfl⟩
  have hz'_mem : z'C.1 ∈ B := ⟨z'C, ch.hmem_left p, rfl⟩
  have hbz'_ne : z'C.1 ≠ bC.1 := fun h => ch.hne_ends p (Subtype.ext h)
  have hB_2c : twoConn (G.induce B) := by
    let e : (G.induce C).induce (ch.B p) ≃g G.induce B :=
      ⟨⟨fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩,
        fun u => ⟨⟨u.1, hB_sub u.2⟩, by
          rcases u.2 with ⟨w, hw, heq⟩
          have : w = ⟨u.1, hB_sub u.2⟩ := Subtype.ext heq
          exact this ▸ hw⟩,
        fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    exact (ch.htwoConn p).iso e
  have hB_good : ∃ v ∈ B, v ≠ bC.1 ∧ v ≠ z'C.1 := by
    have hcard : 3 ≤ B.ncard := by
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
    have hss : ¬ B ⊆ {bC.1, z'C.1} := by
      intro hsub
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 : ({bC.1, z'C.1} : Set V).ncard ≤ 2 := by
        exact (Set.ncard_insert_le _ _).trans (by simp)
      omega
    rw [Set.not_subset] at hss
    obtain ⟨v, hvB, hvnot⟩ := hss
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvnot
    exact ⟨v, hvB, hvnot.1, hvnot.2⟩
  have hB_no_yz : ∀ v ∈ B, v ≠ bC.1 → v ≠ z'C.1 → v ≠ y ∧ v ≠ z ∧ v ≠ oc.t0 := by
    rintro v ⟨u, huB, rfl⟩ hub huz'
    have huL : u ≠ z'C := fun h => huz' (congrArg Subtype.val h)
    have huR : u ≠ bC := fun h => hub (congrArg Subtype.val h)
    have huy : u.1 ≠ y := by
      intro heq
      have hu_eq : u = ⟨y, hyC⟩ := Subtype.ext heq
      by_cases hplast : p.1 + 1 = ch.len
      · apply huR
        have hcl := ch.hclast
        have h1 : bC = ch.c ⟨ch.len, by omega⟩ := congrArg ch.c (Fin.ext hplast)
        exact hu_eq.trans (hcl.symm.trans h1.symm)
      · have hylast : u ∈ ch.B ⟨ch.len - 1, by omega⟩ := by
          have h := ch.hmem_right ⟨ch.len - 1, by omega⟩
          have hidx : (⟨ch.len - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = ⟨ch.len, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, ch.hclast] at h
          exact hu_eq.symm ▸ h
        obtain ⟨_, h2⟩ := ch.hinter p ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) u huB hylast
        exact huR h2
    have huz : u.1 ≠ z := by
      intro heq
      have hu_eq : u = ⟨z, hzC⟩ := Subtype.ext heq
      by_cases hp0 : p.1 = 0
      · apply huL
        have hc0 := ch.hc0
        have h1 : z'C = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext hp0)
        exact hu_eq.trans (hc0.symm.trans h1.symm)
      · have hzfirst : u ∈ ch.B ⟨0, by omega⟩ := by
          have h := ch.hmem_left ⟨0, by omega⟩
          rw [ch.hc0] at h
          exact hu_eq.symm ▸ h
        obtain ⟨h1, h2⟩ := ch.hinter ⟨0, by omega⟩ p (by dsimp only; omega) u hzfirst huB
        exact huL (by rw [h2]; dsimp only [z'C]; congr 1; exact Fin.ext (by dsimp only at h1 ⊢; omega))
    refine ⟨huy, huz, ?_⟩
    cases hf : oc.isFlat
    · rw [oc.ht0_notFlat hf]; exact huy
    · intro heq
      have hnc : ((G.induce C).induce {t : C | t ≠ u}).Connected :=
        ch.noncut_of_mem_interior p huB huL huR
      have hnc' : (G.induce (C \ {u.1})).Connected := (connected_sdiff_singleton_iff u.2).mpr hnc
      rw [heq] at hnc'
      exact oc.t0_cut_of_flat hxy hf hnc'
  have hB_closed : ∀ v ∈ B, v ≠ bC.1 → v ≠ z'C.1 → ∀ w, G.Adj v w → w ∈ B ∨ w ∈ (H.verts : Set V) := by
    rintro v ⟨u, huB, rfl⟩ hub huz' w hadj
    rcases compOf_closed u.2 hadj with hwC | hwH
    · obtain ⟨i, hui, hwi⟩ := ch.hedges u ⟨w, hwC⟩ hadj
      rcases lt_trichotomy i.1 p.1 with hlt | heq | hgt
      · obtain ⟨h1, h2⟩ := ch.hinter i p hlt u hui huB
        exact (huz' (by rw [h2]; dsimp only [z'C]; congr 2; exact Fin.ext (by dsimp only; omega))).elim
      · have hip : i = p := Fin.ext heq
        exact Or.inl ⟨⟨w, hwC⟩, hip ▸ hwi, rfl⟩
      · obtain ⟨_, h2⟩ := ch.hinter p i hgt u huB hui
        exact (hub (by rw [h2])).elim
    · exact Or.inr hwH
  have hb_cut_or_y : bC.1 = y ∨ ¬ (G.induce (C \ {bC.1})).Connected := by
    by_cases hplast : p.1 + 1 = ch.len
    · refine Or.inl ?_
      have hcl := ch.hclast
      have h1 : bC = ch.c ⟨ch.len, by omega⟩ := congrArg ch.c (Fin.ext hplast)
      exact congrArg Subtype.val (h1.trans hcl)
    · refine Or.inr fun hconn => ?_
      have hconn' := (connected_sdiff_singleton_iff bC.2).mp hconn
      exact ch.cut_of_mem_internal (j := p.1 + 1) (by omega) (by omega) hconn'
  obtain ⟨R0, hR0p, hR0supp, _⟩ := ch.exists_suffix_path_avoiding p none (fun _ h => by cases h)
  let embC := Embedding.induce (G := G) C
  let R : G.Walk bC.1 y := R0.map embC.toHom
  have hRp : R.IsPath := hR0p.map embC.injective
  have hRsupp_C : ∀ w ∈ R.support, ∃ u ∈ R0.support, u.1 = w := by
    intro w hw; change w ∈ (R0.map embC.toHom).support at hw
    rw [Walk.support_map, List.mem_map] at hw; exact hw
  have hR_sub : ∀ w ∈ R.support, w ∈ C ∧ (w ∈ B → w = bC.1) := by
    intro w hw
    obtain ⟨u, huR0, rfl⟩ := hRsupp_C w hw
    refine ⟨u.2, ?_⟩
    rintro ⟨u', hu'B, heq⟩
    have huu' : u = u' := Subtype.ext heq.symm
    subst huu'
    rcases hR0supp u huR0 with ⟨i, hip, hui⟩ | hu_eq
    · exact congrArg Subtype.val (ch.hinter p i hip u hu'B hui).2
    · exact congrArg Subtype.val hu_eq
  have hEscape : (∃ v ∈ B, v ≠ bC.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h) ∨
      (z'C.1 ∈ B ∧ z'C.1 ≠ bC.1 ∧ ∃ Q : G.Walk x z'C.1, Q.IsPath ∧
        ∀ w ∈ Q.support, (w ∈ (H.verts : Set V) ∨ w ∈ C) ∧ (w ∈ B → w = z'C.1) ∧ w ∉ R.support) := by
    by_cases hdir : ∃ v ∈ B, v ≠ bC.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj v h
    · exact Or.inl hdir
    · refine Or.inr ⟨hz'_mem, hbz'_ne, ?_⟩
      let LeftC : Set C := {u : C | ∃ i : Fin ch.len, i.1 < p.1 ∧ u ∈ ch.B i}
      let LeftV : Set V := Subtype.val '' LeftC
      let SL : Set V := LeftV ∪ (B \ {bC.1})
      have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
      have hxb : x ≠ bC.1 := fun h => Set.disjoint_left.mp compOf_disjoint bC.2 (h ▸ hxH)
      have hz'SL : z'C.1 ∈ SL := Or.inr ⟨hz'_mem, hbz'_ne⟩
      obtain ⟨qG⟩ := (hG.2 bC.1) ⟨z'C.1, hbz'_ne⟩ ⟨x, hxb⟩
      have hSL_closed : ∀ a ∈ SL, a ≠ bC.1 → ∀ d, d ≠ bC.1 → G.Adj a d → d ∈ SL ∨ d ∈ (H.verts : Set V) := by
        intro a ha hab d hdb hadj
        have haC : a ∈ C := by
          rcases ha with ⟨u, _, rfl⟩ | ⟨haB, _⟩
          · exact u.2
          · exact hB_sub haB
        rcases compOf_closed haC hadj with hdC | hdH
        · refine Or.inl ?_
          obtain ⟨k, hak, hdk⟩ := ch.hedges ⟨a, haC⟩ ⟨d, hdC⟩ hadj
          by_cases hkp : k.1 < p.1
          · exact Or.inl ⟨⟨d, hdC⟩, ⟨k, hkp, hdk⟩, rfl⟩
          · by_cases hkeq : k = p
            · exact Or.inr ⟨⟨⟨d, hdC⟩, hkeq ▸ hdk, rfl⟩, hdb⟩
            · have hpk : p.1 < k.1 := by omega
              rcases ha with ⟨u, ⟨i, hip, hui⟩, rfl⟩ | ⟨⟨u, huB, rfl⟩, _⟩
              · have hik : i.1 < k.1 := by omega
                obtain ⟨h1, _⟩ := ch.hinter i k hik u hui hak
                omega
              · obtain ⟨_, h2⟩ := ch.hinter p k hpk u huB hak
                exact (hab (congrArg Subtype.val h2)).elim
        · exact Or.inr hdH
      have hSL_edge : ∃ a ∈ SL, a ≠ bC.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj a h := by
        have find : ∀ {a d : {t : V | t ≠ bC.1}} (ha : a.1 ∈ SL) (hd : d.1 ∈ (H.verts : Set V))
            (q : (G.induce {t : V | t ≠ bC.1}).Walk a d),
            ∃ u ∈ SL, u ≠ bC.1 ∧ ∃ h ∈ (H.verts : Set V), G.Adj u h := by
          intro a d ha hd q
          induction q with
          | @nil a =>
            have haC : a.1 ∈ C := by
              rcases ha with ⟨u, _, hu⟩ | ⟨hB, _⟩
              · exact hu ▸ u.2
              · exact hB_sub hB
            exact (Set.disjoint_left.mp compOf_disjoint haC hd).elim
          | @cons a e _ hadj qrest ih =>
            rcases hSL_closed a.1 ha a.2 e.1 e.2 hadj with heSL | heH
            · exact ih heSL hd
            · exact ⟨a.1, ha, a.2, e.1, heH, hadj⟩
        exact find hz'SL hxH qG
      obtain ⟨a, haSL, hab, h, hhH, hah⟩ := hSL_edge
      have haL : a ∈ LeftV := by
        rcases haSL with h1 | ⟨haB, _⟩
        · exact h1
        · exact (hdir ⟨a, haB, hab, h, hhH, hah⟩).elim
      obtain ⟨u0, ⟨i0, hi0p, hu0B⟩, rfl⟩ := haL
      have hp_pos : 0 < p.1 := by omega
      have hz'L : z'C ∈ LeftC := ⟨⟨p.1 - 1, by omega⟩, by dsimp only; omega, by
        have := ch.hmem_right ⟨p.1 - 1, by omega⟩
        convert this using 2; exact Fin.ext (by dsimp only; omega)⟩
      have hLeft_reach : (G.induce LeftV).Reachable ⟨u0.1, ⟨u0, ⟨i0, hi0p, hu0B⟩, rfl⟩⟩
          ⟨z'C.1, ⟨z'C, hz'L, rfl⟩⟩ := by
        have hstep : ∀ (k : ℕ) (hk : k < p.1) (w1 w2 : C) (hw1 : w1 ∈ ch.B ⟨k, by omega⟩)
            (hw2 : w2 ∈ ch.B ⟨k, by omega⟩),
            (G.induce LeftV).Reachable
              ⟨w1.1, ⟨w1, ⟨⟨k, by omega⟩, hk, hw1⟩, rfl⟩⟩
              ⟨w2.1, ⟨w2, ⟨⟨k, by omega⟩, hk, hw2⟩, rfl⟩⟩ := by
          intro k hk w1 w2 hw1 hw2
          obtain ⟨q⟩ := (ch.htwoConn ⟨k, by omega⟩).1 ⟨w1, hw1⟩ ⟨w2, hw2⟩
          let f : (G.induce C).induce (ch.B ⟨k, by omega⟩) →g G.induce LeftV :=
            ⟨fun t => ⟨t.1.1, ⟨t.1, ⟨⟨k, by omega⟩, hk, t.2⟩, rfl⟩⟩, fun hadj => hadj⟩
          exact Reachable.map f ⟨q⟩
        have htoRight : ∀ (d : ℕ) (hd : d < p.1) (w : C) (hw : w ∈ ch.B ⟨p.1 - 1 - d, by omega⟩),
            (G.induce LeftV).Reachable
              ⟨w.1, ⟨w, ⟨⟨p.1 - 1 - d, by omega⟩, by dsimp only; omega, hw⟩, rfl⟩⟩
              ⟨z'C.1, ⟨z'C, hz'L, rfl⟩⟩ := by
          intro d
          induction d with
          | zero =>
            intro hd w hw
            have hz'mem : z'C ∈ ch.B ⟨p.1 - 1 - 0, by omega⟩ := by
              have h := ch.hmem_right ⟨p.1 - 1 - 0, by omega⟩
              have h1 : ch.c ⟨p.1 - 1 - 0 + 1, by omega⟩ = z'C :=
                congrArg ch.c (Fin.ext (by dsimp only; omega))
              rwa [h1] at h
            exact hstep (p.1 - 1 - 0) (by omega) w z'C hw hz'mem
          | succ d ih =>
            intro hd w hw
            let mid := ch.c ⟨p.1 - 1 - d, by omega⟩
            have hmidL : mid ∈ ch.B ⟨p.1 - 1 - (d + 1), by omega⟩ := by
              have := ch.hmem_right ⟨p.1 - 1 - (d + 1), by omega⟩
              convert this using 2; exact Fin.ext (by dsimp only; omega)
            have hmidR : mid ∈ ch.B ⟨p.1 - 1 - d, by omega⟩ := ch.hmem_left ⟨p.1 - 1 - d, by omega⟩
            exact (hstep (p.1 - 1 - (d + 1)) (by omega) w mid hw hmidL).trans (ih (by omega) mid hmidR)
        have hd_eq : p.1 - 1 - (p.1 - 1 - i0.1) = i0.1 := by omega
        exact htoRight (p.1 - 1 - i0.1) (by omega) u0 (by convert hu0B using 2; exact Fin.ext hd_eq)
      obtain ⟨qL0⟩ := hLeft_reach
      let embL := Embedding.induce (G := G) LeftV
      let qL : G.Walk u0.1 z'C.1 := qL0.toPath.1.map embL.toHom
      have hqLp : qL.IsPath := qL0.toPath.2.map embL.injective
      have hqL_mem : ∀ w ∈ qL.support, w ∈ LeftV := fun w hw => by
        change w ∈ (qL0.toPath.1.map embL.toHom).support at hw
        rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
      obtain ⟨qH0⟩ := H.connected ⟨x, hxH⟩ ⟨h, hhH⟩
      let embH := Embedding.induce (G := G) (H.verts : Set V)
      let qH : G.Walk x h := qH0.toPath.1.map embH.toHom
      have hqHp : qH.IsPath := qH0.toPath.2.map embH.injective
      have hqH_mem : ∀ w ∈ qH.support, w ∈ (H.verts : Set V) := fun w hw => by
        change w ∈ (qH0.toPath.1.map embH.toHom).support at hw
        rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
      have hLeft_subC : LeftV ⊆ C := by rintro _ ⟨u, _, rfl⟩; exact u.2
      let qHQ : G.Walk h z'C.1 := Walk.cons hah.symm qL
      have hqHQp : qHQ.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun hhL => Set.disjoint_left.mp compOf_disjoint (hLeft_subC (hqL_mem h hhL)) hhH,
          hqLp.support_nodup⟩
      refine ⟨qH.append qHQ, Walk.isPath_append_of_inter hqHp hqHQp ?_, ?_⟩
      · intro w hwH hwHQ
        simp only [qHQ, Walk.support_cons, List.mem_cons] at hwHQ
        rcases hwHQ with rfl | hwL
        · rfl
        · exact (Set.disjoint_left.mp compOf_disjoint (hLeft_subC (hqL_mem w hwL)) (hqH_mem w hwH)).elim
      · intro w hw
        rw [Walk.support_append] at hw
        rcases List.mem_append.mp hw with hwH | hwHQ
        · have hwHV : w ∈ (H.verts : Set V) := hqH_mem w hwH
          exact ⟨Or.inl hwHV,
            fun hwB => (Set.disjoint_left.mp compOf_disjoint (hB_sub hwB) hwHV).elim,
            fun hwR => Set.disjoint_left.mp compOf_disjoint (hR_sub w hwR).1 hwHV⟩
        · simp only [qHQ, Walk.support_cons, List.tail_cons] at hwHQ
          obtain ⟨u, ⟨i, hip, hui⟩, rfl⟩ := hqL_mem w hwHQ
          refine ⟨Or.inr u.2, ?_, ?_⟩
          · rintro ⟨u', hu'B, heq⟩
            have huu' : u = u' := Subtype.ext heq.symm
            subst huu'
            obtain ⟨h1, h2⟩ := ch.hinter i p hip u hui hu'B
            exact congrArg Subtype.val (by rw [h2]; dsimp only [z'C]; congr 1; exact Fin.ext (by dsimp only; omega))
          · intro huR
            obtain ⟨u', hu'R0, heq⟩ := hRsupp_C u.1 huR
            have huu' : u = u' := Subtype.ext heq.symm
            subst huu'
            rcases hR0supp u hu'R0 with ⟨j, hpj, huj⟩ | hu_eq
            · obtain ⟨h1, _⟩ := ch.hinter i j (by omega) u hui huj
              omega
            · have huB : u ∈ ch.B p := hu_eq ▸ ch.hmem_right p
              obtain ⟨h1, h2⟩ := ch.hinter i p hip u hui huB
              have hcb : z'C = bC :=
                (congrArg ch.c (Fin.ext (by dsimp only; omega))).trans (h2.symm.trans hu_eq)
              exact hbz'_ne (congrArg Subtype.val hcb)
  exact ⟨{
    B := B, b := bC.1, z' := z'C.1
    hB_sub := hB_sub, hb_mem := hb_mem, hB_2c := hB_2c
    hB_good := hB_good, hB_no_yz := hB_no_yz, hB_closed := hB_closed
    hb_cut_or_y := hb_cut_or_y, R := R, hR_path := hRp, hR_sub := hR_sub
    hEscape := hEscape
    hR_avoid_noncut := fun v0 hv0C hv0notB hv0y hconn => by
      have hnc' := (connected_sdiff_singleton_iff hv0C).mp hconn
      have havoid : ∀ v1, some (⟨v0, hv0C⟩ : C) = some v1 →
          ∀ j : Fin (ch.len + 1), p.1 + 1 ≤ j.1 → ch.c j ≠ v1 := by
        intro v1 hv1 j hj hcj
        have hv1eq : (⟨v0, hv0C⟩ : C) = v1 := Option.some.inj hv1
        subst hv1eq
        by_cases hjlast : j.1 = ch.len
        · have h1 : ch.c j = ch.c ⟨ch.len, by omega⟩ := congrArg ch.c (Fin.ext hjlast)
          exact hv0y (congrArg Subtype.val (hcj.symm.trans (h1.trans ch.hclast)))
        · have hcut := ch.cut_of_mem_internal (j := j.1) (by omega) (by omega)
          have hset : {u : C | u ≠ ch.c ⟨j.1, by omega⟩} = {u : C | u ≠ ⟨v0, hv0C⟩} := by
            ext u; simp [hcj]
          exact hcut (hset ▸ hnc')
      obtain ⟨R0', hR0'p, hR0'supp, hR0'av⟩ := ch.exists_suffix_path_avoiding p (some ⟨v0, hv0C⟩) havoid
      let R' : G.Walk bC.1 y := R0'.map embC.toHom
      have hR'supp_C : ∀ w ∈ R'.support, ∃ u ∈ R0'.support, u.1 = w := by
        intro w hw; change w ∈ (R0'.map embC.toHom).support at hw
        rw [Walk.support_map, List.mem_map] at hw; exact hw
      refine ⟨R', hR0'p.map embC.injective, fun w hw => ?_⟩
      obtain ⟨u, huR0', rfl⟩ := hR'supp_C w hw
      refine ⟨u.2, fun hu_eq => ?_, ?_⟩
      · have hvu : (⟨v0, hv0C⟩ : C) = u := Subtype.ext hu_eq.symm
        exact hR0'av ⟨v0, hv0C⟩ rfl (hvu ▸ huR0')
      rintro ⟨u', hu'B, heq⟩
      have huu' : u = u' := Subtype.ext heq.symm
      subst huu'
      rcases hR0'supp u huR0' with ⟨i, hip, hui⟩ | hu_eq
      · exact congrArg Subtype.val (ch.hinter p i hip u hu'B hui).2
      · exact congrArg Subtype.val hu_eq
  }, rfl, rfl, rfl⟩

/-- Claim 11 helper: in a `BlockChain` of `(G.induce C, z, y)` of length `≥ 2`, some block has order `≥ 3`. -/
lemma claim11_blockChain_exists_ge3 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hzC : z ∈ compOf G (oc.H.verts : Set V) y) (hyz : y ≠ z)
    (ch : BlockChain (G.induce (compOf G (oc.H.verts : Set V) y))
      ⟨z, hzC⟩ ⟨y, mem_compOf_self (by simpa using oc.H.hy_notMem_verts hxy)⟩)
    (hlen2 : 2 ≤ ch.len) :
    ∃ p : Fin ch.len, 3 ≤ (ch.B p).ncard := by
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  by_contra hall
  push Not at hall
  have hB_eq : ∀ i : Fin ch.len, ch.B i = {ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} := by
    intro i
    have hsub : {ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} ⊆ ch.B i := by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ch.hmem_left i
      · exact ch.hmem_right i
    have h2 : ({ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} : Set C).ncard = 2 := by
      rw [Set.ncard_pair (ch.hne_ends i)]
    exact (Set.eq_of_subset_of_ncard_le hsub (by have := hall i; omega) (Set.toFinite _)).symm
  have hadj_c : ∀ i : Fin ch.len, G.Adj (ch.c ⟨i.1, by omega⟩).1 (ch.c ⟨i.1 + 1, by omega⟩).1 := by
    intro i
    obtain ⟨q⟩ := (ch.htwoConn i).1 ⟨ch.c ⟨i.1, by omega⟩, ch.hmem_left i⟩
      ⟨ch.c ⟨i.1 + 1, by omega⟩, ch.hmem_right i⟩
    have hstep : ∀ {u v : ch.B i} (p : ((G.induce C).induce (ch.B i)).Walk u v),
        u.1 = ch.c ⟨i.1, by omega⟩ → v.1 = ch.c ⟨i.1 + 1, by omega⟩ →
        G.Adj (ch.c ⟨i.1, by omega⟩).1 (ch.c ⟨i.1 + 1, by omega⟩).1 := by
      intro u v p hu hv
      cases p with
      | nil => exact (ch.hne_ends i (hu.symm.trans hv)).elim
      | @cons _ w _ hadj _ =>
        have hwB : w.1 ∈ ({ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} : Set C) := hB_eq i ▸ w.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwB
        have hu1 : u.1.1 = (ch.c ⟨i.1, by omega⟩).1 := congrArg Subtype.val hu
        change G.Adj u.1.1 w.1.1 at hadj
        rw [hu1] at hadj
        rcases hwB with h1 | h2
        · have hw1 : w.1.1 = (ch.c ⟨i.1, by omega⟩).1 := congrArg Subtype.val h1
          rw [hw1] at hadj
          exact (G.loopless.irrefl _ hadj).elim
        · have hw1 : w.1.1 = (ch.c ⟨i.1 + 1, by omega⟩).1 := congrArg Subtype.val h2
          rwa [hw1] at hadj
    exact hstep q rfl rfl
  have hc_inj : ∀ j1 j2 : Fin (ch.len + 1), j1.1 < j2.1 → ch.c j1 ≠ ch.c j2 := by
    intro j1 j2 hlt heq
    by_cases hj2 : j2.1 < ch.len
    · have h1 : ch.c j1 ∈ ch.B ⟨j1.1, by omega⟩ := ch.hmem_left ⟨j1.1, by omega⟩
      have h2 : ch.c j1 ∈ ch.B ⟨j2.1, hj2⟩ := heq ▸ ch.hmem_left ⟨j2.1, hj2⟩
      obtain ⟨_, hval⟩ := ch.hinter ⟨j1.1, by omega⟩ ⟨j2.1, hj2⟩ hlt _ h1 h2
      have : ch.c ⟨j1.1, by omega⟩ = ch.c ⟨j1.1 + 1, by omega⟩ := hval
      exact ch.hne_ends ⟨j1.1, by omega⟩ this
    · have hj2eq : j2.1 = ch.len := by omega
      by_cases h1last : j1.1 + 1 = ch.len
      · exact ch.hne_ends ⟨j1.1, by omega⟩ (by
          have h1 : (⟨j1.1, by omega⟩ : Fin (ch.len + 1)) = j1 := Fin.ext rfl
          have h2 : (⟨j1.1 + 1, by omega⟩ : Fin (ch.len + 1)) = j2 := Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact heq)
      · have h1 : ch.c j1 ∈ ch.B ⟨j1.1, by omega⟩ := ch.hmem_left ⟨j1.1, by omega⟩
        have h2 : ch.c j1 ∈ ch.B ⟨ch.len - 1, by omega⟩ := by
          have hr := ch.hmem_right ⟨ch.len - 1, by omega⟩
          have hidx : (⟨ch.len - 1 + 1, by omega⟩ : Fin (ch.len + 1)) = j2 := Fin.ext (by dsimp only; omega)
          rw [hidx, ← heq] at hr; exact hr
        obtain ⟨_, hval⟩ := ch.hinter ⟨j1.1, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) _ h1 h2
        exact ch.hne_ends ⟨j1.1, by omega⟩ hval
  let b_z := (ch.c ⟨1, by omega⟩).1
  let b_z' := (ch.c ⟨2, by omega⟩).1
  have hbzC : b_z ∈ C := (ch.c ⟨1, by omega⟩).2
  have hbz'C : b_z' ∈ C := (ch.c ⟨2, by omega⟩).2
  have hbz_z : b_z ≠ z := fun h => hc_inj ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)
    (Subtype.ext (by rw [ch.hc0]; exact h.symm))
  have hbz'_z : b_z' ≠ z := fun h => hc_inj ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
    (Subtype.ext (by rw [ch.hc0]; exact h.symm))
  have hbz'_bz : b_z' ≠ b_z := fun h => hc_inj ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp only; omega)
    (Subtype.ext h.symm)
  have hbz_y : b_z ≠ y := fun h => hc_inj ⟨1, by omega⟩ ⟨ch.len, by omega⟩ (by dsimp only; omega)
    (Subtype.ext (by rw [ch.hclast]; exact h))
  have hz0_mem : ⟨z, hzC⟩ ∈ ch.B ⟨0, by omega⟩ := by
    have h := ch.hmem_left ⟨0, by omega⟩; rwa [ch.hc0] at h
  have hNzC : G.neighborSet z ∩ C = {b_z} := by
    ext w; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzw, hwC⟩
      obtain ⟨i, hzi, hwi⟩ := ch.hedges ⟨z, hzC⟩ ⟨w, hwC⟩ hzw
      have hi0 : i = ⟨0, by omega⟩ := by
        by_contra hne
        have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        obtain ⟨_, hval⟩ := ch.hinter ⟨0, by omega⟩ i hpos ⟨z, hzC⟩ hz0_mem hzi
        exact hbz_z (congrArg Subtype.val hval).symm
      rw [hi0, hB_eq ⟨0, by omega⟩] at hwi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
      rcases hwi with h1 | h2
      · have h1' : w = (ch.c ⟨0, by omega⟩).1 := congrArg Subtype.val h1
        rw [ch.hc0] at h1'
        exact (G.ne_of_adj hzw h1'.symm).elim
      · exact congrArg Subtype.val h2
    · rintro rfl
      exact ⟨by have := hadj_c ⟨0, by omega⟩; rwa [ch.hc0] at this, hbzC⟩
  have hNbzC : G.neighborSet b_z ∩ C = {z, b_z'} := by
    ext w; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hbzw, hwC⟩
      obtain ⟨i, hbzi, hwi⟩ := ch.hedges (ch.c ⟨1, by omega⟩) ⟨w, hwC⟩ hbzw
      have hi01 : i.1 = 0 ∨ i.1 = 1 := by
        by_contra hnot; push Not at hnot
        have hgt : 1 < i.1 := by omega
        obtain ⟨_, hval⟩ := ch.hinter ⟨1, by omega⟩ i hgt (ch.c ⟨1, by omega⟩) (ch.hmem_left _) hbzi
        exact ch.hne_ends ⟨1, by omega⟩ hval
      rcases hi01 with hi0 | hi1
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hieq, hB_eq ⟨0, by omega⟩] at hwi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with h1 | h2
        · have h1' : w = (ch.c ⟨0, by omega⟩).1 := congrArg Subtype.val h1
          rw [ch.hc0] at h1'; exact Or.inl h1'
        · exact (G.ne_of_adj hbzw (congrArg Subtype.val h2).symm).elim
      · have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hieq, hB_eq ⟨1, by omega⟩] at hwi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with h1 | h2
        · exact (G.ne_of_adj hbzw (congrArg Subtype.val h1).symm).elim
        · exact Or.inr (congrArg Subtype.val h2)
    · rintro (rfl | rfl)
      · exact ⟨by have := (hadj_c ⟨0, by omega⟩).symm; rwa [ch.hc0] at this, hzC⟩
      · exact ⟨hadj_c ⟨1, by omega⟩, hbz'C⟩
  by_cases hlen_eq2 : ch.len = 2
  ·
    have hbz'_eq_y : b_z' = y := by
      have hcl := ch.hclast
      have h1 : ch.c ⟨2, by omega⟩ = ch.c ⟨ch.len, by omega⟩ := congrArg ch.c (Fin.ext hlen_eq2.symm)
      exact congrArg Subtype.val (h1.trans hcl)
    have hNbzC' : G.neighborSet b_z ∩ C = {z, y} := hbz'_eq_y ▸ hNbzC
    have hNyC : G.neighborSet y ∩ C = {b_z} := by
      ext w; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hyw, hwC⟩
        obtain ⟨i, hyi, hwi⟩ := ch.hedges ⟨y, hyC⟩ ⟨w, hwC⟩ hyw
        have hi1 : i = ⟨1, by omega⟩ := by
          by_contra hne
          have hi_ne1 : i.1 ≠ 1 := fun h => hne (Fin.ext h)
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; dsimp only; omega)
          rw [hi0, hB_eq ⟨0, by omega⟩] at hyi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyi
          rcases hyi with h1 | h2
          · have h1' : y = (ch.c ⟨0, by omega⟩).1 := congrArg Subtype.val h1
            rw [ch.hc0] at h1'; exact hyz h1'
          · exact hbz_y (congrArg Subtype.val h2).symm
        rw [hi1, hB_eq ⟨1, by omega⟩] at hwi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with h1 | h2
        · exact congrArg Subtype.val h1
        · have h2' : w = b_z' := congrArg Subtype.val h2
          exact (G.ne_of_adj hyw (hbz'_eq_y.symm.trans h2'.symm)).elim
      · rintro rfl
        exact ⟨by have := (hadj_c ⟨1, by omega⟩).symm; change G.Adj b_z' b_z at this; rwa [hbz'_eq_y] at this, hbzC⟩
    exact claim10_not_path3 ih hm hcard5 hxy hnxy hnxz hnyz hG hdeg hno hXY oc hzC hyz
      hbzC hbz_y hbz_z hNzC hNbzC' hNyC
  ·
    have hbz'_ne_y : b_z' ≠ y := fun h => hc_inj ⟨2, by omega⟩ ⟨ch.len, by omega⟩ (by dsimp only; omega)
      (Subtype.ext (by rw [ch.hclast]; exact h))
    have hdeg3 := (claim9_z_endblock ih hm hcard5 hxy hnxy hnxz hnyz hG hdeg hno oc hzC hyz
      hbzC hbz_y hbz_z hbz'C hbz'_z hbz'_bz hNzC hNbzC).2.2.2 hbz'_ne_y
    have hNbz'C : G.neighborSet b_z' ∩ C ⊆ {b_z, (ch.c ⟨3, by omega⟩).1} := by
      rintro w ⟨hbz'w, hwC⟩
      obtain ⟨i, hbi, hwi⟩ := ch.hedges (ch.c ⟨2, by omega⟩) ⟨w, hwC⟩ hbz'w
      have hi12 : i.1 = 1 ∨ i.1 = 2 := by
        by_contra hnot; push Not at hnot
        rcases lt_or_gt_of_ne (show i.1 ≠ 1 by omega) with hlt | hgt
        · obtain ⟨h1, _⟩ := ch.hinter i ⟨2, by omega⟩ (by dsimp only; omega) (ch.c ⟨2, by omega⟩) hbi (ch.hmem_left _)
          have h1' : 2 = i.1 + 1 := by dsimp only at h1; exact h1
          omega
        · have hgt2 : 2 < i.1 := by omega
          obtain ⟨_, hval⟩ := ch.hinter ⟨2, by omega⟩ i hgt2 (ch.c ⟨2, by omega⟩) (ch.hmem_left _) hbi
          exact ch.hne_ends ⟨2, by omega⟩ hval
      rcases hi12 with hi1 | hi2
      · have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hieq, hB_eq ⟨1, by omega⟩] at hwi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact (G.ne_of_adj hbz'w (congrArg Subtype.val h2).symm).elim
      · have hieq : i = ⟨2, by omega⟩ := Fin.ext hi2
        rw [hieq, hB_eq ⟨2, by omega⟩] at hwi
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with h1 | h2
        · exact (G.ne_of_adj hbz'w (congrArg Subtype.val h1).symm).elim
        · exact Or.inr (congrArg Subtype.val h2)
    have hle2 : (G.neighborSet b_z' ∩ C).ncard ≤ 2 :=
      (Set.ncard_le_ncard hNbz'C (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
    change 3 ≤ (G.neighborSet b_z' ∩ C).ncard at hdeg3
    omega

/-- Claim 11 (`claim:feasible`): In Case 2 (`C ≠ {y}`), there exists a `FeasibleBlock` of `C`. -/
lemma claim11_exists_feasibleBlock {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC_ne : compOf G (oc.H.verts : Set V) y ≠ {y}) :
    Nonempty (FeasibleBlock G oc) := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  have hCconn : (G.induce C).Connected := compOf_connected (by simpa using H.hy_notMem_verts hxy)
  have hCcard2 : 2 ≤ Fintype.card C := by
    have hex : ∃ u ∈ C, u ≠ y := by
      by_contra hall; push Not at hall
      exact hC_ne (Set.Subset.antisymm (fun u hu => Set.mem_singleton_iff.mpr (hall u hu))
        (Set.singleton_subset_iff.mpr hyC))
    obtain ⟨u, huC, huy⟩ := hex
    have h1 : ({⟨y, hyC⟩, ⟨u, huC⟩} : Finset C).card = 2 :=
      Finset.card_pair (fun h => huy (congrArg Subtype.val h).symm)
    exact h1 ▸ Finset.card_le_univ _
  let zOpt : Option C := if hzC : z ∈ C then some ⟨z, hzC⟩ else none
  rcases connected_trichotomy (G.induce C) hCconn hCcard2 ⟨y, hyC⟩ zOpt with
    h2c | ⟨b', B0, hb', hB0ne, hB02c, hB0closed, hB0noyz⟩ | ⟨z0, hzOpt, hz0y, hroot⟩
  · obtain ⟨fb, _⟩ := feasibleBlock_of_twoConn hxy hnyz hG oc hC_ne h2c; exact ⟨fb⟩
  · obtain ⟨fb, _⟩ := feasibleBlock_of_endBlock hxy hG oc hb' hB0ne hB02c hB0closed (fun u hu hub' => by
      obtain ⟨huy, huzOpt⟩ := hB0noyz u hu hub'
      refine ⟨fun h => huy (Subtype.ext h), fun h => ?_⟩
      have hzC : z ∈ C := h ▸ u.2
      have hzOpt_eq : zOpt = some ⟨z, hzC⟩ := by simp [zOpt, hzC]
      exact huzOpt ⟨z, hzC⟩ hzOpt_eq (Subtype.ext h))
    exact ⟨fb⟩
  · have hzC : z ∈ C := by
      by_cases h : z ∈ C
      · exact h
      · simp [zOpt, h] at hzOpt
    have hz0_eq : z0 = ⟨z, hzC⟩ := by
      simp [zOpt, hzC] at hzOpt; exact hzOpt.symm
    subst hz0_eq
    have hyz : y ≠ z := fun h => hz0y (Subtype.ext h.symm)
    obtain ⟨ch⟩ := exists_blockChain_of_rooted (Fintype.card C) (G.induce C)
      ⟨z, hzC⟩ ⟨y, hyC⟩ le_rfl hz0y hCconn hroot
    by_cases hlen1 : ch.len = 1
    · have hB0_univ : ch.B ⟨0, by omega⟩ = Set.univ := by
        ext u; simp only [Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := ch.hcover u
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        exact hi0 ▸ hi
      have hC2c : twoConn (G.induce C) := by
        let e : (G.induce C).induce (ch.B ⟨0, by omega⟩) ≃g G.induce C :=
          ⟨⟨fun u => u.1, fun u => ⟨u, by rw [hB0_univ]; trivial⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
        exact (ch.htwoConn ⟨0, by omega⟩).iso e
      obtain ⟨fb, _⟩ := feasibleBlock_of_twoConn hxy hnyz hG oc hC_ne hC2c; exact ⟨fb⟩
    · have hlen2 : 2 ≤ ch.len := by have := ch.hlen; omega
      obtain ⟨p, hge3⟩ := claim11_blockChain_exists_ge3 ih hm hcard5 hxy hnxy hnxz hnyz hG
        hdeg hno hXY oc hzC hyz ch hlen2
      obtain ⟨fb, _⟩ := BlockChain.toFeasibleBlock hxy hG oc hzC ch p hge3; exact ⟨fb⟩

/-- Helper: adding an edge preserves 2-connectivity. -/
lemma twoConn_addEdge_of_twoConn {V : Type} {G : SimpleGraph V} (hG : twoConn G) (a b : V) :
    twoConn (addEdge G a b) := by
  have hle : G ≤ addEdge G a b := fun _ _ h => Or.inl h
  refine ⟨hG.1.mono hle, fun w => (hG.2 w).mono fun _ _ h => Or.inl h⟩

/-- Claim 12 (`claim:subsetSbx`): For any feasible block `fb` of `C`,
(1) `N_G(B \ {b}) ∩ H.T = ∅`, and
(2) `2 ≤ (N_G(B \ {b}) ∩ (insert x H.S)).ncard`. -/
lemma claim12_subsetSbx {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (fb : FeasibleBlock G oc) :
    (∀ v ∈ fb.B, v ≠ fb.b → ∀ t ∈ oc.H.T, ¬ G.Adj v t) ∧
    2 ≤ ({u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}).ncard := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hHcard3 : 3 ≤ H.verts.card := H.three_le_card_verts
  have hC_plus_H : C.ncard + H.verts.card ≤ Fintype.card V := by
    have h := Set.ncard_union_eq (compOf_disjoint (G := G) (X := (H.verts : Set V)) (y := y))
      (Set.toFinite _) (Set.toFinite _)
    have hle : (C ∪ (H.verts : Set V)).ncard ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [h, Set.ncard_coe_finset] at hle; exact hle
  have hB_le_C : fb.B.ncard ≤ C.ncard := Set.ncard_le_ncard fb.hB_sub (Set.toFinite _)
  have hpart1 : ∀ v ∈ fb.B, v ≠ fb.b → ∀ t ∈ H.T, ¬ G.Adj v t := by
    intro v0 hv0B hv0b t0 ht0T hv0t0
    have hl_le : H.l ≤ m - 2 := (H.l_bounds hxy hG (by omega) hno).2 ⟨v0, fb.hB_sub hv0B, t0, ht0T, hv0t0⟩
    let U : Set V := {t : V | t ∈ H.T ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v t}
    have hU_disj : Disjoint fb.B U := by
      rw [Set.disjoint_left]
      intro w hwB hwU
      have hwH : w ∈ (oc.H.verts : Set V) := by simp [Core.verts, show w ∈ oc.H.T from hwU.1]
      exact Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) hwH
    let Bstar := contractSet G fb.B U
    let bS : fb.B := ⟨fb.b, fb.hb_mem⟩
    let zS : Option fb.B := if hz'B : fb.z' ∈ fb.B then some ⟨fb.z', hz'B⟩ else none
    have hBstar_2c : twoConn (addEdge Bstar none (some bS)) :=
      twoConn_addEdge_contractSet_of_twoConn fb.hB_2c
        (v := ⟨v0, hv0B⟩) (fun h => hv0b (congrArg Subtype.val h))
        ⟨t0, ⟨ht0T, v0, hv0B, hv0b, hv0t0⟩, hv0t0.symm⟩
    have hcard_lt : Fintype.card (Option fb.B) + Bstar.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
      have h1 : Fintype.card (Option fb.B) = fb.B.ncard + 1 := by
        rw [Fintype.card_option, ← Nat.card_eq_fintype_card]; rfl
      have h2 : Bstar.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_contractSet_le G fb.B U hU_disj
      omega
    obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
    have hvg_ne : (some ⟨vg, hvgB⟩ : Option fb.B) ≠ none ∧
        some ⟨vg, hvgB⟩ ≠ some bS ∧ some ⟨vg, hvgB⟩ ≠ zS := by
      refine ⟨by simp, fun h => hvgb (congrArg Subtype.val (Option.some.inj h)), fun h => ?_⟩
      by_cases hz'B : fb.z' ∈ fb.B <;> simp [zS, hz'B] at h
      exact hvgz' h
    have hBstar_deg : ∀ w : Option fb.B, w ≠ none → w ≠ some bS → w ≠ zS →
        (m - H.l) + 1 ≤ (Bstar.neighborSet w).ncard := by
      intro w hwn hwb hwz
      cases w with
      | none => exact (hwn rfl).elim
      | some u =>
        have hub : u.1 ≠ fb.b := fun h => hwb (congrArg some (Subtype.ext h))
        have huz' : u.1 ≠ fb.z' := by
          intro h
          have hz'B : fb.z' ∈ fb.B := h ▸ u.2
          apply hwz
          simp only [zS, hz'B, ↓reduceDIte]
          exact congrArg some (Subtype.ext h)
        obtain ⟨huy, huz, hut0⟩ := fb.hB_no_yz u.1 u.2 hub huz'
        have hux : u.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub u.2) (by simp [Core.verts, h])
        have hdeg_u : m + 1 ≤ (G.neighborSet u.1).ncard := hdeg u.1 hux huy huz
        have hsplit : (G.neighborSet u.1).ncard =
            (G.neighborSet u.1 ∩ fb.B).ncard + (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard := by
          have hsub : G.neighborSet u.1 ⊆ fb.B ∪ (H.verts : Set V) :=
            fun q hq => fb.hB_closed u.1 u.2 hub huz' q hq
          have hdisj : Disjoint (G.neighborSet u.1 ∩ fb.B) (G.neighborSet u.1 ∩ (H.verts : Set V)) :=
            (compOf_disjoint.mono_left fb.hB_sub).mono Set.inter_subset_right Set.inter_subset_right
          rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
        have hdeg_Bstar : (Bstar.neighborSet (some u)).ncard =
            (G.neighborSet u.1 ∩ fb.B).ncard + if (∃ t ∈ U, G.Adj t u.1) then 1 else 0 :=
          ncard_neighborSet_contractSet (G := G) (S := fb.B) (U := U) u
        have hu_notH : u.1 ∉ (oc.H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint (fb.hB_sub u.2)
        have hcl3 := claim3_deg_to_core oc hu_notH huy hut0
        change (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ H.l + 1 ∧
          ((G.neighborSet u.1 ∩ (H.verts : Set V)).ncard = H.l + 1 →
            (G.neighborSet u.1 ∩ (H.T : Set V)).Nonempty) at hcl3
        by_cases hUadj : ∃ t ∈ U, G.Adj t u.1
        · rw [if_pos hUadj] at hdeg_Bstar
          omega
        · rw [if_neg hUadj] at hdeg_Bstar
          have hle_l : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ H.l := by
            by_contra hgt
            have heq : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard = H.l + 1 := by omega
            obtain ⟨t, hut, htT⟩ := hcl3.2 heq
            exact hUadj ⟨t, ⟨htT, u.1, u.2, hub, hut⟩, hut.symm⟩
          omega
    obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih Bstar (m - H.l) none (some bS) zS hcard_lt (by omega)
      (by simp) ⟨some ⟨vg, hvgB⟩, hvg_ne.1, hvg_ne.2.1, hvg_ne.2.2⟩ hBstar_2c hBstar_deg
    obtain ⟨aQ, dQ, haQ, hdQ, _, _, _, hpathsT⟩ := H.paths_to_T
    have hadm : HasAdmPaths G x y ((m - H.l) + (H.l + 1) - 1) := by
      apply combine_semiAdmPaths (m - H.l) (H.l + 1) (aP + fb.R.length) dP aQ dQ
        (by omega) (by omega) (by omega) haQ hdP hdQ
      intro i hi
      obtain ⟨pB, hpBp, hpBlen⟩ := hpathsP i hi
      obtain ⟨t, qB, htU, hqBp, hqBlen, hqBmem⟩ := lift_contractSet_path hU_disj pB hpBp
      refine ⟨t, qB.append fb.R, Walk.isPath_append_of_inter hqBp fb.hR_path ?_, by simp [hqBlen, hpBlen]; omega, fun j hj => ?_⟩
      · intro w hwq hwR
        rcases hqBmem w hwq with hwt | hwB
        · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1
            (by rw [hwt]; simp [Core.verts, show t ∈ oc.H.T from htU.1])).elim
        · exact (fb.hR_sub w hwR).2 hwB
      · obtain ⟨qH, hqHp, hqHlen, hqHmem⟩ := hpathsT t htU.1 j hj
        refine ⟨qH, hqHp, hqHlen, fun w hwH hwQR => ?_⟩
        rw [Walk.support_append] at hwQR
        rcases List.mem_append.mp hwQR with hwqB | hwR
        · rcases hqBmem w hwqB with hwt | hwB
          · exact hwt
          · exact (Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) (hqHmem w hwH)).elim
        · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w (List.mem_of_mem_tail hwR)).1 (hqHmem w hwH)).elim
    obtain ⟨a, s, ha, hs, hlen⟩ := hadm
    exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩
  refine ⟨hpart1, ?_⟩
  let NS : Set V := {u : V | u ∈ insert x H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}
  by_contra hlt2
  change ¬ 2 ≤ NS.ncard at hlt2
  have hle1 : NS.ncard ≤ 1 := by omega
  by_cases hNSne : NS.Nonempty
  ·
    obtain ⟨v0, hv0NS⟩ := hNSne
    have hNS_eq : NS = {v0} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hv0NS) (by simpa using hle1)
        (Set.toFinite _)).symm
    obtain ⟨hv0xS, u0, hu0B, hu0b, hu0v0⟩ := hv0NS
    have hv0H : v0 ∈ (H.verts : Set V) := by
      rcases Finset.mem_insert.mp hv0xS with hv0x | hv0S
      · simp [Core.verts, hv0x]
      · simp [Core.verts, hv0S]
    have hv0notB : v0 ∉ fb.B := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub h) hv0H
    let B' : Set V := insert v0 fb.B
    let v0' : B' := ⟨v0, Set.mem_insert _ _⟩
    let b' : B' := ⟨fb.b, Set.mem_insert_of_mem _ fb.hb_mem⟩
    let z'B : B' := if hz'B : fb.z' ∈ fb.B then ⟨fb.z', Set.mem_insert_of_mem _ hz'B⟩ else v0'
    have hB'_2c : twoConn (addEdge (G.induce B') v0' b') := by
      let e : addVertex (G.induce fb.B) ({a : fb.B | G.Adj v0 a.1} ∪ {⟨fb.b, fb.hb_mem⟩}) ≃g
          addEdge (G.induce B') v0' b' :=
        ⟨⟨fun o => match o with | none => v0' | some a => ⟨a.1, Set.mem_insert_of_mem _ a.2⟩,
          fun a => if h : a.1 = v0 then none else some ⟨a.1, (Set.mem_insert_iff.mp a.2).resolve_left h⟩,
          fun o => by cases o with | none => simp [v0'] | some a => simp [show a.1 ≠ v0 from fun h => hv0notB (h ▸ a.2)],
          fun a => by by_cases h : a.1 = v0 <;> simp [h, v0', Subtype.ext_iff]⟩,
         by
           intro o1 o2
           cases o1 <;> cases o2
           · simp [addVertex, addEdge]
           · rename_i a
             have hav0 : a.1 ≠ v0 := fun h => hv0notB (h ▸ a.2)
             have hv0b : v0 ≠ fb.b := fun h => hv0notB (h ▸ fb.hb_mem)
             simp [addVertex, addEdge, v0', b', hav0, hv0b, Subtype.ext_iff, Or.comm]
           · rename_i a
             have hav0 : a.1 ≠ v0 := fun h => hv0notB (h ▸ a.2)
             have hv0b : v0 ≠ fb.b := fun h => hv0notB (h ▸ fb.hb_mem)
             simp [addVertex, addEdge, v0', b', hav0, hv0b, Subtype.ext_iff, G.adj_comm, Or.comm]
           · rename_i a1 a2
             have ha1 : a1.1 ≠ v0 := fun h => hv0notB (h ▸ a1.2)
             have ha2 : a2.1 ≠ v0 := fun h => hv0notB (h ▸ a2.2)
             simp [addVertex, addEdge, v0', ha1, ha2]⟩
      exact (twoConn_addVertex fb.hB_2c (u₁ := ⟨u0, hu0B⟩) (u₂ := ⟨fb.b, fb.hb_mem⟩)
        (fun h => hu0b (congrArg Subtype.val h)) (Or.inl hu0v0.symm) (Or.inr rfl)).iso e
    have hcard_lt : Fintype.card B' + (G.induce B').edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
      have h1 : Fintype.card B' = fb.B.ncard + 1 := by
        rw [← Nat.card_eq_fintype_card]
        change B'.ncard = fb.B.ncard + 1
        exact Set.ncard_insert_of_notMem hv0notB (Set.toFinite _)
      have h2 := ncard_edgeSet_induce_le G B'
      omega
    obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
    have hvg_ne : (⟨vg, Set.mem_insert_of_mem _ hvgB⟩ : B') ≠ v0' ∧
        (⟨vg, Set.mem_insert_of_mem _ hvgB⟩ : B') ≠ b' ∧
        (⟨vg, Set.mem_insert_of_mem _ hvgB⟩ : B') ≠ z'B := by
      refine ⟨fun h => hv0notB (by have h' : vg = v0 := congrArg Subtype.val h; rwa [← h']),
        fun h => hvgb (congrArg Subtype.val h), fun h => ?_⟩
      dsimp only [z'B] at h
      split_ifs at h with hz'B
      · exact hvgz' (congrArg Subtype.val h)
      · exact hv0notB (by have h' : vg = v0 := congrArg Subtype.val h; rwa [← h'])
    have hB'_deg : ∀ w : B', w ≠ v0' → w ≠ b' → w ≠ z'B → m + 1 ≤ ((G.induce B').neighborSet w).ncard := by
      intro w hwv hwb hwz
      have hwB : w.1 ∈ fb.B := (Set.mem_insert_iff.mp w.2).resolve_left (fun h => hwv (Subtype.ext h))
      have hwb1 : w.1 ≠ fb.b := fun h => hwb (Subtype.ext h)
      have hwz1 : w.1 ≠ fb.z' := by
        intro h
        have hz'B : fb.z' ∈ fb.B := h ▸ hwB
        apply hwz; simp only [z'B, hz'B, ↓reduceDIte]; exact Subtype.ext h
      obtain ⟨hwy, hwz_orig, _⟩ := fb.hB_no_yz w.1 hwB hwb1 hwz1
      have hwx : w.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) (by simp [Core.verts, h])
      have hsub : G.neighborSet w.1 ⊆ B' := by
        intro q hq
        rcases fb.hB_closed w.1 hwB hwb1 hwz1 q hq with hqB | hqH
        · exact Set.mem_insert_of_mem _ hqB
        · have hqH' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
          rcases hqH' with hqx | hqT | hqS
          · have hqNS : q ∈ NS := ⟨by simp [hqx], w.1, hwB, hwb1, hq⟩
            rw [hNS_eq] at hqNS; exact Set.mem_insert_iff.mpr (Or.inl hqNS)
          · exact (hpart1 w.1 hwB hwb1 q hqT hq).elim
          · have hqNS : q ∈ NS := ⟨Finset.mem_insert_of_mem hqS, w.1, hwB, hwb1, hq⟩
            rw [hNS_eq] at hqNS; exact Set.mem_insert_iff.mpr (Or.inl hqNS)
      have heq : ((G.induce B').neighborSet w).ncard = (G.neighborSet w.1).ncard :=
        Set.ncard_congr (fun q _ => q.1) (fun q hq => hq) (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, hsub hq⟩, hq, rfl⟩)
      rw [heq]; exact hdeg w.1 hwx hwy hwz_orig
    obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih (G.induce B') m v0' b' z'B hcard_lt (by omega)
      (fun h => hv0notB (by have h' : v0 = fb.b := congrArg Subtype.val h; rw [h']; exact fb.hb_mem))
      ⟨⟨vg, Set.mem_insert_of_mem _ hvgB⟩, hvg_ne.1, hvg_ne.2.1, hvg_ne.2.2⟩ hB'_2c hB'_deg
    obtain ⟨qH0⟩ := H.connected ⟨x, by simp [Core.verts]⟩ ⟨v0, hv0H⟩
    let embH := Embedding.induce (G := G) (H.verts : Set V)
    let Q : G.Walk x v0 := qH0.toPath.1.map embH.toHom
    have hQp : Q.IsPath := qH0.toPath.2.map embH.injective
    have hQmem : ∀ w ∈ Q.support, w ∈ (H.verts : Set V) := fun w hw => by
      change w ∈ (qH0.toPath.1.map embH.toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
    refine hno ⟨Q.length + aP + fb.R.length, dP, by omega, hdP, fun i hi => ?_⟩
    obtain ⟨p0, hp0p, hp0len⟩ := hpathsP i hi
    let embB' := Embedding.induce (G := G) B'
    let P : G.Walk v0 fb.b := p0.map embB'.toHom
    have hPp : P.IsPath := hp0p.map embB'.injective
    have hPmem : ∀ w ∈ P.support, w = v0 ∨ w ∈ fb.B := fun w hw => by
      change w ∈ (p0.map embB'.toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact Set.mem_insert_iff.mp t.2
    have hPRp : (P.append fb.R).IsPath := Walk.isPath_append_of_inter hPp fb.hR_path fun w hwP hwR => by
      rcases hPmem w hwP with hwv | hwB
      · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1 (hwv ▸ hv0H)).elim
      · exact (fb.hR_sub w hwR).2 hwB
    refine ⟨Q.append (P.append fb.R), Walk.isPath_append_of_inter hQp hPRp ?_,
      by rw [Walk.length_append, Walk.length_append, show P.length = p0.length from Walk.length_map _ _, hp0len]; omega⟩
    intro w hwQ hwPR
    rw [Walk.support_append] at hwPR
    rcases List.mem_append.mp hwPR with hwP | hwR
    · rcases hPmem w hwP with hwv | hwB
      · exact hwv
      · exact (Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) (hQmem w hwQ)).elim
    · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w (List.mem_of_mem_tail hwR)).1 (hQmem w hwQ)).elim
  ·
    have hnoH : ∀ v ∈ fb.B, v ≠ fb.b → ∀ h ∈ (H.verts : Set V), ¬ G.Adj v h := by
      intro v hvB hvb h hhH hvh
      have hh' : h = x ∨ h ∈ H.T ∨ h ∈ H.S := by simpa [Core.verts] using hhH
      rcases hh' with hhx | hhT | hhS
      · exact hNSne ⟨h, by simp [hhx], v, hvB, hvb, hvh⟩
      · exact hpart1 v hvB hvb h hhT hvh
      · exact hNSne ⟨h, Finset.mem_insert_of_mem hhS, v, hvB, hvb, hvh⟩
    have hEsc2 := fb.hEscape.resolve_left (by rintro ⟨v, hvB, hvb, h, hhH, hvh⟩; exact hnoH v hvB hvb h hhH hvh)
    obtain ⟨hz'B, hz'b, Q, hQp, hQsupp⟩ := hEsc2
    let z'v : fb.B := ⟨fb.z', hz'B⟩
    let bv : fb.B := ⟨fb.b, fb.hb_mem⟩
    have hB_2c_add : twoConn (addEdge (G.induce fb.B) z'v bv) :=
      twoConn_addEdge_of_twoConn fb.hB_2c z'v bv
    have hcard_lt : Fintype.card fb.B + (G.induce fb.B).edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
      have h1 : Fintype.card fb.B = fb.B.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
      have h2 := ncard_edgeSet_induce_le G fb.B
      omega
    obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
    have hB_deg : ∀ w : fb.B, w ≠ z'v → w ≠ bv → w ≠ z'v → m + 1 ≤ ((G.induce fb.B).neighborSet w).ncard := by
      intro w hwz' hwb _
      have hwz1 : w.1 ≠ fb.z' := fun h => hwz' (Subtype.ext h)
      have hwb1 : w.1 ≠ fb.b := fun h => hwb (Subtype.ext h)
      obtain ⟨hwy, hwz_orig, _⟩ := fb.hB_no_yz w.1 w.2 hwb1 hwz1
      have hwx : w.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub w.2) (by simp [Core.verts, h])
      have hsub : G.neighborSet w.1 ⊆ fb.B := fun q hq =>
        (fb.hB_closed w.1 w.2 hwb1 hwz1 q hq).resolve_right (fun hqH => hnoH w.1 w.2 hwb1 q hqH hq)
      have heq : ((G.induce fb.B).neighborSet w).ncard = (G.neighborSet w.1).ncard :=
        Set.ncard_congr (fun q _ => q.1) (fun q hq => hq) (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, hsub hq⟩, hq, rfl⟩)
      rw [heq]; exact hdeg w.1 hwx hwy hwz_orig
    obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih (G.induce fb.B) m z'v bv z'v hcard_lt (by omega)
      (fun h => hz'b (congrArg Subtype.val h))
      ⟨⟨vg, hvgB⟩, fun h => hvgz' (congrArg Subtype.val h), fun h => hvgb (congrArg Subtype.val h),
        fun h => hvgz' (congrArg Subtype.val h)⟩ hB_2c_add hB_deg
    refine hno ⟨Q.length + aP + fb.R.length, dP, by omega, hdP, fun i hi => ?_⟩
    obtain ⟨p0, hp0p, hp0len⟩ := hpathsP i hi
    let embB := Embedding.induce (G := G) fb.B
    let P : G.Walk fb.z' fb.b := p0.map embB.toHom
    have hPp : P.IsPath := hp0p.map embB.injective
    have hPmem : ∀ w ∈ P.support, w ∈ fb.B := fun w hw => by
      change w ∈ (p0.map embB.toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
    have hPRp : (P.append fb.R).IsPath := Walk.isPath_append_of_inter hPp fb.hR_path
      fun w hwP hwR => (fb.hR_sub w hwR).2 (hPmem w hwP)
    refine ⟨Q.append (P.append fb.R), Walk.isPath_append_of_inter hQp hPRp ?_,
      by rw [Walk.length_append, Walk.length_append, show P.length = p0.length from Walk.length_map _ _, hp0len]; omega⟩
    intro w hwQ hwPR
    rw [Walk.support_append] at hwPR
    rcases List.mem_append.mp hwPR with hwP | hwR
    · exact (hQsupp w hwQ).2.1 (hPmem w hwP)
    · exact ((hQsupp w hwQ).2.2 (List.mem_of_mem_tail hwR)).elim

/-- Case 2.1: In Case 2, `H` cannot be of type 1 (since `H.S = ∅` contradicts Claim 12(2)). -/
lemma case2_1_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (fb : FeasibleBlock G oc) (ht1 : oc.H.typ = 1) :
    False := by
  have hS0 : oc.H.S = ∅ := by
    rcases oc.H.hspec with ⟨_, _, hS, _, _, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
    · exact hS
    · omega
    · omega
  have h2 := (claim12_subsetSbx ih hm hxy hG hdeg hno oc fb).2
  have hsub : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} ⊆ {x} := by
    rintro u ⟨hu, _⟩; rw [hS0] at hu; simpa using hu
  have hle1 : ({u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- Case 2.2: In Case 2, `H` cannot be of type 2. -/
lemma case2_2_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (fb : FeasibleBlock G oc) (ht2 : oc.H.typ = 2) :
    False := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have ⟨hnoT, hge2⟩ := claim12_subsetSbx ih hm hxy hG hdeg hno oc fb
  rcases H.hspec with ⟨ht, _⟩ | ⟨_, hl, hScard, hTcard, hxS, hST, hTcl, _⟩ | ⟨ht, _⟩
  · change H.typ = 2 at ht2; omega
  ·
    let U : Set V := {s : V | s ∈ H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v s}
    have hUne : U.Nonempty := by
      by_contra hU0
      rw [Set.not_nonempty_iff_eq_empty] at hU0
      have hsub : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} ⊆ {x} := by
        rintro u ⟨hu, v, hvB, hvb, hvu⟩
        rcases Finset.mem_insert.mp hu with rfl | huS
        · rfl
        · exact (Set.eq_empty_iff_forall_notMem.mp hU0 u ⟨huS, v, hvB, hvb, hvu⟩).elim
      have hle1 : ({u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}).ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    obtain ⟨s0, hs0S, v0, hv0B, hv0b, hv0s0⟩ := hUne
    have hU_disj : Disjoint fb.B U := by
      rw [Set.disjoint_left]
      intro w hwB hwU
      have hwH : w ∈ (oc.H.verts : Set V) := by simp [Core.verts, show w ∈ oc.H.S from hwU.1]
      exact Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) hwH
    let Bstar := contractSet G fb.B U
    let bS : fb.B := ⟨fb.b, fb.hb_mem⟩
    let zS : Option fb.B := if hz'B : fb.z' ∈ fb.B then some ⟨fb.z', hz'B⟩ else none
    have hBstar_2c : twoConn (addEdge Bstar none (some bS)) :=
      twoConn_addEdge_contractSet_of_twoConn fb.hB_2c
        (v := ⟨v0, hv0B⟩) (fun h => hv0b (congrArg Subtype.val h))
        ⟨s0, ⟨hs0S, v0, hv0B, hv0b, hv0s0⟩, hv0s0.symm⟩
    have hcard_lt : Fintype.card (Option fb.B) + Bstar.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
      have hH3 : 3 ≤ H.verts.card := H.three_le_card_verts
      have hCH : C.ncard + H.verts.card ≤ Fintype.card V := by
        have h := Set.ncard_union_eq (compOf_disjoint (G := G) (X := (H.verts : Set V)) (y := y))
          (Set.toFinite _) (Set.toFinite _)
        have hle : (C ∪ (H.verts : Set V)).ncard ≤ Fintype.card V := by
          rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        rw [h, Set.ncard_coe_finset] at hle; exact hle
      have hBC : fb.B.ncard ≤ C.ncard := Set.ncard_le_ncard fb.hB_sub (Set.toFinite _)
      have h1 : Fintype.card (Option fb.B) = fb.B.ncard + 1 := by
        rw [Fintype.card_option, ← Nat.card_eq_fintype_card]; rfl
      have h2 : Bstar.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_contractSet_le G fb.B U hU_disj
      omega
    obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
    have hvg_ne : (some ⟨vg, hvgB⟩ : Option fb.B) ≠ none ∧
        some ⟨vg, hvgB⟩ ≠ some bS ∧ some ⟨vg, hvgB⟩ ≠ zS := by
      refine ⟨by simp, fun h => hvgb (congrArg Subtype.val (Option.some.inj h)), fun h => ?_⟩
      by_cases hz'B : fb.z' ∈ fb.B <;> simp [zS, hz'B] at h
      exact hvgz' h
    have hBstar_deg : ∀ w : Option fb.B, w ≠ none → w ≠ some bS → w ≠ zS →
        (m - 1) + 1 ≤ (Bstar.neighborSet w).ncard := by
      intro w hwn hwb hwz
      cases w with
      | none => exact (hwn rfl).elim
      | some u =>
        have hub : u.1 ≠ fb.b := fun h => hwb (congrArg some (Subtype.ext h))
        have huz' : u.1 ≠ fb.z' := by
          intro h
          have hz'B : fb.z' ∈ fb.B := h ▸ u.2
          apply hwz; simp only [zS, hz'B, ↓reduceDIte]; exact congrArg some (Subtype.ext h)
        obtain ⟨huy, huz, _⟩ := fb.hB_no_yz u.1 u.2 hub huz'
        have hux : u.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub u.2) (by simp [Core.verts, h])
        have hdeg_u : m + 1 ≤ (G.neighborSet u.1).ncard := hdeg u.1 hux huy huz
        have hsplit : (G.neighborSet u.1).ncard =
            (G.neighborSet u.1 ∩ fb.B).ncard + (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard := by
          have hsub : G.neighborSet u.1 ⊆ fb.B ∪ (H.verts : Set V) :=
            fun q hq => fb.hB_closed u.1 u.2 hub huz' q hq
          have hdisj : Disjoint (G.neighborSet u.1 ∩ fb.B) (G.neighborSet u.1 ∩ (H.verts : Set V)) :=
            (compOf_disjoint.mono_left fb.hB_sub).mono Set.inter_subset_right Set.inter_subset_right
          rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
        have hdeg_Bstar : (Bstar.neighborSet (some u)).ncard =
            (G.neighborSet u.1 ∩ fb.B).ncard + if (∃ s ∈ U, G.Adj s u.1) then 1 else 0 :=
          ncard_neighborSet_contractSet (G := G) (S := fb.B) (U := U) u
        have hsub_xS : G.neighborSet u.1 ∩ (H.verts : Set V) ⊆ insert x (H.S : Set V) := by
          rintro q ⟨huq, hqH⟩
          have hq' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
          rcases hq' with rfl | hqT | hqS
          · exact Set.mem_insert _ _
          · exact (hnoT u.1 u.2 hub q hqT huq).elim
          · exact Set.mem_insert_of_mem _ hqS
        by_cases hUadj : ∃ s ∈ U, G.Adj s u.1
        · obtain ⟨s, hsU, hsu⟩ := hUadj
          have hux_not : ¬ G.Adj u.1 x := by
            intro hux_adj
            have hus_ne : u.1 ≠ s := G.ne_of_adj hsu.symm
            have hsx_ne : s ≠ x := fun h => H.hxS (h ▸ hsU.1)
            have hsy_ne : s ≠ y := fun h => H.hyS (h ▸ hsU.1)
            let H1 : Core G x y := {
              typ := 1, l := 1, T := {u.1, s}, S := ∅, htyp := Or.inl rfl
              hxT := by simp [hux.symm, hsx_ne.symm], hxS := by simp
              hyT := by simp [huy.symm, hsy_ne.symm], hyS := by simp
              hdisjTS := Finset.disjoint_empty_right _
              hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hus_ne,
                fun t ht => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                  rcases ht with htu | hts
                  · rw [htu]; exact hux_adj.symm
                  · rw [hts]; exact hxS s hsU.1,
                fun a ha b hb hab => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact (hab rfl).elim
                  · exact hsu.symm
                  · exact hsu
                  · exact (hab rfl).elim⟩
            }
            have hmin := oc.hmin_typ
            have hle1 : minCoreType G x y ≤ 1 := (minCoreType_spec ⟨H1⟩).2 H1
            change H.typ = minCoreType G x y at hmin
            change H.typ = 2 at ht2
            omega
          have hsub_S : G.neighborSet u.1 ∩ (H.verts : Set V) ⊆ (H.S : Set V) := by
            intro q hq
            rcases Set.mem_insert_iff.mp (hsub_xS hq) with hqx | hqS
            · exact (hux_not (hqx ▸ hq.1)).elim
            · exact hqS
          have hle2 : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ 2 := by
            have := Set.ncard_le_ncard hsub_S (Set.toFinite _)
            rw [Set.ncard_coe_finset] at this; omega
          rw [if_pos ⟨s, hsU, hsu⟩] at hdeg_Bstar
          omega
        · have hsub_x : G.neighborSet u.1 ∩ (H.verts : Set V) ⊆ {x} := by
            intro q hq
            rcases Set.mem_insert_iff.mp (hsub_xS hq) with hqx | hqS
            · exact hqx
            · exact (hUadj ⟨q, ⟨hqS, u.1, u.2, hub, hq.1⟩, hq.1.symm⟩).elim
          have hle1 : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ 1 := by
            simpa using Set.ncard_le_ncard hsub_x (Set.toFinite _)
          rw [if_neg hUadj] at hdeg_Bstar
          omega
    obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih Bstar (m - 1) none (some bS) zS hcard_lt (by omega)
      (by simp) ⟨some ⟨vg, hvgB⟩, hvg_ne.1, hvg_ne.2.1, hvg_ne.2.2⟩ hBstar_2c hBstar_deg
    have hpathsS := H.paths_to_S_type2 ht2
    have hadm : HasAdmPaths G x y ((m - 1) + 2 - 1) := by
      apply combine_semiAdmPaths (m - 1) 2 (aP + fb.R.length) dP 3 1
        (by omega) (by omega) (by omega) (by omega) hdP (Or.inl rfl)
      intro i hi
      obtain ⟨pB, hpBp, hpBlen⟩ := hpathsP i hi
      obtain ⟨s, qB, hsU, hqBp, hqBlen, hqBmem⟩ := lift_contractSet_path hU_disj pB hpBp
      refine ⟨s, qB.append fb.R, Walk.isPath_append_of_inter hqBp fb.hR_path ?_, by simp [hqBlen, hpBlen]; omega, fun j hj => ?_⟩
      · intro w hwq hwR
        rcases hqBmem w hwq with hws | hwB
        · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1
            (by rw [hws]; simp [Core.verts, show s ∈ oc.H.S from hsU.1])).elim
        · exact (fb.hR_sub w hwR).2 hwB
      · obtain ⟨qH, hqHp, hqHlen, hqHmem⟩ := hpathsS s hsU.1 j (by omega)
        refine ⟨qH, hqHp, by omega, fun w hwH hwQR => ?_⟩
        rw [Walk.support_append] at hwQR
        rcases List.mem_append.mp hwQR with hwqB | hwR
        · rcases hqBmem w hwqB with hws | hwB
          · exact hws
          · exact (Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) (hqHmem w hwH)).elim
        · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w (List.mem_of_mem_tail hwR)).1 (hqHmem w hwH)).elim
    obtain ⟨a, s, ha, hs, hlen⟩ := hadm
    exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩
  · change H.typ = 2 at ht2; omega

/-! ### Section 5B: Case 2.3 (Type 3 Core — Claims 13–16 and Final Contradiction) -/

/-- Helper: adding a new vertex `v0 ∉ B` adjacent to `u0 ∈ B \ {b}` plus edge `v0 - b` preserves 2-connectivity. -/
lemma twoConn_addEdge_insert {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Set V}
    (hB : twoConn (G.induce B)) {v0 b u0 : V} (hv0 : v0 ∉ B) (hb : b ∈ B) (hu0 : u0 ∈ B)
    (hu0b : u0 ≠ b) (hadj : G.Adj v0 u0) :
    twoConn (addEdge (G.induce (insert v0 B)) ⟨v0, Set.mem_insert _ _⟩
      ⟨b, Set.mem_insert_of_mem _ hb⟩) := by
  let B' := insert v0 B
  let v0' : B' := ⟨v0, Set.mem_insert _ _⟩
  let b' : B' := ⟨b, Set.mem_insert_of_mem _ hb⟩
  have hv0b : v0 ≠ b := fun h => hv0 (h ▸ hb)
  let e : addVertex (G.induce B) ({a : B | G.Adj v0 a.1} ∪ {⟨b, hb⟩}) ≃g
      addEdge (G.induce B') v0' b' :=
    ⟨⟨fun o => match o with | none => v0' | some a => ⟨a.1, Set.mem_insert_of_mem _ a.2⟩,
      fun a => if h : a.1 = v0 then none else some ⟨a.1, (Set.mem_insert_iff.mp a.2).resolve_left h⟩,
      fun o => by cases o with | none => simp [v0'] | some a => simp [show a.1 ≠ v0 from fun h => hv0 (h ▸ a.2)],
      fun a => by by_cases h : a.1 = v0 <;> simp [h, v0', Subtype.ext_iff]⟩,
     by
       intro o1 o2
       cases o1 <;> cases o2
       · simp [addVertex, addEdge]
       · rename_i a
         have hav0 : a.1 ≠ v0 := fun h => hv0 (h ▸ a.2)
         simp [addVertex, addEdge, v0', b', hav0, hv0b, Subtype.ext_iff, Or.comm]
       · rename_i a
         have hav0 : a.1 ≠ v0 := fun h => hv0 (h ▸ a.2)
         simp [addVertex, addEdge, v0', b', hav0, hv0b, Subtype.ext_iff, G.adj_comm, Or.comm]
       · rename_i a1 a2
         have ha1 : a1.1 ≠ v0 := fun h => hv0 (h ▸ a1.2)
         have ha2 : a2.1 ≠ v0 := fun h => hv0 (h ▸ a2.2)
         simp [addVertex, addEdge, v0', ha1, ha2]⟩
  exact (twoConn_addVertex hB (u₁ := ⟨u0, hu0⟩) (u₂ := ⟨b, hb⟩)
    (fun h => hu0b (congrArg Subtype.val h)) (Or.inl hadj) (Or.inr rfl)).iso e

/-- Helper: adding a new vertex `v0 ∉ B` with two distinct neighbors `u1, u2 ∈ B` preserves 2-connectivity. -/
lemma twoConn_insert_two {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Set V}
    (hB : twoConn (G.induce B)) {v0 u1 u2 : V} (hv0 : v0 ∉ B) (hu1 : u1 ∈ B) (hu2 : u2 ∈ B)
    (h12 : u1 ≠ u2) (ha1 : G.Adj v0 u1) (ha2 : G.Adj v0 u2) :
    twoConn (G.induce (insert v0 B)) := by
  let B' := insert v0 B
  let v0' : B' := ⟨v0, Set.mem_insert _ _⟩
  let e : addVertex (G.induce B) {a : B | G.Adj v0 a.1} ≃g G.induce B' :=
    ⟨⟨fun o => match o with | none => v0' | some a => ⟨a.1, Set.mem_insert_of_mem _ a.2⟩,
      fun a => if h : a.1 = v0 then none else some ⟨a.1, (Set.mem_insert_iff.mp a.2).resolve_left h⟩,
      fun o => by cases o with | none => simp [v0'] | some a => simp [show a.1 ≠ v0 from fun h => hv0 (h ▸ a.2)],
      fun a => by by_cases h : a.1 = v0 <;> simp [h, v0', Subtype.ext_iff]⟩,
     by
       intro o1 o2
       cases o1 <;> cases o2 <;> simp [addVertex, v0', G.adj_comm]⟩
  exact (twoConn_addVertex hB (u₁ := ⟨u1, hu1⟩) (u₂ := ⟨u2, hu2⟩)
    (fun h => h12 (congrArg Subtype.val h)) ha1 ha2).iso e

/-- Shared core contradiction for Claim 13 (`H^♯` of types I, II, III with `l' ≥ 2`). -/
lemma claim13_core_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (fb : FeasibleBlock G oc)
    (ht3 : oc.H.typ = 3)
    (l' aQ dQ : ℕ) (hl'2 : 2 ≤ l') (hl_le : oc.H.l ≤ l') (hl'_le : l' ≤ m - 1)
    (haQ : 1 ≤ aQ) (hdQ : dQ = 1 ∨ dQ = 2)
    (vOpt : Option V)
    (hvOpt : ∀ v0, vOpt = some v0 → v0 ∈ compOf G (oc.H.verts : Set V) y ∧ v0 ∉ fb.B ∧ v0 ≠ y ∧
      (G.induce (compOf G (oc.H.verts : Set V) y \ {v0})).Connected)
    (hpathsQ : ∀ s ∈ oc.H.S, ∀ j < l', ∃ q : G.Walk x s, q.IsPath ∧ q.length = aQ + dQ * j ∧
      ∀ w ∈ q.support, w ∈ (oc.H.verts : Set V) ∨ vOpt = some w) :
    False := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have ⟨hnoT, hge2⟩ := claim12_subsetSbx ih hm hxy hG hdeg hno oc fb
  let U : Set V := {s : V | s ∈ H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v s}
  have hUne : U.Nonempty := by
    by_contra hU0
    rw [Set.not_nonempty_iff_eq_empty] at hU0
    have hsub : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} ⊆ {x} := by
      rintro u ⟨hu, v, hvB, hvb, hvu⟩
      rcases Finset.mem_insert.mp hu with rfl | huS
      · rfl
      · exact (Set.eq_empty_iff_forall_notMem.mp hU0 u ⟨huS, v, hvB, hvb, hvu⟩).elim
    have hle1 : ({u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨s0, hs0S, v0, hv0B, hv0b, hv0s0⟩ := hUne
  have hU_disj : Disjoint fb.B U := by
    rw [Set.disjoint_left]
    intro w hwB hwU
    have hwH : w ∈ (oc.H.verts : Set V) := by simp [Core.verts, show w ∈ oc.H.S from hwU.1]
    exact Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) hwH
  let Bstar := contractSet G fb.B U
  let bS : fb.B := ⟨fb.b, fb.hb_mem⟩
  let zS : Option fb.B := if hz'B : fb.z' ∈ fb.B then some ⟨fb.z', hz'B⟩ else none
  have hBstar_2c : twoConn (addEdge Bstar none (some bS)) :=
    twoConn_addEdge_contractSet_of_twoConn fb.hB_2c
      (v := ⟨v0, hv0B⟩) (fun h => hv0b (congrArg Subtype.val h))
      ⟨s0, ⟨hs0S, v0, hv0B, hv0b, hv0s0⟩, hv0s0.symm⟩
  have hcard_lt : Fintype.card (Option fb.B) + Bstar.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
    have hH3 : 3 ≤ H.verts.card := H.three_le_card_verts
    have hCH : C.ncard + H.verts.card ≤ Fintype.card V := by
      have h := Set.ncard_union_eq (compOf_disjoint (G := G) (X := (H.verts : Set V)) (y := y))
        (Set.toFinite _) (Set.toFinite _)
      have hle : (C ∪ (H.verts : Set V)).ncard ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [h, Set.ncard_coe_finset] at hle; exact hle
    have hBC : fb.B.ncard ≤ C.ncard := Set.ncard_le_ncard fb.hB_sub (Set.toFinite _)
    have h1 : Fintype.card (Option fb.B) = fb.B.ncard + 1 := by
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card]; rfl
    have h2 : Bstar.edgeSet.ncard ≤ G.edgeSet.ncard := ncard_edgeSet_contractSet_le G fb.B U hU_disj
    omega
  obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
  have hvg_ne : (some ⟨vg, hvgB⟩ : Option fb.B) ≠ none ∧
      some ⟨vg, hvgB⟩ ≠ some bS ∧ some ⟨vg, hvgB⟩ ≠ zS := by
    refine ⟨by simp, fun h => hvgb (congrArg Subtype.val (Option.some.inj h)), fun h => ?_⟩
    by_cases hz'B : fb.z' ∈ fb.B <;> simp [zS, hz'B] at h
    exact hvgz' h
  have hBstar_deg : ∀ w : Option fb.B, w ≠ none → w ≠ some bS → w ≠ zS →
      (m - l' + 1) + 1 ≤ (Bstar.neighborSet w).ncard := by
    intro w hwn hwb hwz
    cases w with
    | none => exact (hwn rfl).elim
    | some u =>
      have hub : u.1 ≠ fb.b := fun h => hwb (congrArg some (Subtype.ext h))
      have huz' : u.1 ≠ fb.z' := by
        intro h
        have hz'B : fb.z' ∈ fb.B := h ▸ u.2
        apply hwz; simp only [zS, hz'B, ↓reduceDIte]; exact congrArg some (Subtype.ext h)
      obtain ⟨huy, huz, hut0⟩ := fb.hB_no_yz u.1 u.2 hub huz'
      have hux : u.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub u.2) (by simp [Core.verts, h])
      have hdeg_u : m + 1 ≤ (G.neighborSet u.1).ncard := hdeg u.1 hux huy huz
      have hsplit : (G.neighborSet u.1).ncard =
          (G.neighborSet u.1 ∩ fb.B).ncard + (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard := by
        have hsub : G.neighborSet u.1 ⊆ fb.B ∪ (H.verts : Set V) :=
          fun q hq => fb.hB_closed u.1 u.2 hub huz' q hq
        have hdisj : Disjoint (G.neighborSet u.1 ∩ fb.B) (G.neighborSet u.1 ∩ (H.verts : Set V)) :=
          (compOf_disjoint.mono_left fb.hB_sub).mono Set.inter_subset_right Set.inter_subset_right
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
      have hdeg_Bstar : (Bstar.neighborSet (some u)).ncard =
          (G.neighborSet u.1 ∩ fb.B).ncard + if (∃ s ∈ U, G.Adj s u.1) then 1 else 0 :=
        ncard_neighborSet_contractSet (G := G) (S := fb.B) (U := U) u
      by_cases hUadj : ∃ s ∈ U, G.Adj s u.1
      · have hu_notH : u.1 ∉ (oc.H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint (fb.hB_sub u.2)
        have hcl3 := claim3_deg_to_core oc hu_notH huy hut0
        change (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ H.l + 1 ∧
          ((G.neighborSet u.1 ∩ (H.verts : Set V)).ncard = H.l + 1 →
            (G.neighborSet u.1 ∩ (H.T : Set V)).Nonempty) at hcl3
        have hle_l : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ H.l := by
          by_contra hgt
          have heq : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard = H.l + 1 := by omega
          obtain ⟨t, hut, htT⟩ := hcl3.2 heq
          exact hnoT u.1 u.2 hub t htT hut
        rw [if_pos hUadj] at hdeg_Bstar
        change H.l ≤ l' at hl_le
        omega
      · have hsub_x : G.neighborSet u.1 ∩ (H.verts : Set V) ⊆ {x} := by
          rintro q ⟨huq, hqH⟩
          have hq' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
          rcases hq' with hqx | hqT | hqS
          · exact hqx
          · exact (hnoT u.1 u.2 hub q hqT huq).elim
          · exact (hUadj ⟨q, ⟨hqS, u.1, u.2, hub, huq⟩, huq.symm⟩).elim
        have hle1 : (G.neighborSet u.1 ∩ (H.verts : Set V)).ncard ≤ 1 := by
          simpa using Set.ncard_le_ncard hsub_x (Set.toFinite _)
        rw [if_neg hUadj] at hdeg_Bstar
        omega
  obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih Bstar (m - l' + 1) none (some bS) zS hcard_lt (by omega)
    (by simp) ⟨some ⟨vg, hvgB⟩, hvg_ne.1, hvg_ne.2.1, hvg_ne.2.2⟩ hBstar_2c hBstar_deg
  have hR'_ex : ∃ R' : G.Walk fb.b y, R'.IsPath ∧
      ∀ w ∈ R'.support, w ∈ C ∧ (w ∈ fb.B → w = fb.b) ∧ (∀ v1, vOpt = some v1 → w ≠ v1) := by
    cases hv : vOpt with
    | none => exact ⟨fb.R, fb.hR_path, fun w hw => ⟨(fb.hR_sub w hw).1, (fb.hR_sub w hw).2, fun _ h => by cases h⟩⟩
    | some v1 =>
      obtain ⟨hv1C, hv1notB, hv1y, hv1nc⟩ := hvOpt v1 hv
      obtain ⟨R', hR'p, hR'sub⟩ := fb.hR_avoid_noncut v1 hv1C hv1notB hv1y hv1nc
      refine ⟨R', hR'p, fun w hw => ⟨(hR'sub w hw).1, (hR'sub w hw).2.2, fun v2 hv2 => ?_⟩⟩
      have heq : v1 = v2 := Option.some.inj hv2
      exact heq ▸ (hR'sub w hw).2.1
  obtain ⟨R', hR'p, hR'sub⟩ := hR'_ex
  have hadm : HasAdmPaths G x y ((m - l' + 1) + l' - 1) := by
    apply combine_semiAdmPaths (m - l' + 1) l' (aP + R'.length) dP aQ dQ
      (by omega) (by omega) (by omega) haQ hdP hdQ
    intro i hi
    obtain ⟨pB, hpBp, hpBlen⟩ := hpathsP i hi
    obtain ⟨s, qB, hsU, hqBp, hqBlen, hqBmem⟩ := lift_contractSet_path hU_disj pB hpBp
    refine ⟨s, qB.append R', Walk.isPath_append_of_inter hqBp hR'p ?_, by simp [hqBlen, hpBlen]; omega, fun j hj => ?_⟩
    · intro w hwq hwR
      rcases hqBmem w hwq with hws | hwB
      · exact (Set.disjoint_left.mp compOf_disjoint (hR'sub w hwR).1
          (by rw [hws]; simp [Core.verts, show s ∈ H.S from hsU.1])).elim
      · exact (hR'sub w hwR).2.1 hwB
    · obtain ⟨qH, hqHp, hqHlen, hqHmem⟩ := hpathsQ s hsU.1 j hj
      refine ⟨qH, hqHp, hqHlen, fun w hwH hwQR => ?_⟩
      rw [Walk.support_append] at hwQR
      rcases List.mem_append.mp hwQR with hwqB | hwR
      · rcases hqBmem w hwqB with hws | hwB
        · exact hws
        · rcases hqHmem w hwH with hwHV | hwvOpt
          · exact (Set.disjoint_left.mp compOf_disjoint (fb.hB_sub hwB) hwHV).elim
          · exact ((hvOpt w hwvOpt).2.1 hwB).elim
      · have hwR' := List.mem_of_mem_tail hwR
        rcases hqHmem w hwH with hwHV | hwvOpt
        · exact (Set.disjoint_left.mp compOf_disjoint (hR'sub w hwR').1 hwHV).elim
        · exact ((hR'sub w hwR').2.2 w hwvOpt rfl).elim
  obtain ⟨a, s, ha, hs, hlen⟩ := hadm
  exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩

/-- Claim 13 (`claim:l=1`): In Case 2.3 (`H.typ = 3`), `H.l = 1` (so `∃ s1, H.S = {s1}`)
and every non-cut-vertex `v ∈ NC` has `|N_G(v) ∩ H.verts| ≤ 1`. -/
lemma claim13_l_eq_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (fb : FeasibleBlock G oc) (ht3 : oc.H.typ = 3) :
    oc.H.l = 1 ∧ (∃ s1 : V, oc.H.S = {s1}) ∧
    (∀ v ∈ compOf G (oc.H.verts : Set V) y, v ≠ y → v ≠ z →
      (G.induce (compOf G (oc.H.verts : Set V) y \ {v})).Connected →
      (G.neighborSet v ∩ (oc.H.verts : Set V)).ncard ≤ 1) := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, _, _⟩
  · change H.typ = 3 at ht3; omega
  · change H.typ = 3 at ht3; omega
  have ⟨hnoT, hge2⟩ := claim12_subsetSbx ih hm hxy hG hdeg hno oc fb
  have hl_pos : 1 ≤ H.l := by
    by_contra h0
    have hS0 : H.S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} ⊆ {x} := by
      rintro u ⟨hu, _⟩; change u ∈ insert x H.S at hu; rw [hS0] at hu; simpa using hu
    have hle1 : ({u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u}).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hl_eq1 : H.l = 1 := by
    by_contra hne1
    have hl2 : 2 ≤ H.l := by omega
    have hl_le : H.l ≤ m - 1 := (H.l_bounds hxy hG (by omega) hno).1
    refine claim13_core_contra ih hm hxy hG hdeg hno oc fb ht3 H.l 2 2 hl2 le_rfl hl_le
      (by omega) (Or.inr rfl) none (fun _ h => by cases h) (fun s hsS j hj => ?_)
    obtain ⟨q, hqp, hqlen, hqH⟩ := exists_biclique_paths_to_S H.hxT H.hxS H.hdisjTS hxT hTS s hsS j (by omega)
    exact ⟨q, hqp, hqlen, fun w hw => Or.inl (hqH w hw)⟩
  obtain ⟨s1, hs1_eq⟩ := Finset.card_eq_one.mp (by omega : H.S.card = 1)
  have hs1S : s1 ∈ H.S := by rw [hs1_eq]; simp
  refine ⟨hl_eq1, ⟨s1, hs1_eq⟩, ?_⟩
  have hv0_notB : ∀ v0 ∈ C, v0 ≠ y → (G.induce (C \ {v0})).Connected →
      (∃ t ∈ H.T, G.Adj v0 t) → v0 ∉ fb.B := by
    intro v0 _ hv0y hv0nc ⟨t, htT, hv0t⟩ hv0B
    have hv0b : v0 = fb.b := by
      by_contra hne; exact hnoT v0 hv0B hne t htT hv0t
    rcases fb.hb_cut_or_y with hby | hcut
    · exact hv0y (hv0b.trans hby)
    · exact hcut (hv0b ▸ hv0nc)
  intro v0 hv0C hv0y hv0z hv0nc
  have hv0_notH : v0 ∉ (H.verts : Set V) := Set.disjoint_left.mp compOf_disjoint hv0C
  have hv0_t0 : v0 ≠ oc.t0 := by
    cases hf : oc.isFlat
    · rw [oc.ht0_notFlat hf]; exact hv0y
    · intro heq; exact oc.t0_cut_of_flat hxy hf (heq ▸ hv0nc)
  have hcl3 := claim3_deg_to_core oc hv0_notH hv0y hv0_t0
  change (G.neighborSet v0 ∩ (H.verts : Set V)).ncard ≤ H.l + 1 ∧
    ((G.neighborSet v0 ∩ (H.verts : Set V)).ncard = H.l + 1 →
      (G.neighborSet v0 ∩ (H.T : Set V)).Nonempty) at hcl3
  by_contra hgt1
  change ¬ (G.neighborSet v0 ∩ (H.verts : Set V)).ncard ≤ 1 at hgt1
  have heq2 : (G.neighborSet v0 ∩ (H.verts : Set V)).ncard = 2 := by omega
  obtain ⟨t1, hv0t1, ht1T⟩ := hcl3.2 (by omega)
  have hv0notB : v0 ∉ fb.B := hv0_notB v0 hv0C hv0y hv0nc ⟨t1, ht1T, hv0t1⟩
  have hl_le_m2 : H.l ≤ m - 2 := (H.l_bounds hxy hG (by omega) hno).2 ⟨v0, hv0C, t1, ht1T, hv0t1⟩
  have hl_oc : oc.H.l = 1 := hl_eq1
  have hv0x_not : ¬ G.Adj v0 x := by
    intro hv0x
    have hv0_x : v0 ≠ x := G.ne_of_adj hv0x
    have ht1_x : t1 ≠ x := fun h => H.hxT (h ▸ ht1T)
    have ht1_y : t1 ≠ y := fun h => H.hyT (h ▸ ht1T)
    have hv0_t1 : v0 ≠ t1 := G.ne_of_adj hv0t1
    let H1 : Core G x y := {
      typ := 1, l := 1, T := {v0, t1}, S := ∅, htyp := Or.inl rfl
      hxT := by simp [hv0_x.symm, ht1_x.symm], hxS := by simp
      hyT := by simp [hv0y.symm, ht1_y.symm], hyS := by simp
      hdisjTS := Finset.disjoint_empty_right _
      hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hv0_t1,
        fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htv | htt
          · rw [htv]; exact hv0x.symm
          · rw [htt]; exact hxT t1 ht1T,
        fun a ha b hb hab => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hv0t1
          · exact hv0t1.symm
          · exact (hab rfl).elim⟩
    }
    have hmin := oc.hmin_typ
    have hle1 : minCoreType G x y ≤ 1 := (minCoreType_spec ⟨H1⟩).2 H1
    change H.typ = minCoreType G x y at hmin
    change H.typ = 3 at ht3
    omega
  have hex_w2 : ∃ w2 ∈ G.neighborSet v0 ∩ (H.verts : Set V), w2 ≠ t1 := by
    by_contra hall; push Not at hall
    have hsub : G.neighborSet v0 ∩ (H.verts : Set V) ⊆ {t1} := fun w hw => hall w hw
    have hle1 : (G.neighborSet v0 ∩ (H.verts : Set V)).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨w2, ⟨hv0w2, hw2H⟩, hw2_ne⟩ := hex_w2
  have hw2' : w2 = x ∨ w2 ∈ H.T ∨ w2 ∈ H.S := by simpa [Core.verts] using hw2H
  rcases hw2' with hw2x | hw2T | hw2S
  · exact hv0x_not (hw2x ▸ hv0w2)
  ·
    refine claim13_core_contra ih hm hxy hG hdeg hno oc fb ht3 2 2 2 le_rfl (by omega) (by omega)
      (by omega) (Or.inr rfl) (some v0) (fun v1 hv1 => by
        have h : v1 = v0 := Option.some.inj hv1.symm; subst h; exact ⟨hv0C, hv0notB, hv0y, hv0nc⟩)
      (fun s hsS j hj => ?_)
    have hs_eq : s = s1 := by change s ∈ H.S at hsS; rw [hs1_eq] at hsS; simpa using hsS
    rw [hs_eq]
    have hv0_x : v0 ≠ x := fun h => hv0_notH (by simp [Core.verts, h])
    have ht1_x : t1 ≠ x := fun h => H.hxT (h ▸ ht1T)
    have hw2_x : w2 ≠ x := fun h => H.hxT (h ▸ hw2T)
    have hs1_x : s1 ≠ x := fun h => H.hxS (h ▸ hs1S)
    have hv0_s1 : v0 ≠ s1 := fun h => hv0_notH (by rw [h]; simp [Core.verts, hs1S])
    have hT'disj : Disjoint ({t1, w2} : Finset V) ({s1, v0} : Finset V) := by
      rw [Finset.disjoint_left]
      intro u hu hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu2
      rcases hu with rfl | rfl <;> rcases hu2 with h | h
      · exact Finset.disjoint_left.mp H.hdisjTS ht1T (h ▸ hs1S)
      · exact hv0_notH (by rw [← h]; simp [Core.verts, ht1T])
      · exact Finset.disjoint_left.mp H.hdisjTS hw2T (h ▸ hs1S)
      · exact hv0_notH (by rw [← h]; simp [Core.verts, hw2T])
    obtain ⟨q, hqp, hqlen, hqmem⟩ := exists_biclique_paths_to_S
      (x := x) (T' := ({t1, w2} : Finset V)) (S' := ({s1, v0} : Finset V))
      (by simp [ht1_x.symm, hw2_x.symm]) (by simp [hs1_x.symm, hv0_x.symm]) hT'disj
      (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h1 | h2
        · rw [h1]; exact hxT t1 ht1T
        · rw [h2]; exact hxT w2 hw2T)
      (fun t ht u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
        rcases ht with h1 | h1 <;> rcases hu with h2 | h2
        · rw [h1, h2]; exact hTS t1 ht1T s1 hs1S
        · rw [h1, h2]; exact hv0t1.symm
        · rw [h1, h2]; exact hTS w2 hw2T s1 hs1S
        · rw [h1, h2]; exact hv0w2.symm)
      s1 (by simp) j (by rw [Finset.card_pair hw2_ne.symm, Finset.card_pair hv0_s1.symm]; omega)
    refine ⟨q, hqp, hqlen, fun w hw => ?_⟩
    have hwm := hqmem w hw
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hwm
    rcases hwm with h | (h | h) | (h | h)
    · exact Or.inl (by simp [Core.verts, h])
    · exact Or.inl (by rw [h]; simp [Core.verts, show t1 ∈ oc.H.T from ht1T])
    · exact Or.inl (by rw [h]; simp [Core.verts, show w2 ∈ oc.H.T from hw2T])
    · exact Or.inl (by rw [h]; simp [Core.verts, show s1 ∈ oc.H.S from hs1S])
    · exact Or.inr (congrArg some h.symm)
  ·
    have hw2_s1 : w2 = s1 := by rw [hs1_eq] at hw2S; simpa using hw2S
    have hv0s1 : G.Adj v0 s1 := hw2_s1 ▸ hv0w2
    refine claim13_core_contra ih hm hxy hG hdeg hno oc fb ht3 2 2 1 le_rfl (by omega) (by omega)
      (by omega) (Or.inl rfl) (some v0) (fun v1 hv1 => by
        have h : v1 = v0 := Option.some.inj hv1.symm; subst h; exact ⟨hv0C, hv0notB, hv0y, hv0nc⟩)
      (fun s hsS j hj => ?_)
    have hs_eq : s = s1 := by change s ∈ H.S at hsS; rw [hs1_eq] at hsS; simpa using hsS
    rw [hs_eq]
    have ht1_x : x ≠ t1 := G.ne_of_adj (hxT t1 ht1T)
    have hs1_x : x ≠ s1 := fun h => H.hxS (h ▸ hs1S)
    have hv0_x : x ≠ v0 := fun h => hv0_notH (by simp [Core.verts, h.symm])
    have ht1_s1 : t1 ≠ s1 := G.ne_of_adj (hTS t1 ht1T s1 hs1S)
    have ht1_v0 : t1 ≠ v0 := G.ne_of_adj hv0t1.symm
    have hv0_s1 : v0 ≠ s1 := G.ne_of_adj hv0s1
    by_cases hj0 : j = 0
    · refine ⟨Walk.cons (hxT t1 ht1T) (Walk.cons (hTS t1 ht1T s1 hs1S) .nil), ?_, by simp [hj0], ?_⟩
      · rw [Walk.isPath_def]; simp [ht1_x, hs1_x, ht1_s1]
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h | h
        · exact Or.inl (by simp [Core.verts, h])
        · exact Or.inl (by rw [h]; simp [Core.verts, show t1 ∈ oc.H.T from ht1T])
        · exact Or.inl (by rw [h]; simp [Core.verts, show s1 ∈ oc.H.S from hs1S])
    · have hj1 : j = 1 := by omega
      refine ⟨Walk.cons (hxT t1 ht1T) (Walk.cons hv0t1.symm (Walk.cons hv0s1 .nil)), ?_, by simp [hj1], ?_⟩
      · rw [Walk.isPath_def]; simp [ht1_x, hv0_x, hs1_x, ht1_v0, ht1_s1, hv0_s1]
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h | h | h
        · exact Or.inl (by simp [Core.verts, h])
        · exact Or.inl (by rw [h]; simp [Core.verts, show t1 ∈ oc.H.T from ht1T])
        · exact Or.inr (congrArg some h.symm)
        · exact Or.inl (by rw [h]; simp [Core.verts, show s1 ∈ oc.H.S from hs1S])

/-- Claim 14 (`claim:kge3 and EedgeTC`): In Case 2.3 with `H.l = 1` and `H.S = {s1}`,
(1) `3 ≤ m`, and (2) if `z ∈ C` and `z ≠ y`, then `N_G(H.T) ∩ (C \ {y}) ≠ ∅`. -/
lemma claim14_m3_and_T_meets_C {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z s1 : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (H : Core G x y) (ht3 : H.typ = 3) (hl1 : H.l = 1) (hs1 : H.S = {s1}) :
    3 ≤ m ∧ (z ∈ compOf G (H.verts : Set V) y → z ≠ y →
      ∃ c ∈ compOf G (H.verts : Set V) y, c ≠ y ∧ ∃ t ∈ H.T, G.Adj c t) := by
  classical
  let C := compOf G (H.verts : Set V) y
  have hS1 : H.S.card = 1 := by rw [hs1]; simp
  have hmeetsT := claim8_S1_meets_T ih hm hxy hG hdeg hno H ht3 hS1
  have hm3 : 3 ≤ m := by
    have hle := (H.l_bounds hxy hG (by omega) hno).2 hmeetsT
    omega
  refine ⟨hm3, ?_⟩
  intro hzC hzy
  by_contra hnoCy
  push Not at hnoCy
  obtain ⟨cy, hcyC, ty, htyT, hcyty⟩ := hmeetsT
  have hcy_y : cy = y := by
    by_contra hne; exact hnoCy cy hcyC hne ty htyT hcyty
  have hyty : G.Adj y ty := hcy_y ▸ hcyty
  let D : Set V := C \ {y}
  have hzD : z ∈ D := ⟨hzC, hzy⟩
  have hyDC : y ∈ (Dᶜ : Set V) := fun h => h.2 rfl
  have hH_sub_DC : (H.verts : Set V) ⊆ (Dᶜ : Set V) := fun w hw hD =>
    Set.disjoint_left.mp compOf_disjoint hD.1 hw
  have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
  have hs1S : s1 ∈ H.S := by rw [hs1]; simp
  have hs1H : s1 ∈ (H.verts : Set V) := by simp [Core.verts, hs1S]
  have htyH : ty ∈ (H.verts : Set V) := by simp [Core.verts, htyT]
  let xD : (Dᶜ : Set V) := ⟨x, hH_sub_DC hxH⟩
  let yD : (Dᶜ : Set V) := ⟨y, hyDC⟩
  let s1D : (Dᶜ : Set V) := ⟨s1, hH_sub_DC hs1H⟩
  let G' : SimpleGraph (Dᶜ : Set V) := addEdge (G.induce (Dᶜ : Set V)) xD yD
  let K : Set (Dᶜ : Set V) := {u : (Dᶜ : Set V) | u.1 ∈ insert y (H.verts : Set V)}
  have hH2c : twoConn (G.induce (H.verts : Set V)) := twoConn_core_type3_S1 H ht3 hs1
  have hy_notH : y ∉ (H.verts : Set V) := by simpa using H.hy_notMem_verts hxy
  have hK2c : twoConn (G'.induce K) := by
    have h2 := twoConn_addEdge_insert hH2c hy_notH hxH htyH (fun h => H.hxT (h ▸ htyT)) hyty
    let e : addEdge (G.induce (insert y (H.verts : Set V)))
        ⟨y, Set.mem_insert _ _⟩ ⟨x, Set.mem_insert_of_mem _ hxH⟩ ≃g G'.induce K :=
      ⟨⟨fun u => ⟨⟨u.1, by
            rcases u.2 with huy | huH
            · rw [huy]; exact hyDC
            · exact hH_sub_DC huH⟩, u.2⟩,
        fun u => ⟨u.1.1, u.2⟩, fun _ => rfl, fun _ => rfl⟩,
       by
         intro a b
         simp only [G', addEdge, SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
           Equiv.coe_fn_mk, xD, yD, Subtype.ext_iff, ne_eq]
         constructor
         · rintro (h | ⟨hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
           · exact Or.inl h
           · exact Or.inr ⟨hxy.symm, Or.inr ⟨ha, hb⟩⟩
           · exact Or.inr ⟨hxy.symm, Or.inl ⟨ha, hb⟩⟩
         · rintro (h | ⟨hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩)
           · exact Or.inl h
           · exact Or.inr ⟨hxy, Or.inr ⟨ha, hb⟩⟩
           · exact Or.inr ⟨hxy, Or.inl ⟨ha, hb⟩⟩⟩
    exact h2.iso e
  have hG'2c : twoConn G' := by
    refine twoConn_delete_set_of_sub hG (D := D) (H' := G') (fun _ _ h => Or.inl h) hK2c
      (k1 := xD) (k2 := yD) (Set.mem_insert_of_mem _ hxH) (Set.mem_insert _ _)
      (fun h => hxy (congrArg Subtype.val h)) ?_
    intro d hd u hdu
    rcases compOf_closed hd.1 hdu with huC | huH
    · have huy : u.1 = y := by by_contra hne; exact u.2 ⟨huC, hne⟩
      exact Set.mem_insert_iff.mpr (Or.inl huy)
    · exact Set.mem_insert_of_mem _ huH
  have hcard_lt : Fintype.card (Dᶜ : Set V) + (G.induce (Dᶜ : Set V)).edgeSet.ncard <
      Fintype.card V + G.edgeSet.ncard := by
    have h1 : Fintype.card (Dᶜ : Set V) < Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      have huniv : Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
      rw [huniv]
      refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ (Dᶜ : Set V), fun heq => ?_⟩)
        (Set.toFinite _)
      have hzDC : z ∈ (Dᶜ : Set V) := by rw [heq]; trivial
      exact hzDC hzD
    have h2 := ncard_edgeSet_induce_le G (Dᶜ : Set V)
    omega
  have hdeg_DC : ∀ w : (Dᶜ : Set V), w ≠ xD → w ≠ yD → w ≠ s1D →
      m + 1 ≤ ((G.induce (Dᶜ : Set V)).neighborSet w).ncard := by
    intro w hwx hwy hws1
    have hwx1 : w.1 ≠ x := fun h => hwx (Subtype.ext h)
    have hwy1 : w.1 ≠ y := fun h => hwy (Subtype.ext h)
    have hws11 : w.1 ≠ s1 := fun h => hws1 (Subtype.ext h)
    have hwz1 : w.1 ≠ z := fun h => w.2 (h ▸ hzD)
    have hsub : G.neighborSet w.1 ⊆ (Dᶜ : Set V) := by
      intro d hwd hdD
      rcases compOf_closed hdD.1 hwd.symm with hwC | hwH
      · exact w.2 ⟨hwC, hwy1⟩
      · have hw' : w.1 = x ∨ w.1 ∈ H.T ∨ w.1 ∈ H.S := by simpa [Core.verts] using hwH
        rcases hw' with h | hwT | hwS
        · exact hwx1 h
        · exact hnoCy d hdD.1 hdD.2 w.1 hwT hwd.symm
        · rw [hs1] at hwS; exact hws11 (Finset.mem_singleton.mp hwS)
    have heq : ((G.induce (Dᶜ : Set V)).neighborSet w).ncard = (G.neighborSet w.1).ncard :=
      Set.ncard_congr (fun q _ => q.1) (fun q hq => hq) (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, hsub hq⟩, hq, rfl⟩)
    rw [heq]; exact hdeg w.1 hwx1 hwy1 hwz1
  have hty_ne : (⟨ty, hH_sub_DC htyH⟩ : (Dᶜ : Set V)) ≠ xD ∧
      (⟨ty, hH_sub_DC htyH⟩ : (Dᶜ : Set V)) ≠ yD ∧
      (⟨ty, hH_sub_DC htyH⟩ : (Dᶜ : Set V)) ≠ s1D :=
    ⟨fun h => H.hxT (by have h' : ty = x := congrArg Subtype.val h; have ht := htyT; rwa [h'] at ht),
     fun h => H.hyT (by have h' : ty = y := congrArg Subtype.val h; have ht := htyT; rwa [h'] at ht),
     fun h => Finset.disjoint_left.mp H.hdisjTS htyT (by have h' : ty = s1 := congrArg Subtype.val h; have hs := hs1S; rwa [← h'] at hs)⟩
  obtain ⟨a, s, ha, hs, hpaths⟩ := ih (G.induce (Dᶜ : Set V)) m xD yD s1D hcard_lt (by omega)
    (fun h => hxy (congrArg Subtype.val h))
    ⟨⟨ty, hH_sub_DC htyH⟩, hty_ne.1, hty_ne.2.1, hty_ne.2.2⟩ hG'2c hdeg_DC
  refine hno ⟨a, s, ha, hs, fun i hi => ?_⟩
  obtain ⟨p, hp, hplen⟩ := hpaths i hi
  let embDC := Embedding.induce (G := G) (Dᶜ : Set V)
  exact ⟨p.map embDC.toHom, hp.map embDC.injective, (Walk.length_map embDC.toHom p).trans hplen⟩

/-- Claim 15 (`claim:notfeasible`): In Case 2.3 with `H.l = 1, H.S = {s1}, 3 ≤ m`,
(1) for every `fb : FeasibleBlock G oc`, `(fb.B \ {fb.b}) ∩ {y, fb.z'} ≠ ∅`, and
(2) `¬ twoConn (G.induce C)`. -/
lemma claim15_not_feasible {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z s1 : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm3 : 3 ≤ m) (hxy : x ≠ y) (hnyz : ¬ G.Adj y z) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (ht3 : oc.H.typ = 3) (hl1 : oc.H.l = 1) (hs1 : oc.H.S = {s1}) :
    (∀ fb : FeasibleBlock G oc, ∃ v ∈ fb.B, v ≠ fb.b ∧ (v = y ∨ v = fb.z')) ∧
    (compOf G (oc.H.verts : Set V) y ≠ {y} → ¬ twoConn (G.induce (compOf G (oc.H.verts : Set V) y))) := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hH4 : 4 ≤ H.verts.card := by
    have hxTS : x ∉ H.T ∪ H.S := by simp [H.hxT, H.hxS]
    have hcard : H.verts.card = 1 + H.T.card + H.S.card := by
      rw [Core.verts, Finset.card_insert_of_notMem hxTS, Finset.card_union_of_disjoint H.hdisjTS]; omega
    rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hS, hT, _, _, _, _⟩
    · change H.typ = 3 at ht3; omega
    · change H.typ = 3 at ht3; omega
    · change H.l = 1 at hl1; omega
  have hCH : C.ncard + H.verts.card ≤ Fintype.card V := by
    have h := Set.ncard_union_eq (compOf_disjoint (G := G) (X := (H.verts : Set V)) (y := y))
      (Set.toFinite _) (Set.toFinite _)
    have hle : (C ∪ (H.verts : Set V)).ncard ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [h, Set.ncard_coe_finset] at hle; exact hle
  have hpart1 : ∀ fb : FeasibleBlock G oc, ∃ v ∈ fb.B, v ≠ fb.b ∧ (v = y ∨ v = fb.z') := by
    intro fb
    by_contra hno_yz
    push Not at hno_yz
    have ⟨hnoT, hge2⟩ := claim12_subsetSbx ih (by omega) hxy hG hdeg hno oc fb
    have hsub_xs1 : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} ⊆ {x, s1} := by
      rintro u ⟨hu, _⟩; rw [hs1] at hu; simpa using hu
    have hxs1_ne : x ≠ s1 := fun h => H.hxS (by rw [hs1, h]; simp)
    have heq_xs1 : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} = {x, s1} :=
      Set.eq_of_subset_of_ncard_le hsub_xs1 (by rw [Set.ncard_pair hxs1_ne]; exact hge2) (Set.toFinite _)
    have hx_adj : ∃ vx ∈ fb.B, vx ≠ fb.b ∧ G.Adj vx x := by
      have : x ∈ {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} := by rw [heq_xs1]; simp
      exact this.2
    have hs1_adj : ∃ vs ∈ fb.B, vs ≠ fb.b ∧ G.Adj vs s1 := by
      have : s1 ∈ {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb.B, v ≠ fb.b ∧ G.Adj v u} := by rw [heq_xs1]; simp
      exact this.2
    obtain ⟨vx, hvxB, hvxb, hvxx⟩ := hx_adj
    obtain ⟨vs0, hvs0B, hvs0b, hvs0s1⟩ := hs1_adj
    have hxH : x ∈ (H.verts : Set V) := by simp [Core.verts]
    have hs1H : s1 ∈ (H.verts : Set V) := by simp [Core.verts, show s1 ∈ H.S by rw [hs1]; simp]
    have hx_notB : x ∉ fb.B := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub h) hxH
    have hs1_notB : s1 ∉ fb.B := fun h => Set.disjoint_left.mp compOf_disjoint (fb.hB_sub h) hs1H
    have hBC : fb.B.ncard ≤ C.ncard := Set.ncard_le_ncard fb.hB_sub (Set.toFinite _)
    have hw_props : ∀ w ∈ fb.B, w ≠ fb.b → w ≠ fb.z' ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        G.neighborSet w ⊆ fb.B ∪ {x, s1} := by
      intro w hwB hwb
      have hwz' : w ≠ fb.z' := (hno_yz w hwB hwb).2
      obtain ⟨hwy, hwz, _⟩ := fb.hB_no_yz w hwB hwb hwz'
      have hwx : w ≠ x := fun h => hx_notB (h ▸ hwB)
      refine ⟨hwz', hwx, hwy, hwz, fun q hq => ?_⟩
      rcases fb.hB_closed w hwB hwb hwz' q hq with hqB | hqH
      · exact Or.inl hqB
      · have hq' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
        rcases hq' with hqx | hqT | hqS
        · exact Or.inr (Or.inl hqx)
        · exact (hnoT w hwB hwb q hqT hq).elim
        · rw [hs1] at hqS; exact Or.inr (Or.inr (Finset.mem_singleton.mp hqS))
    have hB_ge3 : 3 ≤ fb.B.ncard := by
      obtain ⟨vg, hvgB, hvgb, _⟩ := fb.hB_good
      obtain ⟨_, hgx, hgy, hgz, hgsub⟩ := hw_props vg hvgB hvgb
      have hdeg_g : m + 1 ≤ (G.neighborSet vg).ncard := hdeg vg hgx hgy hgz
      have hdisj : Disjoint (G.neighborSet vg ∩ fb.B) (G.neighborSet vg ∩ ({x, s1} : Set V)) := by
        rw [Set.disjoint_left]
        rintro q ⟨_, hqB⟩ ⟨_, hqxs⟩
        rcases hqxs with rfl | rfl
        · exact hx_notB hqB
        · exact hs1_notB hqB
      have hsplit : (G.neighborSet vg).ncard =
          (G.neighborSet vg ∩ fb.B).ncard + (G.neighborSet vg ∩ ({x, s1} : Set V)).ncard := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hgsub]
      have hle2 : (G.neighborSet vg ∩ ({x, s1} : Set V)).ncard ≤ 2 :=
        (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      have hge2B : 2 ≤ (G.neighborSet vg ∩ fb.B).ncard := by omega
      have hsubB : insert vg (G.neighborSet vg ∩ fb.B) ⊆ fb.B :=
        Set.insert_subset hvgB Set.inter_subset_right
      have hnotmem : vg ∉ G.neighborSet vg ∩ fb.B := fun h => G.loopless.irrefl vg h.1
      have h3 := Set.ncard_le_ncard hsubB (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _)] at h3; omega
    let Ns1 : Set V := {v : V | v ∈ fb.B ∧ G.Adj s1 v}
    by_cases hNs1_2 : 2 ≤ Ns1.ncard
    ·
      have hcard_gt1 : 1 < Ns1.toFinset.card := by rw [← Set.ncard_eq_toFinset_card']; omega
      obtain ⟨u1, hu1', u2, hu2', h12⟩ := Finset.one_lt_card.mp hcard_gt1
      have hu1 : u1 ∈ Ns1 := Set.mem_toFinset.mp hu1'
      have hu2 : u2 ∈ Ns1 := Set.mem_toFinset.mp hu2'
      have hB1_2c : twoConn (G.induce (insert s1 fb.B)) :=
        twoConn_insert_two fb.hB_2c hs1_notB hu1.1 hu2.1 h12 hu1.2 hu2.2
      let B' : Set V := insert x (insert s1 fb.B)
      have hx_notB1 : x ∉ insert s1 fb.B := fun h => by
        rcases Set.mem_insert_iff.mp h with h1 | h2
        · exact hxs1_ne h1
        · exact hx_notB h2
      have hB'_2c : twoConn (addEdge (G.induce B') ⟨x, Set.mem_insert _ _⟩
          ⟨fb.b, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ fb.hb_mem)⟩) :=
        twoConn_addEdge_insert hB1_2c hx_notB1 (Set.mem_insert_of_mem _ fb.hb_mem)
          (Set.mem_insert_of_mem _ hvxB) hvxb hvxx.symm
      have hcard_lt : Fintype.card B' + (G.induce B').edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
        have h1 : Fintype.card B' = fb.B.ncard + 2 := by
          rw [← Nat.card_eq_fintype_card]
          change (insert x (insert s1 fb.B)).ncard = fb.B.ncard + 2
          rw [Set.ncard_insert_of_notMem hx_notB1 (Set.toFinite _),
            Set.ncard_insert_of_notMem hs1_notB (Set.toFinite _)]
        have h2 := ncard_edgeSet_induce_le G B'
        omega
      let x' : B' := ⟨x, Set.mem_insert _ _⟩
      let b' : B' := ⟨fb.b, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ fb.hb_mem)⟩
      let s1' : B' := ⟨s1, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
      have hB'_deg : ∀ w : B', w ≠ x' → w ≠ b' → w ≠ s1' → m + 1 ≤ ((G.induce B').neighborSet w).ncard := by
        intro w hwx hwb hws1
        have hwB : w.1 ∈ fb.B := by
          rcases Set.mem_insert_iff.mp w.2 with h1 | h2
          · exact (hwx (Subtype.ext h1)).elim
          · rcases Set.mem_insert_iff.mp h2 with h3 | h4
            · exact (hws1 (Subtype.ext h3)).elim
            · exact h4
        have hwb1 : w.1 ≠ fb.b := fun h => hwb (Subtype.ext h)
        obtain ⟨_, hwx1, hwy1, hwz1, hsub⟩ := hw_props w.1 hwB hwb1
        have hsub' : G.neighborSet w.1 ⊆ B' := fun q hq => by
          rcases hsub hq with hqB | hqx | hqs1
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hqB)
          · exact Set.mem_insert_iff.mpr (Or.inl hqx)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hqs1))
        have heq : ((G.induce B').neighborSet w).ncard = (G.neighborSet w.1).ncard :=
          Set.ncard_congr (fun q _ => q.1) (fun q hq => hq) (fun _ _ _ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, hsub' hq⟩, hq, rfl⟩)
        rw [heq]; exact hdeg w.1 hwx1 hwy1 hwz1
      obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih (G.induce B') m x' b' s1' hcard_lt (by omega)
        (fun h => hx_notB (by have h' : x = fb.b := congrArg Subtype.val h; have hb := fb.hb_mem; rwa [← h'] at hb))
        ⟨⟨vx, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hvxB)⟩,
          fun h => hx_notB (by have h' : vx = x := congrArg Subtype.val h; have hv := hvxB; rwa [h'] at hv),
          fun h => hvxb (congrArg Subtype.val h),
          fun h => hs1_notB (by have h' : vx = s1 := congrArg Subtype.val h; have hv := hvxB; rwa [h'] at hv)⟩
        hB'_2c hB'_deg
      refine hno ⟨aP + fb.R.length, dP, by omega, hdP, fun i hi => ?_⟩
      obtain ⟨p0, hp0p, hp0len⟩ := hpathsP i hi
      let embB' := Embedding.induce (G := G) B'
      let P : G.Walk x fb.b := p0.map embB'.toHom
      have hPp : P.IsPath := hp0p.map embB'.injective
      have hPmem : ∀ w ∈ P.support, w = x ∨ w = s1 ∨ w ∈ fb.B := fun w hw => by
        change w ∈ (p0.map embB'.toHom).support at hw
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨t, _, rfl⟩ := hw
        rcases Set.mem_insert_iff.mp t.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Set.mem_insert_iff.mp h2)
      refine ⟨P.append fb.R, Walk.isPath_append_of_inter hPp fb.hR_path ?_,
        by rw [Walk.length_append, show P.length = p0.length from Walk.length_map _ _, hp0len]; omega⟩
      intro w hwP hwR
      rcases hPmem w hwP with hwx | hws1 | hwB
      · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1 (hwx ▸ hxH)).elim
      · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1 (hws1 ▸ hs1H)).elim
      · exact (fb.hR_sub w hwR).2 hwB
    ·
      have hNs1_eq : Ns1 = {vs0} :=
        (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (show vs0 ∈ Ns1 from ⟨hvs0B, hvs0s1.symm⟩))
          (by rw [Set.ncard_singleton]; omega) (Set.toFinite _)).symm
      let B' : Set V := insert x fb.B
      let x' : B' := ⟨x, Set.mem_insert _ _⟩
      let b' : B' := ⟨fb.b, Set.mem_insert_of_mem _ fb.hb_mem⟩
      let vs' : B' := ⟨vs0, Set.mem_insert_of_mem _ hvs0B⟩
      have hB'_2c : twoConn (addEdge (G.induce B') x' b') :=
        twoConn_addEdge_insert fb.hB_2c hx_notB fb.hb_mem hvxB hvxb hvxx.symm
      have hcard_lt : Fintype.card B' + (G.induce B').edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
        have h1 : Fintype.card B' = fb.B.ncard + 1 := by
          rw [← Nat.card_eq_fintype_card]; change (insert x fb.B).ncard = fb.B.ncard + 1
          exact Set.ncard_insert_of_notMem hx_notB (Set.toFinite _)
        have h2 := ncard_edgeSet_induce_le G B'
        omega
      have hex_vg : ∃ vg ∈ fb.B, vg ≠ fb.b ∧ vg ≠ vs0 := by
        have hss : ¬ fb.B ⊆ {fb.b, vs0} := fun hsub => by
          have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
          have h2 : ({fb.b, vs0} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
          omega
        rw [Set.not_subset] at hss
        obtain ⟨vg, hvgB, hnot⟩ := hss
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        exact ⟨vg, hvgB, hnot.1, hnot.2⟩
      obtain ⟨vg, hvgB, hvgb, hvgvs⟩ := hex_vg
      have hB'_deg : ∀ w : B', w ≠ x' → w ≠ b' → w ≠ vs' → m + 1 ≤ ((G.induce B').neighborSet w).ncard := by
        intro w hwx hwb hwvs
        have hwB : w.1 ∈ fb.B := (Set.mem_insert_iff.mp w.2).resolve_left (fun h => hwx (Subtype.ext h))
        have hwb1 : w.1 ≠ fb.b := fun h => hwb (Subtype.ext h)
        have hwvs1 : w.1 ≠ vs0 := fun h => hwvs (Subtype.ext h)
        obtain ⟨_, hwx1, hwy1, hwz1, hsub⟩ := hw_props w.1 hwB hwb1
        have hsub' : G.neighborSet w.1 ⊆ B' := fun q hq => by
          rcases hsub hq with hqB | hqx | hqs1
          · exact Set.mem_insert_of_mem _ hqB
          · exact Set.mem_insert_iff.mpr (Or.inl hqx)
          · have hwNs1 : w.1 ∈ Ns1 := ⟨hwB, (hqs1 ▸ hq).symm⟩
            rw [hNs1_eq] at hwNs1; exact (hwvs1 hwNs1).elim
        have heq : ((G.induce B').neighborSet w).ncard = (G.neighborSet w.1).ncard :=
          Set.ncard_congr (fun q _ => q.1) (fun q hq => hq) (fun _ _ _ _ h => Subtype.ext h)
            (fun q hq => ⟨⟨q, hsub' hq⟩, hq, rfl⟩)
        rw [heq]; exact hdeg w.1 hwx1 hwy1 hwz1
      obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih (G.induce B') m x' b' vs' hcard_lt (by omega)
        (fun h => hx_notB (by have h' : x = fb.b := congrArg Subtype.val h; have hb := fb.hb_mem; rwa [← h'] at hb))
        ⟨⟨vg, Set.mem_insert_of_mem _ hvgB⟩,
          fun h => hx_notB (by have h' : vg = x := congrArg Subtype.val h; have hv := hvgB; rwa [h'] at hv),
          fun h => hvgb (congrArg Subtype.val h),
          fun h => hvgvs (congrArg Subtype.val h)⟩ hB'_2c hB'_deg
      refine hno ⟨aP + fb.R.length, dP, by omega, hdP, fun i hi => ?_⟩
      obtain ⟨p0, hp0p, hp0len⟩ := hpathsP i hi
      let embB' := Embedding.induce (G := G) B'
      let P : G.Walk x fb.b := p0.map embB'.toHom
      have hPp : P.IsPath := hp0p.map embB'.injective
      have hPmem : ∀ w ∈ P.support, w = x ∨ w ∈ fb.B := fun w hw => by
        change w ∈ (p0.map embB'.toHom).support at hw
        rw [Walk.support_map, List.mem_map] at hw
        obtain ⟨t, _, rfl⟩ := hw; exact Set.mem_insert_iff.mp t.2
      refine ⟨P.append fb.R, Walk.isPath_append_of_inter hPp fb.hR_path ?_,
        by rw [Walk.length_append, show P.length = p0.length from Walk.length_map _ _, hp0len]; omega⟩
      intro w hwP hwR
      rcases hPmem w hwP with hwx | hwB
      · exact (Set.disjoint_left.mp compOf_disjoint (fb.hR_sub w hwR).1 (hwx ▸ hxH)).elim
      · exact (fb.hR_sub w hwR).2 hwB
  refine ⟨hpart1, ?_⟩
  intro hC_ne hC2c
  obtain ⟨fb, hB_eq, hb_eq, hz'_eq⟩ := feasibleBlock_of_twoConn hxy hnyz hG oc hC_ne hC2c
  obtain ⟨v, hvB, hvb, hv_yz'⟩ := hpart1 fb
  rw [hB_eq] at hvB; rw [hb_eq] at hvb; rw [hz'_eq] at hv_yz'
  have hvz : v = z := hv_yz'.resolve_left hvb
  have hzC : z ∈ C := hvz ▸ hvB
  have hzy : z ≠ y := hvz ▸ hvb
  obtain ⟨c, hcC, hcy, t, htT, hct⟩ :=
    (claim14_m3_and_T_meets_C ih (by omega) hxy hG hdeg hno H ht3 hl1 hs1).2 hzC hzy
  exact (claim12_subsetSbx ih (by omega) hxy hG hdeg hno oc fb).1 c
    (hB_eq.symm ▸ hcC) (hb_eq.symm ▸ hcy) t htT hct

/-- Claim 16 (`claim:if Bp has order>=3`): In Case 2.3 with `H.l = 1` and `|N_G(v) ∩ V(H)| ≤ 1`
for all `v ∈ NC`, in a `BlockChain ch` of `(G.induce C, z, y)` with `3 ≤ (ch.B p).ncard`,
no vertex in `⋃_{i < p} ch.B i` is adjacent to `H.T`. -/
lemma claim16_left_no_T {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hxy : x ≠ y) (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (oc : OptimalCore G x y z) (hl1 : oc.H.l = 1)
    (hNC_le1 : ∀ v ∈ compOf G (oc.H.verts : Set V) y, v ≠ y → v ≠ z →
      (G.induce (compOf G (oc.H.verts : Set V) y \ {v})).Connected →
      (G.neighborSet v ∩ (oc.H.verts : Set V)).ncard ≤ 1)
    (hzC : z ∈ compOf G (oc.H.verts : Set V) y)
    (ch : BlockChain (G.induce (compOf G (oc.H.verts : Set V) y))
      ⟨z, hzC⟩ ⟨y, mem_compOf_self (by simpa using oc.H.hy_notMem_verts hxy)⟩)
    (p : Fin ch.len) (hge3 : 3 ≤ (ch.B p).ncard) :
    ∀ i : Fin ch.len, i.1 < p.1 → ∀ u ∈ ch.B i, ∀ t ∈ oc.H.T, ¬ G.Adj u.1 t := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  intro i0 hi0p u0 hu0B t0 ht0T hu0t0
  obtain ⟨fb, hB_eq, hb_eq, hz'_eq⟩ := BlockChain.toFeasibleBlock hxy hG oc hzC ch p hge3
  let Bp : Set V := Subtype.val '' (ch.B p)
  change fb.B = Bp at hB_eq
  let z'C : C := ch.c ⟨p.1, by omega⟩
  let bC : C := ch.c ⟨p.1 + 1, by omega⟩
  have hBp_2c : twoConn (G.induce Bp) := hB_eq ▸ fb.hB_2c
  have hBp_sub : Bp ⊆ C := hB_eq ▸ fb.hB_sub
  have hz'Bp : z'C.1 ∈ Bp := ⟨z'C, ch.hmem_left p, rfl⟩
  have hbBp : bC.1 ∈ Bp := ⟨bC, ch.hmem_right p, rfl⟩
  have hzb_ne : z'C.1 ≠ bC.1 := fun h => ch.hne_ends p (Subtype.ext h)
  have hcard_lt : Fintype.card Bp + (G.induce Bp).edgeSet.ncard < Fintype.card V + G.edgeSet.ncard := by
    have hH3 : 3 ≤ H.verts.card := H.three_le_card_verts
    have hCH : C.ncard + H.verts.card ≤ Fintype.card V := by
      have h := Set.ncard_union_eq (compOf_disjoint (G := G) (X := (H.verts : Set V)) (y := y))
        (Set.toFinite _) (Set.toFinite _)
      have hle : (C ∪ (H.verts : Set V)).ncard ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [h, Set.ncard_coe_finset] at hle; exact hle
    have hBpC : Bp.ncard ≤ C.ncard := Set.ncard_le_ncard hBp_sub (Set.toFinite _)
    have h1 : Fintype.card Bp = Bp.ncard := by rw [← Nat.card_eq_fintype_card]; rfl
    have h2 := ncard_edgeSet_induce_le G Bp
    omega
  obtain ⟨vg, hvgB, hvgb, hvgz'⟩ := fb.hB_good
  rw [hB_eq] at hvgB; rw [hb_eq] at hvgb; rw [hz'_eq] at hvgz'
  let z'v : Bp := ⟨z'C.1, hz'Bp⟩
  let bv : Bp := ⟨bC.1, hbBp⟩
  have hBp_deg : ∀ w : Bp, w ≠ z'v → w ≠ bv → w ≠ z'v →
      (m - 1) + 1 ≤ ((G.induce Bp).neighborSet w).ncard := by
    intro w hwz' hwb _
    have hwz'1 : w.1 ≠ z'C.1 := fun h => hwz' (Subtype.ext h)
    have hwb1 : w.1 ≠ bC.1 := fun h => hwb (Subtype.ext h)
    obtain ⟨u, huB, huw⟩ := w.2
    have hwy_z := fb.hB_no_yz w.1 (hB_eq.symm ▸ w.2) (hb_eq.symm ▸ hwb1) (hz'_eq.symm ▸ hwz'1)
    have hwx : w.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint (huw ▸ u.2) (by simp [Core.verts, h])
    have hnc : (G.induce (C \ {w.1})).Connected := by
      have h1 := ch.noncut_of_mem_interior p huB
        (fun h => hwz'1 (huw.symm.trans (congrArg Subtype.val h)))
        (fun h => hwb1 (huw.symm.trans (congrArg Subtype.val h)))
      have h2 := (connected_sdiff_singleton_iff u.2).mpr h1
      rwa [huw] at h2
    have hle1 : (G.neighborSet w.1 ∩ (H.verts : Set V)).ncard ≤ 1 :=
      hNC_le1 w.1 (huw ▸ u.2) hwy_z.1 hwy_z.2.1 hnc
    have hsub : G.neighborSet w.1 ⊆ Bp ∪ (H.verts : Set V) := fun q hq => by
      have h := fb.hB_closed w.1 (hB_eq.symm ▸ w.2) (hb_eq.symm ▸ hwb1) (hz'_eq.symm ▸ hwz'1) q hq
      rwa [hB_eq] at h
    have hdisj : Disjoint (G.neighborSet w.1 ∩ Bp) (G.neighborSet w.1 ∩ (H.verts : Set V)) :=
      (compOf_disjoint.mono_left hBp_sub).mono Set.inter_subset_right Set.inter_subset_right
    have hsplit : (G.neighborSet w.1).ncard =
        (G.neighborSet w.1 ∩ Bp).ncard + (G.neighborSet w.1 ∩ (H.verts : Set V)).ncard := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
    have heq : ((G.induce Bp).neighborSet w).ncard = (G.neighborSet w.1 ∩ Bp).ncard :=
      Set.ncard_congr (fun q _ => q.1) (fun q hq => ⟨hq, q.2⟩) (fun _ _ _ _ h => Subtype.ext h)
        (fun q ⟨hq, hqB⟩ => ⟨⟨q, hqB⟩, hq, rfl⟩)
    have hdeg_w := hdeg w.1 hwx hwy_z.1 hwy_z.2.1
    rw [heq]; omega
  obtain ⟨aP, dP, haP, hdP, hpathsP⟩ := ih (G.induce Bp) (m - 1) z'v bv z'v hcard_lt (by omega)
    (fun h : z'v = bv => hzb_ne (congrArg (Subtype.val : Bp → V) h))
    ⟨⟨vg, hvgB⟩, fun h => hvgz' (congrArg Subtype.val h), fun h => hvgb (congrArg Subtype.val h),
      fun h => hvgz' (congrArg Subtype.val h)⟩ (twoConn_addEdge_of_twoConn hBp_2c z'v bv) hBp_deg
  obtain ⟨R0, hR0p, hR0supp, _⟩ := ch.exists_suffix_path_avoiding p none (fun _ h => by cases h)
  let embC := Embedding.induce (G := G) C
  let R' : G.Walk bC.1 y := R0.map embC.toHom
  have hR'p : R'.IsPath := hR0p.map embC.injective
  have hR'supp : ∀ w ∈ R'.support, ∃ u ∈ R0.support, u.1 = w := fun w hw => by
    change w ∈ (R0.map embC.toHom).support at hw
    rw [Walk.support_map, List.mem_map] at hw; exact hw
  let LeftC : Set C := {u : C | ∃ j : Fin ch.len, j.1 < p.1 ∧ u ∈ ch.B j}
  let LeftV : Set V := Subtype.val '' LeftC
  have hp_pos : 0 < p.1 := by omega
  have hz'L : z'C ∈ LeftC := ⟨⟨p.1 - 1, by omega⟩, by dsimp only; omega, by
    have h := ch.hmem_right ⟨p.1 - 1, by omega⟩
    have h1 : ch.c ⟨p.1 - 1 + 1, by omega⟩ = z'C := congrArg ch.c (Fin.ext (by dsimp only; omega))
    rwa [h1] at h⟩
  have hLeft_reach : (G.induce LeftV).Reachable ⟨u0.1, ⟨u0, ⟨i0, hi0p, hu0B⟩, rfl⟩⟩
      ⟨z'C.1, ⟨z'C, hz'L, rfl⟩⟩ := by
    have hstep : ∀ (k : ℕ) (hk : k < p.1) (w1 w2 : C) (hw1 : w1 ∈ ch.B ⟨k, by omega⟩)
        (hw2 : w2 ∈ ch.B ⟨k, by omega⟩),
        (G.induce LeftV).Reachable
          ⟨w1.1, ⟨w1, ⟨⟨k, by omega⟩, hk, hw1⟩, rfl⟩⟩
          ⟨w2.1, ⟨w2, ⟨⟨k, by omega⟩, hk, hw2⟩, rfl⟩⟩ := by
      intro k hk w1 w2 hw1 hw2
      obtain ⟨q⟩ := (ch.htwoConn ⟨k, by omega⟩).1 ⟨w1, hw1⟩ ⟨w2, hw2⟩
      let f : (G.induce C).induce (ch.B ⟨k, by omega⟩) →g G.induce LeftV :=
        ⟨fun t => ⟨t.1.1, ⟨t.1, ⟨⟨k, by omega⟩, hk, t.2⟩, rfl⟩⟩, fun hadj => hadj⟩
      exact Reachable.map f ⟨q⟩
    have htoRight : ∀ (d : ℕ) (hd : d < p.1) (w : C) (hw : w ∈ ch.B ⟨p.1 - 1 - d, by omega⟩),
        (G.induce LeftV).Reachable
          ⟨w.1, ⟨w, ⟨⟨p.1 - 1 - d, by omega⟩, by dsimp only; omega, hw⟩, rfl⟩⟩
          ⟨z'C.1, ⟨z'C, hz'L, rfl⟩⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd w hw
        have hz'm : z'C ∈ ch.B ⟨p.1 - 1 - 0, by omega⟩ := by
          have h := ch.hmem_right ⟨p.1 - 1 - 0, by omega⟩
          have h1 : ch.c ⟨p.1 - 1 - 0 + 1, by omega⟩ = z'C := congrArg ch.c (Fin.ext (by dsimp only; omega))
          rwa [h1] at h
        exact hstep (p.1 - 1 - 0) (by omega) w z'C hw hz'm
      | succ d ih =>
        intro hd w hw
        let mid := ch.c ⟨p.1 - 1 - d, by omega⟩
        have hmidL : mid ∈ ch.B ⟨p.1 - 1 - (d + 1), by omega⟩ := by
          have h := ch.hmem_right ⟨p.1 - 1 - (d + 1), by omega⟩
          have h1 : ch.c ⟨p.1 - 1 - (d + 1) + 1, by omega⟩ = mid := congrArg ch.c (Fin.ext (by dsimp only; omega))
          rwa [h1] at h
        have hmidR : mid ∈ ch.B ⟨p.1 - 1 - d, by omega⟩ := ch.hmem_left ⟨p.1 - 1 - d, by omega⟩
        exact (hstep (p.1 - 1 - (d + 1)) (by omega) w mid hw hmidL).trans (ih (by omega) mid hmidR)
    have hd_eq : p.1 - 1 - (p.1 - 1 - i0.1) = i0.1 := by omega
    exact htoRight (p.1 - 1 - i0.1) (by omega) u0 (by convert hu0B using 2; exact Fin.ext hd_eq)
  obtain ⟨qL0⟩ := hLeft_reach
  let embL := Embedding.induce (G := G) LeftV
  let qL : G.Walk u0.1 z'C.1 := qL0.toPath.1.map embL.toHom
  have hqLp : qL.IsPath := qL0.toPath.2.map embL.injective
  have hqL_mem : ∀ w ∈ qL.support, w ∈ LeftV := fun w hw => by
    change w ∈ (qL0.toPath.1.map embL.toHom).support at hw
    rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
  have hLeft_subC : LeftV ⊆ C := by rintro _ ⟨u, _, rfl⟩; exact u.2
  obtain ⟨aQ, dQ, haQ, hdQ, _, _, _, hpathsT⟩ := H.paths_to_T
  let tailL : G.Walk t0 z'C.1 := Walk.cons hu0t0.symm qL
  have htailLp : tailL.IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨fun ht0L => Set.disjoint_left.mp compOf_disjoint (hLeft_subC (hqL_mem t0 ht0L))
      (by simp [Core.verts, show t0 ∈ H.T from ht0T]), hqLp.support_nodup⟩
  have hadm : HasAdmPaths G x y ((m - 1) + (H.l + 1) - 1) := by
    apply combine_semiAdmPaths (m - 1) (H.l + 1) (aP + R'.length) dP (aQ + tailL.length) dQ
      (by omega) (by omega) (by omega) (by omega) hdP hdQ
    intro i hi
    obtain ⟨p0, hp0p, hp0len⟩ := hpathsP i hi
    let embBp := Embedding.induce (G := G) Bp
    let P : G.Walk z'C.1 bC.1 := p0.map embBp.toHom
    have hPp : P.IsPath := hp0p.map embBp.injective
    have hPmem : ∀ w ∈ P.support, w ∈ Bp := fun w hw => by
      change w ∈ (p0.map embBp.toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw; obtain ⟨t, _, rfl⟩ := hw; exact t.2
    have hPRp : (P.append R').IsPath := Walk.isPath_append_of_inter hPp hR'p fun w hwP hwR => by
      obtain ⟨u, huR0, rfl⟩ := hR'supp w hwR
      obtain ⟨u', hu'B, heq⟩ := hPmem u.1 hwP
      have huu' : u = u' := Subtype.ext heq.symm; subst huu'
      rcases hR0supp u huR0 with ⟨j, hpj, huj⟩ | hu_eq
      · exact congrArg Subtype.val (ch.hinter p j hpj u hu'B huj).2
      · exact congrArg Subtype.val hu_eq
    refine ⟨z'C.1, P.append R', hPRp,
      by rw [Walk.length_append, show P.length = p0.length from Walk.length_map _ _, hp0len]; omega,
      fun j hj => ?_⟩
    obtain ⟨qH, hqHp, hqHlen, hqHmem⟩ := hpathsT t0 ht0T j hj
    have hqQ_p : (qH.append tailL).IsPath := Walk.isPath_append_of_inter hqHp htailLp fun w hwH hwTL => by
      simp only [tailL, Walk.support_cons, List.mem_cons] at hwTL
      rcases hwTL with rfl | hwL
      · rfl
      · exact (Set.disjoint_left.mp compOf_disjoint (hLeft_subC (hqL_mem w hwL)) (hqHmem w hwH)).elim
    refine ⟨qH.append tailL, hqQ_p, by rw [Walk.length_append, hqHlen]; omega, fun w hwQ hwPR => ?_⟩
    have hw_notH : w ∉ (H.verts : Set V) := by
      rw [Walk.support_append] at hwPR
      rcases List.mem_append.mp hwPR with hwP | hwR
      · exact fun h => Set.disjoint_left.mp compOf_disjoint (hBp_sub (hPmem w hwP)) h
      · obtain ⟨u, _, rfl⟩ := hR'supp w (List.mem_of_mem_tail hwR)
        exact fun h => Set.disjoint_left.mp compOf_disjoint u.2 h
    have hwL : w ∈ LeftV := by
      rw [Walk.support_append] at hwQ
      rcases List.mem_append.mp hwQ with hwH | hwTL
      · exact (hw_notH (hqHmem w hwH)).elim
      · simp only [tailL, Walk.support_cons, List.tail_cons] at hwTL
        exact hqL_mem w hwTL
    obtain ⟨u, ⟨k, hkp, huk⟩, rfl⟩ := hwL
    rw [Walk.support_append] at hwPR
    rcases List.mem_append.mp hwPR with hwP | hwR
    · obtain ⟨u', hu'B, heq⟩ := hPmem u.1 hwP
      have huu' : u = u' := Subtype.ext heq.symm; subst huu'
      obtain ⟨h1, h2⟩ := ch.hinter k p hkp u huk hu'B
      exact congrArg Subtype.val (h2.trans (congrArg ch.c (Fin.ext (by dsimp only at h1 ⊢; exact h1.symm))))
    · obtain ⟨u', hu'R0, heq⟩ := hR'supp u.1 (List.mem_of_mem_tail hwR)
      have huu' : u = u' := Subtype.ext heq.symm; subst huu'
      rcases hR0supp u hu'R0 with ⟨r, hpr, hur⟩ | hu_eq
      · obtain ⟨h1, _⟩ := ch.hinter k r (by omega) u huk hur; omega
      · have huBp : u ∈ ch.B p := hu_eq ▸ ch.hmem_right p
        obtain ⟨h1, h2⟩ := ch.hinter k p hkp u huk huBp
        have hcb : z'C = bC := (congrArg ch.c (Fin.ext (by dsimp only at h1 ⊢; exact h1))).trans (h2.symm.trans hu_eq)
        exact (hzb_ne (congrArg Subtype.val hcb)).elim
  obtain ⟨a, s, ha, hs, hlen⟩ := hadm
  change H.l = 1 at hl1
  exact hno ⟨a, s, ha, hs, fun i hi => hlen i (by omega)⟩

/-- Case 2.3: In Case 2 (`C ≠ {y}`), `H` cannot be of type 3. -/
lemma case2_3_contra {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {x y z : V} (ih : IndHyp (Fintype.card V + G.edgeSet.ncard))
    (hm : 2 ≤ m) (hcard5 : 5 ≤ Fintype.card V) (hxy : x ≠ y)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hG : twoConn G)
    (hdeg : ∀ v : V, v ≠ x → v ≠ y → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard)
    (hno : ¬ HasAdmPaths G x y m)
    (hXY : OptimalXY G x y z) (oc : OptimalCore G x y z)
    (hC_ne : compOf G (oc.H.verts : Set V) y ≠ {y})
    (fb0 : FeasibleBlock G oc) (ht3 : oc.H.typ = 3) :
    False := by
  classical
  let H := oc.H
  let C := compOf G (H.verts : Set V) y
  have hyC : y ∈ C := mem_compOf_self (by simpa using H.hy_notMem_verts hxy)
  have hCconn : (G.induce C).Connected := compOf_connected (by simpa using H.hy_notMem_verts hxy)
  obtain ⟨hl1, ⟨s1, hs1⟩, hNC_le1⟩ := claim13_l_eq_one ih hm hxy hG hdeg hno oc fb0 ht3
  have ⟨hm3, hT_meets_Cy⟩ := claim14_m3_and_T_meets_C ih hm hxy hG hdeg hno H ht3 hl1 hs1
  have ⟨h15_1, h15_2⟩ := claim15_not_feasible ih hm3 hxy hnyz hG hdeg hno oc ht3 hl1 hs1
  have hC_not2c : ¬ twoConn (G.induce C) := h15_2 hC_ne
  have hCcard2 : 2 ≤ Fintype.card C := by
    have hex : ∃ u ∈ C, u ≠ y := by
      by_contra hall; push Not at hall
      exact hC_ne (Set.Subset.antisymm (fun u hu => Set.mem_singleton_iff.mpr (hall u hu))
        (Set.singleton_subset_iff.mpr hyC))
    obtain ⟨u, huC, huy⟩ := hex
    have h1 : ({⟨y, hyC⟩, ⟨u, huC⟩} : Finset C).card = 2 :=
      Finset.card_pair (fun h => huy (congrArg Subtype.val h).symm)
    exact h1 ▸ Finset.card_le_univ _
  let zOpt : Option C := if hzC : z ∈ C then some ⟨z, hzC⟩ else none
  rcases connected_trichotomy (G.induce C) hCconn hCcard2 ⟨y, hyC⟩ zOpt with
    h2c | ⟨b', B0, hb', hB0ne, hB02c, hB0closed, hB0noyz⟩ | ⟨z0, hzOpt, hz0y, hroot⟩
  · exact hC_not2c h2c
  ·
    have hnoyz' : ∀ u ∈ B0, u ≠ b' → u.1 ≠ y ∧ u.1 ≠ z := fun u hu hub' => by
      obtain ⟨huy, huzOpt⟩ := hB0noyz u hu hub'
      refine ⟨fun h => huy (Subtype.ext h), fun h => ?_⟩
      have hzC : z ∈ C := h ▸ u.2
      exact huzOpt ⟨z, hzC⟩ (by simp [zOpt, hzC]) (Subtype.ext h)
    obtain ⟨fb, hB_eq, hb_eq, hz'_eq⟩ := feasibleBlock_of_endBlock hxy hG oc hb' hB0ne hB02c hB0closed hnoyz'
    obtain ⟨v, hvB, hvb, hv_yz'⟩ := h15_1 fb
    rw [hB_eq] at hvB; rw [hb_eq] at hvb; rw [hz'_eq] at hv_yz'
    obtain ⟨u, huB0, rfl⟩ := hvB
    have hub' : u ≠ b' := fun h => hvb (congrArg Subtype.val h)
    rcases hv_yz' with h1 | h2
    · exact (hnoyz' u huB0 hub').1 h1
    · exact (hnoyz' u huB0 hub').2 h2
  ·
    have hzC : z ∈ C := by by_cases h : z ∈ C; exact h; simp [zOpt, h] at hzOpt
    have hz0_eq : z0 = ⟨z, hzC⟩ := by simp [zOpt, hzC] at hzOpt; exact hzOpt.symm
    subst hz0_eq
    have hzy : z ≠ y := fun h => hz0y (Subtype.ext h)
    obtain ⟨ch⟩ := exists_blockChain_of_rooted (Fintype.card C) (G.induce C)
      ⟨z, hzC⟩ ⟨y, hyC⟩ le_rfl hz0y hCconn hroot
    have hlen2 : 2 ≤ ch.len := by
      have := ch.hlen
      by_contra hlt
      have hlen1 : ch.len = 1 := by omega
      have hB0_univ : ch.B ⟨0, by omega⟩ = Set.univ := by
        ext u; simp only [Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := ch.hcover u
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        exact hi0 ▸ hi
      exact hC_not2c ((ch.htwoConn ⟨0, by omega⟩).iso
        ⟨⟨fun u => u.1, fun u => ⟨u, by rw [hB0_univ]; trivial⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩)
    let GoodP : Finset (Fin ch.len) := Finset.univ.filter fun i => 3 ≤ (ch.B i).ncard
    have hGoodP_ne : GoodP.Nonempty := by
      obtain ⟨p0, hp0⟩ := claim11_blockChain_exists_ge3 ih hm hcard5 hxy hnxy hnxz hnyz hG
        hdeg hno hXY oc hzC hzy.symm ch hlen2
      exact ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩⟩
    let p : Fin ch.len := GoodP.max' hGoodP_ne
    have hp_ge3 : 3 ≤ (ch.B p).ncard := (Finset.mem_filter.mp (Finset.max'_mem GoodP hGoodP_ne)).2
    have hp_max : ∀ i : Fin ch.len, p.1 < i.1 → (ch.B i).ncard ≤ 2 := by
      intro i hip
      by_contra hgt
      have hiG : i ∈ GoodP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hle := Finset.le_max' GoodP i hiG
      exact not_lt_of_ge hle hip
    obtain ⟨fb_p, hBp_eq, hbp_eq, _⟩ := BlockChain.toFeasibleBlock hxy hG oc hzC ch p hp_ge3
    have ⟨hBp_noT, hBp_ge2⟩ := claim12_subsetSbx ih hm hxy hG hdeg hno oc fb_p
    have hLeft_noT := claim16_left_no_T ih hm hxy hG hdeg hno oc hl1 hNC_le1 hzC ch p hp_ge3
    have hsmall_eq : ∀ i : Fin ch.len, p.1 < i.1 →
        ch.B i = {ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} := by
      intro i hip
      have hsub : {ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} ⊆ ch.B i := by
        intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl; exact ch.hmem_left i; exact ch.hmem_right i
      have h2 : ({ch.c ⟨i.1, by omega⟩, ch.c ⟨i.1 + 1, by omega⟩} : Set C).ncard = 2 :=
        Set.ncard_pair (ch.hne_ends i)
      exact (Set.eq_of_subset_of_ncard_le hsub (by have := hp_max i hip; omega) (Set.toFinite _)).symm
    have hp_lt_last : p.1 + 1 < ch.len := by
      by_contra hge
      have hplast : p.1 + 1 = ch.len := by omega
      have hbp_y : fb_p.b = y := by
        rw [hbp_eq]
        exact congrArg Subtype.val ((congrArg ch.c (Fin.ext hplast)).trans ch.hclast)
      obtain ⟨c, hcC, hcy, t, htT, hct⟩ := hT_meets_Cy hzC hzy
      obtain ⟨i, hi⟩ := ch.hcover ⟨c, hcC⟩
      by_cases hip : i.1 < p.1
      · exact hLeft_noT i hip ⟨c, hcC⟩ hi t htT hct
      · have hieq : i = p := Fin.ext (by omega)
        exact hBp_noT c (hBp_eq.symm ▸ ⟨⟨c, hcC⟩, hieq ▸ hi, rfl⟩) (hbp_y.symm ▸ hcy) t htT hct
    let ct1 : C := ch.c ⟨ch.len - 1, by omega⟩
    have hBlast : ch.B ⟨ch.len - 1, by omega⟩ = {ct1, ⟨y, hyC⟩} := by
      have h := hsmall_eq ⟨ch.len - 1, by omega⟩ (by dsimp only; omega)
      have hlast : ch.c ⟨ch.len - 1 + 1, by omega⟩ = ⟨y, hyC⟩ :=
        (congrArg ch.c (Fin.ext (by dsimp only; omega))).trans ch.hclast
      rwa [hlast] at h
    have hNyC_sub : G.neighborSet y ∩ C ⊆ {ct1.1} := by
      rintro w ⟨hyw, hwC⟩
      obtain ⟨i, hyi, hwi⟩ := ch.hedges ⟨y, hyC⟩ ⟨w, hwC⟩ hyw
      have hi_last : i = ⟨ch.len - 1, by omega⟩ := by
        by_contra hne
        have hilt : i.1 < ch.len - 1 := by have := i.2; have : i.1 ≠ ch.len - 1 := fun h => hne (Fin.ext h); omega
        have hylast : ⟨y, hyC⟩ ∈ ch.B ⟨ch.len - 1, by omega⟩ := by rw [hBlast]; simp
        obtain ⟨h1, h2⟩ := ch.hinter i ⟨ch.len - 1, by omega⟩ hilt ⟨y, hyC⟩ hyi hylast
        have hyct1 : (⟨y, hyC⟩ : C) = ct1 := h2.trans (congrArg ch.c (Fin.ext (by dsimp only at h1 ⊢; omega)))
        have hne_end := ch.hne_ends ⟨ch.len - 1, by omega⟩
        have hlast : ch.c ⟨ch.len - 1 + 1, by omega⟩ = ⟨y, hyC⟩ :=
          (congrArg ch.c (Fin.ext (by dsimp only; omega))).trans ch.hclast
        exact hne_end (hyct1.symm.trans hlast.symm)
      rw [hi_last, hBlast] at hwi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
      rcases hwi with h1 | h2
      · exact congrArg Subtype.val h1
      · exact (G.ne_of_adj hyw (congrArg Subtype.val h2).symm).elim
    have hx_adj : ∃ vx ∈ fb_p.B, vx ≠ fb_p.b ∧ G.Adj vx x := by
      have hsub : {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb_p.B, v ≠ fb_p.b ∧ G.Adj v u} ⊆ {x, s1} := by
        rintro u ⟨hu, _⟩; rw [hs1] at hu; simpa using hu
      have hxs1_ne : x ≠ s1 := fun h => H.hxS (by rw [hs1, h]; simp)
      have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hxs1_ne]; exact hBp_ge2) (Set.toFinite _)
      have : x ∈ {u : V | u ∈ insert x oc.H.S ∧ ∃ v ∈ fb_p.B, v ≠ fb_p.b ∧ G.Adj v u} := by rw [heq]; simp
      exact this.2
    obtain ⟨vx, hvxB, hvxb, hvxx⟩ := hx_adj
    rcases H.hspec with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hScard, hTcard, hxT, hTS, _, _⟩
    · change H.typ = 3 at ht3; omega
    · change H.typ = 3 at ht3; omega
    have hvx_notT : vx ∉ H.T := fun h => Set.disjoint_left.mp compOf_disjoint (fb_p.hB_sub hvxB)
      (by simp [Core.verts, show vx ∈ oc.H.T from h])
    have hNx_sub : insert vx (H.T : Set V) ⊆ G.neighborSet x := by
      intro w hw; rcases Set.mem_insert_iff.mp hw with rfl | hwT
      · exact hvxx.symm
      · exact hxT w hwT
    have hdegx_ge : H.T.card + 1 ≤ (G.neighborSet x).ncard := by
      have h := Set.ncard_le_ncard hNx_sub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hvx_notT (Set.toFinite _), Set.ncard_coe_finset] at h; exact h
    have hty_eq : minCoreType G x y = minCoreType G y x := by
      have h1 : minCoreType G x y = 3 := by rw [← oc.hmin_typ, ht3]
      have h2 := hXY.1
      have h3 := minCoreType_le_three G y x
      omega
    have hmin_yx : minCoreType G y x = 3 := by rw [← hty_eq, ← oc.hmin_typ, ht3]
    have hdegy_ge : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := hXY.2.1 hty_eq
    have hysplit : (G.neighborSet y).ncard =
        (G.neighborSet y ∩ C).ncard + (G.neighborSet y ∩ (H.verts : Set V)).ncard := by
      have hsub : G.neighborSet y ⊆ C ∪ (H.verts : Set V) := fun q hq => compOf_closed hyC hq
      have hdisj : Disjoint (G.neighborSet y ∩ C) (G.neighborSet y ∩ (H.verts : Set V)) :=
        compOf_disjoint.mono Set.inter_subset_right Set.inter_subset_right
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hsub]
    have hNyC_le1 : (G.neighborSet y ∩ C).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hNyC_sub (Set.toFinite _)
    have hNyH_ge : H.T.card ≤ (G.neighborSet y ∩ (H.verts : Set V)).ncard := by omega
    have hno_tri_y : ∀ a b : V, a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y →
        G.Adj y a → G.Adj y b → ¬ G.Adj a b := by
      intro a b hab hax hbx hay hby hya hyb hadj
      let Hy1 : Core G y x := {
        typ := 1, l := 1, T := {a, b}, S := ∅, htyp := Or.inl rfl
        hxT := by simp [hay.symm, hby.symm], hxS := by simp
        hyT := by simp [hax.symm, hbx.symm], hyS := by simp
        hdisjTS := Finset.disjoint_empty_right _
        hspec := Or.inl ⟨rfl, le_rfl, rfl, Finset.card_pair hab,
          fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with hta | htb; rw [hta]; exact hya; rw [htb]; exact hyb,
          fun u hu v hv huv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact hadj
            · exact hadj.symm
            · exact (huv rfl).elim⟩
      }
      have hle1 : minCoreType G y x ≤ 1 := (minCoreType_spec ⟨Hy1⟩).2 Hy1
      omega
    have hs1S : s1 ∈ H.S := by rw [hs1]; simp
    have hy_nos1 : ¬ G.Adj y s1 := by
      intro hys1
      have hNyH_sub : G.neighborSet y ∩ (H.verts : Set V) ⊆ insert s1 (H.T : Set V) := by
        rintro q ⟨hyq, hqH⟩
        have hq' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
        rcases hq' with hqx | hqT | hqS
        · exact (hnxy (hqx ▸ hyq).symm).elim
        · exact Set.mem_insert_of_mem _ hqT
        · rw [hs1] at hqS; exact Set.mem_insert_iff.mpr (Or.inl (Finset.mem_singleton.mp hqS))
      have hex_t : ∃ t ∈ H.T, G.Adj y t := by
        by_contra hall; push Not at hall
        have hsub : G.neighborSet y ∩ (H.verts : Set V) ⊆ {s1} := fun q hq => by
          rcases Set.mem_insert_iff.mp (hNyH_sub hq) with rfl | hqT
          · rfl
          · exact (hall q hqT hq.1).elim
        have hle1 : (G.neighborSet y ∩ (H.verts : Set V)).ncard ≤ 1 := by
          simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      obtain ⟨t, htT, hyt⟩ := hex_t
      exact hno_tri_y t s1 (fun h => Finset.disjoint_left.mp H.hdisjTS htT (h ▸ hs1S))
        (fun h => H.hxT (h ▸ htT)) (fun h => H.hxS (h ▸ hs1S))
        (fun h => H.hyT (h ▸ htT)) (fun h => H.hyS (h ▸ hs1S)) hyt hys1 (hTS t htT s1 hs1S)
    have hNyH_subT : G.neighborSet y ∩ (H.verts : Set V) ⊆ (H.T : Set V) := by
      rintro q ⟨hyq, hqH⟩
      have hq' : q = x ∨ q ∈ H.T ∨ q ∈ H.S := by simpa [Core.verts] using hqH
      rcases hq' with hqx | hqT | hqS
      · exact (hnxy (hqx ▸ hyq).symm).elim
      · exact hqT
      · rw [hs1] at hqS; exact (hy_nos1 (Finset.mem_singleton.mp hqS ▸ hyq)).elim
    have hNyH_leT : (G.neighborSet y ∩ (H.verts : Set V)).ncard ≤ H.T.card := by
      rw [← Set.ncard_coe_finset H.T]; exact Set.ncard_le_ncard hNyH_subT (Set.toFinite _)
    have hNyH_eqT : G.neighborSet y ∩ (H.verts : Set V) = (H.T : Set V) :=
      Set.eq_of_subset_of_ncard_le hNyH_subT (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
    have hNyC_eq : G.neighborSet y ∩ C = {ct1.1} :=
      Set.eq_of_subset_of_ncard_le hNyC_sub (by simp; omega) (Set.toFinite _)
    have hy_ct1 : G.Adj y ct1.1 := by
      have : ct1.1 ∈ G.neighborSet y ∩ C := by rw [hNyC_eq]; simp
      exact this.1
    have hct1_y : ct1.1 ≠ y := (G.ne_of_adj hy_ct1).symm
    have hct1_x : ct1.1 ≠ x := fun h => Set.disjoint_left.mp compOf_disjoint ct1.2 (by simp [Core.verts, h])
    have hct1_noT : ∀ t ∈ H.T, ¬ G.Adj ct1.1 t := by
      intro t htT hct1t
      have hyt : G.Adj y t := by
        have : t ∈ G.neighborSet y ∩ (H.verts : Set V) := by rw [hNyH_eqT]; exact htT
        exact this.1
      have hct1_t : ct1.1 ≠ t := G.ne_of_adj hct1t
      exact hno_tri_y ct1.1 t hct1_t hct1_x (fun h => H.hxT (h ▸ htT)) hct1_y (fun h => H.hyT (h ▸ htT))
        hy_ct1 hyt hct1t
    have hp_lt_pen : p.1 + 2 < ch.len := by
      by_contra hge
      have hppen : p.1 + 1 = ch.len - 1 := by omega
      have hbp_ct1 : fb_p.b = ct1.1 := by
        rw [hbp_eq]; exact congrArg Subtype.val (congrArg ch.c (Fin.ext hppen))
      obtain ⟨c, hcC, hcy, t, htT, hct⟩ := hT_meets_Cy hzC hzy
      obtain ⟨i, hi⟩ := ch.hcover ⟨c, hcC⟩
      by_cases hip : i.1 < p.1
      · exact hLeft_noT i hip ⟨c, hcC⟩ hi t htT hct
      · by_cases hieq : i = p
        · by_cases hc_ct1 : c = ct1.1
          · exact hct1_noT t htT (hc_ct1 ▸ hct)
          · exact hBp_noT c (hBp_eq.symm ▸ ⟨⟨c, hcC⟩, hieq ▸ hi, rfl⟩) (hbp_ct1.symm ▸ hc_ct1) t htT hct
        · have hilast : i = ⟨ch.len - 1, by omega⟩ := Fin.ext (by
            have := i.2; have hi_ne_p : i.1 ≠ p.1 := fun h => hieq (Fin.ext h); dsimp only; omega)
          rw [hilast, hBlast] at hi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
          rcases hi with h1 | h2
          · exact hct1_noT t htT (congrArg Subtype.val h1 ▸ hct)
          · exact hcy (congrArg Subtype.val h2)
    let ct2 : C := ch.c ⟨ch.len - 2, by omega⟩
    have hBpen : ch.B ⟨ch.len - 2, by omega⟩ = {ct2, ct1} := by
      have h := hsmall_eq ⟨ch.len - 2, by omega⟩ (by dsimp only; omega)
      have h1 : ch.c ⟨ch.len - 2 + 1, by omega⟩ = ct1 := congrArg ch.c (Fin.ext (by dsimp only; omega))
      rwa [h1] at h
    have hNx_eq : G.neighborSet x = insert vx (H.T : Set V) :=
      (Set.eq_of_subset_of_ncard_le hNx_sub
        (by rw [Set.ncard_insert_of_notMem hvx_notT (Set.toFinite _), Set.ncard_coe_finset]; omega)
        (Set.toFinite _)).symm
    have hct1_ne_vx : ct1.1 ≠ vx := by
      intro heq
      rw [hBp_eq] at hvxB
      obtain ⟨u, huBp, huvx⟩ := hvxB
      have hu_eq : u = ct1 := Subtype.ext (huvx.trans heq.symm)
      have hct1_in_Bp : ct1 ∈ ch.B p := hu_eq ▸ huBp
      have hct1_in_last : ct1 ∈ ch.B ⟨ch.len - 1, by omega⟩ := by rw [hBlast]; simp
      obtain ⟨h1, _⟩ := ch.hinter p ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) ct1 hct1_in_Bp hct1_in_last
      dsimp only at h1; omega
    have hct1_nox : ¬ G.Adj ct1.1 x := by
      intro hadj
      have hm : ct1.1 ∈ G.neighborSet x := hadj.symm
      rw [hNx_eq] at hm
      rcases Set.mem_insert_iff.mp hm with h1 | h2
      · exact hct1_ne_vx h1
      · exact Set.disjoint_left.mp compOf_disjoint ct1.2 (by simp [Core.verts, h2])
    have hct1_sub : G.neighborSet ct1.1 ⊆ {y, ct2.1, s1} := by
      intro w hcw
      rcases compOf_closed ct1.2 hcw with hwC | hwH
      · obtain ⟨i, hci, hwi⟩ := ch.hedges ct1 ⟨w, hwC⟩ hcw
        have hi_cases : i = ⟨ch.len - 2, by omega⟩ ∨ i = ⟨ch.len - 1, by omega⟩ := by
          by_contra hnot; push Not at hnot
          have hilt : i.1 < ch.len - 2 := by
            have := i.2
            have h1 : i.1 ≠ ch.len - 2 := fun h => hnot.1 (Fin.ext h)
            have h2 : i.1 ≠ ch.len - 1 := fun h => hnot.2 (Fin.ext h)
            omega
          have hct1_last : ct1 ∈ ch.B ⟨ch.len - 1, by omega⟩ := by rw [hBlast]; simp
          obtain ⟨h1, _⟩ := ch.hinter i ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) ct1 hci hct1_last
          dsimp only at h1; omega
        rcases hi_cases with hi2 | hi1
        · rw [hi2, hBpen] at hwi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
          rcases hwi with h1 | h2
          · exact Or.inr (Or.inl (congrArg Subtype.val h1))
          · exact (G.ne_of_adj hcw (congrArg Subtype.val h2).symm).elim
        · rw [hi1, hBlast] at hwi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
          rcases hwi with h1 | h2
          · exact (G.ne_of_adj hcw (congrArg Subtype.val h1).symm).elim
          · exact Or.inl (congrArg Subtype.val h2)
      · have hw' : w = x ∨ w ∈ H.T ∨ w ∈ H.S := by simpa [Core.verts] using hwH
        rcases hw' with hwx | hwT | hwS
        · exact (hct1_nox (hwx ▸ hcw)).elim
        · exact (hct1_noT w hwT hcw).elim
        · rw [hs1] at hwS; exact Or.inr (Or.inr (Finset.mem_singleton.mp hwS))
    have hct1_z : ct1.1 ≠ z := by
      intro heq
      have hct1_0 : ct1 ∈ ch.B ⟨0, by omega⟩ := by
        have h := ch.hmem_left ⟨0, by omega⟩; rw [ch.hc0] at h
        have hcz : ct1 = ⟨z, hzC⟩ := Subtype.ext heq; exact hcz.symm ▸ h
      have hct1_last : ct1 ∈ ch.B ⟨ch.len - 1, by omega⟩ := by rw [hBlast]; simp
      obtain ⟨h1, _⟩ := ch.hinter ⟨0, by omega⟩ ⟨ch.len - 1, by omega⟩ (by dsimp only; omega) ct1 hct1_0 hct1_last
      dsimp only at h1; omega
    have hdeg_ct1 : m + 1 ≤ (G.neighborSet ct1.1).ncard := hdeg ct1.1 hct1_x hct1_y hct1_z
    have hle3 : (G.neighborSet ct1.1).ncard ≤ 3 :=
      (Set.ncard_le_ncard hct1_sub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by
          have := Set.ncard_insert_le ct2.1 ({s1} : Set V); simp at this; omega))
    omega

/-! ### Section 6: Main Theorem Assembly (`coy_main`) -/

/-- **Chiba–Ota–Yamashita (2023), Theorem 3**:
For every finite graph `G`, `m ≥ 1`, distinct `x, y` with `twoConn (addEdge G x y)`,
`z : V` with `∃ v, v ≠ x ∧ v ≠ y ∧ v ≠ z`, and `deg_G(v) ≥ m + 1` for all `v ∉ {x, y, z}`,
there exist `m` admissible `(x, y)`-paths in `G`. -/
theorem coy_main : ∀ N : ℕ, IndHyp N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V _ _ G m x y z hN hm hxy hgood hroot hdeg
    by_contra hno
    have hih : IndHyp (Fintype.card V + G.edgeSet.ncard) :=
      fun {V'} _ _ G' m' x' y' z' hlt => ih (Fintype.card V' + G'.edgeSet.ncard + 1) (by omega) G' m' x' y' z' (by omega)
    have ⟨hm2, hcard5⟩ := claim1 hm hxy hgood hroot hdeg hno
    have hG : twoConn G := claim2_twoConn hih hm2 hcard5 hxy hroot hdeg hno
    have ⟨hnxy, hnxz, hnyz⟩ := claim2_indep hih hm2 hcard5 hxy hG hdeg hno
    have hsolve : ∀ (a b : V), a ≠ b → ¬ G.Adj a b → ¬ G.Adj a z → ¬ G.Adj b z →
        (∀ v : V, v ≠ a → v ≠ b → v ≠ z → m + 1 ≤ (G.neighborSet v).ncard) →
        ¬ HasAdmPaths G a b m → OptimalXY G a b z → False := by
      intro a b hab hnab hnaz hnbz hdeg' hno' hXY
      obtain ⟨oc⟩ := exists_optimalCore hG hcard5 hab hnab hnbz
      have hC_ne : compOf G (oc.H.verts : Set V) b ≠ {b} :=
        case1_contra hih hm2 hcard5 hab hnab hnaz hnbz hG hdeg' hno' hXY oc
      obtain ⟨fb⟩ := claim11_exists_feasibleBlock hih hm2 hcard5 hab hnab hnaz hnbz hG hdeg' hno' hXY oc hC_ne
      rcases oc.H.htyp with ht1 | ht2 | ht3
      · exact case2_1_contra hih hm2 hab hG hdeg' hno' oc fb ht1
      · exact case2_2_contra hih hm2 hab hG hdeg' hno' oc fb ht2
      · exact case2_3_contra hih hm2 hcard5 hab hnab hnaz hnbz hG hdeg' hno' hXY oc hC_ne fb ht3
    rcases optimalXY_or_swap G x y z with hXY | hYX
    · exact hsolve x y hxy hnxy hnxz hnyz hdeg hno hXY
    · exact hsolve y x hxy.symm (fun h => hnxy h.symm) hnyz hnxz
        (fun v hvy hvx hvz => hdeg v hvx hvy hvz) (fun h => hno h.symm) hYX

end COY


theorem OMA.solution : OMA.R_Arxiv_2605_02731_dean_conjecture_R1.H2 := by
  classical
  intro V _ G k x y z hk hcard hxy hroot hdeg
  have hgood : ∃ v : V, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
    have hlt : ({x, y, z} : Finset V).card < (Finset.univ : Finset V).card := by
      have hle : ({x, y, z} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by
          have := Finset.card_insert_le y ({z} : Finset V); simp at this; omega)
      rw [Finset.card_univ]; omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨v, hv.1, hv.2.1, hv.2.2⟩
  exact COY.coy_main (Fintype.card V + G.edgeSet.ncard + 1) G (k - 1) x y z
    (by omega) (by omega) hxy hgood hroot
    (fun v hvx hvy hvz => by have := hdeg v hvx hvy hvz; omega)
