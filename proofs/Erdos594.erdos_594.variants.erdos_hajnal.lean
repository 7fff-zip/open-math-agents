import FormalConjectures.ErdosProblems.«594»

/-
The core of this file (namespace E594P) is adapted from the formalization of Erdős Problem 594
in https://github.com/plby/lean-proofs (src/latest/ErdosProblems/Erdos594.lean), Copyright (c)
2026 Boris Alexeev, released under Apache 2.0 (see
https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos594.md), formalizing the
theorem of Paul Erdős, András Hajnal and Saharon Shelah [EHS74]. The ci (namespace
OMA594Bridge), which specializes the hypothesis to colorings by the natural numbers, is new.
-/

/-!
# Erdős Problem 594

Every graph with no countable proper coloring contains all sufficiently large
odd cycles.  The mathematical proof and the correspondence between its lemmas
and this development are in `tex/594.tex`.
-/

open Function Set SimpleGraph
open scoped Ordinal

namespace E594P

noncomputable section

open scoped Classical

universe u

variable {V : Type u}

/-- A graph is uncountably chromatic when it has no coloring by natural numbers. -/
def bh (G : SimpleGraph V) : Prop :=
  IsEmpty (G.Coloring ℕ)

lemma af {G : SimpleGraph V} :
    bh G ↔ ¬ Nonempty (G.Coloring ℕ) := by
  simp [bh]

/-! ## Combining countable colorings -/

/-- Color a graph by choosing a countable coloring on every connected component. -/
noncomputable def aw (G : SimpleGraph V)
    (C : (c : G.ConnectedComponent) → c.toSimpleGraph.Coloring ℕ) :
    G.Coloring ℕ :=
  G.homOfConnectedComponents C

/-- If every connected component is countably colorable, so is the whole graph. -/
lemma au (G : SimpleGraph V)
    (h : ∀ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph.Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  exact ⟨aw G (fun c ↦ Classical.choice (h c))⟩

/-- An uncountably chromatic graph has an uncountably chromatic connected component. -/
lemma ah {G : SimpleGraph V}
    (hG : bh G) :
    ∃ c : G.ConnectedComponent, bh c.toSimpleGraph := by
  rw [af] at hG
  simp_rw [af]
  by_contra! h
  exact hG (au G h)

/-- A finite edge-union of countably colorable graphs is countably colorable. -/
lemma ay {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hH : ∀ i, Nonempty ((H i).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : Fin n) → (H i).Coloring ℕ := fun i ↦ Classical.choice (hH i)
  let color : V → ℕ := fun v ↦ Encodable.encode (fun i ↦ C i v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hfun : (fun i ↦ C i v) = fun i ↦ C i w :=
    Encodable.encode_injective heq
  have hi : ∃ i, (H i).Adj v w := by
    simpa only [iSup_adj] using hle hvw
  obtain ⟨i, hi⟩ := hi
  exact (C i).valid hi (congrFun hfun i)

/-- In a finite edge decomposition of an uncountably chromatic graph, one
summand is uncountably chromatic. -/
lemma ae {n : ℕ} {G : SimpleGraph V}
    (H : Fin n → SimpleGraph V) (hle : G ≤ ⨆ i, H i)
    (hG : bh G) :
    ∃ i, bh (H i) := by
  rw [af] at hG
  simp_rw [af]
  by_contra! h
  exact hG (ay H hle h)

/-! ## Breadth-first layers -/

/-- Vertices at graph distance `i` from a root.  This is used only in a
connected graph, so the junk value of `SimpleGraph.dist` off the root component
does not arise. -/
def cj (G : SimpleGraph V) (root : V) (i : ℕ) : Set V :=
  {v | G.dist root v = i}

@[simp]
lemma cg {G : SimpleGraph V} {root v : V} {i : ℕ} :
    v ∈ cj G root i ↔ G.dist root v = i :=
  Iff.rfl

/-- Countable colorings of all distance layers combine to color a connected graph. -/
lemma ba {G : SimpleGraph V} (_hconn : G.Connected) (root : V)
    (h : ∀ i : ℕ, Nonempty ((G.induce (cj G root i)).Coloring ℕ)) :
    Nonempty (G.Coloring ℕ) := by
  classical
  let C : (i : ℕ) → (G.induce (cj G root i)).Coloring ℕ :=
    fun i ↦ Classical.choice (h i)
  let D : ℕ → V → ℕ := fun i v ↦
    if hv : v ∈ cj G root i then C i ⟨v, hv⟩ else 0
  let color : V → ℕ := fun v ↦
    Nat.pairEquiv (G.dist root v, D (G.dist root v) v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hvw heq
  have hp := Nat.pairEquiv.injective heq
  have hdist : G.dist root v = G.dist root w := congrArg Prod.fst hp
  have hcolor : D (G.dist root v) v = D (G.dist root w) w := congrArg Prod.snd hp
  have hv : v ∈ cj G root (G.dist root w) := hdist
  have hw : w ∈ cj G root (G.dist root w) := rfl
  have hadj : (G.induce (cj G root (G.dist root w))).Adj
      ⟨v, hv⟩ ⟨w, hw⟩ := hvw
  exact (C (G.dist root w)).valid hadj (by simpa [D, cj, hdist, hv, hw] using hcolor)

/-- Some breadth-first cj of a connected uncountably chromatic graph is
uncountably chromatic. -/
lemma am {G : SimpleGraph V}
    (hconn : G.Connected) (hG : bh G) (root : V) :
    ∃ i : ℕ, bh (G.induce (cj G root i)) := by
  rw [af] at hG
  simp_rw [af]
  by_contra! h
  exact hG (ba hconn root h)

/-! ## Two geodesics and their last common vertex -/

/-- On a path, a vertex lying strictly after `w` has a strictly longer
initial segment than `w`.  Expressing "after" by membership in `dropUntil`
avoids choosing numerical positions in later arguments. -/
lemma ak {G : SimpleGraph V} {a b w x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hw : w ∈ p.support)
    (hx : x ∈ (p.dropUntil w hw).support) (xw : x ≠ w) :
    (p.takeUntil w hw).length <
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length := by
  classical
  let pw := p.takeUntil w hw
  let pr := p.dropUntil w hw
  obtain ⟨n, hxn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  change n ≤ pr.length at hnle
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    subst n
    exact xw (by simpa [pr] using hxn.symm)
  have hlen : pw.length + pr.length = p.length := by
    simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  have hposle : pw.length + n ≤ p.length := by omega
  have hget : p.getVert (pw.length + n) = x := by
    conv_lhs => rw [← p.take_spec hw]
    rw [Walk.getVert_append]
    simpa [pw, pr, hnpos.ne'] using hxn
  have hend : p.getVert
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length = x :=
    p.getVert_length_takeUntil _
  have heq : pw.length + n =
      (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length :=
    hp.getVert_injOn hposle (p.length_takeUntil_le_length _) (hget.trans hend.symm)
  change pw.length < (p.takeUntil x (p.support_dropUntil_subset_support hw hx)).length
  omega

/-- Every initial segment of a geodesic from `root` is again geodesic. -/
lemma aj {G : SimpleGraph V} {root u x : V}
    (p : G.Walk root u) (hp : p.length = G.dist root u) (hx : x ∈ p.support) :
    (p.takeUntil x hx).length = G.dist root x :=
  length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)

/-- Distinct vertices in one breadth-first cj are joined through earlier
layers by a simple path of positive even length, bounded by twice the cj
index. -/
lemma bp {G : SimpleGraph V} (hconn : G.Connected)
    {root u v : V} {i : ℕ} (hu : G.dist root u = i) (hv : G.dist root v = i)
    (huv : u ≠ v) :
    ∃ m < i, ∃ q : G.Walk u v,
      q.IsPath ∧ q.length = 2 * (m + 1) ∧
        ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist root u
  obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist root v
  let common : Finset V := p.support.toFinset ∩ r.support.toFinset
  have hcommon : common.Nonempty := by
    refine ⟨root, ?_⟩
    simp [common, p.start_mem_support, r.start_mem_support]
  obtain ⟨w, hw_common, hw_max⟩ :=
    common.exists_max_image (G.dist root) hcommon
  have hwp : w ∈ p.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).1
  have hwr : w ∈ r.support := by
    exact (by simpa [common] using hw_common : w ∈ p.support ∧ w ∈ r.support).2
  have hp_take : (p.takeUntil w hwp).length = G.dist root w :=
    aj p hp_len hwp
  have hr_take : (r.takeUntil w hwr).length = G.dist root w :=
    aj r hr_len hwr
  have hdist_le : G.dist root w ≤ i := by
    have := p.length_takeUntil_le_length hwp
    omega
  have hdist_lt : G.dist root w < i := by
    refine lt_of_le_of_ne hdist_le ?_
    intro heq
    have hwu : w = u := by
      rw [← p.getVert_length_takeUntil hwp, hp_take, heq, ← hu, ← hp_len,
        p.getVert_length]
    have hwv : w = v := by
      rw [← r.getVert_length_takeUntil hwr, hr_take, heq, ← hv, ← hr_len,
        r.getVert_length]
    exact huv (hwu.symm.trans hwv)
  let pu : G.Walk u w := (p.dropUntil w hwp).reverse
  let rv : G.Walk w v := r.dropUntil w hwr
  have hpu_path : pu.IsPath := (hp_path.dropUntil hwp).reverse
  have hrv_path : rv.IsPath := hr_path.dropUntil hwr
  have hdisj : pu.support.Disjoint rv.support.tail := by
    intro x hxpu hxrv
    have hxpd : x ∈ (p.dropUntil w hwp).support := by
      simpa [pu, Walk.support_reverse] using hxpu
    have hxrd : x ∈ (r.dropUntil w hwr).support := List.mem_of_mem_tail hxrv
    have hwnot : w ∉ rv.support.tail := by
      have hn := hrv_path.support_nodup
      rw [← rv.cons_tail_support] at hn
      exact hn.notMem
    have hxw : x ≠ w := fun h ↦ by subst x; exact hwnot hxrv
    have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
    have hxr : x ∈ r.support := r.support_dropUntil_subset_support hwr hxrd
    have hxcommon : x ∈ common := by simpa [common] using And.intro hxp hxr
    have hle := hw_max x hxcommon
    have hlt := ak p hp_path hwp hxpd hxw
    have hxp_take := aj p hp_len hxp
    omega
  let q : G.Walk u v := pu.append rv
  have hq_path : q.IsPath := by
    change (pu.append rv).IsPath
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨hpu_path.support_nodup, hrv_path.support_nodup.tail, hdisj⟩
  have hp_drop : (p.dropUntil w hwp).length = i - G.dist root w := by
    have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hwp)
    omega
  have hr_drop : (r.dropUntil w hwr).length = i - G.dist root w := by
    have hsplit : (r.takeUntil w hwr).length + (r.dropUntil w hwr).length = r.length := by
      simpa only [Walk.length_append] using congrArg Walk.length (r.take_spec hwr)
    omega
  let m := i - G.dist root w - 1
  have hm : m < i := by omega
  refine ⟨m, hm, q, hq_path, ?_, ?_⟩
  · simp only [q, Walk.length_append, pu, rv, Walk.length_reverse]
    omega
  · intro x hxq hxu hxv
    change x ∈ (pu.append rv).support at hxq
    rw [Walk.mem_support_append_iff] at hxq
    rcases hxq with hxpu | hxrv
    · have hxpd : x ∈ (p.dropUntil w hwp).support := by
        simpa [pu, Walk.support_reverse] using hxpu
      have hxp : x ∈ p.support := p.support_dropUntil_subset_support hwp hxpd
      have htake := aj p hp_len hxp
      have hlt := p.length_takeUntil_lt_length hxp hxu
      omega
    · have hxr : x ∈ r.support :=
        r.support_dropUntil_subset_support hwr hxrv
      have htake := aj r hr_len hxr
      have hlt := r.length_takeUntil_lt_length hxr hxv
      omega

/-! ## The finite edge decomposition of a cj -/

/-- There is an even `u`--`v` path of the prescribed length whose internal
vertices lie strictly below cj `i`. -/
def ca (G : SimpleGraph V) (root : V) (i m : ℕ) (u v : V) : Prop :=
  ∃ q : G.Walk u v,
    q.IsPath ∧ q.length = 2 * (m + 1) ∧
      ∀ x ∈ q.support, x ≠ u → x ≠ v → G.dist root x < i

/-- The `m`-th auxiliary graph in the Erdős--Hajnal--Shelah decomposition of
one breadth-first cj. -/
def ce (G : SimpleGraph V) (root : V) (i m : ℕ) :
    SimpleGraph (cj G root i) where
  Adj u v := G.Adj u.1 v.1 ∧ ca G root i m u.1 v.1
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨huv, q, hq, hlen, hinterior⟩
    refine ⟨huv.symm, q.reverse, hq.reverse, by simpa, ?_⟩
    intro x hx hxv hxu
    exact hinterior x (by simpa [Walk.support_reverse] using hx) hxu hxv⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v.1 h.1⟩

/-- Every edge inside cj `i` belongs to one of the `i` detour graphs. -/
lemma aq {G : SimpleGraph V} (hconn : G.Connected)
    (root : V) (i : ℕ) :
    G.induce (cj G root i) ≤ ⨆ m : Fin i, ce G root i m := by
  intro u v huv
  have huv_val : (u : V) ≠ (v : V) := fun h ↦ huv.ne (Subtype.ext h)
  obtain ⟨m, hm, q, hq, hlen, hinterior⟩ :=
    bp hconn u.property v.property huv_val
  rw [iSup_adj]
  refine ⟨⟨m, hm⟩, ?_⟩
  change G.Adj u.1 v.1 ∧ ca G root i m u.1 v.1
  exact ⟨huv, q, hq, hlen, hinterior⟩

/-- An uncountably chromatic cj has an uncountably chromatic detour class. -/
lemma ad {G : SimpleGraph V}
    (hconn : G.Connected) (root : V) (i : ℕ)
    (hi : bh (G.induce (cj G root i))) :
    ∃ m : Fin i, bh (ce G root i m) :=
  ae
    (fun m : Fin i ↦ ce G root i m)
    (aq hconn root i) hi

/-! ## Replacing one edge of an even cycle -/

/-- The forgetful homomorphism from a detour graph to the original graph. -/
def bz (G : SimpleGraph V) (root : V) (i m : ℕ) :
    ce G root i m →g G where
  toFun v := v.1
  map_rel' h := h.1

/-- Replacing the first edge of a `2j`-cycle in the `m`-th detour graph by
its associated path produces a simple odd cycle of length `2 (m+j) + 1` in
the original graph. -/
lemma ap {G : SimpleGraph V} {root : V} {i m j : ℕ}
    {z : cj G root i} (c : (ce G root i m).Walk z z)
    (hc : c.IsCycle) (hlen : c.length = 2 * j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * (m + j) + 1 := by
  cases c with
  | nil => simp [Walk.isCycle_def] at hc
  | cons hadj p =>
      have hp : p.IsPath := (Walk.cons_isCycle_iff p hadj).mp hc |>.1
      have hp_len : p.length + 1 = 2 * j := by
        rw [← Walk.length_cons hadj p]
        exact hlen
      rcases hadj with ⟨hadjG, q, hq, hq_len, hq_interior⟩
      let f := bz G root i m
      let pG := p.map f
      have hpG : pG.IsPath := hp.map Subtype.val_injective
      have hdisj : q.support.tail.Disjoint pG.support.tail := by
        rw [List.disjoint_left]
        intro x hxq hxp
        have hxq' : x ∈ q.support := List.mem_of_mem_tail hxq
        have hxu : x ≠ (z : V) := by
          have hn : ((z : V) :: q.support.tail).Nodup := by
            simpa only [q.cons_tail_support] using hq.support_nodup
          exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hxq)
        have hlt := hq_interior x hxq' hxu (by
          intro hx
          subst x
          have hn := hpG.support_nodup
          rw [← pG.cons_tail_support] at hn
          exact (List.nodup_cons.mp hn).1 hxp)
        rw [Walk.support_map] at hxp
        obtain ⟨y, hyp, hyx⟩ := List.mem_map.mp (List.mem_of_mem_tail hxp)
        have hy_layer : G.dist root (y : V) = i := y.property
        simp only [f, bz] at hyx
        subst x
        change G.dist root (y : V) < i at hlt
        omega
      refine ⟨z, q.append pG, ?_, ?_⟩
      · exact hq.isCycle_append hpG hdisj (Or.inl (by omega))
      · have hlength : q.length + p.length = 2 * (m + j) + 1 := by omega
        calc
          (q.append pG).length = q.length + pG.length := Walk.length_append q pG
          _ = 2 * (m + j) + 1 := by simpa [pG] using hlength

/-! ## The Erdős--Hajnal finite-bipartite theorem -/

/-- A concrete copy of `K_(n,n)`: the two maps are automatically disjoint,
since a common value would create a loop. -/
def bd (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ l r : Fin n ↪ V, ∀ a b, G.Adj (l a) (r b)

/-- Common neighbors of the range of a finite embedding. -/
def bu (G : SimpleGraph V) {n : ℕ} (f : Fin n ↪ V) : Set V :=
  {v | ∀ a, G.Adj (f a) v}

lemma aa {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ bd G n) (f : Fin n ↪ V) :
    (bu G f).Finite := by
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (bu G f) := not_finite_iff_infinite.mp hinf
  let g₀ : Fin n ↪ bu G f :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (bu G f))
  let g : Fin n ↪ V := g₀.trans (Function.Embedding.subtype _)
  apply hfree
  refine ⟨f, g, fun a b ↦ ?_⟩
  exact (g₀ b).property a

/-- One finitary closure step: adjoin the common neighbors of every embedded
`n`-set already contained in `A`. -/
def cf (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  A ∪ ⋃ f : Fin n ↪ A, bu G (f.trans (Function.Embedding.subtype _))

lemma bq (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ cf G n A :=
  subset_union_left

lemma bv (G : SimpleGraph V) (n : ℕ) : Monotone (cf G n) := by
  intro A B hAB x hx
  rcases hx with hx | hx
  · exact Or.inl (hAB hx)
  · right
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨f, hxf⟩ := hx
    let e : A ↪ B := Set.embeddingOfSubset A B hAB
    refine ⟨f.trans e, ?_⟩
    exact hxf

lemma bs {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ bd G n) (A : Set V) :
    Cardinal.mk (cf G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  have hindex : Cardinal.mk (Fin n ↪ A) ≤ K := by
    calc
      Cardinal.mk (Fin n ↪ A) ≤ Cardinal.mk (Fin n → A) :=
        Cardinal.mk_embedding_le_arrow _ _
      _ = Cardinal.mk A ^ (n : Cardinal) := by simp
      _ ≤ K := Cardinal.power_nat_le_max
  have hfiber : ∀ f : Fin n ↪ A,
      Cardinal.mk (bu G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    intro f
    exact (Cardinal.lt_aleph0_iff_set_finite.mpr
      (aa hfree _)).le.trans hK
  have hunion : Cardinal.mk (⋃ f : Fin n ↪ A,
      bu G (f.trans (Function.Embedding.subtype _))) ≤ K := by
    refine (Cardinal.mk_iUnion_le _).trans ?_
    refine (mul_le_mul' hindex (ciSup_le' hfiber)).trans ?_
    exact (Cardinal.mul_eq_self hK).le
  unfold cf
  refine (Cardinal.mk_union_le _ _).trans ?_
  exact (add_le_add (le_max_left _ _) hunion).trans (Cardinal.add_eq_self hK).le

/-- The closure obtained by iterating `cf` countably many times. -/
def cc (G : SimpleGraph V) (n : ℕ) (A : Set V) : Set V :=
  ⋃ k : ℕ, (cf G n)^[k] A

lemma bl (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    A ⊆ cc G n A := by
  intro x hx
  rw [cc, mem_iUnion]
  exact ⟨0, hx⟩

lemma bf (G : SimpleGraph V) (n : ℕ) (A : Set V) :
    Monotone (fun k ↦ (cf G n)^[k] A) :=
  (bv G n).monotone_iterate_of_le_map (bq G n A)

lemma bg {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ bd G n) (A : Set V) (k : ℕ) :
    Cardinal.mk ((cf G n)^[k] A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (bs hfree _).trans (max_le ih hK)

lemma bm {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ bd G n) (A : Set V) :
    Cardinal.mk (cc G n A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  let K : Cardinal := max (Cardinal.mk A) Cardinal.aleph0
  have hK : Cardinal.aleph0 ≤ K := le_max_right _ _
  unfold cc
  have hUnion := Cardinal.mk_iUnion_le_lift
    (fun k : ℕ ↦ (cf G n)^[k] A)
  rw [Cardinal.lift_id'.{0, u}] at hUnion
  simp only [Cardinal.lift_id'.{0, u}] at hUnion
  have hNat : Cardinal.lift.{u} (Cardinal.mk ℕ) ≤ K := by simpa using hK
  have hiter : (⨆ k : ℕ, Cardinal.mk ((cf G n)^[k] A)) ≤ K :=
    ciSup_le' (bg hfree A)
  exact hUnion.trans (Cardinal.mul_le_of_le hK hNat hiter)

/-- The countable iteration is closed under taking common neighbors of an
embedded `n`-set.  Finiteness of `Fin n` lets us put all generators in one
finite stage. -/
lemma ai {G : SimpleGraph V} {n : ℕ} (A : Set V)
    (f : Fin n ↪ cc G n A) :
    bu G (f.trans (Function.Embedding.subtype _)) ⊆
      cc G n A := by
  classical
  have hfstage : ∀ a : Fin n, ∃ k : ℕ, (f a : V) ∈ (cf G n)^[k] A := by
    intro a
    simpa only [cc, mem_iUnion] using (f a).property
  choose k hk using hfstage
  let K : ℕ := Finset.univ.sup k
  have hkK (a : Fin n) : k a ≤ K := by
    exact Finset.le_sup (f := k) (Finset.mem_univ a)
  let fK : Fin n ↪ ((cf G n)^[K] A) :=
    { toFun := fun a ↦
        ⟨f a, (bf G n A (hkK a)) (hk a)⟩
      inj' := by
        intro a b hab
        apply f.injective
        have hv : (f a : V) = (f b : V) :=
          congrArg (fun z : ((cf G n)^[K] A) ↦ (z : V)) hab
        exact Subtype.ext hv }
  intro x hx
  have hxK : x ∈ bu G
      (fK.trans (Function.Embedding.subtype _)) := by
    intro a
    exact hx a
  have hxstep : x ∈ cf G n ((cf G n)^[K] A) := by
    right
    rw [mem_iUnion]
    exact ⟨fK, hxK⟩
  rw [cc, mem_iUnion]
  refine ⟨K + 1, ?_⟩
  simpa only [Function.iterate_succ_apply'] using hxstep

lemma bn (G : SimpleGraph V) (n : ℕ) :
    Monotone (cc G n) := by
  intro A B hAB x hx
  rw [cc, mem_iUnion] at hx ⊢
  obtain ⟨k, hx⟩ := hx
  exact ⟨k, ((bv G n).iterate k hAB) hx⟩

/-- Finitarity of the closure at a limit: an element generated from the strict
initial segment below `a` is already generated from the closed initial segment
below some single `b < a`. -/
lemma ar [LinearOrder V] {G : SimpleGraph V}
    {n : ℕ} (hn : 0 < n) {a x : V}
    (hx : x ∈ cc G n (Iio a)) :
    ∃ b < a, x ∈ cc G n (Iic b) := by
  classical
  rw [cc, mem_iUnion] at hx
  obtain ⟨k, hx⟩ := hx
  induction k generalizing x with
  | zero =>
      refine ⟨x, hx, bl G n (Iic x) ?_⟩
      exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply'] at hx
      rcases hx with hx | hx
      · exact ih hx
      · simp only [mem_iUnion] at hx
        obtain ⟨f, hxf⟩ := hx
        have hgen : ∀ j : Fin n, ∃ b < a,
            (f j : V) ∈ cc G n (Iic b) := by
          intro j
          exact ih (f j).property
        choose b hb_lt hb_mem using hgen
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        have huniv : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
        let bmax : V := Finset.univ.sup' huniv b
        have hb_le (j : Fin n) : b j ≤ bmax := by
          exact Finset.le_sup' b (Finset.mem_univ j)
        have hbmax_lt : bmax < a := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          exact hb_lt j
        let fmax : Fin n ↪ cc G n (Iic bmax) :=
          { toFun := fun j ↦
              ⟨f j, (bn G n
                (show Iic (b j) ⊆ Iic bmax by
                  intro y hy
                  exact hy.trans (hb_le j))) (hb_mem j)⟩
            inj' := by
              intro j₁ j₂ hj
              apply f.injective
              have hv : (f j₁ : V) = (f j₂ : V) :=
                congrArg (fun z : cc G n (Iic bmax) ↦ (z : V)) hj
              exact Subtype.ext hv }
        refine ⟨bmax, hbmax_lt, ?_⟩
        apply ai (G := G) (A := Iic bmax) fmax
        intro j
        exact hxf j

/-- The first closed initial segment which generates a vertex. -/
noncomputable def cd [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : V :=
  wellFounded_lt.min {a | v ∈ cc G n (Iic a)}
    ⟨v, bl G n (Iic v) le_rfl⟩

lemma bt [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) :
    v ∈ cc G n (Iic (cd G n v)) :=
  by
    unfold cd
    exact wellFounded_lt.min_mem {a | v ∈ cc G n (Iic a)}
      ⟨v, bl G n (Iic v) le_rfl⟩

lemma bj [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) {v a : V}
    (h : v ∈ cc G n (Iic a)) :
    cd G n v ≤ a := by
  apply le_of_not_gt
  intro ha
  unfold cd at ha
  exact wellFounded_lt.not_lt_min {b | v ∈ cc G n (Iic b)} h ha

lemma bb [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    v ∉ cc G n (Iio (cd G n v)) := by
  intro hv
  obtain ⟨b, hb, hvb⟩ := ar hn hv
  exact (not_lt_of_ge (bj G n hvb)) hb

/-- Vertices born at one closure rank. -/
def ch [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) : Set V :=
  {v | cd G n v = a}

lemma av [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (a : V) :
    ch G n a ⊆ cc G n (Iic a) := by
  intro v hv
  change cd G n v = a at hv
  rw [← hv]
  exact bt G n v

lemma bx [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hfree : ¬ bd G n)
    (huncountable : Cardinal.aleph0 < Cardinal.mk V)
    (hord : (Cardinal.mk V).ord = typeLT V) (a : V) :
    Cardinal.mk (ch G n a) < Cardinal.mk V := by
  have hIio : Cardinal.mk (Iio a) < Cardinal.mk V :=
    Cardinal.mk_Iio_lt a hord
  have hIic : Cardinal.mk (Iic a) < Cardinal.mk V := by
    rw [← Iio_insert]
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt huncountable.le hIio
        (Cardinal.one_lt_aleph0.trans huncountable))
  have hmax : max (Cardinal.mk (Iic a)) Cardinal.aleph0 < Cardinal.mk V :=
    max_lt hIic huncountable
  exact (Cardinal.mk_subtype_mono (av G n a)).trans_lt
    ((bm hfree (Iic a)).trans_lt hmax)

/-- Cross-block neighbors which were born at an earlier closure rank. -/
def bk [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (v : V) : Set V :=
  {w | cd G n w < cd G n v ∧ G.Adj w v}

lemma ax [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (v : V) :
    (bk G n v).Finite := by
  rw [← Set.finite_coe_iff]
  by_contra hinf
  let _ : Infinite (bk G n v) := not_finite_iff_infinite.mp hinf
  let f : Fin n ↪ bk G n v :=
    Fin.valEmbedding.trans (Infinite.natEmbedding (bk G n v))
  let fcl : Fin n ↪ cc G n (Iio (cd G n v)) :=
    { toFun := fun j ↦
        ⟨f j, bn G n
          (show Iic (cd G n (f j : V)) ⊆ Iio (cd G n v) by
            intro x hx
            exact lt_of_le_of_lt hx (f j).property.1)
          (bt G n (f j : V))⟩
      inj' := by
        intro j₁ j₂ hj
        apply f.injective
        have hv : (f j₁ : V) = (f j₂ : V) :=
          congrArg
            (fun z : cc G n (Iio (cd G n v)) ↦ (z : V)) hj
        exact Subtype.ext hv }
  have hvcommon : v ∈ bu G
      (fcl.trans (Function.Embedding.subtype _)) := by
    intro j
    exact (f j).property.2
  exact bb hn v
    (ai (G := G)
      (A := Iio (cd G n v)) fcl hvcommon)

private noncomputable def bc {r : V → V → Prop}
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    (v : V) (rec : ∀ w, r w v → ℕ) : ℕ :=
  letI : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  letI : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  (Finset.univ.sup fun w : {w // r w v ∧ G.Adj w v} ↦ rec w.1 w.2.1) + 1

/-- Greedy natural-number coloring along a well-founded relation, assuming
that every vertex has only finitely many adjacent predecessors. -/
noncomputable def bi {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite) : V → ℕ :=
  hr.fix (bc G hfin)

lemma be {r : V → V → Prop} (hr : WellFounded r)
    (G : SimpleGraph V) (hfin : ∀ v, {w | r w v ∧ G.Adj w v}.Finite)
    {u v : V} (huv : r u v) (hadj : G.Adj u v) :
    bi hr G hfin u ≠ bi hr G hfin v := by
  unfold bi
  apply ne_of_lt
  conv_rhs => rw [WellFounded.fix_eq]
  unfold bc
  let _ : Finite {w // r w v ∧ G.Adj w v} :=
    Set.finite_coe_iff.mpr (hfin v)
  let _ : Fintype {w // r w v ∧ G.Adj w v} := Fintype.ofFinite _
  exact Nat.lt_succ_of_le <| Finset.le_sup
    (f := fun w : {w // r w v ∧ G.Adj w v} ↦
      hr.fix (bc G hfin) w.1)
    (show (⟨u, huv, hadj⟩ : {w // r w v ∧ G.Adj w v}) ∈ Finset.univ by simp)

def cb [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (u v : V) : Prop :=
  cd G n u < cd G n v

lemma br [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) : WellFounded (cb G n) :=
  InvImage.wf (cd G n) wellFounded_lt

/-- A proper coloring of all edges joining distinct rank fibers. -/
noncomputable def bw [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) : V → ℕ :=
  bi (br G n) G
    (ax (G := G) hn)

lemma bo [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n) {u v : V}
    (hrank : cd G n u < cd G n v) (hadj : G.Adj u v) :
    bw G n hn u ≠ bw G n hn v :=
  be (br G n) G
    (ax (G := G) hn) hrank hadj

lemma ao (G : SimpleGraph V)
    (hV : Cardinal.mk V ≤ Cardinal.aleph0) : Nonempty (G.Coloring ℕ) := by
  have he : Nonempty (V ↪ ℕ) := Cardinal.lift_mk_le'.mp (by simpa using hV)
  let e : V ↪ ℕ := Classical.choice he
  refine ⟨SimpleGraph.Coloring.mk e ?_⟩
  intro u v huv heq
  exact G.ne_of_adj huv (e.injective heq)

lemma az {G : SimpleGraph V} {n : ℕ}
    (hfree : ¬ bd G n) (S : Set V) :
    ¬ bd (G.induce S) n := by
  rintro ⟨l, r, hlr⟩
  apply hfree
  refine ⟨l.trans (Function.Embedding.subtype _),
    r.trans (Function.Embedding.subtype _), fun a b ↦ ?_⟩
  exact hlr a b

/-- Erdős--Hajnal: omitting one finite complete bipartite graph forces a
countable coloring.  The proof is by induction on the cardinality of the
vertex type, using the closure-rank blocks above. -/
theorem ac {n : ℕ} (hn : 0 < n) :
    ∀ {V : Type u} (G : SimpleGraph V),
      ¬ bd G n → Nonempty (G.Coloring ℕ) := by
  intro V
  let P : Cardinal.{u} → Prop := fun c ↦
    ∀ (W : Type u), Cardinal.mk W = c → ∀ (G : SimpleGraph W),
      ¬ bd G n → Nonempty (G.Coloring ℕ)
  have hP : ∀ c : Cardinal.{u}, P c := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
        intro W hW G hfree
        by_cases hcount : Cardinal.mk W ≤ Cardinal.aleph0
        · exact ao G hcount
        · have huncountable : Cardinal.aleph0 < Cardinal.mk W := lt_of_not_ge hcount
          obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq W
          let _ : IsWellOrder W r := hr
          let _ : LinearOrder W := IsWellOrder.linearOrder r
          let _ : WellFoundedLT W := ⟨hr.wf⟩
          have hord' : (Cardinal.mk W).ord = typeLT W := hord
          have hfiberColor (a : W) :
              Nonempty ((G.induce (ch G n a)).Coloring ℕ) := by
            have hsmall := bx hfree huncountable hord' a
            have hi := ih (Cardinal.mk (ch G n a)) (hsmall.trans_eq hW)
            exact hi (ch G n a) rfl (G.induce (ch G n a))
              (az hfree _)
          let C : (a : W) → (G.induce (ch G n a)).Coloring ℕ :=
            fun a ↦ Classical.choice (hfiberColor a)
          let D : W → W → ℕ := fun a v ↦
            if hv : v ∈ ch G n a then C a ⟨v, hv⟩ else 0
          let color : W → ℕ := fun v ↦ Nat.pairEquiv
            (D (cd G n v) v, bw G n hn v)
          refine ⟨SimpleGraph.Coloring.mk color ?_⟩
          intro v w hvw heq
          have hp := Nat.pairEquiv.injective heq
          by_cases hrank : cd G n v = cd G n w
          · have hv : v ∈ ch G n (cd G n v) := rfl
            have hw : w ∈ ch G n (cd G n v) := by
              exact hrank.symm
            have hlocal := (C (cd G n v)).valid
              (show (G.induce (ch G n (cd G n v))).Adj
                ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            apply hlocal
            have hfst := congrArg Prod.fst hp
            change D (cd G n v) v = D (cd G n w) w at hfst
            have hDeq : D (cd G n v) v = D (cd G n v) w := by
              calc
                D (cd G n v) v = D (cd G n w) w := hfst
                _ = D (cd G n v) w :=
                  congrArg (fun a ↦ D a w) hrank.symm
            simpa only [D, dif_pos hv, dif_pos hw] using hDeq
          · have hcross : bw G n hn v = bw G n hn w :=
              congrArg Prod.snd hp
            rcases lt_or_gt_of_ne hrank with hlt | hgt
            · exact (bo G n hn hlt hvw) hcross
            · exact (bo G n hn hgt hvw.symm) hcross.symm
  exact hP (Cardinal.mk V) V rfl

/-! ## Even cycles in uncountably chromatic graphs -/

/-- The alternating vertices of a concrete `K_(j,j)` form a simple cycle of
length `2 * j`. -/
lemma ag {G : SimpleGraph V} {j : ℕ}
    (hj : 2 ≤ j) (hK : bd G j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  rcases hK with ⟨l, r, hlr⟩
  have heven : Even (j * 2) := ⟨j, by omega⟩
  let idx : Fin (j * 2) → Fin j := fun x ↦ ⟨x.val / 2, by omega⟩
  let leftColor : Fin (j * 2) → Prop := fun x ↦ x.val % 2 = 0
  let f : Fin (j * 2) ↪ V :=
    ⟨fun x ↦ if leftColor x then l (idx x) else r (idx x), by
      intro x y hxy
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · have hidx : idx x = idx y := l.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 0 := hx
        have hmody : y.val % 2 = 0 := hy
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega
      · have hcross : G.Adj (l (idx x)) (r (idx y)) := hlr _ _
        have heq : l (idx x) = r (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq).elim
      · have hcross : G.Adj (l (idx y)) (r (idx x)) := hlr _ _
        have heq : r (idx x) = l (idx y) := by simpa [hx, hy] using hxy
        exact (hcross.ne heq.symm).elim
      · have hidx : idx x = idx y := r.injective (by simpa [hx, hy] using hxy)
        apply Fin.ext
        have hmodx : x.val % 2 = 1 := by omega
        have hmody : y.val % 2 = 1 := by omega
        have hdiv : x.val / 2 = y.val / 2 := congrArg Fin.val hidx
        omega⟩
  let φ : cycleGraph (j * 2) →g G :=
    ⟨f, by
      intro x y hxy
      have hcolor := (cycleGraph.bicoloring_of_even (j * 2) heven).valid hxy
      change decide (leftColor x) ≠ decide (leftColor y) at hcolor
      by_cases hx : leftColor x <;> by_cases hy : leftColor y
      · exact (hcolor (by simp [hx, hy])).elim
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using hlr (idx x) (idx y)
      · change G.Adj (if leftColor x then l (idx x) else r (idx x))
          (if leftColor y then l (idx y) else r (idx y))
        simpa [hx, hy] using (hlr (idx y) (idx x)).symm
      · exact (hcolor (by simp [hx, hy])).elim⟩
  have hcopy : cycleGraph (j * 2) ⊑ G := ⟨⟨φ, f.injective⟩⟩
  obtain ⟨v, w, hw, hlen⟩ :=
    (cycleGraph_isContained_iff (n := j * 2) (by omega)).mp hcopy
  exact ⟨v, w, hw, by omega⟩

/-- Every uncountably chromatic graph contains a simple cycle of each even
length at least four. -/
lemma ab {G : SimpleGraph V}
    (hG : bh G) {j : ℕ} (hj : 2 ≤ j) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * j := by
  have hK : bd G j := by
    by_contra hfree
    exact (af.mp hG)
      (ac (by omega) G hfree)
  exact ag hj hK

/-! ## Assembly of the Erdős--Hajnal--Shelah argument -/

/-- The theorem for a connected graph.  The threshold is two more than the
index of the uncountably chromatic detour class. -/
lemma al {G : SimpleGraph V}
    (hconn : G.Connected) (hG : bh G) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1 := by
  let root : V := Classical.choice hconn.nonempty
  obtain ⟨i, hi⟩ := am hconn hG root
  obtain ⟨m, hm⟩ := ad hconn root i hi
  refine ⟨m.val + 2, fun k hk ↦ ?_⟩
  let j := k - m.val
  have hj : 2 ≤ j := by omega
  obtain ⟨z, c, hc, hlen⟩ :=
    ab hm hj
  obtain ⟨v, w, hw, hwlen⟩ :=
    ap c hc hlen
  refine ⟨v, w, hw, ?_⟩
  omega

end

end E594P

/-- Erdős Problem 594: every graph without a countable coloring contains a
cycle of every sufficiently large odd length. -/
theorem E594P.main_594 :
    ∀ (V : Type) (G : SimpleGraph V), IsEmpty (G.Coloring ℕ) →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 2 * k + 1 := by
  intro V G hG
  obtain ⟨c, hc⟩ := E594P.ah
    (G := G) hG
  obtain ⟨N, hN⟩ := E594P.al
    c.connected_toSimpleGraph hc
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨v, w, hw, hlen⟩ := hN k hk
  let f := c.toSimpleGraph_hom
  refine ⟨f v, w.map f, hw.map Subtype.val_injective, ?_⟩
  simpa [f] using hlen

namespace OMA594Bridge

open Cardinal

theorem ci : type_of% @Erdos594.erdos_594.variants.erdos_hajnal := by
  intro V G h
  refine E594P.main_594 V G (h ℕ ?_)
  rw [Cardinal.mk_nat]
  exact Cardinal.aleph0_le_aleph 1

end OMA594Bridge

theorem OMA.solution : type_of% @Erdos594.erdos_594.variants.erdos_hajnal := OMA594Bridge.ci
