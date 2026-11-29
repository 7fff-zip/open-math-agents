import OMAStatements.S_wp_turan_s_brick_factory_problem

-- Reduction wp-turan-s-brick-factory-problem.R1 of Turán's brick factory problem
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- In `main`, we prove directly:
--   1. Zarankiewicz's upper bound `cr(K_{m,n}) ≤ ⌊m/2⌋ ⌊(m-1)/2⌋ ⌊n/2⌋ ⌊(n-1)/2⌋` for all `m, n`
--      (Zarankiewicz 1954; Urbaník 1955), via an explicit straight-line drawing on the coordinate axes.
--   2. Symmetry `cr(K_{m,n}) = cr(K_{n,m})`.
--   3. The full reduction from all `(m, n)` to the open odd-odd core `7 ≤ m ≤ n`:
--      - `m ≤ 2` or `n ≤ 2` holds unconditionally (upper bound gives 0).
--      - Even `m` or even `n` reduces to odd `m - 1` or `n - 1` via H1.
--      - All `K_{3,n}` and `K_{4,n}` reduce to the single nonplanarity base case `K_{3,3}` (H2) via H1.
--      - All `K_{5,n}` and `K_{6,n}` reduce to odd `K_{5,n}` (H3) via H1.
--
-- Known hypotheses:
--   H1: Kleitman's double-counting / vertex-deletion lower bound (D. J. Kleitman, J. Combin. Theory 9, 1970).
--   H2: Nonplanarity of K_{3,3} (K. Kuratowski, Fund. Math. 15, 1930).
--   H3: Kleitman's lower bound for K_{5,n} with odd n ≥ 5 (D. J. Kleitman, J. Combin. Theory 9, 1970).
-- Open hypothesis:
--   H4: Zarankiewicz lower bound for odd m, n with 7 ≤ m ≤ n.

namespace OMA.R_wp_turan_s_brick_factory_problem_R1

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- Kleitman's vertex-deletion double-counting inequality (1970): removing each of the `m` vertices
on the left of an optimal drawing of `K_{m,n}` (in which no two adjacent edges cross) counts every
crossing `m - 2` times, giving `m * cr(K_{m-1,n}) ≤ (m - 2) * cr(K_{m,n})` for all `m ≥ 3`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 3 ≤ m →
    m * cr (completeBipartiteGraph (Fin (m - 1)) (Fin n)) ≤
      (m - 2) * cr (completeBipartiteGraph (Fin m) (Fin n))

/-- Nonplanarity of `K_{3,3}` (Kuratowski 1930): every admissible drawing of `K_{3,3}` has at least
one crossing. -/
def H2 : Prop :=
  1 ≤ cr (completeBipartiteGraph (Fin 3) (Fin 3))

/-- Kleitman's theorem for `K_{5,n}` (D. J. Kleitman, The crossing number of `K_{5,n}`,
J. Combin. Theory 9 (1970), 315-323): for every odd `n ≥ 5`,
`cr(K_{5,n}) ≥ 4 * ⌊n/2⌋ * ⌊(n-1)/2⌋`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n →
    4 * (n / 2) * ((n - 1) / 2) ≤ cr (completeBipartiteGraph (Fin 5) (Fin n))

/-- Open core of Zarankiewicz's conjecture: the crossing-number lower bound for complete bipartite
graphs `K_{m,n}` with both `m` and `n` odd and `7 ≤ m ≤ n`. -/
def H4 : Prop :=
  ∀ m n : ℕ, Odd m → Odd n → 7 ≤ m → m ≤ n →
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n))

lemma exists_drawing_pullback {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Drawing H) (hD : D.Good) :
    ∃ D' : Drawing G, D'.Good ∧ D'.crossings.ncard ≤ D.crossings.ncard := by
  let mapD : G.Dart → H.Dart := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  let D' : Drawing G := {
    pos := fun v => D.pos (e v)
    pos_inj := D.pos_inj.comp e.injective
    arc := fun d => D.arc (mapD d)
    arc_inj := fun d => D.arc_inj (mapD d)
    arc_symm := fun d => D.arc_symm (mapD d)
    arc_avoids := fun d t ht hmem => by
      rcases hmem with ⟨v, hv⟩
      exact D.arc_avoids (mapD d) t ht ⟨e v, hv⟩
  }
  let f : Sym2 V × Sym2 V × P → Sym2 W × Sym2 W × P :=
    fun p => (Sym2.map e p.1, Sym2.map e p.2.1, p.2.2)
  have hf_inj : Function.Injective f := by
    intro p q h
    rcases p with ⟨a1, b1, x1⟩
    rcases q with ⟨a2, b2, x2⟩
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Sym2.map.injective e.injective h.1)
      (Prod.ext (Sym2.map.injective e.injective h.2.1) h.2.2)
  have hinner : ∀ u : Sym2 V, D'.inner u ⊆ D.inner (Sym2.map e u) := by
    intro u x hx
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨d, hd, t, ht, rfl⟩
    refine ⟨mapD d, ?_, t, ht, rfl⟩
    rw [← hd]
    rfl
  have hedge : ∀ u : Sym2 V, u ∈ G.edgeSet → Sym2.map e u ∈ H.edgeSet := by
    intro u hu
    induction u using Sym2.ind with
    | _ a b => exact e.map_rel_iff.mpr hu
  have hmaps : MapsTo f D'.crossings D.crossings := by
    rintro ⟨e1, e2, x⟩ ⟨he1, he2, hne, hx1, hx2⟩
    refine ⟨hedge e1 he1, hedge e2 he2, ?_, hinner e1 hx1, hinner e2 hx2⟩
    intro h; exact hne (Sym2.map.injective e.injective h)
  have hfin : D'.crossings.Finite :=
    (hD.subset hmaps.image_subset).of_finite_image hf_inj.injOn
  have hcard : D'.crossings.ncard ≤ D.crossings.ncard := by
    calc D'.crossings.ncard
        = (f '' D'.crossings).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ D.crossings.ncard := Set.ncard_le_ncard hmaps.image_subset hD
  exact ⟨D', hfin, hcard⟩

lemma cr_le_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cr G ≤ cr H := by
  by_cases hgood : ∃ D : Drawing H, D.Good
  · obtain ⟨D₀, hD₀⟩ := hgood
    have hneH : {n | ∃ D : Drawing H, D.Good ∧ n = D.crossings.ncard / 2}.Nonempty :=
      ⟨_, D₀, hD₀, rfl⟩
    obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hneH
    change cr H = D.crossings.ncard / 2 at hcr
    obtain ⟨D', hD', hcard⟩ := exists_drawing_pullback e D hD
    have hle : cr G ≤ D'.crossings.ncard / 2 := Nat.sInf_le ⟨D', hD', rfl⟩
    rw [hcr]
    omega
  · have hEmptyH : {n | ∃ D : Drawing H, D.Good ∧ n = D.crossings.ncard / 2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨D, hD, _⟩ => hgood ⟨D, hD⟩
    have hEmptyG : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨D, hD, _⟩
      obtain ⟨D', hD', _⟩ := exists_drawing_pullback e.symm D hD
      exact hgood ⟨D', hD'⟩
    unfold cr
    rw [hEmptyH, hEmptyG]

lemma cr_completeBipartiteGraph_comm (m n : ℕ) :
    cr (completeBipartiteGraph (Fin m) (Fin n)) = cr (completeBipartiteGraph (Fin n) (Fin m)) := by
  let e : completeBipartiteGraph (Fin m) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin m) :=
    { toEquiv := Equiv.sumComm (Fin m) (Fin n)
      map_rel_iff' := by
        intro a b
        cases a <;> cases b <;> simp [completeBipartiteGraph] }
  exact le_antisymm (cr_le_of_iso e) (cr_le_of_iso e.symm)

lemma card_lt_pairs (a b : ℕ) :
    ((Finset.Ico a b ×ˢ Finset.Ico a b).filter fun p => p.1 < p.2).card = (b - a).choose 2 := by
  have h1 : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter fun p => p.1 < p.2).card =
      ((Finset.Ico a b).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp.2)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_Ico, hp.1.1, hp.1.2]
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
      have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
      have hx : x ∈ Finset.Ico a b := hs.1 (Finset.mem_insert_self _ _)
      have hy : y ∈ Finset.Ico a b :=
        hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), by simp [hx, hy, hlt], rfl⟩
      · exact ⟨(y, x), by simp [hx, hy, hgt], Finset.pair_comm y x⟩
  rw [h1, Finset.card_powersetCard, Nat.card_Ico]

lemma choose_two_split (m : ℕ) :
    (m / 2).choose 2 + (m - m / 2).choose 2 = (m / 2) * ((m - 1) / 2) := by
  have h : ∀ k : ℕ, k.choose 2 = k * (k - 1) / 2 := fun k => Nat.choose_two_right k
  rw [h, h]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k - 1) / 2 = k - 1 := by omega
    have h3 : k + k - k = k := by omega
    rw [h1, h2, h3]
    have h4 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 - 1) / 2 = k := by omega
    have h3 : 2 * k + 1 - k = k + 1 := by omega
    rw [h1, h2, h3]
    have h4 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have h5 : 2 ∣ (k + 1) * k := by
      have := (Nat.even_mul_pred_self (k + 1)).two_dvd
      simpa using this
    have h6 : k * (k - 1) + (k + 1) * k = 2 * (k * k) := by
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel] at *
    omega

lemma card_same_side_lt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.1.val < p.2.val).card = (m / 2) * ((m - 1) / 2) := by
  let S1 := (Finset.Ico 0 (m / 2) ×ˢ Finset.Ico 0 (m / 2)).filter fun p => p.1 < p.2
  let S2 := (Finset.Ico (m / 2) m ×ˢ Finset.Ico (m / 2) m).filter fun p => p.1 < p.2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
    omega
  have hbij : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.1.val < p.2.val).card = (S1 ∪ S2).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨⟨⟨Nat.zero_le _, h1⟩, ⟨Nat.zero_le _, h2⟩⟩, hp.2⟩
      · right; exact ⟨⟨⟨h1, p.1.isLt⟩, ⟨h2, p.2.isLt⟩⟩, hp.2⟩
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq
      simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
      rcases hq with ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hlt⟩ | ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, hlt⟩
      · refine ⟨(⟨q.1, by omega⟩, ⟨q.2, by omega⟩), ?_, rfl⟩
        simp [h1, h2, hlt]
      · refine ⟨(⟨q.1, h1'⟩, ⟨q.2, h2'⟩), ?_, rfl⟩
        simp [h1, h2, hlt]
  rw [hbij, Finset.card_union_of_disjoint hdisj]
  have hc1 := card_lt_pairs 0 (m / 2)
  have hc2 := card_lt_pairs (m / 2) m
  change S1.card + S2.card = _
  rw [hc1, hc2, Nat.sub_zero, choose_two_split]

lemma card_same_side_gt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
        p.2.val < p.1.val).card = (m / 2) * ((m - 1) / 2) := by
  rw [← card_same_side_lt m]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨by tauto, hp.2⟩
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2 heq.1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(q.2, q.1),
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by tauto, hq.2⟩, rfl⟩

/-- Zarankiewicz's upper bound (1954): placing the two parts of `K_{m,n}` symmetrically on the
coordinate axes and joining edges by straight-line segments gives an admissible drawing with at
most `⌊m/2⌋ ⌊(m-1)/2⌋ ⌊n/2⌋ ⌊(n-1)/2⌋` crossings. -/
lemma cr_completeBipartiteGraph_le (m n : ℕ) :
    cr (completeBipartiteGraph (Fin m) (Fin n)) ≤
      (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  let xcoord : Fin m → ℝ := fun i =>
    if i.val < m / 2 then ((i.val + 1 : ℕ) : ℝ) else -((i.val - m / 2 + 1 : ℕ) : ℝ)
  let ycoord : Fin n → ℝ := fun j =>
    if j.val < n / 2 then ((j.val + 1 : ℕ) : ℝ) else -((j.val - n / 2 + 1 : ℕ) : ℝ)
  have hx_pos : ∀ i, i.val < m / 2 → 0 < xcoord i := by
    intro i h; simp only [xcoord, if_pos h]; positivity
  have hx_neg : ∀ i, m / 2 ≤ i.val → xcoord i < 0 := by
    intro i h
    simp only [xcoord, if_neg (not_lt.mpr h)]
    have : (0 : ℝ) < ((i.val - m / 2 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hy_pos : ∀ j, j.val < n / 2 → 0 < ycoord j := by
    intro j h; simp only [ycoord, if_pos h]; positivity
  have hy_neg : ∀ j, n / 2 ≤ j.val → ycoord j < 0 := by
    intro j h
    simp only [ycoord, if_neg (not_lt.mpr h)]
    have : (0 : ℝ) < ((j.val - n / 2 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hx_ne : ∀ i, xcoord i ≠ 0 := by
    intro i
    by_cases h : i.val < m / 2
    · exact ne_of_gt (hx_pos i h)
    · exact ne_of_lt (hx_neg i (not_lt.mp h))
  have hy_ne : ∀ j, ycoord j ≠ 0 := by
    intro j
    by_cases h : j.val < n / 2
    · exact ne_of_gt (hy_pos j h)
    · exact ne_of_lt (hy_neg j (not_lt.mp h))
  have hx_inj : Function.Injective xcoord := by
    intro i1 i2 heq
    by_cases h1 : i1.val < m / 2 <;> by_cases h2 : i2.val < m / 2
    · simp only [xcoord, if_pos h1, if_pos h2] at heq
      have : i1.val + 1 = i2.val + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
    · linarith [hx_pos i1 h1, hx_neg i2 (not_lt.mp h2)]
    · linarith [hx_neg i1 (not_lt.mp h1), hx_pos i2 h2]
    · simp only [xcoord, if_neg h1, if_neg h2, neg_inj] at heq
      have : i1.val - m / 2 + 1 = i2.val - m / 2 + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
  have hy_inj : Function.Injective ycoord := by
    intro j1 j2 heq
    by_cases h1 : j1.val < n / 2 <;> by_cases h2 : j2.val < n / 2
    · simp only [ycoord, if_pos h1, if_pos h2] at heq
      have : j1.val + 1 = j2.val + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
    · linarith [hy_pos j1 h1, hy_neg j2 (not_lt.mp h2)]
    · linarith [hy_neg j1 (not_lt.mp h1), hy_pos j2 h2]
    · simp only [ycoord, if_neg h1, if_neg h2, neg_inj] at heq
      have : j1.val - n / 2 + 1 = j2.val - n / 2 + 1 := by exact_mod_cast heq
      exact Fin.ext (by omega)
  let pos : Fin m ⊕ Fin n → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![xcoord i, 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ycoord j]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact congrArg Sum.inl (hx_inj h0)
      | inr j2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact absurd h0 (hx_ne i1)
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 := congrArg (fun p : P => p.ofLp 0) h
        exact absurd h0.symm (hx_ne i2)
      | inr j2 =>
        have h1 := congrArg (fun p : P => p.ofLp 1) h
        exact congrArg Sum.inr (hy_inj h1)
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun := by
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
        · exact continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      have h0 : (t1 : ℝ) - (t2 : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    arc_symm := fun d => by
      apply Path.ext
      funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ht hmem => by
      rcases ht with ⟨ht0, ht1⟩
      rcases hmem with ⟨v, hv⟩
      have h0_ne : ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 ≠ 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * xcoord i + (t : ℝ) * 0 = (1 - (t : ℝ)) * xcoord i := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hx_ne i)
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * 0 + (t : ℝ) * xcoord i = (t : ℝ) * xcoord i := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hx_ne i)
          | inr _ => simp [completeBipartiteGraph] at hadj
      have h1_ne : ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 ≠ 0 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * 0 + (t : ℝ) * ycoord j = (t : ℝ) * ycoord j := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hy_ne j)
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
              Matrix.cons_val_zero]
            have : (1 - (t : ℝ)) * ycoord j + (t : ℝ) * 0 = (1 - (t : ℝ)) * ycoord j := by ring
            rw [this]
            exact mul_ne_zero (by linarith) (hy_ne j)
          | inr _ => simp [completeBipartiteGraph] at hadj
      cases v with
      | inl i =>
        have h1 := congrArg (fun p : P => p.ofLp 1) hv
        exact h1_ne h1.symm
      | inr j =>
        have h0 := congrArg (fun p : P => p.ofLp 0) hv
        exact h0_ne h0.symm
  }
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧ p.ofLp 0 = u * xcoord i ∧ p.ofLp 1 = (1 - u) * ycoord j := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩
      · simp [D, pos, hfst, hsnd]
      · simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩
      · simp [D, pos, hfst, hsnd]
      · simp [D, pos, hfst, hsnd]
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u with
      | inl i =>
        cases w with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases w with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [completeBipartiteGraph] at he
  have hcross_props : ∀ i1 i2 : Fin m, ∀ j1 j2 : Fin n, ∀ p : P,
      s(Sum.inl i1, Sum.inr j1) ≠ s(Sum.inl i2, Sum.inr j2) →
      p ∈ D.inner s(Sum.inl i1, Sum.inr j1) →
      p ∈ D.inner s(Sum.inl i2, Sum.inr j2) →
      (((i1.val < m / 2 ∧ i2.val < m / 2) ∨ (m / 2 ≤ i1.val ∧ m / 2 ≤ i2.val)) ∧
       ((j1.val < n / 2 ∧ j2.val < n / 2) ∨ (n / 2 ≤ j1.val ∧ n / 2 ≤ j2.val)) ∧
       ((i1.val < i2.val ∧ j2.val < j1.val) ∨ (i2.val < i1.val ∧ j1.val < j2.val))) ∧
      p.ofLp 0 = (xcoord i1 * xcoord i2 * (ycoord j2 - ycoord j1)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) ∧
      p.ofLp 1 = (ycoord j1 * ycoord j2 * (xcoord i1 - xcoord i2)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := by
    intro i1 i2 j1 j2 p hne hp1 hp2
    obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p hp1
    obtain ⟨u2, hu20, hu21, hx2, hy2⟩ := hinner_eq i2 j2 p hp2
    have heqx : u1 * xcoord i1 = u2 * xcoord i2 := hx1.symm.trans hx2
    have heqy : (1 - u1) * ycoord j1 = (1 - u2) * ycoord j2 := hy1.symm.trans hy2
    have hside_x : (i1.val < m / 2 ∧ i2.val < m / 2) ∨ (m / 2 ≤ i1.val ∧ m / 2 ≤ i2.val) := by
      by_cases h1 : i1.val < m / 2 <;> by_cases h2 : i2.val < m / 2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have ha : 0 < u1 * xcoord i1 := mul_pos hu10 (hx_pos i1 h1)
        have hb : u2 * xcoord i2 < 0 := mul_neg_of_pos_of_neg hu20 (hx_neg i2 (not_lt.mp h2))
        linarith
      · exfalso
        have ha : u1 * xcoord i1 < 0 := mul_neg_of_pos_of_neg hu10 (hx_neg i1 (not_lt.mp h1))
        have hb : 0 < u2 * xcoord i2 := mul_pos hu20 (hx_pos i2 h2)
        linarith
      · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
    have hside_y : (j1.val < n / 2 ∧ j2.val < n / 2) ∨ (n / 2 ≤ j1.val ∧ n / 2 ≤ j2.val) := by
      by_cases h1 : j1.val < n / 2 <;> by_cases h2 : j2.val < n / 2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have ha : 0 < (1 - u1) * ycoord j1 := mul_pos (by linarith) (hy_pos j1 h1)
        have hb : (1 - u2) * ycoord j2 < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (hy_neg j2 (not_lt.mp h2))
        linarith
      · exfalso
        have ha : (1 - u1) * ycoord j1 < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (hy_neg j1 (not_lt.mp h1))
        have hb : 0 < (1 - u2) * ycoord j2 := mul_pos (by linarith) (hy_pos j2 h2)
        linarith
      · exact Or.inr ⟨not_lt.mp h1, not_lt.mp h2⟩
    have hi_ne : i1 ≠ i2 := by
      intro hi
      subst hi
      have hu : u1 = u2 := mul_right_cancel₀ (hx_ne i1) heqx
      rw [hu] at heqy
      have hj : ycoord j1 = ycoord j2 := mul_left_cancel₀ (by linarith : (1 - u2) ≠ 0) heqy
      exact hne (by rw [hy_inj hj])
    have hrat_x_lt : i1.val < i2.val → u2 < u1 := by
      intro hlt
      rcases hside_x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxc : xcoord i1 < xcoord i2 := by
          simp only [xcoord, if_pos h1, if_pos h2]
          exact_mod_cast (show i1.val + 1 < i2.val + 1 by omega)
        have hpos2 : 0 < xcoord i2 := hx_pos i2 h2
        nlinarith
      · have hxc : xcoord i2 < xcoord i1 := by
          simp only [xcoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
          have : ((i1.val - m / 2 + 1 : ℕ) : ℝ) < ((i2.val - m / 2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show i1.val - m / 2 + 1 < i2.val - m / 2 + 1 by omega)
          linarith
        have hneg2 : xcoord i2 < 0 := hx_neg i2 h2
        nlinarith
    have hrat_x_gt : i2.val < i1.val → u1 < u2 := by
      intro hlt
      rcases hside_x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxc : xcoord i2 < xcoord i1 := by
          simp only [xcoord, if_pos h1, if_pos h2]
          exact_mod_cast (show i2.val + 1 < i1.val + 1 by omega)
        have hpos1 : 0 < xcoord i1 := hx_pos i1 h1
        nlinarith
      · have hxc : xcoord i1 < xcoord i2 := by
          simp only [xcoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]
          have : ((i2.val - m / 2 + 1 : ℕ) : ℝ) < ((i1.val - m / 2 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show i2.val - m / 2 + 1 < i1.val - m / 2 + 1 by omega)
          linarith
        have hneg1 : xcoord i1 < 0 := hx_neg i1 h1
        nlinarith
    have hrat_y_lt : u2 < u1 → j2.val < j1.val := by
      intro hu
      rcases hside_y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hyc : ycoord j2 < ycoord j1 := by
          have hp1 : 0 < ycoord j1 := hy_pos j1 h1
          have hp2 : 0 < ycoord j2 := hy_pos j2 h2
          nlinarith
        simp only [ycoord, if_pos h1, if_pos h2] at hyc
        have : j2.val + 1 < j1.val + 1 := by exact_mod_cast hyc
        omega
      · have hyc : ycoord j1 < ycoord j2 := by
          have hn1 : ycoord j1 < 0 := hy_neg j1 h1
          have hn2 : ycoord j2 < 0 := hy_neg j2 h2
          nlinarith
        simp only [ycoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)] at hyc
        have : ((j2.val - n / 2 + 1 : ℕ) : ℝ) < ((j1.val - n / 2 + 1 : ℕ) : ℝ) := by linarith
        have : j2.val - n / 2 + 1 < j1.val - n / 2 + 1 := by exact_mod_cast this
        omega
    have hrat_y_gt : u1 < u2 → j1.val < j2.val := by
      intro hu
      rcases hside_y with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hyc : ycoord j1 < ycoord j2 := by
          have hp1 : 0 < ycoord j1 := hy_pos j1 h1
          have hp2 : 0 < ycoord j2 := hy_pos j2 h2
          nlinarith
        simp only [ycoord, if_pos h1, if_pos h2] at hyc
        have : j1.val + 1 < j2.val + 1 := by exact_mod_cast hyc
        omega
      · have hyc : ycoord j2 < ycoord j1 := by
          have hn1 : ycoord j1 < 0 := hy_neg j1 h1
          have hn2 : ycoord j2 < 0 := hy_neg j2 h2
          nlinarith
        simp only [ycoord, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)] at hyc
        have : ((j1.val - n / 2 + 1 : ℕ) : ℝ) < ((j2.val - n / 2 + 1 : ℕ) : ℝ) := by linarith
        have : j1.val - n / 2 + 1 < j2.val - n / 2 + 1 := by exact_mod_cast this
        omega
    have hord : (i1.val < i2.val ∧ j2.val < j1.val) ∨ (i2.val < i1.val ∧ j1.val < j2.val) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
      · exact Or.inl ⟨hlt, hrat_y_lt (hrat_x_lt hlt)⟩
      · exact Or.inr ⟨hgt, hrat_y_gt (hrat_x_gt hgt)⟩
    have hu1_eq : u1 * (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) =
        xcoord i2 * (ycoord j2 - ycoord j1) := by
      calc u1 * (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1)
          = (u1 * xcoord i1) * ycoord j2 - xcoord i2 * (u1 * ycoord j1) := by ring
        _ = (u2 * xcoord i2) * ycoord j2 - xcoord i2 * (u1 * ycoord j1) := by rw [heqx]
        _ = xcoord i2 * (ycoord j2 - ((1 - u2) * ycoord j2) - u1 * ycoord j1) := by ring
        _ = xcoord i2 * (ycoord j2 - ((1 - u1) * ycoord j1) - u1 * ycoord j1) := by rw [heqy]
        _ = xcoord i2 * (ycoord j2 - ycoord j1) := by ring
    have hdet_sub : xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1 ≠ 0 := by
      intro hdet0
      rw [hdet0, mul_zero] at hu1_eq
      have hy0 : ycoord j2 - ycoord j1 = 0 := (mul_eq_zero.mp hu1_eq.symm).resolve_left (hx_ne i2)
      have hj : j2 = j1 := hy_inj (sub_eq_zero.mp hy0)
      rcases hord with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    have hu1_div : u1 = (xcoord i2 * (ycoord j2 - ycoord j1)) /
        (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := eq_div_of_mul_eq hdet_sub hu1_eq
    refine ⟨⟨hside_x, hside_y, hord⟩, ?_, ?_⟩
    · rw [hx1, hu1_div]; ring
    · rw [hy1, hu1_div]
      have h1u : 1 - xcoord i2 * (ycoord j2 - ycoord j1) /
          (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) =
          ycoord j2 * (xcoord i1 - xcoord i2) /
            (xcoord i1 * ycoord j2 - xcoord i2 * ycoord j1) := by
        rw [one_sub_div hdet_sub]; ring
      rw [h1u]; ring
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    obtain ⟨_, h1x, h1y⟩ := hcross_props i1 i2 j1 j2 p1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2
    obtain ⟨_, h2x, h2y⟩ := hcross_props i1 i2 j1 j2 p2 hp2.2.2.1 hp2.2.2.2.1 hp2.2.2.2.2
    have hp : p1 = p2 := by
      ext k
      fin_cases k
      · exact h1x.trans h2x.symm
      · exact h1y.trans h2y.symm
    rw [hp]
  let Alt : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
      p.1.val < p.2.val
  let Agt : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    ((p.1.val < m / 2 ∧ p.2.val < m / 2) ∨ (m / 2 ≤ p.1.val ∧ m / 2 ≤ p.2.val)) ∧
      p.2.val < p.1.val
  let Blt : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    ((p.1.val < n / 2 ∧ p.2.val < n / 2) ∨ (n / 2 ≤ p.1.val ∧ n / 2 ≤ p.2.val)) ∧
      p.1.val < p.2.val
  let Bgt : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    ((p.1.val < n / 2 ∧ p.2.val < n / 2) ∨ (n / 2 ≤ p.1.val ∧ n / 2 ≤ p.2.val)) ∧
      p.2.val < p.1.val
  let S : Finset ((Fin m × Fin m) × (Fin n × Fin n)) := (Alt ×ˢ Bgt) ∪ (Agt ×ˢ Blt)
  let g : (Fin m × Fin m) × (Fin n × Fin n) →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) :=
    fun q => (s(Sum.inl q.1.1, Sum.inr q.2.1), s(Sum.inl q.1.2, Sum.inr q.2.2))
  have himg_sub : proj '' D.crossings ⊆ g '' (S : Set _) := by
    rintro ⟨a1, a2⟩ ⟨⟨e1, e2, p⟩, hmem, hpeq⟩
    simp only [proj, Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hmem.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hmem.2.1
    obtain ⟨⟨hsx, hsy, hord⟩, _, _⟩ :=
      hcross_props i1 i2 j1 j2 p hmem.2.2.1 hmem.2.2.2.1 hmem.2.2.2.2
    refine ⟨((i1, i2), (j1, j2)), ?_, rfl⟩
    simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_product, Alt, Agt, Blt, Bgt,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hord with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; exact ⟨⟨hsx, hi⟩, ⟨hsy, hj⟩⟩
    · right; exact ⟨⟨hsx, hi⟩, ⟨hsy, hj⟩⟩
  have hfin_img : (proj '' D.crossings).Finite :=
    (S.finite_toSet.image g).subset himg_sub
  have hGood : D.Good := hfin_img.of_finite_image hproj_inj
  have hcard_S : S.card ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := by
    have hle : S.card ≤ (Alt ×ˢ Bgt).card + (Agt ×ˢ Blt).card := Finset.card_union_le _ _
    rw [Finset.card_product, Finset.card_product] at hle
    have h1 : Alt.card = (m / 2) * ((m - 1) / 2) := card_same_side_lt m
    have h2 : Agt.card = (m / 2) * ((m - 1) / 2) := card_same_side_gt m
    have h3 : Blt.card = (n / 2) * ((n - 1) / 2) := card_same_side_lt n
    have h4 : Bgt.card = (n / 2) * ((n - 1) / 2) := card_same_side_gt n
    rw [h1, h2, h3, h4] at hle
    linarith
  have hncard : D.crossings.ncard ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := by
    calc D.crossings.ncard
        = (proj '' D.crossings).ncard := hproj_inj.ncard_image.symm
      _ ≤ (g '' (S : Set _)).ncard := Set.ncard_le_ncard himg_sub (S.finite_toSet.image g)
      _ ≤ (S : Set ((Fin m × Fin m) × (Fin n × Fin n))).ncard := Set.ncard_image_le S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ 2 * ((m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) := hcard_S
  have hcr_le : cr (completeBipartiteGraph (Fin m) (Fin n)) ≤ D.crossings.ncard / 2 :=
    Nat.sInf_le ⟨D, hGood, rfl⟩
  omega

lemma even_step_left (h1 : H1) {k n : ℕ} (hk : 2 ≤ k)
    (ih : ((2 * k - 1) / 2) * ((2 * k - 1 - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * k - 1)) (Fin n))) :
    ((2 * k) / 2) * ((2 * k - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := by
  have hcnt := h1 (2 * k) n (by omega)
  have hdiv1 : (2 * k) / 2 = k := by omega
  have hdiv2 : (2 * k - 1) / 2 = k - 1 := by omega
  have hdiv3 : (2 * k - 1 - 1) / 2 = k - 1 := by omega
  rw [hdiv2, hdiv3] at ih
  rw [hdiv1, hdiv2]
  have hmul : (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2)) =
      (2 * k) * ((k - 1) * (k - 1) * (n / 2) * ((n - 1) / 2)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : 2 * (j + 2) - 2 = 2 * (j + 1) := by omega
    rw [hsub1, hsub2]
    ring
  have hle : (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2)) ≤
      (2 * k - 2) * cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := by
    calc (2 * k - 2) * (k * (k - 1) * (n / 2) * ((n - 1) / 2))
        = (2 * k) * ((k - 1) * (k - 1) * (n / 2) * ((n - 1) / 2)) := hmul
      _ ≤ (2 * k) * cr (completeBipartiteGraph (Fin (2 * k - 1)) (Fin n)) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (2 * k - 2) * cr (completeBipartiteGraph (Fin (2 * k)) (Fin n)) := hcnt
  exact Nat.le_of_mul_le_mul_left hle (by omega)

lemma even_step_right (h1 : H1) {m l : ℕ} (hl : 2 ≤ l)
    (ih : (m / 2) * ((m - 1) / 2) * ((2 * l - 1) / 2) * ((2 * l - 1 - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin (2 * l - 1)))) :
    (m / 2) * ((m - 1) / 2) * ((2 * l) / 2) * ((2 * l - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin (2 * l))) := by
  rw [cr_completeBipartiteGraph_comm] at ih ⊢
  have ih' : ((2 * l - 1) / 2) * ((2 * l - 1 - 1) / 2) * (m / 2) * ((m - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin (2 * l - 1)) (Fin m)) := by
    linarith [ih]
  have hstep := even_step_left h1 hl ih'
  linarith [hstep]

lemma lower_three (h1 : H1) (h2 : H2) (n : ℕ) :
    (3 / 2) * ((3 - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin 3) (Fin n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · have : (n - 1) / 2 = 0 := by omega
      simp [this]
    · by_cases hn3 : n = 3
      · subst hn3
        simpa [H2] using h2
      · rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          exact even_step_right h1 hl (ih (2 * l - 1) (by omega))
        · have hl : 2 ≤ l := by omega
          have hih := ih (2 * l) (by omega)
          have hdiv1 : (2 * l) / 2 = l := by omega
          have hdiv2 : (2 * l - 1) / 2 = l - 1 := by omega
          have hdiv3 : (2 * l + 1) / 2 = l := by omega
          have hdiv4 : (2 * l + 1 - 1) / 2 = l := by omega
          rw [hdiv1, hdiv2] at hih
          have hih' : l * (l - 1) ≤ cr (completeBipartiteGraph (Fin 3) (Fin (2 * l))) := by
            simpa using hih
          have hcnt := h1 (2 * l + 1) 3 (by omega)
          have hsub : 2 * l + 1 - 1 = 2 * l := by omega
          rw [hsub, cr_completeBipartiteGraph_comm (2 * l) 3,
            cr_completeBipartiteGraph_comm (2 * l + 1) 3] at hcnt
          have hprod : (2 * l + 1) * (l * (l - 1)) ≤
              (2 * l - 1) * cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) := by
            have hstep := Nat.mul_le_mul_left (2 * l + 1) hih'
            exact le_trans hstep (by simpa [show 2 * l + 1 - 2 = 2 * l - 1 by omega] using hcnt)
          have hgoal : l * l ≤ cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) := by
            by_contra hlt
            have hcr_lt : cr (completeBipartiteGraph (Fin 3) (Fin (2 * l + 1))) < l * l :=
              Nat.lt_of_not_ge hlt
            obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
            have h1' : j + 2 - 1 = j + 1 := by omega
            have h2' : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
            rw [h1', h2'] at hprod
            have hcr_le : cr (completeBipartiteGraph (Fin 3) (Fin (2 * (j + 2) + 1))) + 1 ≤
                (j + 2) * (j + 2) := hcr_lt
            nlinarith
          rw [hdiv3, hdiv4]
          simpa using hgoal

lemma lower_odd_odd (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {m n : ℕ} (hm : Odd m) (hn : Odd n) (hm3 : 3 ≤ m) (hn3 : 3 ≤ n) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  have haux : ∀ a b : ℕ, Odd a → Odd b → 3 ≤ a → a ≤ b →
      (a / 2) * ((a - 1) / 2) * (b / 2) * ((b - 1) / 2) ≤
        cr (completeBipartiteGraph (Fin a) (Fin b)) := by
    intro a b ha hb ha3 hab
    by_cases ha3' : a = 3
    · subst ha3'; exact lower_three h1 h2 b
    · by_cases ha5 : a = 5
      · subst ha5
        have := h3 b hb (by omega)
        simpa [Nat.mul_assoc] using this
      · have ha7 : 7 ≤ a := by
          rcases ha with ⟨k, rfl⟩
          omega
        exact h4 a b ha hb ha7 hab
  rcases le_total m n with hle | hle
  · exact haux m n hm hn hm3 hle
  · rw [cr_completeBipartiteGraph_comm]
    have := haux n m hn hm hn3 hle
    linarith [this]

lemma lower_all (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (m n : ℕ) :
    (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤
      cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  by_cases hm2 : m ≤ 2
  · have : (m - 1) / 2 = 0 := by omega
    simp [this]
  · by_cases hn2 : n ≤ 2
    · have : (n - 1) / 2 = 0 := by omega
      simp [this]
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
      · have hk : 2 ≤ k := by omega
        have hkk : k + k = 2 * k := by omega
        rw [hkk]
        have hm1_odd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
        rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hn_odd
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          have hn1_odd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
          exact even_step_left h1 hk (even_step_right h1 hl
            (lower_odd_odd h1 h2 h3 h4 hm1_odd hn1_odd (by omega) (by omega)))
        · exact even_step_left h1 hk
            (lower_odd_odd h1 h2 h3 h4 hm1_odd hn_odd (by omega) (by omega))
      · rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hn_odd
        · have hl : 2 ≤ l := by omega
          have hll : l + l = 2 * l := by omega
          rw [hll]
          have hn1_odd : Odd (2 * l - 1) := ⟨l - 1, by omega⟩
          exact even_step_right h1 hl
            (lower_odd_odd h1 h2 h3 h4 hm_odd hn1_odd (by omega) (by omega))
        · exact lower_odd_odd h1 h2 h3 h4 hm_odd hn_odd (by omega) (by omega)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_turan_s_brick_factory_problem.main := by
  intro h1 h2 h3 h4 m n
  exact le_antisymm (cr_completeBipartiteGraph_le m n) (lower_all h1 h2 h3 h4 m n)

end OMA.R_wp_turan_s_brick_factory_problem_R1
