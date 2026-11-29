import OMAReductions.R_arxiv_1811_10503_R2_H1_R1_H3_R1

-- Derived from the merged proof of arxiv-1811.10503.R2.H1.R1.H3.
-- Step arxiv-1811.10503.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction arxiv-1811.10503.R2.H1.R1.H3.R1
-- The step is the ancestor H3 with two extra hypotheses (one cyclic class, an order range),
-- so it follows by dropping them. The ancestor proof is copied below unchanged except that
-- its final OMA.solution line is removed.


/-!
Proof of `arxiv-1811.10503.R2.H1.R1.H3`: the `n = 7` blocked case of Sun's Conjecture 4.1.

Every element of the blocked 7-element subset `A` shares its cyclic subgroup with at least one
other element of `A`, so `A` decomposes into cyclic classes of sizes `(3, 2, 2)`, `(4, 3)`,
`(5, 2)`, or `(7)`.
- `(3, 2, 2)` places the two pairs in complementary slots `{1, 7}` and `{2, 6}` via
  `either_pair_orientation`, and the triple in `{3, 4, 5}` (at most 1 collision per pair for
  `d > 16`, plus a 3-permutation kernel certificate for `d ∈ {11, 13}`).
- `(4, 3)` places the triple in `{1, 2, 3}` (at most 1 collision per pair for all `d ≥ 11`)
  and the quad in `{4, 5, 6, 7}` (at most 1 collision per pair for `d > 33`; at most 2 with no
  all-double `K_4` for `d ∈ {17, 19, 23, 29, 31}`; a 5-permutation certificate for `d ∈ {11, 13}`).
- `(5, 2)` places the pair in `{1, 7}` and the 5-tuple in `{2, 3, 4, 5, 6}` (at most 2 collisions
  per pair with triangle-free double graph for `d > 32`, blocking at most `19 * 6 = 114 < 120`
  permutations; no all-double `K_5` for `d ∈ {17, 19, 23, 29, 31}`; a 7-permutation certificate
  for `d ∈ {11, 13}`).
- `(7)` separates small prime orders `d ∈ {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}` from
  `48 < d`. Whenever total pair collisions are at most 41, at most `41 * 120 = 4920 < 5040`
  permutations are blocked. Small orders with collisions `≥ 42` are discharged by 13-permutation
  pruned kernel certificates (primitive-root max-gap DFS for `d ≤ 29` and degree-split DFS for
  `31 ≤ d ≤ 47`). For `48 < d`, pair collisions are bounded by `21 + 2|A| + |B| + |C|` where
  `A: y = x^2`, `B: y = x^3`, `C: y^2 = x^3`, and a direct algebraic analysis of `|A|` proves
  `2|A| + |B| + |C| ≤ 20`.
-/

-- Step arxiv-1811.10503.R2.H1.R1.H3: hypothesis H3 of reduction arxiv-1811.10503.R2.H1.R1
-- Credit: @yhay81

namespace OMA.SunSeven

open Finset Subgroup OMA.SunPowerPermutation

/- Part 0: Explicit small permutations and order classification -/

private def fn3 (p0 p1 p2 : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2

private def perm3OfPair (f finv : Fin 3 → Fin 3)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 3) :=
  ⟨f, finv, h1, h2⟩

private def permList3 : List (Equiv.Perm (Fin 3)) :=
  [ perm3OfPair (fn3 1 0 2) (fn3 1 0 2) (by decide) (by decide),
    perm3OfPair (fn3 1 2 0) (fn3 2 0 1) (by decide) (by decide),
    perm3OfPair (fn3 0 2 1) (fn3 0 2 1) (by decide) (by decide) ]

private def fn4 (p0 p1 p2 p3 : Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3

private def perm4OfPair (f finv : Fin 4 → Fin 4)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 4) :=
  ⟨f, finv, h1, h2⟩

private def permList4 : List (Equiv.Perm (Fin 4)) :=
  [ perm4OfPair (fn4 3 1 0 2) (fn4 2 1 3 0) (by decide) (by decide),
    perm4OfPair (fn4 0 3 1 2) (fn4 0 2 3 1) (by decide) (by decide),
    perm4OfPair (fn4 0 3 2 1) (fn4 0 3 2 1) (by decide) (by decide),
    perm4OfPair (fn4 1 3 2 0) (fn4 3 0 2 1) (by decide) (by decide),
    perm4OfPair (fn4 0 1 3 2) (fn4 0 1 3 2) (by decide) (by decide) ]

private def fn5 (p0 p1 p2 p3 p4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4

private def perm5OfPair (f finv : Fin 5 → Fin 5)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 5) :=
  ⟨f, finv, h1, h2⟩

private def permList5 : List (Equiv.Perm (Fin 5)) :=
  [ perm5OfPair (fn5 4 3 1 2 0) (fn5 4 2 3 1 0) (by decide) (by decide),
    perm5OfPair (fn5 4 3 2 1 0) (fn5 4 3 2 1 0) (by decide) (by decide),
    perm5OfPair (fn5 3 4 1 2 0) (fn5 4 2 3 0 1) (by decide) (by decide),
    perm5OfPair (fn5 1 0 2 3 4) (fn5 1 0 2 3 4) (by decide) (by decide),
    perm5OfPair (fn5 2 1 0 3 4) (fn5 2 1 0 3 4) (by decide) (by decide),
    perm5OfPair (fn5 2 0 3 4 1) (fn5 1 4 0 2 3) (by decide) (by decide),
    perm5OfPair (fn5 2 3 1 4 0) (fn5 4 2 0 1 3) (by decide) (by decide) ]

private def fn7 (p0 p1 p2 p3 p4 p5 p6 : Fin 7) : Fin 7 → Fin 7
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4
  | ⟨5, _⟩ => p5
  | ⟨6, _⟩ => p6

private def perm7OfPair (f finv : Fin 7 → Fin 7)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 7) :=
  ⟨f, finv, h1, h2⟩

private theorem order_coprime_eight {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (x : G) {u : ℕ} (hu : 0 < u) (hu8 : u ≤ 8) :
    (orderOf x).Coprime u := by
  by_contra hn
  obtain ⟨p, hp, hpd, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx0 : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x ^ (orderOf x / p))
  rw [orderOf_pow_orderOf_div hx0 hpd]
  exact mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd hu hpu).trans hu8⟩

private def smallPrimes7 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private theorem order_cases_seven {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) {x : G} (hx : x ≠ 1) :
    orderOf x ∈ smallPrimes7 ∨ 48 < orderOf x := by
  let d := orderOf x
  have hpos : 0 < d := (isOfFinOrder_of_finite x).orderOf_pos
  have hne : d ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  have hgt : 8 < d := by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega, h⟩)
  have h2 : d.Coprime 2 := order_coprime_eight hsmall x (u := 2) (by decide) (by decide)
  have h3 : d.Coprime 3 := order_coprime_eight hsmall x (u := 3) (by decide) (by decide)
  have h5 : d.Coprime 5 := order_coprime_eight hsmall x (u := 5) (by decide) (by decide)
  have h7 : d.Coprime 7 := order_coprime_eight hsmall x (u := 7) (by decide) (by decide)
  by_cases hl : 48 < d
  · exact Or.inr hl
  have hfin : ∀ u : Fin 49, 8 < u.val → u.val.Coprime 2 → u.val.Coprime 3 →
      u.val.Coprime 5 → u.val.Coprime 7 → u.val ∈ smallPrimes7 := by
    decide +kernel
  exact Or.inl (hfin ⟨d, by omega⟩ hgt h2 h3 h5 h7)

private theorem order_ge_eleven {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) {x : G} (hx : x ≠ 1) : 11 ≤ orderOf x := by
  rcases order_cases_seven hsmall hx with h | h
  · have hge : ∀ d ∈ smallPrimes7, 11 ≤ d := by decide +kernel
    exact hge _ h
  · omega

private theorem pow_injective_of_coprime {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) {k : ℕ} (hk0 : 0 < k) (hk8 : k ≤ 8) :
    Function.Injective (fun x : G => x ^ k) := by
  intro x y h
  change x ^ k = y ^ k at h
  have hdvd : orderOf (x / y) ∣ k := orderOf_dvd_of_pow_eq_one (by rw [div_pow, h, div_self'])
  have hcop := order_coprime_eight hsmall (x / y) hk0 hk8
  have hord := (Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)

private theorem range_filter_length_eq_fin_card (n : ℕ) (P : Fin n → Bool) :
    ((List.range n).filter fun i => if h : i < n then P ⟨i, h⟩ else false).length =
      ((univ : Finset (Fin n)).filter fun i => P i = true).card := by
  have hval : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  have hmap : (List.range n).filter (fun i => if h : i < n then P ⟨i, h⟩ else false) =
      ((List.finRange n).filter P).map Fin.val := by
    rw [← hval, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  rw [hmap, List.length_map]
  have hnd : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

/- Part 1: Cyclic-class partition of 7 elements -/

private theorem partition_seven {X : Type*} [DecidableEq X] (c : Fin 7 → X)
    (hcomp : ∀ i, ∃ j, i ≠ j ∧ c i = c j) :
    (∀ i, c i = c 0) ∨
    (∃ σ : Equiv.Perm (Fin 7),
      c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 3) = c (σ 4) ∧ c (σ 4) = c (σ 5) ∧
      c (σ 5) = c (σ 6) ∧ c (σ 0) ≠ c (σ 2)) ∨
    (∃ σ : Equiv.Perm (Fin 7),
      c (σ 0) = c (σ 1) ∧ c (σ 1) = c (σ 2) ∧ c (σ 3) = c (σ 4) ∧ c (σ 4) = c (σ 5) ∧
      c (σ 5) = c (σ 6) ∧ c (σ 0) ≠ c (σ 3)) ∨
    (∃ σ : Equiv.Perm (Fin 7),
      c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 4) = c (σ 5) ∧ c (σ 5) = c (σ 6) ∧
      c (σ 0) ≠ c (σ 2) ∧ c (σ 0) ≠ c (σ 4) ∧ c (σ 2) ≠ c (σ 4)) := by
  have hconst_le3 : ∀ T : Finset (Fin 7), T.card ≤ 3 →
      (∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ c i = c j) → ∀ i ∈ T, ∀ j ∈ T, c i = c j := by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i', hi', hii', hcii'⟩ := hTc i hi
    obtain ⟨j', hj', hjj', hcjj'⟩ := hTc j hj
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hij' : i ≠ j' := fun h => hne (h ▸ hcjj'.symm)
    have hi'j : i' ≠ j := fun h => hne (hcii'.trans (h ▸ rfl))
    have hi'j' : i' ≠ j' := fun h => hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4 : ({i, i', j, j'} : Finset (Fin 7)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hjj']
      · simp [hi'j, hi'j']
      · simp [hii', hij, hij']
    have hsub : ({i, i', j, j'} : Finset (Fin 7)) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    omega
  have hge2_of_nonempty : ∀ (T : Finset (Fin 7)), T.Nonempty →
      (∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ c i = c j) → 2 ≤ T.card := by
    intro T ⟨i, hi⟩ hTc
    obtain ⟨j, hj, hij, _⟩ := hTc i hi
    have hsub : ({i, j} : Finset (Fin 7)) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hi
      · rwa [mem_singleton.mp hx]
    have h2 : ({i, j} : Finset (Fin 7)).card = 2 := card_pair hij
    exact h2 ▸ card_le_card hsub
  have build2 : ∀ (k : ℕ) (hk : k ≤ 7) (A B : Finset (Fin 7)),
      Disjoint A B → A.card = k → B.card = 7 - k →
      ∃ σ : Equiv.Perm (Fin 7),
        (∀ i : Fin 7, i.val < k → σ i ∈ A) ∧ (∀ i : Fin 7, k ≤ i.val → σ i ∈ B) := by
    intro k hk A B hAB hA hB
    let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB : Fin (7 - k) ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f : Fin 7 → Fin 7 := fun i =>
      if hi : i.val < k then (eA ⟨i.val, hi⟩).val else (eB ⟨i.val - k, by omega⟩).val
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hval := congrArg Fin.val (eA.injective (Subtype.ext hij))
        dsimp at hval; exact Fin.ext hval
      · exact (Finset.disjoint_left.mp hAB (eA ⟨i.val, hi⟩).property
          (hij ▸ (eB ⟨j.val - k, by omega⟩).property)).elim
      · exact (Finset.disjoint_left.mp hAB (eA ⟨j.val, hj⟩).property
          (hij.symm ▸ (eB ⟨i.val - k, by omega⟩).property)).elim
      · have hval := congrArg Fin.val (eB.injective (Subtype.ext hij))
        dsimp at hval; exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin 7) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ, fun i hi => ?_, fun i hi => ?_⟩
    · change f i ∈ A; dsimp [f]; rw [dif_pos hi]; exact (eA ⟨i.val, hi⟩).property
    · change f i ∈ B; dsimp [f]; rw [dif_neg (by omega)]; exact (eB ⟨i.val - k, by omega⟩).property
  have build3_223 : ∀ (A B C : Finset (Fin 7)),
      Disjoint A B → Disjoint A C → Disjoint B C →
      A.card = 2 → B.card = 2 → C.card = 3 →
      ∃ σ : Equiv.Perm (Fin 7),
        σ 0 ∈ A ∧ σ 1 ∈ A ∧ σ 2 ∈ B ∧ σ 3 ∈ B ∧ σ 4 ∈ C ∧ σ 5 ∈ C ∧ σ 6 ∈ C := by
    intro A B C hAB hAC hBC hA hB hC
    let e0 : Fin 2 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let e1 : Fin 2 ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let e2 : Fin 3 ≃ C := (Fintype.equivFinOfCardEq (by simpa using hC)).symm
    let f : Fin 7 → Fin 7 := fun i =>
      if h0 : i.val < 2 then (e0 ⟨i.val, h0⟩).val
      else if h1 : i.val < 4 then (e1 ⟨i.val - 2, by omega⟩).val
      else (e2 ⟨i.val - 4, by omega⟩).val
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi0 hj0 hj1 hj0 hi1 hj1 hi1 hj1
      · have hv := congrArg Fin.val (e0.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext hv
      · exact (Finset.disjoint_left.mp hAB (e0 _).property (hij ▸ (e1 _).property)).elim
      · exact (Finset.disjoint_left.mp hAC (e0 _).property (hij ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hAB (e0 _).property (hij.symm ▸ (e1 _).property)).elim
      · have hv := congrArg Fin.val (e1.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext (by omega)
      · exact (Finset.disjoint_left.mp hBC (e1 _).property (hij ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hAC (e0 _).property (hij.symm ▸ (e2 _).property)).elim
      · exact (Finset.disjoint_left.mp hBC (e1 _).property (hij.symm ▸ (e2 _).property)).elim
      · have hv := congrArg Fin.val (e2.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin 7) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ,
      by change f 0 ∈ A; simp [f],
      by change f 1 ∈ A; simp [f],
      by change f 2 ∈ B; simp [f],
      by change f 3 ∈ B; simp [f],
      by change f 4 ∈ C; simp [f],
      by change f 5 ∈ C; simp [f],
      by change f 6 ∈ C; simp [f]⟩
  by_cases hall : ∀ i, c i = c 0
  · exact Or.inl hall
  let S₀ : Finset (Fin 7) := univ.filter fun i => c i = c 0
  let S₁ : Finset (Fin 7) := univ.filter fun i => c i ≠ c 0
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1; exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion01 : S₀ ∪ S₁ = univ := by
    ext i; simp only [S₀, S₁, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  have hsum01 : S₀.card + S₁.card = 7 := by
    rw [← card_union_of_disjoint hdisj01, hunion01, card_univ, Fintype.card_fin]
  have hS0_comp : ∀ i ∈ S₀, ∃ j ∈ S₀, i ≠ j ∧ c i = c j := fun i hi => by
    obtain ⟨j, hij, hcij⟩ := hcomp i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hcij.symm.trans (mem_filter.mp hi).2⟩, hij, hcij⟩
  have hS1_comp : ∀ i ∈ S₁, ∃ j ∈ S₁, i ≠ j ∧ c i = c j := fun i hi => by
    obtain ⟨j, hij, hcij⟩ := hcomp i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
  have hS0_ge2 : 2 ≤ S₀.card := hge2_of_nonempty S₀ ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ hS0_comp
  have hS1_ne : S₁.Nonempty := by
    have : ∃ i, c i ≠ c 0 := by by_contra! h; exact hall h
    obtain ⟨i, hi⟩ := this
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hS1_ge2 : 2 ≤ S₁.card := hge2_of_nonempty S₁ hS1_ne hS1_comp
  have hS0_const : ∀ i ∈ S₀, ∀ j ∈ S₀, c i = c j := fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS01_ne : ∀ i ∈ S₀, ∀ j ∈ S₁, c i ≠ c j := fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card = 5 ∨ S₀.card = 4 ∨ S₀.card = 3 ∨ S₀.card = 2 by omega) with h5 | h4 | h3 | h2
  · -- (5, 2) with S₀ size 5, S₁ size 2
    have hS1_const := hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ, hA, hB⟩ := build2 2 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS0_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
    · exact (hS01_ne _ (hB 2 (by decide)) _ (hA 0 (by decide))).symm
  · -- (4, 3) with S₀ size 4, S₁ size 3
    have hS1_const := hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ, hA, hB⟩ := build2 3 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS1_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS0_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
    · exact (hS01_ne _ (hB 3 (by decide)) _ (hA 0 (by decide))).symm
  · -- S₀ size 3, S₁ size 4: S₁ is either a single class (4, 3) or two pairs (3, 2, 2)
    obtain ⟨u, hu⟩ := hS1_ne
    let T₀ : Finset (Fin 7) := S₁.filter fun i => c i = c u
    let T₁ : Finset (Fin 7) := S₁.filter fun i => c i ≠ c u
    have hdisjT : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1; exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT : T₀ ∪ T₁ = S₁ := by
      ext i; simp only [T₀, T₁, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : c i = c u
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    have hsumT : T₀.card + T₁.card = 4 := by
      rw [← card_union_of_disjoint hdisjT, hunionT]; omega
    have hT0_comp : ∀ i ∈ T₀, ∃ j ∈ T₀, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij.symm.trans (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT1_comp : ∀ i ∈ T₁, ∃ j ∈ T₁, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT0_ge2 : 2 ≤ T₀.card := hge2_of_nonempty T₀ ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩ hT0_comp
    by_cases hT1e : T₁ = ∅
    · have hS1_const : ∀ i ∈ S₁, ∀ j ∈ S₁, c i = c j := by
        intro i hi j hj
        have hT0eq : T₀ = S₁ := by rw [← hunionT, hT1e, union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ, hA, hB⟩ := build2 3 (by omega) S₀ S₁ hdisj01 h3 (by omega)
      refine Or.inr (Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS0_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS1_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 3 (by decide))
    · have hT1_ge2 : 2 ≤ T₁.card := hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_const : ∀ i ∈ T₀, ∀ j ∈ T₀, c i = c j := fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const := hconst_le3 T₁ (by omega) hT1_comp
      have hT0_sub : T₀ ⊆ S₁ := filter_subset _ _
      have hT1_sub : T₁ ⊆ S₁ := filter_subset _ _
      obtain ⟨σ, h0m, h1m, h2m, h3m, h4m, h5m, h6m⟩ := build3_223 T₀ T₁ S₀ hdisjT
        (hdisj01.symm.mono_left hT0_sub) (hdisj01.symm.mono_left hT1_sub) (by omega) (by omega) h3
      refine Or.inr (Or.inr (Or.inr ⟨σ, hT0_const _ h0m _ h1m, hT1_const _ h2m _ h3m,
        hS0_const _ h4m _ h5m, hS0_const _ h5m _ h6m,
        fun h => (mem_filter.mp h2m).2 (h.symm.trans (mem_filter.mp h0m).2),
        (hS01_ne _ h4m _ (hT0_sub h0m)).symm, (hS01_ne _ h4m _ (hT1_sub h2m)).symm⟩))
  · -- S₀ size 2, S₁ size 5: S₁ is either a single class (5, 2) or (3, 2) -> (3, 2, 2)
    obtain ⟨u, hu⟩ := hS1_ne
    let T₀ : Finset (Fin 7) := S₁.filter fun i => c i = c u
    let T₁ : Finset (Fin 7) := S₁.filter fun i => c i ≠ c u
    have hdisjT : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1; exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT : T₀ ∪ T₁ = S₁ := by
      ext i; simp only [T₀, T₁, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : c i = c u
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    have hsumT : T₀.card + T₁.card = 5 := by
      rw [← card_union_of_disjoint hdisjT, hunionT]; omega
    have hT0_comp : ∀ i ∈ T₀, ∃ j ∈ T₀, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij.symm.trans (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT1_comp : ∀ i ∈ T₁, ∃ j ∈ T₁, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT0_ge2 : 2 ≤ T₀.card := hge2_of_nonempty T₀ ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩ hT0_comp
    by_cases hT1e : T₁ = ∅
    · have hS1_const : ∀ i ∈ S₁, ∀ j ∈ S₁, c i = c j := by
        intro i hi j hj
        have hT0eq : T₀ = S₁ := by rw [← hunionT, hT1e, union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ, hA, hB⟩ := build2 2 (by omega) S₀ S₁ hdisj01 h2 (by omega)
      refine Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS1_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS1_const _ (hB 5 (by decide)) _ (hB 6 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 2 (by decide))
    · have hT1_ge2 : 2 ≤ T₁.card := hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_const : ∀ i ∈ T₀, ∀ j ∈ T₀, c i = c j := fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const := hconst_le3 T₁ (by omega) hT1_comp
      have hT0_sub : T₀ ⊆ S₁ := filter_subset _ _
      have hT1_sub : T₁ ⊆ S₁ := filter_subset _ _
      rcases (show T₀.card = 2 ∨ T₀.card = 3 by omega) with hT02 | hT03
      · obtain ⟨σ, h0m, h1m, h2m, h3m, h4m, h5m, h6m⟩ := build3_223 S₀ T₀ T₁
          (hdisj01.mono_right hT0_sub) (hdisj01.mono_right hT1_sub) hdisjT h2 hT02 (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨σ, hS0_const _ h0m _ h1m, hT0_const _ h2m _ h3m,
          hT1_const _ h4m _ h5m, hT1_const _ h5m _ h6m,
          hS01_ne _ h0m _ (hT0_sub h2m), hS01_ne _ h0m _ (hT1_sub h4m),
          fun h => (mem_filter.mp h4m).2 (h.symm.trans (mem_filter.mp h2m).2)⟩))
      · obtain ⟨σ, h0m, h1m, h2m, h3m, h4m, h5m, h6m⟩ := build3_223 S₀ T₁ T₀
          (hdisj01.mono_right hT1_sub) (hdisj01.mono_right hT0_sub) hdisjT.symm h2 (by omega) hT03
        refine Or.inr (Or.inr (Or.inr ⟨σ, hS0_const _ h0m _ h1m, hT1_const _ h2m _ h3m,
          hT0_const _ h4m _ h5m, hT0_const _ h5m _ h6m,
          hS01_ne _ h0m _ (hT1_sub h2m), hS01_ne _ h0m _ (hT0_sub h4m),
          fun h => (mem_filter.mp h2m).2 (h.trans (mem_filter.mp h4m).2)⟩))

/- Part 2: Sub-block lemmas for (3, 2, 2), (4, 3), and (5, 2) -/

private theorem ratioSlots_123_unique :
    ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1) → p = q := by
  decide +kernel

private theorem ratioSlots_345_unique :
    ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 3) * (q.2.val + 3) = (q.1.val + 3) * (p.2.val + 3) → p = q := by
  decide +kernel

private theorem exists_perm_three_of_le_one {G : Type*} [Group G] [DecidableEq G] (shift : ℕ)
    (a : Fin 3 → G)
    (hle : ∀ p : Fin 3 × Fin 3, p.1 < p.2 →
      ((univ : Finset (Fin 3 × Fin 3)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)).card ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + shift)) := by
  classical
  let slots (p : Fin 3 × Fin 3) : Finset (Fin 3 × Fin 3) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)
  let incPairs : Finset (Fin 3 × Fin 3) := univ.filter fun p => p.1 < p.2
  let fixed3 (p q : Fin 3 × Fin 3) : Finset (Equiv.Perm (Fin 3)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  have hfix3 : ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixed3 p q).card = 1 := by
    decide +kernel
  let bad : Finset (Equiv.Perm (Fin 3)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed3 p)
  have hbad_le : bad.card ≤ 3 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed3 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed3 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _p ∈ incPairs, 1 := sum_le_sum fun p hp => hle p (mem_filter.mp hp).2
      _ = 3 := by simp [incPairs]; decide +kernel
  have hall : (univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 3), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 3))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 3) (huv : u < v) :
      a u ^ ((σ u).val + shift) ≠ a v ^ ((σ v).val + shift) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

private theorem exists_perm_three_slots123 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 3 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hmem (i : Fin 3) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 3) ≠ 1 by decide) (hx.trans h.symm)
  have hord (i : Fin 3) : 11 ≤ orderOf (a i) := by
    have heq : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem i))
      (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
    rw [heq]; exact order_ge_eleven hsmall hbase
  apply exists_perm_three_of_le_one 1 a
  intro p _
  rw [Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  have hq₁' := (mem_filter.mp hq₁).2
  have hq₂' := (mem_filter.mp hq₂).2
  have hpow : a p.1 ^ ((q₁.1.val + 1) * (q₂.2.val + 1)) =
      a p.1 ^ ((q₂.1.val + 1) * (q₁.2.val + 1)) := by
    calc
      _ = (a p.1 ^ (q₁.1.val + 1)) ^ (q₂.2.val + 1) := pow_mul ..
      _ = (a p.2 ^ (q₁.2.val + 1)) ^ (q₂.2.val + 1) := congrArg (· ^ _) hq₁'.2
      _ = (a p.2 ^ (q₂.2.val + 1)) ^ (q₁.2.val + 1) := pow_right_comm ..
      _ = (a p.1 ^ (q₂.1.val + 1)) ^ (q₁.2.val + 1) := congrArg (· ^ _) hq₂'.2.symm
      _ = _ := (pow_mul ..).symm
  have hm := pow_eq_pow_iff_modEq.mp hpow
  have hL : 1 ≤ (q₁.1.val + 1) * (q₂.2.val + 1) ∧ (q₁.1.val + 1) * (q₂.2.val + 1) ≤ 9 := by
    have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
  have hR : 1 ≤ (q₂.1.val + 1) * (q₁.2.val + 1) ∧ (q₂.1.val + 1) * (q₁.2.val + 1) ≤ 9 := by
    have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
  have ho := hord p.1
  have hrat : (q₁.1.val + 1) * (q₂.2.val + 1) = (q₂.1.val + 1) * (q₁.2.val + 1) := by
    rcases lt_trichotomy ((q₁.1.val + 1) * (q₂.2.val + 1)) ((q₂.1.val + 1) * (q₁.2.val + 1)) with
      hlt | heq | hgt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
    · exact heq
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
  exact ratioSlots_123_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat

private theorem triple_slots345_certificate :
    ∀ d : Fin 14, (d.val = 11 ∨ d.val = 13) →
    ∀ x y : Fin d.val, 1 < x.val → x.val < y.val →
      let r : Fin 3 → ℕ := fun i => if i = 0 then 1 else if i = 1 then x.val else y.val
      ∃ σ ∈ permList3,
        ∀ i j : Fin 3, (r (σ i) * (i.val + 3)) % d.val = (r (σ j) * (j.val + 3)) % d.val → i = j := by
  decide +kernel

private theorem exists_perm_three_slots345 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 3 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + 3)) := by
  classical
  have hmem (i : Fin 3) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 3) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 3) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig : 16 < orderOf (a 0)
  · apply exists_perm_three_of_le_one 3 a
    intro p _
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    have hq₁' := (mem_filter.mp hq₁).2
    have hq₂' := (mem_filter.mp hq₂).2
    have hpow : a p.1 ^ ((q₁.1.val + 3) * (q₂.2.val + 3)) =
        a p.1 ^ ((q₂.1.val + 3) * (q₁.2.val + 3)) := by
      calc
        _ = (a p.1 ^ (q₁.1.val + 3)) ^ (q₂.2.val + 3) := pow_mul ..
        _ = (a p.2 ^ (q₁.2.val + 3)) ^ (q₂.2.val + 3) := congrArg (· ^ _) hq₁'.2
        _ = (a p.2 ^ (q₂.2.val + 3)) ^ (q₁.2.val + 3) := pow_right_comm ..
        _ = (a p.1 ^ (q₂.1.val + 3)) ^ (q₁.2.val + 3) := congrArg (· ^ _) hq₂'.2.symm
        _ = _ := (pow_mul ..).symm
    have hm := pow_eq_pow_iff_modEq.mp hpow
    have hL : 9 ≤ (q₁.1.val + 3) * (q₂.2.val + 3) ∧ (q₁.1.val + 3) * (q₂.2.val + 3) ≤ 25 := by
      have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
    have hR : 9 ≤ (q₂.1.val + 3) * (q₁.2.val + 3) ∧ (q₂.1.val + 3) * (q₁.2.val + 3) ≤ 25 := by
      have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
    have ho : 16 < orderOf (a p.1) := (hord_eq p.1).symm ▸ hbig
    have hrat : (q₁.1.val + 3) * (q₂.2.val + 3) = (q₂.1.val + 3) * (q₁.2.val + 3) := by
      rcases lt_trichotomy ((q₁.1.val + 3) * (q₂.2.val + 3)) ((q₂.1.val + 3) * (q₁.2.val + 3)) with
        hlt | heq | hgt
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
      · exact heq
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
    exact ratioSlots_345_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
  · set d := orderOf (a 0)
    have hde : d = 11 ∨ d = 13 := by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1 : 1 < d := by omega
    let e : Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r : Fin 3 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
    have hrep (i : Fin 3) : a 0 ^ (r i).val = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
    have hbase_r : (r 0).val = 1 := by
      have : r 0 = ⟨1, hd1⟩ := by
        apply e.injective; apply Subtype.ext
        change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ); rw [hrep, pow_one]
      exact congrArg Fin.val this
    have hr_inj : Function.Injective (fun i : Fin 3 => (r i).val) := fun i j h => by
      dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
    have hr_pos (i : Fin 3) : 0 < (r i).val := by
      by_contra h0
      have hv : (r i).val = 0 := by omega
      have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
      have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
      exact hbase h0m
    have hne12 : (r 1).val ≠ (r 2).val := hr_inj.ne (by decide)
    have hgt1 (i : Fin 3) (hi : i ≠ 0) : 1 < (r i).val := by
      have hne : (r i).val ≠ 1 := by rw [← hbase_r]; exact hr_inj.ne hi
      have := hr_pos i; omega
    let τ : Equiv.Perm (Fin 3) := if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0 : τ 0 = 0 := by dsimp [τ]; split_ifs <;> decide
    have hτ_lt : (r (τ 1)).val < (r (τ 2)).val := by
      dsimp [τ]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hτ_gt1 : 1 < (r (τ 1)).val := hgt1 (τ 1) (by
      intro h; exact (by decide : (1 : Fin 3) ≠ 0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ, _, hσ⟩ := triple_slots345_certificate ⟨d, by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ, ?_⟩
    intro i j h
    apply hσ i j
    have hin (k : Fin 3) :
        (if k = 0 then 1 else if k = 1 then (r (τ 1)).val else (r (τ 2)).val) = (r (τ k)).val := by
      fin_cases k
      · simp [hτ0, hbase_r]
      · simp
      · simp
    change (if σ i = 0 then 1 else if σ i = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val + 3) % d =
      (if σ j = 0 then 1 else if σ j = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val + 3) % d
    rw [hin (σ i), hin (σ j)]
    change a (τ (σ i)) ^ (i.val + 3) = a (τ (σ j)) ^ (j.val + 3) at h
    rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h

/- Quad in slots {4, 5, 6, 7} for (4, 3) -/

private theorem ratioSlots_4567_unique :
    ∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 4) * (q.2.val + 4) = (q.1.val + 4) * (p.2.val + 4) → p = q := by
  decide +kernel

private theorem quad_slots4567_small_cert :
    ∀ d : Fin 14, (d.val = 11 ∨ d.val = 13) →
    ∀ x y z : Fin d.val, 1 < x.val → x.val < y.val → y.val < z.val →
      let r : Fin 4 → ℕ := fun i =>
        if i = 0 then 1 else if i = 1 then x.val else if i = 2 then y.val else z.val
      ∃ σ ∈ permList4,
        ∀ i j : Fin 4, (r (σ i) * (i.val + 4)) % d.val = (r (σ j) * (j.val + 4)) % d.val → i = j := by
  decide +kernel

private theorem slots4567_mid_max_le_two :
    ∀ d : Fin 32, (d.val = 17 ∨ d.val = 19 ∨ d.val = 23 ∨ d.val = 29 ∨ d.val = 31) →
    ∀ a b : Fin d.val, 0 < a.val → 0 < b.val → a.val ≠ b.val →
      ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a.val * (q.1.val + 4)) % d.val = (b.val * (q.2.val + 4)) % d.val).card ≤ 2 := by
  decide +kernel

private def pair4567Double (d a b : ℕ) : Bool :=
  2 ≤ ((List.range 4).flatMap fun i => (List.range 4).filter fun j =>
    i ≠ j ∧ (a * (i + 4)) % d = (b * (j + 4)) % d).length

private def nbrs4567 (d : ℕ) : List ℕ :=
  (List.range d).filter fun w => decide (1 < w) && pair4567Double d 1 w

private def noK4InNbrs4567 (d : ℕ) : Bool :=
  let ns := nbrs4567 d
  ns.all fun x => ns.all fun y => ns.all fun z =>
    !(decide (x < y && y < z) && pair4567Double d x y && pair4567Double d x z && pair4567Double d y z)

private theorem slots4567_mid_no_K4_fast :
    noK4InNbrs4567 17 && noK4InNbrs4567 19 && noK4InNbrs4567 23 &&
    noK4InNbrs4567 29 && noK4InNbrs4567 31 = true := by
  decide +kernel

private theorem slots4567_mid_no_K4 (d : ℕ) (hd : d = 17 ∨ d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31)
    (x y z : Fin d) (hx : 1 < x.val) (hxy : x.val < y.val) (hyz : y.val < z.val)
    (h1x : pair4567Double d 1 x.val = true) (h1y : pair4567Double d 1 y.val = true)
    (h1z : pair4567Double d 1 z.val = true) (hxy' : pair4567Double d x.val y.val = true)
    (hxz' : pair4567Double d x.val z.val = true) (hyz' : pair4567Double d y.val z.val = true) :
    False := by
  have hcert : noK4InNbrs4567 d = true := by
    have h := slots4567_mid_no_K4_fast
    simp only [Bool.and_eq_true] at h
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hx_m : x.val ∈ nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, by simp [hx, h1x]⟩
  have hy_m : y.val ∈ nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr y.isLt, by simp [show 1 < y.val by omega, h1y]⟩
  have hz_m : z.val ∈ nbrs4567 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr z.isLt, by simp [show 1 < z.val by omega, h1z]⟩
  unfold noK4InNbrs4567 at hcert
  have h1 := List.all_eq_true.mp hcert x.val hx_m
  have h2 := List.all_eq_true.mp h1 y.val hy_m
  have h3 := List.all_eq_true.mp h2 z.val hz_m
  simp only [hxy, hyz, hxy', hxz', hyz', decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true] at h3

private theorem pair4567Double_iff (d a b : ℕ) :
    pair4567Double d a b = true ↔
      2 ≤ ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 4)) % d = (b * (q.2.val + 4)) % d).card := by
  have hrow (i : Fin 4) :
      ((List.range 4).filter fun j =>
        decide (i.val ≠ j ∧ (a * (i.val + 4)) % d = (b * (j + 4)) % d)).length =
      ((univ : Finset (Fin 4)).filter fun j =>
        i ≠ j ∧ (a * (i.val + 4)) % d = (b * (j.val + 4)) % d).card := by
    have h := range_filter_length_eq_fin_card 4
      (fun j => decide (i ≠ j ∧ (a * (i.val + 4)) % d = (b * (j.val + 4)) % d))
    have hcongr :
        ((List.range 4).filter fun j =>
          decide (i.val ≠ j ∧ (a * (i.val + 4)) % d = (b * (j + 4)) % d)) =
        ((List.range 4).filter fun j =>
          if hj : j < 4 then decide (i ≠ ⟨j, hj⟩ ∧ (a * (i.val + 4)) % d = (b * (j + 4)) % d)
          else false) := by
      apply List.filter_congr
      intro j hj
      have hj4 : j < 4 := List.mem_range.mp hj
      simp [hj4, Fin.ext_iff]
    rw [hcongr, h]; simp
  have hcard :
      ((List.range 4).flatMap fun i => (List.range 4).filter fun j =>
        decide (i ≠ j ∧ (a * (i + 4)) % d = (b * (j + 4)) % d)).length =
      ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 4)) % d = (b * (q.2.val + 4)) % d).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
          (if i ≠ j ∧ (a * (i.val + 4)) % d = (b * (j.val + 4)) % d then 1 else 0) =
        ∑ i : Fin 4, ((univ : Finset (Fin 4)).filter fun j =>
          i ≠ j ∧ (a * (i.val + 4)) % d = (b * (j.val + 4)) % d).card := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.card_filter]
    rw [hsum, Fin.sum_univ_four, ← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
    simp [List.range_succ, List.range_zero]; omega
  unfold pair4567Double
  rw [decide_eq_true_eq, hcard]

private theorem exists_perm_four_of_sum_le_11 {G : Type*} [Group G] [DecidableEq G] (shift : ℕ)
    (a : Fin 4 → G)
    (hsum : ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
      ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)).card ≤ 11) :
    ∃ σ : Equiv.Perm (Fin 4), Function.Injective (fun i : Fin 4 => a (σ i) ^ (i.val + shift)) := by
  classical
  let slots (p : Fin 4 × Fin 4) : Finset (Fin 4 × Fin 4) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)
  let incPairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2
  have hsum' : ∑ p ∈ incPairs, (slots p).card ≤ 11 := hsum
  let fixed4 (p q : Fin 4 × Fin 4) : Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  have hfix4 : ∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixed4 p q).card = 2 := by
    decide +kernel
  let bad : Finset (Equiv.Perm (Fin 4)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed4 p)
  have hbad_le : bad.card ≤ 22 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed4 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed4 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 2 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => hfix4 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 2 * ∑ p ∈ incPairs, (slots p).card := by rw [← mul_sum]
      _ ≤ 22 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 4), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 4))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 4) (huv : u < v) :
      a u ^ ((σ u).val + shift) ≠ a v ^ ((σ v).val + shift) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

private theorem exists_perm_four_slots4567 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 4 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 4), Function.Injective (fun i : Fin 4 => a (σ i) ^ (i.val + 4)) := by
  classical
  have hmem (i : Fin 4) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 4) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 4) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig : 33 < orderOf (a 0)
  · apply exists_perm_four_of_sum_le_11 4 a
    let incPairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2
    have hle1 (p : Fin 4 × Fin 4) :
        ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
          q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 4) = a p.2 ^ (q.2.val + 4)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      have hq₁' := (mem_filter.mp hq₁).2
      have hq₂' := (mem_filter.mp hq₂).2
      have hpow : a p.1 ^ ((q₁.1.val + 4) * (q₂.2.val + 4)) =
          a p.1 ^ ((q₂.1.val + 4) * (q₁.2.val + 4)) := by
        calc
          _ = (a p.1 ^ (q₁.1.val + 4)) ^ (q₂.2.val + 4) := pow_mul ..
          _ = (a p.2 ^ (q₁.2.val + 4)) ^ (q₂.2.val + 4) := congrArg (· ^ _) hq₁'.2
          _ = (a p.2 ^ (q₂.2.val + 4)) ^ (q₁.2.val + 4) := pow_right_comm ..
          _ = (a p.1 ^ (q₂.1.val + 4)) ^ (q₁.2.val + 4) := congrArg (· ^ _) hq₂'.2.symm
          _ = _ := (pow_mul ..).symm
      have hm := pow_eq_pow_iff_modEq.mp hpow
      have hL : 16 ≤ (q₁.1.val + 4) * (q₂.2.val + 4) ∧ (q₁.1.val + 4) * (q₂.2.val + 4) ≤ 49 := by
        have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
      have hR : 16 ≤ (q₂.1.val + 4) * (q₁.2.val + 4) ∧ (q₂.1.val + 4) * (q₁.2.val + 4) ≤ 49 := by
        have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
      have ho : 33 < orderOf (a p.1) := (hord_eq p.1).symm ▸ hbig
      have hrat : (q₁.1.val + 4) * (q₂.2.val + 4) = (q₂.1.val + 4) * (q₁.2.val + 4) := by
        rcases lt_trichotomy ((q₁.1.val + 4) * (q₂.2.val + 4)) ((q₂.1.val + 4) * (q₁.2.val + 4)) with
          hlt | heq | hgt
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
        · exact heq
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
      exact ratioSlots_4567_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
    calc
      ∑ p ∈ incPairs, _ ≤ ∑ _p ∈ incPairs, 1 := sum_le_sum fun p _ => hle1 p
      _ = 6 := by simp [incPairs]; decide +kernel
      _ ≤ 11 := by decide
  · set d := orderOf (a 0)
    have hd_cases : (d = 11 ∨ d = 13) ∨ (d = 17 ∨ d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31) := by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1 : 1 < d := by rcases hd_cases with h | h <;> omega
    let e : Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r : Fin 4 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
    have hrep (i : Fin 4) : a 0 ^ (r i).val = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
    have hbase_r : (r 0).val = 1 := by
      have : r 0 = ⟨1, hd1⟩ := by
        apply e.injective; apply Subtype.ext
        change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ); rw [hrep, pow_one]
      exact congrArg Fin.val this
    have hr_inj : Function.Injective (fun i : Fin 4 => (r i).val) := fun i j h => by
      dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
    have hr_pos (i : Fin 4) : 0 < (r i).val := by
      by_contra h0
      have hv : (r i).val = 0 := by omega
      have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
      have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
      exact hbase h0m
    -- Sort {r 1, r 2, r 3} into strictly increasing order via 3-swap bubble sort
    let t1 : Equiv.Perm (Fin 4) := if (r 1).val < (r 2).val then 1 else Equiv.swap 1 2
    let r1 : Fin 4 → Fin d := r ∘ t1
    let t2 : Equiv.Perm (Fin 4) := if (r1 2).val < (r1 3).val then 1 else Equiv.swap 2 3
    let r2 : Fin 4 → Fin d := r1 ∘ t2
    let t3 : Equiv.Perm (Fin 4) := if (r2 1).val < (r2 2).val then 1 else Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 4) := t3.trans (t2.trans t1)
    have hτ0 : τ 0 = 0 := by
      have ht1 : t1 0 = 0 := by dsimp [t1]; split_ifs <;> decide
      have ht2 : t2 0 = 0 := by dsimp [t2]; split_ifs <;> decide
      have ht3 : t3 0 = 0 := by dsimp [t3]; split_ifs <;> decide
      simp [τ, ht3, ht2, ht1]
    have hr1_lt : (r1 1).val < (r1 2).val := by
      have hne : (r 1).val ≠ (r 2).val := hr_inj.ne (by decide)
      dsimp [r1, t1]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hr2_13 : (r2 1).val < (r2 3).val := by
      have hne : (r1 2).val ≠ (r1 3).val := (hr_inj.comp t1.injective).ne (by decide)
      dsimp [r2, t2]; split_ifs with h
      · simp only [Equiv.Perm.one_apply]; omega
      · have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
        rw [h1, Equiv.swap_apply_right]; exact hr1_lt
    have hr2_23 : (r2 2).val < (r2 3).val := by
      have hne : (r1 2).val ≠ (r1 3).val := (hr_inj.comp t1.injective).ne (by decide)
      dsimp [r2, t2]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hτ12 : (r (τ 1)).val < (r (τ 2)).val := by
      have hne : (r2 1).val ≠ (r2 2).val :=
        ((hr_inj.comp t1.injective).comp t2.injective).ne (by decide)
      change (r2 (t3 1)).val < (r2 (t3 2)).val
      dsimp [t3]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hτ23 : (r (τ 2)).val < (r (τ 3)).val := by
      have h3 : t3 3 = 3 := by dsimp [t3]; split_ifs <;> decide
      change (r2 (t3 2)).val < (r2 (t3 3)).val
      rw [h3]
      dsimp [t3]; split_ifs with h
      · exact hr2_23
      · rw [Equiv.swap_apply_right]; exact hr2_13
    have hτ1_gt1 : 1 < (r (τ 1)).val := by
      have hne : (r (τ 1)).val ≠ 1 := by
        rw [← hbase_r]
        exact hr_inj.ne (fun h => (by decide : (1 : Fin 4) ≠ 0) (τ.injective (h.trans hτ0.symm)))
      have := hr_pos (τ 1); omega
    rcases hd_cases with hde | hde
    · obtain ⟨σ, _, hσ⟩ := quad_slots4567_small_cert ⟨d, by omega⟩ hde (r (τ 1)) (r (τ 2)) (r (τ 3))
        hτ1_gt1 hτ12 hτ23
      refine ⟨σ.trans τ, ?_⟩
      intro i j h
      apply hσ i j
      have hin (k : Fin 4) :
          (if k = 0 then 1 else if k = 1 then (r (τ 1)).val
            else if k = 2 then (r (τ 2)).val else (r (τ 3)).val) = (r (τ k)).val := by
        fin_cases k
        · simp [hτ0, hbase_r]
        · simp
        · simp
        · simp
      change (if σ i = 0 then 1 else if σ i = 1 then (r (τ 1)).val
          else if σ i = 2 then (r (τ 2)).val else (r (τ 3)).val) * (i.val + 4) % d =
        (if σ j = 0 then 1 else if σ j = 1 then (r (τ 1)).val
          else if σ j = 2 then (r (τ 2)).val else (r (τ 3)).val) * (j.val + 4) % d
      rw [hin (σ i), hin (σ j)]
      change a (τ (σ i)) ^ (i.val + 4) = a (τ (σ j)) ^ (j.val + 4) at h
      rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
      exact pow_eq_pow_iff_modEq.mp h
    · apply exists_perm_four_of_sum_le_11 4 a
      let slots (p : Fin 4 × Fin 4) : Finset (Fin 4 × Fin 4) :=
        univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 4) = a p.2 ^ (q.2.val + 4)
      let incPairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2
      have hslot_eq (i j : Fin 4) :
          slots (i, j) = univ.filter fun q : Fin 4 × Fin 4 =>
            q.1 ≠ q.2 ∧ ((r i).val * (q.1.val + 4)) % d = ((r j).val * (q.2.val + 4)) % d := by
        ext q
        simp only [slots, mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨hne, heq⟩ <;> refine ⟨hne, ?_⟩
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p : Fin 4 × Fin 4) (hp : p.1 < p.2) : (slots p).card ≤ 2 := by
        rw [hslot_eq p.1 p.2]
        exact slots4567_mid_max_le_two ⟨d, by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1 : ∃ p ∈ incPairs, (slots p).card ≤ 1 := by
        by_contra! hall2
        have hsymm (i j : Fin 4) (hij : i ≠ j) : 2 ≤ (slots (i, j)).card := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i, j) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · have h2 := hall2 (j, i) (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            have hcard : (slots (i, j)).card = (slots (j, i)).card := by
              refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
              · intro q hq; have hq' := (mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩
              · intro q₁ _ q₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq; have hq' := (mem_filter.mp hq).2
                exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩, rfl⟩
            omega
        have hdbl (i j : Fin 4) (hij : i ≠ j) :
            pair4567Double d (r (τ i)).val (r (τ j)).val = true := by
          rw [pair4567Double_iff]
          have := hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have h0val : (r (τ 0)).val = 1 := by rw [hτ0, hbase_r]
        exact slots4567_mid_no_K4 d hde (r (τ 1)) (r (τ 2)) (r (τ 3)) hτ1_gt1 hτ12 hτ23
          (by simpa [h0val] using hdbl 0 1 (by decide))
          (by simpa [h0val] using hdbl 0 2 (by decide))
          (by simpa [h0val] using hdbl 0 3 (by decide))
          (hdbl 1 2 (by decide)) (hdbl 1 3 (by decide)) (hdbl 2 3 (by decide))
      obtain ⟨p₀, hp₀, hlow⟩ := hex_le1
      have hrest : ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ (incPairs.erase p₀).card * 2 := by
        simpa using (sum_le_sum (fun p hp => hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ ∑ _p ∈ incPairs.erase p₀, 2)
      have hc : (incPairs.erase p₀).card = 5 := by
        rw [card_erase_of_mem hp₀, show incPairs.card = 6 by decide +kernel]
      rw [hc] at hrest
      change ∑ p ∈ incPairs, (slots p).card ≤ 11
      rw [← sum_erase_add _ _ hp₀]
      omega

/- 5-tuple in slots {2, 3, 4, 5, 6} for (5, 2) -/

private theorem fixedSlots5_card (p q : Fin 5 × Fin 5) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ((univ : Finset (Equiv.Perm (Fin 5))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card = 6 := by
  classical
  have mk_pair : ∀ (x y : Fin 5), x ≠ y → ∃ α : Equiv.Perm (Fin 5), α 0 = x ∧ α 1 = y := by
    intro x y hxy
    let α₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 x
    have hα₁0 : α₁ 0 = x := Equiv.swap_apply_left 0 x
    have hne0 : α₁.symm y ≠ 0 := by
      intro h; apply hxy; rw [← hα₁0, ← h, Equiv.apply_symm_apply]
    let α : Equiv.Perm (Fin 5) := (Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α, ?_, ?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0) = x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1) = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  obtain ⟨α, hα0, hα1⟩ := mk_pair p.1 p.2 hp
  obtain ⟨β, hβ0, hβ1⟩ := mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ : Finset (Equiv.Perm (Fin 5))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card =
      ((univ : Finset (Equiv.Perm (Fin 5))).filter fun σ => σ 0 = 0 ∧ σ 1 = 1).card := by
    refine Finset.card_bij (fun σ _ => α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1, h2⟩ := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp [hα0, h1, ← hβ0]
      · simp [hα1, h2, ← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h' : σ₁ = α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β) := by ext x; simp
      have h'' : σ₂ = α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β) := by ext x; simp
      rw [h', h'', h]
    · intro τ hτ
      have ⟨h1, h2⟩ := (mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [← hα0, h1, hβ0]
      · simp [← hα1, h2, hβ1]
      · ext x; simp
  rw [hbij1]
  decide +kernel

private theorem exists_perm_five_of_sum_le_19 {G : Type*} [Group G] [DecidableEq G] (shift : ℕ)
    (a : Fin 5 → G)
    (hsum : ∑ p ∈ (univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2),
      ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)).card ≤ 19) :
    ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + shift)) := by
  classical
  let slots (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)
  let incPairs : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2
  have hsum' : ∑ p ∈ incPairs, (slots p).card ≤ 19 := hsum
  let fixed5 (p q : Fin 5 × Fin 5) : Finset (Equiv.Perm (Fin 5)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  let bad : Finset (Equiv.Perm (Fin 5)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed5 p)
  have hbad_le : bad.card ≤ 114 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed5 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed5 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 6 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => fixedSlots5_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 6 * ∑ p ∈ incPairs, (slots p).card := by rw [← mul_sum]
      _ ≤ 114 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 5), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 5))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 5) (huv : u < v) :
      a u ^ ((σ u).val + shift) ≠ a v ^ ((σ v).val + shift) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

private theorem ratioSlots_23456_card_le :
    let rs := fun p : Fin 5 × Fin 5 =>
      (univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 2) * (q.2.val + 2) = (q.1.val + 2) * (p.2.val + 2)
    ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → (rs p).card ≤ 2 := by
  dsimp only
  decide +kernel

private theorem ratioSlots_23456_double :
    let rs := fun p : Fin 5 × Fin 5 =>
      (univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 2) * (q.2.val + 2) = (q.1.val + 2) * (p.2.val + 2)
    ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 → 2 ≤ (rs p).card →
      ((0, 2) : Fin 5 × Fin 5) ∈ rs p ∨ ((2, 0) : Fin 5 × Fin 5) ∈ rs p ∨
      ((0, 1) : Fin 5 × Fin 5) ∈ rs p ∨ ((1, 0) : Fin 5 × Fin 5) ∈ rs p := by
  dsimp only
  decide +kernel

private theorem five_slots23456_small_cert :
    ∀ d : Fin 14, (d.val = 11 ∨ d.val = 13) →
    ∀ w x y z : Fin d.val, 1 < w.val → w.val < x.val → x.val < y.val → y.val < z.val →
      let r : Fin 5 → ℕ := fun i =>
        if i = 0 then 1 else if i = 1 then w.val else if i = 2 then x.val
        else if i = 3 then y.val else z.val
      ∃ σ ∈ permList5,
        ∀ i j : Fin 5, (r (σ i) * (i.val + 2)) % d.val = (r (σ j) * (j.val + 2)) % d.val → i = j := by
  decide +kernel

private theorem slots23456_mid_max_le_two :
    ∀ d : Fin 32, (d.val = 17 ∨ d.val = 19 ∨ d.val = 23 ∨ d.val = 29 ∨ d.val = 31) →
    ∀ a b : Fin d.val, 0 < a.val → 0 < b.val → a.val ≠ b.val →
      ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ (a.val * (q.1.val + 2)) % d.val = (b.val * (q.2.val + 2)) % d.val).card ≤ 2 := by
  decide +kernel

private def pair23456Double (d a b : ℕ) : Bool :=
  2 ≤ ((List.range 5).flatMap fun i => (List.range 5).filter fun j =>
    i ≠ j ∧ (a * (i + 2)) % d = (b * (j + 2)) % d).length

private def nbrs23456 (d : ℕ) : List ℕ :=
  (List.range d).filter fun w => decide (1 < w) && pair23456Double d 1 w

private def noK4InNbrs23456 (d : ℕ) : Bool :=
  let ns := nbrs23456 d
  ns.all fun x => ns.all fun y => ns.all fun z =>
    !(decide (x < y && y < z) && pair23456Double d x y && pair23456Double d x z && pair23456Double d y z)

private theorem slots23456_mid_no_K4_fast :
    noK4InNbrs23456 17 && noK4InNbrs23456 19 && noK4InNbrs23456 23 &&
    noK4InNbrs23456 29 && noK4InNbrs23456 31 = true := by
  decide +kernel

private theorem slots23456_mid_no_K4 (d : ℕ) (hd : d = 17 ∨ d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31)
    (x y z : Fin d) (hx : 1 < x.val) (hxy : x.val < y.val) (hyz : y.val < z.val)
    (h1x : pair23456Double d 1 x.val = true) (h1y : pair23456Double d 1 y.val = true)
    (h1z : pair23456Double d 1 z.val = true) (hxy' : pair23456Double d x.val y.val = true)
    (hxz' : pair23456Double d x.val z.val = true) (hyz' : pair23456Double d y.val z.val = true) :
    False := by
  have hcert : noK4InNbrs23456 d = true := by
    have h := slots23456_mid_no_K4_fast
    simp only [Bool.and_eq_true] at h
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hx_m : x.val ∈ nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, by simp [hx, h1x]⟩
  have hy_m : y.val ∈ nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr y.isLt, by simp [show 1 < y.val by omega, h1y]⟩
  have hz_m : z.val ∈ nbrs23456 d :=
    List.mem_filter.mpr ⟨List.mem_range.mpr z.isLt, by simp [show 1 < z.val by omega, h1z]⟩
  unfold noK4InNbrs23456 at hcert
  have h1 := List.all_eq_true.mp hcert x.val hx_m
  have h2 := List.all_eq_true.mp h1 y.val hy_m
  have h3 := List.all_eq_true.mp h2 z.val hz_m
  simp only [hxy, hyz, hxy', hxz', hyz', decide_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true] at h3

private theorem pair23456Double_iff (d a b : ℕ) :
    pair23456Double d a b = true ↔
      2 ≤ ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 2)) % d = (b * (q.2.val + 2)) % d).card := by
  have hrow (i : Fin 5) :
      ((List.range 5).filter fun j =>
        decide (i.val ≠ j ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)).length =
      ((univ : Finset (Fin 5)).filter fun j =>
        i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d).card := by
    have h := range_filter_length_eq_fin_card 5
      (fun j => decide (i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d))
    have hcongr :
        ((List.range 5).filter fun j =>
          decide (i.val ≠ j ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)) =
        ((List.range 5).filter fun j =>
          if hj : j < 5 then decide (i ≠ ⟨j, hj⟩ ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)
          else false) := by
      apply List.filter_congr
      intro j hj
      have hj5 : j < 5 := List.mem_range.mp hj
      simp [hj5, Fin.ext_iff]
    rw [hcongr, h]; simp
  have hcard :
      ((List.range 5).flatMap fun i => (List.range 5).filter fun j =>
        decide (i ≠ j ∧ (a * (i + 2)) % d = (b * (j + 2)) % d)).length =
      ((univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 2)) % d = (b * (q.2.val + 2)) % d).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hsum : ∑ i : Fin 5, ∑ j : Fin 5,
          (if i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d then 1 else 0) =
        ∑ i : Fin 5, ((univ : Finset (Fin 5)).filter fun j =>
          i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d).card := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.card_filter]
    rw [hsum, Fin.sum_univ_five, ← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3, ← hrow 4]
    simp [List.range_succ, List.range_zero]; omega
  unfold pair23456Double
  rw [decide_eq_true_eq, hcard]

private theorem exists_perm_five_slots23456 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 5 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 5), Function.Injective (fun i : Fin 5 => a (σ i) ^ (i.val + 2)) := by
  classical
  have hmem (i : Fin 5) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 5) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 5) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig : 32 < orderOf (a 0)
  · apply exists_perm_five_of_sum_le_19 2 a
    let slots (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
      univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 2) = a p.2 ^ (q.2.val + 2)
    let incPairs : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2
    have hpow2_inj := pow_injective_of_coprime hsmall (k := 2) (by decide) (by decide)
    have hclassify (x y : G) (hx : 32 < orderOf x) :
        let cols := (univ : Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1 ≠ q.2 ∧ x ^ (q.1.val + 2) = y ^ (q.2.val + 2)
        cols.card ≤ 2 ∧
        (2 ≤ cols.card → x ^ 2 = y ∨ y ^ 2 = x ∨ x ^ 3 = y ^ 2 ∨ y ^ 3 = x ^ 2) := by
      dsimp only
      let cols := (univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        q.1 ≠ q.2 ∧ x ^ (q.1.val + 2) = y ^ (q.2.val + 2)
      let rs := fun p : Fin 5 × Fin 5 =>
        (univ : Finset (Fin 5 × Fin 5)).filter fun q =>
          q.1 ≠ q.2 ∧ (p.1.val + 2) * (q.2.val + 2) = (q.1.val + 2) * (p.2.val + 2)
      change cols.card ≤ 2 ∧ (2 ≤ cols.card → _)
      by_cases hc : cols.Nonempty
      · obtain ⟨p, hp⟩ := hc
        have hp' := (mem_filter.mp hp).2
        have hsub : cols ⊆ rs p := by
          intro q hq
          have hq' := (mem_filter.mp hq).2
          have hpow : x ^ ((p.1.val + 2) * (q.2.val + 2)) = x ^ ((q.1.val + 2) * (p.2.val + 2)) := by
            calc
              _ = (x ^ (p.1.val + 2)) ^ (q.2.val + 2) := pow_mul ..
              _ = (y ^ (p.2.val + 2)) ^ (q.2.val + 2) := congrArg (· ^ _) hp'.2
              _ = (y ^ (q.2.val + 2)) ^ (p.2.val + 2) := pow_right_comm ..
              _ = (x ^ (q.1.val + 2)) ^ (p.2.val + 2) := congrArg (· ^ _) hq'.2.symm
              _ = _ := (pow_mul ..).symm
          have hm := pow_eq_pow_iff_modEq.mp hpow
          have hL : 4 ≤ (p.1.val + 2) * (q.2.val + 2) ∧ (p.1.val + 2) * (q.2.val + 2) ≤ 36 := by
            have := p.1.isLt; have := q.2.isLt; constructor <;> nlinarith
          have hR : 4 ≤ (q.1.val + 2) * (p.2.val + 2) ∧ (q.1.val + 2) * (p.2.val + 2) ≤ 36 := by
            have := q.1.isLt; have := p.2.isLt; constructor <;> nlinarith
          refine mem_filter.mpr ⟨mem_univ _, hq'.1, ?_⟩
          rcases lt_trichotomy ((p.1.val + 2) * (q.2.val + 2)) ((q.1.val + 2) * (p.2.val + 2)) with
            hlt | heq | hgt
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
          · exact heq
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
        have hrc : (rs p).card ≤ 2 := ratioSlots_23456_card_le p hp'.1
        refine ⟨(card_le_card hsub).trans hrc, fun h2 => ?_⟩
        have heq := eq_of_subset_of_card_le hsub (hrc.trans h2)
        have hmem_col : ∀ q ∈ cols, x ^ (q.1.val + 2) = y ^ (q.2.val + 2) := fun q hq =>
          (mem_filter.mp hq).2.2
        rcases ratioSlots_23456_double p hp'.1 (h2.trans (card_le_card hsub)) with h | h | h | h
        · change (0, 2) ∈ rs p at h; rw [← heq] at h
          have h24 : x ^ 2 = y ^ 4 := by simpa using hmem_col _ h
          exact Or.inr (Or.inl (hpow2_inj (by
            change (y ^ 2) ^ 2 = x ^ 2; rw [← pow_mul]; exact h24.symm)))
        · change (2, 0) ∈ rs p at h; rw [← heq] at h
          have h42 : x ^ 4 = y ^ 2 := by simpa using hmem_col _ h
          exact Or.inl (hpow2_inj (by
            change (x ^ 2) ^ 2 = y ^ 2; rw [← pow_mul]; exact h42))
        · change (0, 1) ∈ rs p at h; rw [← heq] at h
          exact Or.inr (Or.inr (Or.inr (by simpa using (hmem_col _ h).symm)))
        · change (1, 0) ∈ rs p at h; rw [← heq] at h
          exact Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))
      · rw [not_nonempty_iff_eq_empty.mp hc]; simp
    have hle2 (p : Fin 5 × Fin 5) : (slots p).card ≤ 2 :=
      (hclassify (a p.1) (a p.2) ((hord_eq p.1).symm ▸ hbig)).1
    have hex_le1 : ∃ p ∈ incPairs, (slots p).card ≤ 1 := by
      by_contra! hall2
      have hrel (u v : Fin 5) (huv : u < v) :
          a u ^ 2 = a v ∨ a v ^ 2 = a u ∨ a u ^ 3 = a v ^ 2 ∨ a v ^ 3 = a u ^ 2 :=
        (hclassify (a u) (a v) ((hord_eq u).symm ▸ hbig)).2
          (hall2 (u, v) (mem_filter.mpr ⟨mem_univ _, huv⟩))
      have h01 := hrel 0 1 (by decide)
      have h12 := hrel 1 2 (by decide)
      have h02 := hrel 0 2 (by decide)
      -- Express each pair relation as (a u)^p = (a v)^q with (p, q) in {(2,1),(1,2),(3,2),(2,3)}
      have hkill (p q : ℕ) (hneq : p ≠ q) (hdiff : (if p < q then q - p else p - q) ≤ 32)
          (heq : a 0 ^ p = a 0 ^ q) : False := by
        have hm := pow_eq_pow_iff_modEq.mp heq
        split_ifs at hdiff with hlt
        · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
        · have hgt : q < p := by omega
          have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
      have hrat_pair : ∀ (x y : G), (x ^ 2 = y ∨ y ^ 2 = x ∨ x ^ 3 = y ^ 2 ∨ y ^ 3 = x ^ 2) →
          ∃ p q : ℕ, ((p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 3 ∧ q = 2) ∨ (p = 2 ∧ q = 3)) ∧
            x ^ p = y ^ q := by
        rintro x y (h | h | h | h)
        · exact ⟨2, 1, Or.inl ⟨rfl, rfl⟩, by simpa using h⟩
        · exact ⟨1, 2, Or.inr (Or.inl ⟨rfl, rfl⟩), by simpa using h.symm⟩
        · exact ⟨3, 2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩
        · exact ⟨2, 3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h.symm⟩
      obtain ⟨p1, q1, hp1, he1⟩ := hrat_pair (a 0) (a 1) h01
      obtain ⟨p2, q2, hp2, he2⟩ := hrat_pair (a 1) (a 2) h12
      obtain ⟨p3, q3, hp3, he3⟩ := hrat_pair (a 0) (a 2) h02
      have hprod : a 0 ^ (p1 * p2 * q3) = a 0 ^ (q1 * q2 * p3) := by
        calc
          a 0 ^ (p1 * p2 * q3) = ((a 0 ^ p1) ^ p2) ^ q3 := by rw [pow_mul, pow_mul]
          _ = ((a 1 ^ q1) ^ p2) ^ q3 := by rw [he1]
          _ = ((a 1 ^ p2) ^ q1) ^ q3 := by rw [pow_right_comm (a 1) q1 p2]
          _ = ((a 2 ^ q2) ^ q1) ^ q3 := by rw [he2]
          _ = (a 2 ^ q3) ^ (q1 * q2) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          _ = (a 0 ^ p3) ^ (q1 * q2) := by rw [← he3]
          _ = a 0 ^ (q1 * q2 * p3) := by rw [← pow_mul]; congr 1; ring
      have hnot_eq : p1 * p2 * q3 ≠ q1 * q2 * p3 ∧
          (if p1 * p2 * q3 < q1 * q2 * p3 then q1 * q2 * p3 - p1 * p2 * q3
            else p1 * p2 * q3 - q1 * q2 * p3) ≤ 32 := by
        rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hp3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact hkill _ _ hnot_eq.1 hnot_eq.2 hprod
    obtain ⟨p₀, hp₀, hlow⟩ := hex_le1
    have hrest : ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ (incPairs.erase p₀).card * 2 := by
      simpa using (sum_le_sum (fun p _ => hle2 p) :
        ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ ∑ _p ∈ incPairs.erase p₀, 2)
    have hc : (incPairs.erase p₀).card = 9 := by
      rw [card_erase_of_mem hp₀, show incPairs.card = 10 by decide +kernel]
    rw [hc] at hrest
    change ∑ p ∈ incPairs, (slots p).card ≤ 19
    rw [← sum_erase_add _ _ hp₀]
    omega
  · set d := orderOf (a 0)
    have hd_cases : (d = 11 ∨ d = 13) ∨ (d = 17 ∨ d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31) := by
      rcases order_cases_seven hsmall hbase with h | h
      · simp only [smallPrimes7, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega
      · omega
    have hd1 : 1 < d := by rcases hd_cases with h | h <;> omega
    let e : Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r : Fin 5 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
    have hrep (i : Fin 5) : a 0 ^ (r i).val = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
    have hbase_r : (r 0).val = 1 := by
      have : r 0 = ⟨1, hd1⟩ := by
        apply e.injective; apply Subtype.ext
        change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ); rw [hrep, pow_one]
      exact congrArg Fin.val this
    have hr_inj : Function.Injective (fun i : Fin 5 => (r i).val) := fun i j h => by
      dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
    have hr_pos (i : Fin 5) : 0 < (r i).val := by
      by_contra h0
      have hv : (r i).val = 0 := by omega
      have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
      have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
      exact hbase h0m
    -- Sort {r 1, r 2, r 3, r 4} into strictly increasing order using Finset.orderEmbOfFin
    let S4 : Finset ℕ := ((univ : Finset (Fin 5)).erase 0).image (fun i => (r i).val)
    have hS4_card : S4.card = 4 := by
      rw [card_image_of_injective _ hr_inj, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]
    let emb : Fin 4 ↪o ℕ := S4.orderEmbOfFin hS4_card
    have hemb_mem (k : Fin 4) : ∃ i : Fin 5, i ≠ 0 ∧ (r i).val = emb k := by
      have hm := S4.orderEmbOfFin_mem hS4_card k
      obtain ⟨i, hi, heq⟩ := mem_image.mp hm
      exact ⟨i, (mem_erase.mp hi).1, heq⟩
    let τf : Fin 5 → Fin 5 := fun i =>
      if h : i = 0 then 0 else (hemb_mem ⟨i.val - 1, by omega⟩).choose
    have hτf_spec (k : Fin 4) : (r (τf ⟨k.val + 1, by omega⟩)).val = emb k := by
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin 5) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [τf, dif_neg hne0, Nat.add_sub_cancel, Fin.eta]
      exact (hemb_mem k).choose_spec.2
    have hτf_inj : Function.Injective τf := by
      intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · exact hi.trans hj.symm
        · exfalso
          have hspec := (hemb_mem ⟨j.val - 1, by omega⟩).choose_spec.1
          have h0 : τf j = 0 := by rw [← hij, hi]; simp [τf]
          simp only [τf, dif_neg hj] at h0
          exact hspec h0
      · by_cases hj : j = 0
        · exfalso
          have hspec := (hemb_mem ⟨i.val - 1, by omega⟩).choose_spec.1
          have h0 : τf i = 0 := by rw [hij, hj]; simp [τf]
          simp only [τf, dif_neg hi] at h0
          exact hspec h0
        · have hi_eq : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 : emb ⟨i.val - 1, by omega⟩ = emb ⟨j.val - 1, by omega⟩ := by
            rw [← hτf_spec ⟨i.val - 1, by omega⟩, ← hτf_spec ⟨j.val - 1, by omega⟩,
              ← hi_eq, ← hj_eq, hij]
          have hv := congrArg Fin.val (emb.injective h1)
          dsimp at hv; exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨hτf_inj, rfl⟩)
    have hτ0 : τ 0 = 0 := by change τf 0 = 0; simp [τf]
    have hτ12 : (r (τ 1)).val < (r (τ 2)).val := by
      change (r (τf ⟨(0 : Fin 4).val + 1, by omega⟩)).val < (r (τf ⟨(1 : Fin 4).val + 1, by omega⟩)).val
      rw [hτf_spec 0, hτf_spec 1]; exact emb.strictMono (by decide)
    have hτ23 : (r (τ 2)).val < (r (τ 3)).val := by
      change (r (τf ⟨(1 : Fin 4).val + 1, by omega⟩)).val < (r (τf ⟨(2 : Fin 4).val + 1, by omega⟩)).val
      rw [hτf_spec 1, hτf_spec 2]; exact emb.strictMono (by decide)
    have hτ34 : (r (τ 3)).val < (r (τ 4)).val := by
      change (r (τf ⟨(2 : Fin 4).val + 1, by omega⟩)).val < (r (τf ⟨(3 : Fin 4).val + 1, by omega⟩)).val
      rw [hτf_spec 2, hτf_spec 3]; exact emb.strictMono (by decide)
    have hτ1_gt1 : 1 < (r (τ 1)).val := by
      have hne : (r (τ 1)).val ≠ 1 := by
        rw [← hbase_r]
        exact hr_inj.ne (fun h => (by decide : (1 : Fin 5) ≠ 0) (τ.injective (h.trans hτ0.symm)))
      have := hr_pos (τ 1); omega
    rcases hd_cases with hde | hde
    · obtain ⟨σ, _, hσ⟩ := five_slots23456_small_cert ⟨d, by omega⟩ hde
        (r (τ 1)) (r (τ 2)) (r (τ 3)) (r (τ 4)) hτ1_gt1 hτ12 hτ23 hτ34
      refine ⟨σ.trans τ, ?_⟩
      intro i j h
      apply hσ i j
      have hin (k : Fin 5) :
          (if k = 0 then 1 else if k = 1 then (r (τ 1)).val else if k = 2 then (r (τ 2)).val
            else if k = 3 then (r (τ 3)).val else (r (τ 4)).val) = (r (τ k)).val := by
        fin_cases k
        · simp [hτ0, hbase_r]
        · simp
        · simp
        · simp
        · simp
      change (if σ i = 0 then 1 else if σ i = 1 then (r (τ 1)).val
          else if σ i = 2 then (r (τ 2)).val else if σ i = 3 then (r (τ 3)).val
          else (r (τ 4)).val) * (i.val + 2) % d =
        (if σ j = 0 then 1 else if σ j = 1 then (r (τ 1)).val
          else if σ j = 2 then (r (τ 2)).val else if σ j = 3 then (r (τ 3)).val
          else (r (τ 4)).val) * (j.val + 2) % d
      rw [hin (σ i), hin (σ j)]
      change a (τ (σ i)) ^ (i.val + 2) = a (τ (σ j)) ^ (j.val + 2) at h
      rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
      exact pow_eq_pow_iff_modEq.mp h
    · apply exists_perm_five_of_sum_le_19 2 a
      let slots (p : Fin 5 × Fin 5) : Finset (Fin 5 × Fin 5) :=
        univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 2) = a p.2 ^ (q.2.val + 2)
      let incPairs : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2
      have hslot_eq (i j : Fin 5) :
          slots (i, j) = univ.filter fun q : Fin 5 × Fin 5 =>
            q.1 ≠ q.2 ∧ ((r i).val * (q.1.val + 2)) % d = ((r j).val * (q.2.val + 2)) % d := by
        ext q
        simp only [slots, mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨hne, heq⟩ <;> refine ⟨hne, ?_⟩
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p : Fin 5 × Fin 5) (hp : p.1 < p.2) : (slots p).card ≤ 2 := by
        rw [hslot_eq p.1 p.2]
        exact slots23456_mid_max_le_two ⟨d, by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1 : ∃ p ∈ incPairs, (slots p).card ≤ 1 := by
        by_contra! hall2
        have hsymm (i j : Fin 5) (hij : i ≠ j) : 2 ≤ (slots (i, j)).card := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i, j) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · have h2 := hall2 (j, i) (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            have hcard : (slots (i, j)).card = (slots (j, i)).card := by
              refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
              · intro q hq; have hq' := (mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩
              · intro q₁ _ q₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq; have hq' := (mem_filter.mp hq).2
                exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩, rfl⟩
            omega
        have hdbl (i j : Fin 5) (hij : i ≠ j) :
            pair23456Double d (r (τ i)).val (r (τ j)).val = true := by
          rw [pair23456Double_iff]
          have := hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have h0val : (r (τ 0)).val = 1 := by rw [hτ0, hbase_r]
        exact slots23456_mid_no_K4 d hde (r (τ 1)) (r (τ 2)) (r (τ 3)) hτ1_gt1 hτ12 hτ23
          (by simpa [h0val] using hdbl 0 1 (by decide))
          (by simpa [h0val] using hdbl 0 2 (by decide))
          (by simpa [h0val] using hdbl 0 3 (by decide))
          (hdbl 1 2 (by decide)) (hdbl 1 3 (by decide)) (hdbl 2 3 (by decide))
      obtain ⟨p₀, hp₀, hlow⟩ := hex_le1
      have hrest : ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ (incPairs.erase p₀).card * 2 := by
        simpa using (sum_le_sum (fun p hp => hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ ∑ _p ∈ incPairs.erase p₀, 2)
      have hc : (incPairs.erase p₀).card = 9 := by
        rw [card_erase_of_mem hp₀, show incPairs.card = 10 by decide +kernel]
      rw [hc] at hrest
      change ∑ p ∈ incPairs, (slots p).card ≤ 19
      rw [← sum_erase_add _ _ hp₀]
      omega

/- Part 3: Single-class pigeonhole lemma for n = 7 (`sum <= 41 -> exists perm`) -/

private theorem fixedSlots7_card (p q : Fin 7 × Fin 7) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ((univ : Finset (Equiv.Perm (Fin 7))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card = 120 := by
  classical
  have mk_pair : ∀ (x y : Fin 7), x ≠ y → ∃ α : Equiv.Perm (Fin 7), α 0 = x ∧ α 1 = y := by
    intro x y hxy
    let α₁ : Equiv.Perm (Fin 7) := Equiv.swap 0 x
    have hα₁0 : α₁ 0 = x := Equiv.swap_apply_left 0 x
    have hne0 : α₁.symm y ≠ 0 := by
      intro h; apply hxy; rw [← hα₁0, ← h, Equiv.apply_symm_apply]
    let α : Equiv.Perm (Fin 7) := (Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α, ?_, ?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0) = x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1) = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  obtain ⟨α, hα0, hα1⟩ := mk_pair p.1 p.2 hp
  obtain ⟨β, hβ0, hβ1⟩ := mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ : Finset (Equiv.Perm (Fin 7))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card =
      ((univ : Finset (Equiv.Perm (Fin 7))).filter fun σ => σ 0 = 0 ∧ σ 1 = 1).card := by
    refine Finset.card_bij (fun σ _ => α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1, h2⟩ := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp [hα0, h1, ← hβ0]
      · simp [hα1, h2, ← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h' : σ₁ = α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β) := by ext x; simp
      have h'' : σ₂ = α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β) := by ext x; simp
      rw [h', h'', h]
    · intro τ hτ
      have ⟨h1, h2⟩ := (mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [← hα0, h1, hβ0]
      · simp [← hα1, h2, hβ1]
      · ext x; simp
  rw [hbij1]
  let liftFn (τ : Equiv.Perm (Fin 5)) (i : Fin 7) : Fin 7 :=
    if h : i.val < 2 then i else ⟨(τ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  let lift (τ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) :=
    ⟨liftFn τ, liftFn τ.symm,
      fun i => by
        dsimp [liftFn]
        by_cases h1 : i.val < 2
        · simp [h1]
        · have h2 : ¬ ((τ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [h1, ↓reduceDIte, Fin.val_mk, h2, Nat.add_sub_cancel, Fin.eta,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp; omega),
      fun i => by
        dsimp [liftFn]
        by_cases h1 : i.val < 2
        · simp [h1]
        · have h2 : ¬ ((τ.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [h1, ↓reduceDIte, Fin.val_mk, h2, Nat.add_sub_cancel, Fin.eta,
            Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)⟩
  have hbij2 :
      ((univ : Finset (Equiv.Perm (Fin 5))).card) =
      ((univ : Finset (Equiv.Perm (Fin 7))).filter fun σ => σ 0 = 0 ∧ σ 1 = 1).card := by
    refine Finset.card_bij (fun τ _ => lift τ) ?_ ?_ ?_
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> simp [lift, liftFn]
    · intro τ₁ _ τ₂ _ h
      ext k
      have hk := congrArg (fun σ : Equiv.Perm (Fin 7) => (σ ⟨k.val + 2, by omega⟩).val) h
      simp only [lift, liftFn, Equiv.coe_fn_mk, show ¬(k.val + 2 < 2) by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta] at hk
      omega
    · intro σ hσ
      have ⟨h0, h1⟩ := (mem_filter.mp hσ).2
      have hge2 (i : Fin 7) (hi : 2 ≤ i.val) : 2 ≤ (σ i).val := by
        by_contra hlt
        have : σ i = 0 ∨ σ i = 1 := by omega
        rcases this with hs | hs
        · have := σ.injective (hs.trans h0.symm); omega
        · have := σ.injective (hs.trans h1.symm); omega
      have hge2s (i : Fin 7) (hi : 2 ≤ i.val) : 2 ≤ (σ.symm i).val := by
        by_contra hlt
        have : σ.symm i = 0 ∨ σ.symm i = 1 := by omega
        rcases this with hs | hs
        · have : i = 0 := by rw [← σ.apply_symm_apply i, hs, h0]
          omega
        · have : i = 1 := by rw [← σ.apply_symm_apply i, hs, h1]
          omega
      let τ : Equiv.Perm (Fin 5) :=
        ⟨fun k => ⟨(σ ⟨k.val + 2, by omega⟩).val - 2, by omega⟩,
         fun k => ⟨(σ.symm ⟨k.val + 2, by omega⟩).val - 2, by omega⟩,
         fun k => by
           have hg := hge2 ⟨k.val + 2, by omega⟩ (by dsimp; omega)
           ext; dsimp
           have hmk : (⟨(σ ⟨k.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 7) =
               σ ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
           rw [hmk, Equiv.symm_apply_apply]; dsimp; omega,
         fun k => by
           have hg := hge2s ⟨k.val + 2, by omega⟩ (by dsimp; omega)
           ext; dsimp
           have hmk : (⟨(σ.symm ⟨k.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 7) =
               σ.symm ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
           rw [hmk, Equiv.apply_symm_apply]; dsimp; omega⟩
      refine ⟨τ, mem_univ _, ?_⟩
      ext i
      change (liftFn τ i).val = (σ i).val
      dsimp [liftFn]
      split_ifs with hi
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact congrArg Fin.val h0.symm
        · exact congrArg Fin.val h1.symm
      · have hg := hge2 i (by omega)
        dsimp [τ]
        have hmk : (⟨i.val - 2 + 2, by omega⟩ : Fin 7) = i := Fin.ext (by dsimp; omega)
        rw [hmk]; omega
  rw [← hbij2, card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem exists_perm_seven_of_sum_le_41 {G : Type*} [Group G] [DecidableEq G] (a : Fin 7 → G)
    (hsum : ∑ p ∈ (univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2),
      ((univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)).card ≤ 41) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  classical
  let slots (p : Fin 7 × Fin 7) : Finset (Fin 7 × Fin 7) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let incPairs : Finset (Fin 7 × Fin 7) := univ.filter fun p => p.1 < p.2
  have hsum' : ∑ p ∈ incPairs, (slots p).card ≤ 41 := hsum
  let fixed7 (p q : Fin 7 × Fin 7) : Finset (Equiv.Perm (Fin 7)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  let bad : Finset (Equiv.Perm (Fin 7)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed7 p)
  have hbad_le : bad.card ≤ 4920 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed7 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed7 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 120 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => fixedSlots7_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 120 * ∑ p ∈ incPairs, (slots p).card := by rw [← mul_sum]
      _ ≤ 4920 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 7))).card = 5040 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 7), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 7))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 7) (huv : u < v) : a u ^ ((σ u).val + 1) ≠ a v ^ ((σ v).val + 1) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

/- Part 4: Small prime orders `d ∈ {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}` -/

private def distinct7 (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Bool :=
  a0 != a1 && a0 != a2 && a0 != a3 && a0 != a4 && a0 != a5 && a0 != a6 &&
  a1 != a2 && a1 != a3 && a1 != a4 && a1 != a5 && a1 != a6 &&
  a2 != a3 && a2 != a4 && a2 != a5 && a2 != a6 &&
  a3 != a4 && a3 != a5 && a3 != a6 &&
  a4 != a5 && a4 != a6 &&
  a5 != a6

private theorem distinct7_sound (f : Fin 7 → ℕ)
    (h : distinct7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) = true) :
    Function.Injective f := by
  simp only [distinct7, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h06⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h16⟩,
    h23⟩, h24⟩, h25⟩, h26⟩,
    h34⟩, h35⟩, h36⟩,
    h45⟩, h46⟩,
    h56⟩ := h
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;>
    first | exact hne rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)

private def checkTuple7 (d r0 r1 r2 r3 r4 r5 r6 : ℕ) : Bool :=
  distinct7 ((r0 * 1) % d) ((r5 * 2) % d) ((r4 * 3) % d) ((r3 * 4) % d) ((r6 * 5) % d) ((r2 * 6) % d) ((r1 * 7) % d) ||
  distinct7 ((r5 * 1) % d) ((r6 * 2) % d) ((r4 * 3) % d) ((r1 * 4) % d) ((r2 * 5) % d) ((r0 * 6) % d) ((r3 * 7) % d) ||
  distinct7 ((r5 * 1) % d) ((r3 * 2) % d) ((r1 * 3) % d) ((r2 * 4) % d) ((r4 * 5) % d) ((r6 * 6) % d) ((r0 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r6 * 3) % d) ((r5 * 4) % d) ((r1 * 5) % d) ((r2 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r5 * 2) % d) ((r0 * 3) % d) ((r4 * 4) % d) ((r6 * 5) % d) ((r3 * 6) % d) ((r2 * 7) % d) ||
  distinct7 ((r6 * 1) % d) ((r0 * 2) % d) ((r5 * 3) % d) ((r4 * 4) % d) ((r2 * 5) % d) ((r3 * 6) % d) ((r1 * 7) % d) ||
  distinct7 ((r3 * 1) % d) ((r1 * 2) % d) ((r0 * 3) % d) ((r5 * 4) % d) ((r2 * 5) % d) ((r6 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r4 * 1) % d) ((r5 * 2) % d) ((r3 * 3) % d) ((r2 * 4) % d) ((r1 * 5) % d) ((r0 * 6) % d) ((r6 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r0 * 2) % d) ((r6 * 3) % d) ((r5 * 4) % d) ((r2 * 5) % d) ((r3 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r2 * 3) % d) ((r5 * 4) % d) ((r1 * 5) % d) ((r4 * 6) % d) ((r6 * 7) % d) ||
  distinct7 ((r1 * 1) % d) ((r0 * 2) % d) ((r4 * 3) % d) ((r6 * 4) % d) ((r3 * 5) % d) ((r2 * 6) % d) ((r5 * 7) % d) ||
  distinct7 ((r3 * 1) % d) ((r6 * 2) % d) ((r0 * 3) % d) ((r2 * 4) % d) ((r1 * 5) % d) ((r5 * 6) % d) ((r4 * 7) % d) ||
  distinct7 ((r0 * 1) % d) ((r3 * 2) % d) ((r5 * 3) % d) ((r6 * 4) % d) ((r2 * 5) % d) ((r4 * 6) % d) ((r1 * 7) % d)

private def checkList7 (d : ℕ) : List ℕ → Bool
  | [r0, r1, r2, r3, r4, r5, r6] => checkTuple7 d r0 r1 r2 r3 r4 r5 r6
  | _ => false

private theorem checkTuple7_sound (d : ℕ) (r : Fin 7 → ℕ)
    (h : checkTuple7 d (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) = true) :
    ∃ σ : Equiv.Perm (Fin 7),
      ∀ i j : Fin 7, (r (σ i) * (i.val + 1)) % d = (r (σ j) * (j.val + 1)) % d → i = j := by
  unfold checkTuple7 at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12)
  · refine ⟨perm7OfPair (fn7 0 5 4 3 6 2 1) (fn7 0 6 5 3 2 1 4) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 0 5 4 3 6 2 1 i) * (i.val + 1)) % d) h0
  · refine ⟨perm7OfPair (fn7 5 6 4 1 2 0 3) (fn7 5 3 4 6 2 0 1) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 5 6 4 1 2 0 3 i) * (i.val + 1)) % d) h1
  · refine ⟨perm7OfPair (fn7 5 3 1 2 4 6 0) (fn7 6 2 3 1 4 0 5) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 5 3 1 2 4 6 0 i) * (i.val + 1)) % d) h2
  · refine ⟨perm7OfPair (fn7 0 3 6 5 1 2 4) (fn7 0 4 5 1 6 3 2) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 0 3 6 5 1 2 4 i) * (i.val + 1)) % d) h3
  · refine ⟨perm7OfPair (fn7 1 5 0 4 6 3 2) (fn7 2 0 6 5 3 1 4) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 1 5 0 4 6 3 2 i) * (i.val + 1)) % d) h4
  · refine ⟨perm7OfPair (fn7 6 0 5 4 2 3 1) (fn7 1 6 4 5 3 2 0) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 6 0 5 4 2 3 1 i) * (i.val + 1)) % d) h5
  · refine ⟨perm7OfPair (fn7 3 1 0 5 2 6 4) (fn7 2 1 4 0 6 3 5) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 3 1 0 5 2 6 4 i) * (i.val + 1)) % d) h6
  · refine ⟨perm7OfPair (fn7 4 5 3 2 1 0 6) (fn7 5 4 3 2 0 1 6) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 4 5 3 2 1 0 6 i) * (i.val + 1)) % d) h7
  · refine ⟨perm7OfPair (fn7 1 0 6 5 2 3 4) (fn7 1 0 4 5 6 3 2) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 1 0 6 5 2 3 4 i) * (i.val + 1)) % d) h8
  · refine ⟨perm7OfPair (fn7 0 3 2 5 1 4 6) (fn7 0 4 2 1 5 3 6) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 0 3 2 5 1 4 6 i) * (i.val + 1)) % d) h9
  · refine ⟨perm7OfPair (fn7 1 0 4 6 3 2 5) (fn7 1 0 5 4 2 6 3) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 1 0 4 6 3 2 5 i) * (i.val + 1)) % d) h10
  · refine ⟨perm7OfPair (fn7 3 6 0 2 1 5 4) (fn7 2 4 3 0 6 5 1) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 3 6 0 2 1 5 4 i) * (i.val + 1)) % d) h11
  · refine ⟨perm7OfPair (fn7 0 3 5 6 2 4 1) (fn7 0 6 4 1 5 2 3) (by decide) (by decide), ?_⟩
    exact distinct7_sound (fun i : Fin 7 => (r (fn7 0 3 5 6 2 4 1 i) * (i.val + 1)) % d) h12

private theorem checkList7_sound (d : ℕ) (L : List ℕ) (hL : L.length = 7)
    (hchk : checkList7 d L = true) :
    ∃ σ : Equiv.Perm (Fin 7),
      ∀ i j : Fin 7,
        (L[(σ i).val]'(by omega) * (i.val + 1)) % d =
        (L[(σ j).val]'(by omega) * (j.val + 1)) % d → i = j := by
  rcases L with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hL)
  dsimp only [checkList7] at hchk
  let r : Fin 7 → ℕ := fun i => ([r0, r1, r2, r3, r4, r5, r6])[i.val]'i.isLt
  exact checkTuple7_sound d r hchk

private def col7Count (d a b : ℕ) : ℕ :=
  ((List.range 7).flatMap fun i => (List.range 7).filter fun j =>
    decide (i ≠ j ∧ (a * (i + 1)) % d = (b * (j + 1)) % d)).length

private theorem col7Count_eq_card (d a b : ℕ) :
    col7Count d a b =
      ((univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 1)) % d = (b * (q.2.val + 1)) % d).card := by
  have hrow (i : Fin 7) :
      ((List.range 7).filter fun j =>
        decide (i.val ≠ j ∧ (a * (i.val + 1)) % d = (b * (j + 1)) % d)).length =
      ((univ : Finset (Fin 7)).filter fun j =>
        i ≠ j ∧ (a * (i.val + 1)) % d = (b * (j.val + 1)) % d).card := by
    have h := range_filter_length_eq_fin_card 7
      (fun j => decide (i ≠ j ∧ (a * (i.val + 1)) % d = (b * (j.val + 1)) % d))
    have hcongr :
        ((List.range 7).filter fun j =>
          decide (i.val ≠ j ∧ (a * (i.val + 1)) % d = (b * (j + 1)) % d)) =
        ((List.range 7).filter fun j =>
          if hj : j < 7 then decide (i ≠ ⟨j, hj⟩ ∧ (a * (i.val + 1)) % d = (b * (j + 1)) % d)
          else false) := by
      apply List.filter_congr
      intro j hj
      have hj7 : j < 7 := List.mem_range.mp hj
      simp [hj7, Fin.ext_iff]
    rw [hcongr, h]; simp
  unfold col7Count
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin 7, ∑ j : Fin 7,
        (if i ≠ j ∧ (a * (i.val + 1)) % d = (b * (j.val + 1)) % d then 1 else 0) =
      ∑ i : Fin 7, ((univ : Finset (Fin 7)).filter fun j =>
        i ≠ j ∧ (a * (i.val + 1)) % d = (b * (j.val + 1)) % d).card := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.card_filter]
  rw [hsum, Fin.sum_univ_seven, ← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3, ← hrow 4, ← hrow 5,
    ← hrow 6]
  simp [List.range_succ, List.range_zero]; omega

private theorem col7Count_symm (d a b : ℕ) : col7Count d a b = col7Count d b a := by
  rw [col7Count_eq_card, col7Count_eq_card]
  refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
  · intro q hq; have hq' := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩
  · intro q₁ _ q₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro q hq; have hq' := (mem_filter.mp hq).2
    exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩, rfl⟩

private theorem sum_incPairs7 (f : Fin 7 → Fin 7 → ℕ) :
    ∑ p ∈ (univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2), f p.1 p.2 =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 + f 0 6 +
      f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 1 6 +
      f 2 3 + f 2 4 + f 2 5 + f 2 6 +
      f 3 4 + f 3 5 + f 3 6 +
      f 4 5 + f 4 6 +
      f 5 6 := by
  have h : (univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2) =
      ({(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
        (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
        (2, 3), (2, 4), (2, 5), (2, 6),
        (3, 4), (3, 5), (3, 6),
        (4, 5), (4, 6),
        (5, 6)} : Finset (Fin 7 × Fin 7)) := by decide +kernel
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true,
    Nat.add_assoc]

private theorem sum_incPairs7_perm (w : Fin 7 → Fin 7 → ℕ)
    (hsymm : ∀ i j, w i j = w j i) (π : Equiv.Perm (Fin 7)) :
    ∑ p ∈ (univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2), w (π p.1) (π p.2) =
    ∑ p ∈ (univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2), w p.1 p.2 := by
  refine Finset.sum_bij
    (fun p _ => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (mem_filter.mp hp).2
    have hne : π p.1 ≠ π p.2 := π.injective.ne hlt.ne
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
    split_ifs at heq with ha hb hb
    · exact Prod.ext (π.injective (Prod.mk.inj heq).1) (π.injective (Prod.mk.inj heq).2)
    · have e1 := π.injective (Prod.mk.inj heq).1
      have e2 := π.injective (Prod.mk.inj heq).2
      omega
    · have e1 := π.injective (Prod.mk.inj heq).1
      have e2 := π.injective (Prod.mk.inj heq).2
      omega
    · exact Prod.ext (π.injective (Prod.mk.inj heq).2) (π.injective (Prod.mk.inj heq).1)
  · intro q hq
    have hqlt : q.1 < q.2 := (mem_filter.mp hq).2
    have hne : π.symm q.1 ≠ π.symm q.2 := π.symm.injective.ne hqlt.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(π.symm q.1, π.symm q.2), mem_filter.mpr ⟨mem_univ _, hlt⟩, ?_⟩
      simp [hqlt]
    · refine ⟨(π.symm q.2, π.symm q.1), mem_filter.mpr ⟨mem_univ _, hgt⟩, ?_⟩
      simp [not_lt.mpr hqlt.le]
  · intro p _
    split_ifs
    · rfl
    · exact hsymm _ _

private theorem mul_unit_mod_iff {d u uinv x y : ℕ} (hu : (u * uinv) % d = 1) :
    (u * x) % d = (u * y) % d ↔ x % d = y % d := by
  constructor
  · intro h
    have h1 : (uinv * ((u * x) % d)) % d = (uinv * ((u * y) % d)) % d := by rw [h]
    rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm uinv u] at h1
    rw [Nat.mul_mod (u * uinv) x, Nat.mul_mod (u * uinv) y, hu, one_mul, one_mul,
      Nat.mod_mod, Nat.mod_mod] at h1
    exact h1
  · intro h
    rw [Nat.mul_mod, Nat.mul_mod u y, h]

private theorem col7Count_mul_unit {d u uinv a b : ℕ} (hu : (u * uinv) % d = 1) :
    col7Count d ((u * a) % d) ((u * b) % d) = col7Count d a b := by
  rw [col7Count_eq_card, col7Count_eq_card]
  congr 1; ext q
  simp only [mem_filter, mem_univ, true_and]
  apply and_congr_right; intro _
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_assoc]
  exact mul_unit_mod_iff hu

private theorem tri_step_nat (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have hev : Even ((k + 1) * k) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev
    have h1 : (k + 1) * k / 2 = t := by omega
    have h2 : (k + 2) * (k + 1) = 2 * (t + k + 1) := by linarith
    have h3 : (k + 2) * (k + 1) / 2 = t + k + 1 := by omega
    simp only [Nat.add_sub_cancel, h1, h3]
    omega

/- Part 4a: Primitive-root max-gap DFS for `p ∈ {11, 13, 17, 19, 23, 29}` -/

-- p = 11, primitive root g = 2
private def powTab11 (k : ℕ) : ℕ := (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 3 then 8 else 5)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 10 else 9) else 7) else (if k ≤ 8 then 3 else 6)))
private def logTab11 (k : ℕ) : ℕ := (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 1) else (if k ≤ 4 then (if k ≤ 3 then 8 else 2) else 4)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 9 else 7) else 3) else (if k ≤ 9 then 6 else 5)))
private def colExpTab11 (k : ℕ) : ℕ := (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 5) else 5) else (if k ≤ 3 then 5 else 4)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 4 else 4) else 5) else (if k ≤ 8 then 5 else 5)))
-- p = 13, primitive root g = 2
private def powTab13 (k : ℕ) : ℕ := (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 4 then (if k ≤ 3 then 8 else 3) else 6)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 12 else 11) else 9) else (if k ≤ 10 then (if k ≤ 9 then 5 else 10) else 7)))
private def logTab13 (k : ℕ) : ℕ := (if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 1 else 4)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 9) else 5)) else (if k ≤ 9 then (if k ≤ 8 then (if k ≤ 7 then 11 else 3) else 8) else (if k ≤ 11 then (if k ≤ 10 then 10 else 7) else 6)))
private def colExpTab13 (k : ℕ) : ℕ := (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 4) else 4) else (if k ≤ 4 then (if k ≤ 3 then 4 else 4) else 4)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 4) else 4) else (if k ≤ 10 then (if k ≤ 9 then 4 else 4) else 4)))
-- p = 17, primitive root g = 3
private def powTab17 (k : ℕ) : ℕ := (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 1 else 3) else (if k ≤ 2 then 9 else 10)) else (if k ≤ 5 then (if k ≤ 4 then 13 else 5) else (if k ≤ 6 then 15 else 11))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 16 else 14) else (if k ≤ 10 then 8 else 7)) else (if k ≤ 13 then (if k ≤ 12 then 4 else 12) else (if k ≤ 14 then 2 else 6))))
private def logTab17 (k : ℕ) : ℕ := (if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 14) else (if k ≤ 3 then 1 else 12)) else (if k ≤ 6 then (if k ≤ 5 then 5 else 15) else (if k ≤ 7 then 11 else 10))) else (if k ≤ 12 then (if k ≤ 10 then (if k ≤ 9 then 2 else 3) else (if k ≤ 11 then 7 else 13)) else (if k ≤ 14 then (if k ≤ 13 then 4 else 9) else (if k ≤ 15 then 6 else 8))))
private def colExpTab17 (k : ℕ) : ℕ := (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 4) else (if k ≤ 2 then 3 else 3)) else (if k ≤ 5 then (if k ≤ 4 then 3 else 3) else (if k ≤ 6 then 3 else 2))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 0 else 2) else (if k ≤ 10 then 3 else 3)) else (if k ≤ 13 then (if k ≤ 12 then 3 else 3) else (if k ≤ 14 then 3 else 4))))
-- p = 19, primitive root g = 2
private def powTab19 (k : ℕ) : ℕ := (if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else 4) else (if k ≤ 3 then 8 else 16)) else (if k ≤ 6 then (if k ≤ 5 then 13 else 7) else (if k ≤ 7 then 14 else 9))) else (if k ≤ 13 then (if k ≤ 11 then (if k ≤ 10 then (if k ≤ 9 then 18 else 17) else 15) else (if k ≤ 12 then 11 else 3)) else (if k ≤ 15 then (if k ≤ 14 then 6 else 12) else (if k ≤ 16 then 5 else 10))))
private def logTab19 (k : ℕ) : ℕ := (if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 1) else (if k ≤ 3 then 13 else 2)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 16 else 14) else 6) else (if k ≤ 8 then 3 else 8))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 17 else 12) else 15) else (if k ≤ 13 then 5 else 7)) else (if k ≤ 16 then (if k ≤ 15 then 11 else 4) else (if k ≤ 17 then 10 else 9))))
private def colExpTab19 (k : ℕ) : ℕ := (if k ≤ 8 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else 3) else (if k ≤ 3 then 2 else 3)) else (if k ≤ 6 then (if k ≤ 5 then 3 else 3) else (if k ≤ 7 then 2 else 2))) else (if k ≤ 13 then (if k ≤ 11 then (if k ≤ 10 then (if k ≤ 9 then 0 else 2) else 2) else (if k ≤ 12 then 3 else 3)) else (if k ≤ 15 then (if k ≤ 14 then 3 else 2) else (if k ≤ 16 then 3 else 3))))
-- p = 23, primitive root g = 5
private def powTab23 (k : ℕ) : ℕ := (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 1 else 5) else 2) else (if k ≤ 4 then (if k ≤ 3 then 10 else 4) else 20)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 8 else 17) else 16) else (if k ≤ 9 then 11 else 9))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 22 else 18) else 21) else (if k ≤ 15 then (if k ≤ 14 then 13 else 19) else 3)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 15 else 6) else 7) else (if k ≤ 20 then 12 else 14))))
private def logTab23 (k : ℕ) : ℕ := (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 2) else (if k ≤ 4 then (if k ≤ 3 then 16 else 4) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 18 else 19) else 6) else (if k ≤ 10 then (if k ≤ 9 then 10 else 3) else 9))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 20 else 14) else 21) else (if k ≤ 16 then (if k ≤ 15 then 17 else 8) else 7)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 12 else 15) else 5) else (if k ≤ 21 then 13 else 11))))
private def colExpTab23 (k : ℕ) : ℕ := (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else 3) else (if k ≤ 4 then (if k ≤ 3 then 3 else 3) else 2)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 2) else 2) else (if k ≤ 9 then 0 else 1))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 0 else 1) else 0) else (if k ≤ 15 then (if k ≤ 14 then 2 else 2) else 2)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 2 else 3) else 3) else (if k ≤ 20 then 3 else 3))))
-- p = 29, primitive root g = 2
private def powTab29 (k : ℕ) : ℕ := (if k ≤ 13 then (if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 1 else 2) else (if k ≤ 2 then 4 else 8)) else (if k ≤ 5 then (if k ≤ 4 then 16 else 3) else 6)) else (if k ≤ 10 then (if k ≤ 8 then (if k ≤ 7 then 12 else 24) else (if k ≤ 9 then 19 else 9)) else (if k ≤ 12 then (if k ≤ 11 then 18 else 7) else 14))) else (if k ≤ 20 then (if k ≤ 17 then (if k ≤ 15 then (if k ≤ 14 then 28 else 27) else (if k ≤ 16 then 25 else 21)) else (if k ≤ 19 then (if k ≤ 18 then 13 else 26) else 23)) else (if k ≤ 24 then (if k ≤ 22 then (if k ≤ 21 then 17 else 5) else (if k ≤ 23 then 10 else 20)) else (if k ≤ 26 then (if k ≤ 25 then 11 else 22) else 15))))
private def logTab29 (k : ℕ) : ℕ := (if k ≤ 14 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 1 else 5)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 22) else (if k ≤ 6 then 6 else 12))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 3 else 10) else (if k ≤ 10 then 23 else 25)) else (if k ≤ 13 then (if k ≤ 12 then 7 else 18) else 13))) else (if k ≤ 21 then (if k ≤ 18 then (if k ≤ 16 then (if k ≤ 15 then 27 else 4) else (if k ≤ 17 then 21 else 11)) else (if k ≤ 20 then (if k ≤ 19 then 9 else 24) else 17)) else (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then 26 else 20) else (if k ≤ 24 then 8 else 16)) else (if k ≤ 27 then (if k ≤ 26 then 19 else 15) else 14))))
private def colExpTab29 (k : ℕ) : ℕ := (if k ≤ 13 then (if k ≤ 6 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 3) else (if k ≤ 2 then 1 else 1)) else (if k ≤ 5 then (if k ≤ 4 then 2 else 2) else 3)) else (if k ≤ 10 then (if k ≤ 8 then (if k ≤ 7 then 2 else 1) else (if k ≤ 9 then 0 else 2)) else (if k ≤ 12 then (if k ≤ 11 then 2 else 2) else 0))) else (if k ≤ 20 then (if k ≤ 17 then (if k ≤ 15 then (if k ≤ 14 then 0 else 0) else (if k ≤ 16 then 2 else 2)) else (if k ≤ 19 then (if k ≤ 18 then 2 else 0) else 1)) else (if k ≤ 24 then (if k ≤ 22 then (if k ≤ 21 then 2 else 3) else (if k ≤ 23 then 2 else 2)) else (if k ≤ 26 then (if k ≤ 25 then 1 else 1) else 3))))

private def checkRangeFrom (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f lo && checkRangeFrom (lo + 1) k f

private theorem checkRangeFrom_sound (lo k : ℕ) (f : ℕ → Bool)
    (h : checkRangeFrom lo k f = true) :
    ∀ e, lo ≤ e → e < lo + k → f e = true := by
  induction k generalizing lo with
  | zero => intro e h1 h2; omega
  | succ k ih =>
    simp only [checkRangeFrom, Bool.and_eq_true] at h
    intro e h1 h2
    by_cases he : e = lo
    · exact he ▸ h.1
    · exact ih (lo + 1) h.2 e (by omega) (by omega)

private def addColE (m : ℕ) (colE : ℕ → ℕ) (e : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => colE ((e + m - y) % m) + addColE m colE e ys

private def pairSumE (m : ℕ) (colE : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => addColE m colE x xs + pairSumE m colE xs

private theorem addColE_le (m maxW : ℕ) (hm : 0 < m) (colE : ℕ → ℕ)
    (hmax : ∀ k < m, colE k ≤ maxW) (e : ℕ) (ys : List ℕ) :
    addColE m colE e ys ≤ ys.length * maxW := by
  induction ys with
  | nil => simp [addColE]
  | cons y ys ih =>
    simp only [addColE, List.length_cons, Nat.add_mul, one_mul]
    have h1 := hmax ((e + m - y) % m) (Nat.mod_lt _ hm)
    omega

private theorem pairSumE_append_le (m maxW : ℕ) (hm : 0 < m) (colE : ℕ → ℕ)
    (hmax : ∀ k < m, colE k ≤ maxW) (L₁ L₂ : List ℕ) :
    pairSumE m colE (L₁ ++ L₂) ≤
      pairSumE m colE L₂ + (L₁.length * L₂.length + L₁.length * (L₁.length - 1) / 2) * maxW := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pairSumE, List.length_cons]
    have hadd := addColE_le m maxW hm colE hmax x (xs ++ L₂)
    rw [List.length_append] at hadd
    have htri := tri_step_nat xs.length
    have hmul : (xs.length + L₂.length) * maxW +
        (xs.length * L₂.length + xs.length * (xs.length - 1) / 2) * maxW =
        ((xs.length + 1) * L₂.length + (xs.length + 1) * xs.length / 2) * maxW := by
      rw [← Nat.add_mul]
      congr 1
      have : (xs.length + 1) * L₂.length = xs.length * L₂.length + L₂.length := by ring
      omega
    simp only [Nat.add_sub_cancel]
    omega

private def gapChain (G : ℕ) : ℕ → List ℕ → ℕ → Prop
  | last, [], e6 => last < e6 ∧ e6 ≤ last + G
  | last, e :: rest, e6 => last < e ∧ e ≤ last + G ∧ gapChain G e rest e6

private theorem gapChain_bounds (G : ℕ) (es : List ℕ) :
    ∀ a b, gapChain G a es b → a + es.length < b ∧ b ≤ a + (es.length + 1) * G := by
  induction es with
  | nil =>
    intro a b h; simp only [gapChain, List.length_nil, Nat.add_zero, Nat.zero_add, one_mul] at h ⊢; exact h
  | cons e rest ih =>
    intro a b ⟨h1, h2, h3⟩
    obtain ⟨hb1, hb2⟩ := ih e b h3
    simp only [List.length_cons]
    constructor
    · omega
    · have : (rest.length + 1 + 1) * G = G + (rest.length + 1) * G := by ring
      omega

private def checkGapLoop (p m G e6 maxW : ℕ) (powT colE : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, chosen, tot =>
      if tot < 42 then true else checkList7 p (chosen.map powT)
  | rem + 1, last, chosen, tot =>
      let remP := (rem + 1) * (7 - (rem + 1)) + (rem + 1) * rem / 2
      if tot + remP * maxW < 42 then true
      else
        let lo := max (last + 1) (e6 - (rem + 1) * G)
        let hi := min (last + G) (e6 - (rem + 1))
        checkRangeFrom lo (hi + 1 - lo) fun e =>
          checkGapLoop p m G e6 maxW powT colE rem e (e :: chosen)
            (tot + addColE m colE e chosen)

private theorem checkGapLoop_sound (p m G e6 maxW : ℕ) (hm : 0 < m) (powT colE : ℕ → ℕ)
    (hmax : ∀ k < m, colE k ≤ maxW) (rem : ℕ) :
    ∀ (last : ℕ) (chosen : List ℕ) (tot : ℕ),
      chosen.length + rem = 7 →
      tot = pairSumE m colE chosen →
      checkGapLoop p m G e6 maxW powT colE rem last chosen tot = true →
      ∀ (es : List ℕ),
        es.length = rem →
        gapChain G last es e6 →
        42 ≤ pairSumE m colE (es.reverse ++ chosen) →
        checkList7 p ((es.reverse ++ chosen).map powT) = true := by
  induction rem with
  | zero =>
    intro last chosen tot _ htot hchk es hes _ hsum
    have hnil : es = [] := List.eq_nil_of_length_eq_zero hes
    subst hnil
    simp only [List.reverse_nil, List.nil_append] at hsum ⊢
    unfold checkGapLoop at hchk
    rw [htot] at hchk
    split_ifs at hchk with hlt
    · omega
    · exact hchk
  | succ rem ih =>
    intro last chosen tot hlen htot hchk es hes hgap hsum
    rcases es with _ | ⟨e, rest⟩
    · simp at hes
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hes
    have hrev : (e :: rest).reverse ++ chosen = rest.reverse ++ (e :: chosen) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hsum ⊢
    unfold checkGapLoop at hchk
    dsimp only at hchk
    split_ifs at hchk with hprune
    · exfalso
      have hle := pairSumE_append_le m maxW hm colE hmax (e :: rest).reverse chosen
      have hcl : chosen.length = 7 - (rem + 1) := by omega
      rw [hrev, List.length_reverse, List.length_cons, hes, hcl] at hle
      simp only [Nat.add_sub_cancel] at hle
      omega
    · obtain ⟨hlt_e, hle_e, hgap_rest⟩ := hgap
      obtain ⟨hb1, hb2⟩ := gapChain_bounds G rest e e6 hgap_rest
      rw [hes] at hb1 hb2
      let lo := max (last + 1) (e6 - (rem + 1) * G)
      let hi := min (last + G) (e6 - (rem + 1))
      have hlo : lo ≤ e := max_le (by omega) (by omega)
      have hhi : e ≤ hi := le_min hle_e (by omega)
      have hsub_chk := checkRangeFrom_sound lo (hi + 1 - lo) _ hchk e hlo (by omega)
      have hlen' : (e :: chosen).length + rem = 7 := by simp only [List.length_cons]; omega
      have htot' : tot + addColE m colE e chosen = pairSumE m colE (e :: chosen) := by
        simp only [pairSumE, htot]; omega
      exact ih e (e :: chosen) (tot + addColE m colE e chosen) hlen' htot' hsub_chk
        rest hes hgap_rest hsum

private def checkPrimeGapRange (p m maxW : ℕ) (powT colE : ℕ → ℕ) (gLo gCount : ℕ) : Bool :=
  checkRangeFrom gLo gCount fun G =>
    let e6 := m - G
    if e6 < 6 || 6 * G < e6 then true
    else checkGapLoop p m G e6 maxW powT colE 5 0 [e6, 0] (pairSumE m colE [e6, 0])

private theorem exists_perm_seven_prim_core {G : Type*} [CommGroup G] [Finite G]
    (p m maxW : ℕ) (hm : m = p - 1) (hp11 : 11 ≤ p)
    (powT logT colE : ℕ → ℕ)
    (hlog : ∀ x : Fin p, 0 < x.val → logT x.val < m ∧ powT (logT x.val) = x.val)
    (hpow_mul : ∀ a b : Fin m, (powT a.val * powT b.val) % p = powT ((a.val + b.val) % m))
    (hpow_inv : ∀ b : Fin m, (powT b.val * powT ((m - b.val) % m)) % p = 1)
    (hcolE_spec : ∀ k : Fin m, colE k.val = col7Count p 1 (powT k.val))
    (hcolE_max : ∀ k : Fin m, colE k.val ≤ maxW)
    (hcert : ∀ G, G < m → 6 ≤ m - G → m - G ≤ 6 * G →
      checkGapLoop p m G (m - G) maxW powT colE 5 0 [m - G, 0] (pairSumE m colE [m - G, 0]) = true)
    (a : Fin 7 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) (hord : orderOf (a 0) = p) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hm_pos : 0 < m := by omega
  have hmem (i : Fin 7) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx; have := orderOf_eq_one_iff.mpr hx; omega
  let eqZ : Fin p ≃ zpowers (a 0) :=
    (finCongr hord.symm).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
  let r : Fin 7 → Fin p := fun i => eqZ.symm ⟨a i, hmem i⟩
  have hrep (i : Fin 7) : a 0 ^ (r i).val = a i :=
    congrArg Subtype.val (eqZ.apply_symm_apply ⟨a i, hmem i⟩)
  have hr_inj : Function.Injective (fun i : Fin 7 => (r i).val) := fun i j h => by
    dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
  have hr_pos (i : Fin 7) : 0 < (r i).val := by
    by_contra h0
    have hv : (r i).val = 0 := by omega
    have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
    have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
    exact hbase h0m
  let slots (q : Fin 7 × Fin 7) : Finset (Fin 7 × Fin 7) :=
    univ.filter fun s => s.1 ≠ s.2 ∧ a q.1 ^ (s.1.val + 1) = a q.2 ^ (s.2.val + 1)
  let incPairs : Finset (Fin 7 × Fin 7) := univ.filter fun q => q.1 < q.2
  by_cases hle41 : ∑ q ∈ incPairs, (slots q).card ≤ 41
  · exact exists_perm_seven_of_sum_le_41 a hle41
  have hge42 : 42 ≤ ∑ q ∈ incPairs, (slots q).card := by omega
  have hslot_card (i j : Fin 7) : (slots (i, j)).card = col7Count p (r i).val (r j).val := by
    rw [col7Count_eq_card]
    congr 1; ext s
    simp only [slots, mem_filter, mem_univ, true_and]
    apply and_congr_right; intro _
    rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hord]
    rfl
  -- Map each residue r i to its discrete log in [0, m)
  let lg (i : Fin 7) : ℕ := logT (r i).val
  have hlg_lt (i : Fin 7) : lg i < m := (hlog (r i) (hr_pos i)).1
  have hpow_lg (i : Fin 7) : powT (lg i) = (r i).val := (hlog (r i) (hr_pos i)).2
  have hlg_inj : Function.Injective lg := fun i j h =>
    hr_inj (by dsimp only; rw [← hpow_lg i, ← hpow_lg j, h])
  have hcolE_pair (x y : ℕ) (hx : x < m) (hy : y < m) :
      colE ((x + m - y) % m) = col7Count p (powT x) (powT y) := by
    have hinv := hpow_inv ⟨y, hy⟩
    have hmul_eq : (powT ((m - y) % m) * powT x) % p = powT ((x + m - y) % m) := by
      have := hpow_mul ⟨(m - y) % m, Nat.mod_lt _ hm_pos⟩ ⟨x, hx⟩
      have harg : ((m - y) % m + x) % m = (x + m - y) % m := by
        rw [Nat.mod_add_mod, Nat.add_comm (m - y) x]
        congr 1; omega
      simpa [harg] using this
    have hmul_y : (powT ((m - y) % m) * powT y) % p = 1 := by
      rw [Nat.mul_comm]; exact hinv
    have hc := col7Count_mul_unit (d := p) (u := powT ((m - y) % m)) (uinv := powT y)
      (a := powT x) (b := powT y) (by rw [Nat.mul_comm]; exact hinv)
    rw [hmul_eq, hmul_y] at hc
    rw [← hc, col7Count_symm, hcolE_spec ⟨(x + m - y) % m, Nat.mod_lt _ hm_pos⟩]
  -- Sort {lg i | i : Fin 7} into strictly increasing order e 0 < e 1 < ... < e 6 < m
  let Slg : Finset ℕ := univ.image lg
  have hSlg_card : Slg.card = 7 := by
    rw [card_image_of_injective _ hlg_inj, card_univ, Fintype.card_fin]
  let emb : Fin 7 ↪o ℕ := Slg.orderEmbOfFin hSlg_card
  have hemb_mem (k : Fin 7) : ∃ i : Fin 7, lg i = emb k := by
    obtain ⟨i, _, hi⟩ := mem_image.mp (Slg.orderEmbOfFin_mem hSlg_card k)
    exact ⟨i, hi⟩
  let idxOf : Fin 7 → Fin 7 := fun k => (hemb_mem k).choose
  have hlg_idxOf (k : Fin 7) : lg (idxOf k) = emb k := (hemb_mem k).choose_spec
  have hidxOf_inj : Function.Injective idxOf := fun k₁ k₂ h =>
    emb.injective (by rw [← hlg_idxOf k₁, ← hlg_idxOf k₂, h])
  let πSort : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective idxOf ((Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨hidxOf_inj, rfl⟩)
  have he_lt (k : Fin 7) : emb k < m := by rw [← hlg_idxOf k]; exact hlg_lt _
  have he_mono : ∀ {i j : Fin 7}, i < j → emb i < emb j := fun h => emb.strictMono h
  -- Cyclic gaps
  let gap (k : Fin 7) : ℕ :=
    if hk : k.val < 6 then emb ⟨k.val + 1, by omega⟩ - emb k else emb 0 + m - emb 6
  have hgap_pos (k : Fin 7) : 1 ≤ gap k := by
    dsimp [gap]; split_ifs with hk
    · have := he_mono (show k < ⟨k.val + 1, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
      omega
    · have := he_lt 6; omega
  have hgap_sum : ∑ k : Fin 7, gap k = m := by
    rw [Fin.sum_univ_seven]
    have h01 := he_mono (show (0 : Fin 7) < 1 by decide)
    have h12 := he_mono (show (1 : Fin 7) < 2 by decide)
    have h23 := he_mono (show (2 : Fin 7) < 3 by decide)
    have h34 := he_mono (show (3 : Fin 7) < 4 by decide)
    have h45 := he_mono (show (4 : Fin 7) < 5 by decide)
    have h56 := he_mono (show (5 : Fin 7) < 6 by decide)
    have h6m := he_lt 6
    have hg0 : gap 0 = emb 1 - emb 0 := rfl
    have hg1 : gap 1 = emb 2 - emb 1 := rfl
    have hg2 : gap 2 = emb 3 - emb 2 := rfl
    have hg3 : gap 3 = emb 4 - emb 3 := rfl
    have hg4 : gap 4 = emb 5 - emb 4 := rfl
    have hg5 : gap 5 = emb 6 - emb 5 := rfl
    have hg6 : gap 6 = emb 0 + m - emb 6 := rfl
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]
    omega
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image (univ : Finset (Fin 7)) gap univ_nonempty
  let Gval : ℕ := gap kmax
  have hG_le (k : Fin 7) : gap k ≤ Gval := hkmax k (mem_univ k)
  have hG_lt : Gval < m := by
    have hsum_ge : Gval + 6 ≤ ∑ k : Fin 7, gap k := by
      rw [← Finset.add_sum_erase _ _ (mem_univ kmax)]
      have hrest : ∑ k ∈ (univ : Finset (Fin 7)).erase kmax, 1 ≤
          ∑ k ∈ (univ : Finset (Fin 7)).erase kmax, gap k :=
        sum_le_sum fun k _ => hgap_pos k
      have hcard : ((univ : Finset (Fin 7)).erase kmax).card = 6 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      simp only [sum_const, smul_eq_mul, mul_one, hcard] at hrest
      omega
    omega
  have hm_le_7G : m ≤ 7 * Gval := by
    have hle : ∑ k : Fin 7, gap k ≤ ∑ _k : Fin 7, Gval := sum_le_sum fun k _ => hG_le k
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have he6_ge6 : 6 ≤ m - Gval := by
    have hsum_ge : Gval + 6 ≤ ∑ k : Fin 7, gap k := by
      rw [← Finset.add_sum_erase _ _ (mem_univ kmax)]
      have hrest : ∑ k ∈ (univ : Finset (Fin 7)).erase kmax, 1 ≤
          ∑ k ∈ (univ : Finset (Fin 7)).erase kmax, gap k :=
        sum_le_sum fun k _ => hgap_pos k
      have hcard : ((univ : Finset (Fin 7)).erase kmax).card = 6 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      simp only [sum_const, smul_eq_mul, mul_one, hcard] at hrest
      omega
    omega
  -- Rotate exponents so the gap after kmax is placed at the end: f 0 = 0, f 6 = m - Gval
  let rotIdx (t : Fin 7) : Fin 7 := ⟨(kmax.val + 1 + t.val) % 7, Nat.mod_lt _ (by decide)⟩
  have hrot_inj : Function.Injective rotIdx := by
    intro t₁ t₂ h
    have hv := congrArg Fin.val h; dsimp [rotIdx] at hv
    have := t₁.isLt; have := t₂.isLt; have := kmax.isLt
    exact Fin.ext (by omega)
  let πRot : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective rotIdx ((Fintype.bijective_iff_injective_and_card rotIdx).mpr ⟨hrot_inj, rfl⟩)
  let base : ℕ := emb (rotIdx 0)
  have hbase_lt : base < m := he_lt _
  let f (t : Fin 7) : ℕ := (emb (rotIdx t) + m - base) % m
  have hf_lt (t : Fin 7) : f t < m := Nat.mod_lt _ hm_pos
  have hf0 : f 0 = 0 := by
    dsimp [f, base]
    have : emb (rotIdx 0) + m - emb (rotIdx 0) = m := by omega
    rw [this, Nat.mod_self]
  have hf_step (t : Fin 7) (ht : t.val < 6) :
      f ⟨t.val + 1, by omega⟩ = f t + gap (rotIdx t) := by
    have hshift (x : ℕ) (hx : x < m) :
        (x + m - base) % m = if base ≤ x then x - base else x + m - base := by
      split_ifs with hle
      · have : x + m - base = (x - base) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    let u := rotIdx t
    let v := rotIdx ⟨t.val + 1, by omega⟩
    have hu_ne : u ≠ kmax := by
      intro h; have hv := congrArg Fin.val h; dsimp [u, rotIdx] at hv
      have := kmax.isLt; omega
    have hfu : f t = if base ≤ emb u then emb u - base else emb u + m - base :=
      hshift (emb u) (he_lt u)
    have hfv : f ⟨t.val + 1, by omega⟩ = if base ≤ emb v then emb v - base else emb v + m - base :=
      hshift (emb v) (he_lt v)
    rw [hfu, hfv]
    by_cases hu6 : u.val < 6
    · have hv_eq : v = ⟨u.val + 1, by omega⟩ := by
        ext; dsimp [u, v, rotIdx] at hu6 ⊢; have := kmax.isLt; omega
      have hgap_u : gap u = emb v - emb u := by
        dsimp [gap]; rw [dif_pos hu6, ← hv_eq]
      have huv_lt : emb u < emb v := he_mono (by rw [hv_eq]; exact Fin.lt_def.mpr (by dsimp; omega))
      have hno_cross : ¬ (emb u < base ∧ base ≤ emb v) := by
        rintro ⟨h1, h2⟩
        have hlt1 : u < rotIdx 0 := emb.strictMono.lt_iff_lt.mp h1
        have hle2 : rotIdx 0 ≤ v := emb.strictMono.le_iff_le.mp h2
        have hv1 : (rotIdx 0).val = (kmax.val + 1) % 7 := by dsimp [rotIdx]
        have hu_lt := Fin.lt_def.mp hlt1
        have hv_le := Fin.le_def.mp hle2
        have hv_val : v.val = u.val + 1 := congrArg Fin.val hv_eq
        have hklt := kmax.isLt
        have hu_ne' : u.val ≠ kmax.val := fun h => hu_ne (Fin.ext h)
        omega
      rw [hgap_u]
      split_ifs <;> omega
    · have hu_eq6 : u = 6 := Fin.ext (by have := u.isLt; omega)
      have hv_eq0 : v = 0 := by
        ext; dsimp [u, v, rotIdx] at hu_eq6 ⊢
        have hu6' : (kmax.val + 1 + t.val) % 7 = 6 := congrArg Fin.val hu_eq6
        have := kmax.isLt; omega
      have hgap_u : gap u = emb 0 + m - emb 6 := by
        dsimp [gap]; rw [dif_neg hu6]
      have hk_lt6 : kmax.val < 6 := by
        have : u.val ≠ kmax.val := fun h => hu_ne (Fin.ext h)
        have := kmax.isLt; omega
      have hrot0_pos : 0 < (rotIdx 0).val := by
        dsimp [rotIdx]; omega
      have hb_gt0 : emb 0 < base := he_mono (Fin.lt_def.mpr hrot0_pos)
      have hb_le6 : base ≤ emb 6 := emb.monotone (Fin.le_def.mpr (by have := (rotIdx 0).isLt; omega))
      rw [hgap_u, hu_eq6, hv_eq0, if_neg (by omega), if_pos hb_le6]
      have := he_lt 6
      omega
  have hf6 : f 6 = m - Gval := by
    have hs0 : f 1 = f 0 + gap (rotIdx 0) := hf_step 0 (by decide)
    have hs1 : f 2 = f 1 + gap (rotIdx 1) := hf_step 1 (by decide)
    have hs2 : f 3 = f 2 + gap (rotIdx 2) := hf_step 2 (by decide)
    have hs3 : f 4 = f 3 + gap (rotIdx 3) := hf_step 3 (by decide)
    have hs4 : f 5 = f 4 + gap (rotIdx 4) := hf_step 4 (by decide)
    have hs5 : f 6 = f 5 + gap (rotIdx 5) := hf_step 5 (by decide)
    have hsum_rot : ∑ t : Fin 7, gap (rotIdx t) = m := by
      have : ∑ t : Fin 7, gap (πRot t) = ∑ k : Fin 7, gap k := Equiv.sum_comp πRot gap
      simpa [πRot] using this.trans hgap_sum
    rw [Fin.sum_univ_seven] at hsum_rot
    have hrot6 : rotIdx 6 = kmax := by
      ext; dsimp [rotIdx]; have := kmax.isLt; omega
    have hg6 : gap (rotIdx 6) = Gval := by rw [hrot6]
    omega
  have hchain : gapChain Gval 0 [f 1, f 2, f 3, f 4, f 5] (m - Gval) := by
    have hs0 : f 1 = f 0 + gap (rotIdx 0) := hf_step 0 (by decide)
    have hs1 : f 2 = f 1 + gap (rotIdx 1) := hf_step 1 (by decide)
    have hs2 : f 3 = f 2 + gap (rotIdx 2) := hf_step 2 (by decide)
    have hs3 : f 4 = f 3 + gap (rotIdx 3) := hf_step 3 (by decide)
    have hs4 : f 5 = f 4 + gap (rotIdx 4) := hf_step 4 (by decide)
    have hs5 : f 6 = f 5 + gap (rotIdx 5) := hf_step 5 (by decide)
    have hp0 := hgap_pos (rotIdx 0); have hl0 := hG_le (rotIdx 0)
    have hp1 := hgap_pos (rotIdx 1); have hl1 := hG_le (rotIdx 1)
    have hp2 := hgap_pos (rotIdx 2); have hl2 := hG_le (rotIdx 2)
    have hp3 := hgap_pos (rotIdx 3); have hl3 := hG_le (rotIdx 3)
    have hp4 := hgap_pos (rotIdx 4); have hl4 := hG_le (rotIdx 4)
    have hp5 := hgap_pos (rotIdx 5); have hl5 := hG_le (rotIdx 5)
    simp only [gapChain]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  -- Build the permutation ordPerm mapping list positions [f 5, f 4, f 3, f 2, f 1, f 6, f 0] to Fin 7
  let ordPerm : Equiv.Perm (Fin 7) :=
    perm7OfPair (fn7 5 4 3 2 1 6 0) (fn7 6 4 3 2 1 0 5) (by decide) (by decide)
  let L : List ℕ := [f 5, f 4, f 3, f 2, f 1, m - Gval, 0]
  have hL_eq : L = [f 1, f 2, f 3, f 4, f 5].reverse ++ [m - Gval, 0] := rfl
  have hL_get (k : Fin 7) : L[k.val]'(by simp [L]) = f (ordPerm k) := by
    fin_cases k <;> simp [L, ordPerm, perm7OfPair, fn7, hf0, hf6]
  -- Pair collision count of f (ordPerm k) equals pair collision count of a (πSort (πRot (ordPerm k)))
  have hcol_rot (i j : Fin 7) :
      colE ((f i + m - f j) % m) = col7Count p (r (πSort (πRot i))).val (r (πSort (πRot j))).val := by
    rw [hcolE_pair (f i) (f j) (hf_lt i) (hf_lt j)]
    have harg : (f i + m - f j) % m = (emb (rotIdx i) + m - emb (rotIdx j)) % m := by
      have hi := he_lt (rotIdx i); have hj := he_lt (rotIdx j)
      have h1 : (emb (rotIdx i) + m - base) % m + m - (emb (rotIdx j) + m - base) % m ≡
          emb (rotIdx i) + m - emb (rotIdx j) [MOD m] := by
        -- prove directly via cases on <= base
        by_cases hbi : base ≤ emb (rotIdx i) <;> by_cases hbj : base ≤ emb (rotIdx j)
        · have e1 : (emb (rotIdx i) + m - base) % m = emb (rotIdx i) - base := by
            have : emb (rotIdx i) + m - base = (emb (rotIdx i) - base) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (emb (rotIdx j) + m - base) % m = emb (rotIdx j) - base := by
            have : emb (rotIdx j) + m - base = (emb (rotIdx j) - base) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e1, e2]
          have : emb (rotIdx i) - base + m - (emb (rotIdx j) - base) = emb (rotIdx i) + m - emb (rotIdx j) := by omega
          rw [this]
        · have e1 : (emb (rotIdx i) + m - base) % m = emb (rotIdx i) - base := by
            have : emb (rotIdx i) + m - base = (emb (rotIdx i) - base) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (emb (rotIdx j) + m - base) % m = emb (rotIdx j) + m - base :=
            Nat.mod_eq_of_lt (by omega)
          rw [e1, e2]
          have hsub : emb (rotIdx i) + m - emb (rotIdx j) =
              (emb (rotIdx i) - base + m - (emb (rotIdx j) + m - base)) + m := by omega
          rw [hsub, Nat.ModEq, Nat.add_mod_right]
        · have e1 : (emb (rotIdx i) + m - base) % m = emb (rotIdx i) + m - base :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (emb (rotIdx j) + m - base) % m = emb (rotIdx j) - base := by
            have : emb (rotIdx j) + m - base = (emb (rotIdx j) - base) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e1, e2]
          have hsub : emb (rotIdx i) + m - base + m - (emb (rotIdx j) - base) =
              (emb (rotIdx i) + m - emb (rotIdx j)) + m := by omega
          rw [hsub, Nat.ModEq, Nat.add_mod_right]
        · have e1 : (emb (rotIdx i) + m - base) % m = emb (rotIdx i) + m - base :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (emb (rotIdx j) + m - base) % m = emb (rotIdx j) + m - base :=
            Nat.mod_eq_of_lt (by omega)
          rw [e1, e2]
          have : emb (rotIdx i) + m - base + m - (emb (rotIdx j) + m - base) =
              emb (rotIdx i) + m - emb (rotIdx j) := by omega
          rw [this]
      exact h1
    rw [← hcolE_pair (f i) (f j) (hf_lt i) (hf_lt j), harg,
      hcolE_pair (emb (rotIdx i)) (emb (rotIdx j)) (he_lt _) (he_lt _)]
    have hr1 : powT (emb (rotIdx i)) = (r (πSort (πRot i))).val := by
      change powT (emb (rotIdx i)) = (r (idxOf (rotIdx i))).val
      rw [← hlg_idxOf, hpow_lg]
    have hr2 : powT (emb (rotIdx j)) = (r (πSort (πRot j))).val := by
      change powT (emb (rotIdx j)) = (r (idxOf (rotIdx j))).val
      rw [← hlg_idxOf, hpow_lg]
    rw [hr1, hr2]
  have hpairSum_eq : pairSumE m colE L = ∑ q ∈ incPairs, (slots q).card := by
    let πAll : Equiv.Perm (Fin 7) := ordPerm.trans (πRot.trans πSort)
    have hperm_sum := sum_incPairs7_perm (fun i j => col7Count p (r i).val (r j).val)
      (fun i j => col7Count_symm p _ _) πAll
    have htot_eq : ∑ q ∈ incPairs, (slots q).card =
        ∑ q ∈ incPairs, col7Count p (r q.1).val (r q.2).val :=
      sum_congr rfl fun q _ => hslot_card q.1 q.2
    rw [htot_eq, ← hperm_sum, sum_incPairs7 (fun u v => col7Count p (r (πAll u)).val (r (πAll v)).val)]
    have hterm (u v : Fin 7) :
        col7Count p (r (πAll u)).val (r (πAll v)).val =
        colE ((f (ordPerm u) + m - f (ordPerm v)) % m) :=
      (hcol_rot (ordPerm u) (ordPerm v)).symm
    simp only [hterm, L, pairSumE, addColE, ordPerm, perm7OfPair, fn7, Equiv.coe_fn_mk, hf0, hf6]
    omega
  have hchk_list : checkList7 p (L.map powT) = true := by
    rw [hL_eq]
    exact checkGapLoop_sound p m Gval (m - Gval) maxW hm_pos powT colE
      (fun k hk => hcolE_max ⟨k, hk⟩) 5 0 [m - Gval, 0] (pairSumE m colE [m - Gval, 0])
      rfl rfl (hcert Gval hG_lt he6_ge6 (by omega))
      [f 1, f 2, f 3, f 4, f 5] rfl hchain (by rw [← hL_eq, hpairSum_eq]; exact hge42)
  obtain ⟨σ, hσ⟩ := checkList7_sound p (L.map powT) (by simp [L]) hchk_list
  let πAll : Equiv.Perm (Fin 7) := ordPerm.trans (πRot.trans πSort)
  refine ⟨σ.trans πAll, ?_⟩
  intro i j hij
  apply hσ i j
  have hget_map (k : Fin 7) :
      ((L.map powT)[k.val]'(by simp [L])) = powT (f (ordPerm k)) := by
    rw [List.getElem_map, hL_get]
  rw [hget_map (σ i), hget_map (σ j)]
  have hpow_shift (k : Fin 7) :
      (powT base * powT (f k)) % p = (r (πSort (πRot k))).val := by
    have := hpow_mul ⟨base, hbase_lt⟩ ⟨f k, hf_lt k⟩
    have harg : (base + f k) % m = emb (rotIdx k) := by
      have hk := he_lt (rotIdx k)
      dsimp only [f]
      rw [Nat.add_mod_mod]
      have h1 : base + (emb (rotIdx k) + m - base) = emb (rotIdx k) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [harg] at this
    have hrk : powT (emb (rotIdx k)) = (r (πSort (πRot k))).val := by
      change powT (emb (rotIdx k)) = (r (idxOf (rotIdx k))).val
      rw [← hlg_idxOf, hpow_lg]
    exact this.trans hrk
  have hu := hpow_inv ⟨base, hbase_lt⟩
  rw [← mul_unit_mod_iff hu]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mod_mul_mod (powT base * _),
    ← Nat.mod_mul_mod (powT base * _), hpow_shift (ordPerm (σ i)), hpow_shift (ordPerm (σ j))]
  change a (πAll (σ i)) ^ (i.val + 1) = a (πAll (σ j)) ^ (j.val + 1) at hij
  rw [← hrep (πAll (σ i)), ← hrep (πAll (σ j)), ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hord] at hij
  exact hij

private theorem prim_tables_11 :
    (∀ x : Fin 11, 0 < x.val → logTab11 x.val < 10 ∧ powTab11 (logTab11 x.val) = x.val) ∧
    (∀ a b : Fin 10, (powTab11 a.val * powTab11 b.val) % 11 = powTab11 ((a.val + b.val) % 10)) ∧
    (∀ b : Fin 10, (powTab11 b.val * powTab11 ((10 - b.val) % 10)) % 11 = 1) ∧
    (∀ k : Fin 10, colExpTab11 k.val = col7Count 11 1 (powTab11 k.val)) ∧
    (∀ k : Fin 10, colExpTab11 k.val ≤ 5) := by decide +kernel

private theorem prim_tables_13 :
    (∀ x : Fin 13, 0 < x.val → logTab13 x.val < 12 ∧ powTab13 (logTab13 x.val) = x.val) ∧
    (∀ a b : Fin 12, (powTab13 a.val * powTab13 b.val) % 13 = powTab13 ((a.val + b.val) % 12)) ∧
    (∀ b : Fin 12, (powTab13 b.val * powTab13 ((12 - b.val) % 12)) % 13 = 1) ∧
    (∀ k : Fin 12, colExpTab13 k.val = col7Count 13 1 (powTab13 k.val)) ∧
    (∀ k : Fin 12, colExpTab13 k.val ≤ 4) := by decide +kernel

private theorem prim_tables_17 :
    (∀ x : Fin 17, 0 < x.val → logTab17 x.val < 16 ∧ powTab17 (logTab17 x.val) = x.val) ∧
    (∀ a b : Fin 16, (powTab17 a.val * powTab17 b.val) % 17 = powTab17 ((a.val + b.val) % 16)) ∧
    (∀ b : Fin 16, (powTab17 b.val * powTab17 ((16 - b.val) % 16)) % 17 = 1) ∧
    (∀ k : Fin 16, colExpTab17 k.val = col7Count 17 1 (powTab17 k.val)) ∧
    (∀ k : Fin 16, colExpTab17 k.val ≤ 4) := by decide +kernel

private theorem prim_tables_19 :
    (∀ x : Fin 19, 0 < x.val → logTab19 x.val < 18 ∧ powTab19 (logTab19 x.val) = x.val) ∧
    (∀ a b : Fin 18, (powTab19 a.val * powTab19 b.val) % 19 = powTab19 ((a.val + b.val) % 18)) ∧
    (∀ b : Fin 18, (powTab19 b.val * powTab19 ((18 - b.val) % 18)) % 19 = 1) ∧
    (∀ k : Fin 18, colExpTab19 k.val = col7Count 19 1 (powTab19 k.val)) ∧
    (∀ k : Fin 18, colExpTab19 k.val ≤ 3) := by decide +kernel

private theorem prim_tables_23 :
    (∀ x : Fin 23, 0 < x.val → logTab23 x.val < 22 ∧ powTab23 (logTab23 x.val) = x.val) ∧
    (∀ a b : Fin 22, (powTab23 a.val * powTab23 b.val) % 23 = powTab23 ((a.val + b.val) % 22)) ∧
    (∀ b : Fin 22, (powTab23 b.val * powTab23 ((22 - b.val) % 22)) % 23 = 1) ∧
    (∀ k : Fin 22, colExpTab23 k.val = col7Count 23 1 (powTab23 k.val)) ∧
    (∀ k : Fin 22, colExpTab23 k.val ≤ 3) := by decide +kernel

private theorem prim_tables_29 :
    (∀ x : Fin 29, 0 < x.val → logTab29 x.val < 28 ∧ powTab29 (logTab29 x.val) = x.val) ∧
    (∀ a b : Fin 28, (powTab29 a.val * powTab29 b.val) % 29 = powTab29 ((a.val + b.val) % 28)) ∧
    (∀ b : Fin 28, (powTab29 b.val * powTab29 ((28 - b.val) % 28)) % 29 = 1) ∧
    (∀ k : Fin 28, colExpTab29 k.val = col7Count 29 1 (powTab29 k.val)) ∧
    (∀ k : Fin 28, colExpTab29 k.val ≤ 3) := by decide +kernel

private theorem prim_cert_11 : checkPrimeGapRange 11 10 5 powTab11 colExpTab11 2 3 = true := by
  decide +kernel

private theorem prim_cert_13 : checkPrimeGapRange 13 12 4 powTab13 colExpTab13 2 5 = true := by
  decide +kernel

private theorem prim_cert_17 : checkPrimeGapRange 17 16 4 powTab17 colExpTab17 3 8 = true := by
  decide +kernel

private theorem prim_cert_19 : checkPrimeGapRange 19 18 3 powTab19 colExpTab19 3 10 = true := by
  decide +kernel

private theorem prim_cert_23 : checkPrimeGapRange 23 22 3 powTab23 colExpTab23 4 13 = true := by
  decide +kernel

private theorem prim_cert_29a : checkPrimeGapRange 29 28 3 powTab29 colExpTab29 4 5 = true := by
  decide +kernel

private theorem prim_cert_29b : checkPrimeGapRange 29 28 3 powTab29 colExpTab29 9 3 = true := by
  decide +kernel

private theorem prim_cert_29c : checkPrimeGapRange 29 28 3 powTab29 colExpTab29 12 11 = true := by
  decide +kernel

private theorem gap_range_extract {p m maxW gLo gCount : ℕ} {powT colE : ℕ → ℕ}
    (hcert : checkPrimeGapRange p m maxW powT colE gLo gCount = true)
    {G : ℕ} (h1 : gLo ≤ G) (h2 : G < gLo + gCount) (h3 : 6 ≤ m - G) (h4 : m - G ≤ 6 * G) :
    checkGapLoop p m G (m - G) maxW powT colE 5 0 [m - G, 0] (pairSumE m colE [m - G, 0]) = true := by
  have h := checkRangeFrom_sound gLo gCount _ hcert G h1 h2
  dsimp only at h
  have hf : (decide (m - G < 6) || decide (6 * G < m - G)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hf] at h
  exact h

/- Part 4b: Degree-split DFS for `d ∈ {31, 37, 41, 43, 47}` -/

-- d = 31
private def cands31 : List ℕ := [2, 16, 3, 5, 6, 7, 9, 11, 17, 18, 19, 21, 23, 25, 26, 27, 4, 8, 12, 13, 14, 20, 22, 24, 10, 15, 28, 29, 30]
private def invTab31 (k : ℕ) : ℕ := (if k ≤ 15 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else (if k ≤ 2 then 16 else 21)) else (if k ≤ 5 then (if k ≤ 4 then 8 else 25) else (if k ≤ 6 then 26 else 9))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 4 else 7) else (if k ≤ 10 then 28 else 17)) else (if k ≤ 13 then (if k ≤ 12 then 13 else 12) else (if k ≤ 14 then 20 else 29)))) else (if k ≤ 23 then (if k ≤ 19 then (if k ≤ 17 then (if k ≤ 16 then 2 else 11) else (if k ≤ 18 then 19 else 18)) else (if k ≤ 21 then (if k ≤ 20 then 14 else 3) else (if k ≤ 22 then 24 else 27))) else (if k ≤ 27 then (if k ≤ 25 then (if k ≤ 24 then 22 else 5) else (if k ≤ 26 then 6 else 23)) else (if k ≤ 29 then (if k ≤ 28 then 10 else 15) else 30))))
private def col1Tab31 (k : ℕ) : ℕ := (if k ≤ 15 then (if k ≤ 7 then (if k ≤ 3 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else (if k ≤ 2 then 3 else 2)) else (if k ≤ 5 then (if k ≤ 4 then 1 else 2) else (if k ≤ 6 then 2 else 2))) else (if k ≤ 11 then (if k ≤ 9 then (if k ≤ 8 then 1 else 2) else (if k ≤ 10 then 0 else 2)) else (if k ≤ 13 then (if k ≤ 12 then 1 else 1) else (if k ≤ 14 then 1 else 0)))) else (if k ≤ 23 then (if k ≤ 19 then (if k ≤ 17 then (if k ≤ 16 then 3 else 2) else (if k ≤ 18 then 2 else 2)) else (if k ≤ 21 then (if k ≤ 20 then 1 else 2) else (if k ≤ 22 then 1 else 2))) else (if k ≤ 27 then (if k ≤ 25 then (if k ≤ 24 then 1 else 2) else (if k ≤ 26 then 2 else 2)) else (if k ≤ 29 then (if k ≤ 28 then 0 else 0) else 0))))
-- d = 37
private def cands37 : List ℕ := [2, 19, 3, 6, 7, 11, 13, 16, 20, 22, 25, 27, 31, 32, 4, 5, 8, 10, 14, 15, 21, 23, 26, 28, 29, 30, 9, 12, 17, 18, 24, 33, 34, 35, 36]
private def invTab37 (k : ℕ) : ℕ := (if k ≤ 18 then (if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 19) else (if k ≤ 3 then 25 else 28)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 15 else 31) else 16) else (if k ≤ 8 then 14 else 33))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 26 else 27) else 34) else (if k ≤ 13 then 20 else 8)) else (if k ≤ 16 then (if k ≤ 15 then 5 else 7) else (if k ≤ 17 then 24 else 35)))) else (if k ≤ 27 then (if k ≤ 23 then (if k ≤ 21 then (if k ≤ 20 then (if k ≤ 19 then 2 else 13) else 30) else (if k ≤ 22 then 32 else 29)) else (if k ≤ 25 then (if k ≤ 24 then 17 else 3) else (if k ≤ 26 then 10 else 11))) else (if k ≤ 32 then (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 4 else 23) else 21) else (if k ≤ 31 then 6 else 22)) else (if k ≤ 34 then (if k ≤ 33 then 9 else 12) else (if k ≤ 35 then 18 else 36)))))
private def col1Tab37 (k : ℕ) : ℕ := (if k ≤ 18 then (if k ≤ 9 then (if k ≤ 4 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 3 then 2 else 1)) else (if k ≤ 7 then (if k ≤ 6 then (if k ≤ 5 then 1 else 2) else 2) else (if k ≤ 8 then 1 else 0))) else (if k ≤ 14 then (if k ≤ 12 then (if k ≤ 11 then (if k ≤ 10 then 1 else 2) else 0) else (if k ≤ 13 then 2 else 1)) else (if k ≤ 16 then (if k ≤ 15 then 1 else 2) else (if k ≤ 17 then 0 else 0)))) else (if k ≤ 27 then (if k ≤ 23 then (if k ≤ 21 then (if k ≤ 20 then (if k ≤ 19 then 3 else 2) else 1) else (if k ≤ 22 then 2 else 1)) else (if k ≤ 25 then (if k ≤ 24 then 0 else 2) else (if k ≤ 26 then 1 else 2))) else (if k ≤ 32 then (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 1 else 1) else 1) else (if k ≤ 31 then 2 else 2)) else (if k ≤ 34 then (if k ≤ 33 then 0 else 0) else (if k ≤ 35 then 0 else 0)))))
-- d = 41
private def cands41 : List ℕ := [2, 21, 3, 6, 7, 12, 14, 22, 24, 28, 4, 5, 8, 9, 11, 15, 16, 17, 18, 23, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 10, 13, 19, 20, 27, 37, 38, 39, 40]
private def invTab41 (k : ℕ) : ℕ := (if k ≤ 20 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 21) else (if k ≤ 4 then (if k ≤ 3 then 14 else 31) else 33)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 7 else 6) else 36) else (if k ≤ 9 then 32 else 37))) else (if k ≤ 15 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 15 else 24) else 19) else (if k ≤ 14 then 3 else 11)) else (if k ≤ 18 then (if k ≤ 17 then (if k ≤ 16 then 18 else 29) else 16) else (if k ≤ 19 then 13 else 39)))) else (if k ≤ 30 then (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then (if k ≤ 21 then 2 else 28) else 25) else (if k ≤ 24 then 12 else 23)) else (if k ≤ 28 then (if k ≤ 27 then (if k ≤ 26 then 30 else 38) else 22) else (if k ≤ 29 then 17 else 26))) else (if k ≤ 35 then (if k ≤ 33 then (if k ≤ 32 then (if k ≤ 31 then 4 else 9) else 5) else (if k ≤ 34 then 35 else 34)) else (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 8 else 10) else 27) else (if k ≤ 39 then 20 else 40)))))
private def col1Tab41 (k : ℕ) : ℕ := (if k ≤ 20 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 2 else 2) else 1) else (if k ≤ 9 then 1 else 0))) else (if k ≤ 15 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 1 else 2) else 0) else (if k ≤ 14 then 2 else 1)) else (if k ≤ 18 then (if k ≤ 17 then (if k ≤ 16 then 1 else 1) else 1) else (if k ≤ 19 then 0 else 0)))) else (if k ≤ 30 then (if k ≤ 25 then (if k ≤ 23 then (if k ≤ 22 then (if k ≤ 21 then 3 else 2) else 1) else (if k ≤ 24 then 2 else 1)) else (if k ≤ 28 then (if k ≤ 27 then (if k ≤ 26 then 1 else 0) else 2) else (if k ≤ 29 then 1 else 1))) else (if k ≤ 35 then (if k ≤ 33 then (if k ≤ 32 then (if k ≤ 31 then 1 else 1) else 1) else (if k ≤ 34 then 1 else 1)) else (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 1 else 0) else 0) else (if k ≤ 39 then 0 else 0)))))
-- d = 43
private def cands43 : List ℕ := [2, 22, 3, 7, 15, 23, 25, 29, 31, 37, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 18, 19, 24, 26, 27, 30, 33, 34, 35, 36, 14, 17, 20, 21, 28, 32, 38, 39, 40, 41, 42]
private def invTab43 (k : ℕ) : ℕ := (if k ≤ 21 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 22) else (if k ≤ 4 then (if k ≤ 3 then 29 else 11) else 26)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 36 else 37) else 27) else (if k ≤ 9 then 24 else 13))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 4 else 18) else 10) else (if k ≤ 15 then (if k ≤ 14 then 40 else 23) else 35)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 38 else 12) else 34) else (if k ≤ 20 then 28 else 41)))) else (if k ≤ 32 then (if k ≤ 27 then (if k ≤ 24 then (if k ≤ 23 then (if k ≤ 22 then 2 else 15) else 9) else (if k ≤ 26 then (if k ≤ 25 then 31 else 5) else 8)) else (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 20 else 3) else 33) else (if k ≤ 31 then 25 else 39))) else (if k ≤ 37 then (if k ≤ 35 then (if k ≤ 34 then (if k ≤ 33 then 30 else 19) else 16) else (if k ≤ 36 then 6 else 7)) else (if k ≤ 40 then (if k ≤ 39 then (if k ≤ 38 then 17 else 32) else 14) else (if k ≤ 41 then 21 else 42)))))
private def col1Tab43 (k : ℕ) : ℕ := (if k ≤ 21 then (if k ≤ 10 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 1 else 2) else 1) else (if k ≤ 9 then 1 else 1))) else (if k ≤ 16 then (if k ≤ 13 then (if k ≤ 12 then (if k ≤ 11 then 1 else 1) else 1) else (if k ≤ 15 then (if k ≤ 14 then 0 else 2) else 1)) else (if k ≤ 19 then (if k ≤ 18 then (if k ≤ 17 then 0 else 1) else 1) else (if k ≤ 20 then 0 else 0)))) else (if k ≤ 32 then (if k ≤ 27 then (if k ≤ 24 then (if k ≤ 23 then (if k ≤ 22 then 3 else 2) else 1) else (if k ≤ 26 then (if k ≤ 25 then 2 else 1) else 1)) else (if k ≤ 30 then (if k ≤ 29 then (if k ≤ 28 then 0 else 2) else 1) else (if k ≤ 31 then 2 else 0))) else (if k ≤ 37 then (if k ≤ 35 then (if k ≤ 34 then (if k ≤ 33 then 1 else 1) else 1) else (if k ≤ 36 then 1 else 2)) else (if k ≤ 40 then (if k ≤ 39 then (if k ≤ 38 then 0 else 0) else 0) else (if k ≤ 41 then 0 else 0)))))
-- d = 47
private def cands47 : List ℕ := [2, 24, 3, 7, 16, 25, 27, 32, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 26, 29, 33, 34, 36, 37, 38, 39, 40, 41, 11, 15, 22, 23, 28, 30, 31, 35, 42, 43, 44, 45, 46]
private def invTab47 (k : ℕ) : ℕ := (if k ≤ 23 then (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 1) else 24) else (if k ≤ 4 then (if k ≤ 3 then 16 else 12) else 19)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 8 else 27) else 6) else (if k ≤ 10 then (if k ≤ 9 then 21 else 33) else 30))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 4 else 29) else 37) else (if k ≤ 16 then (if k ≤ 15 then 22 else 3) else 36)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 34 else 5) else 40) else (if k ≤ 22 then (if k ≤ 21 then 9 else 15) else 45)))) else (if k ≤ 35 then (if k ≤ 29 then (if k ≤ 26 then (if k ≤ 25 then (if k ≤ 24 then 2 else 32) else 38) else (if k ≤ 28 then (if k ≤ 27 then 7 else 42) else 13)) else (if k ≤ 32 then (if k ≤ 31 then (if k ≤ 30 then 11 else 44) else 25) else (if k ≤ 34 then (if k ≤ 33 then 10 else 18) else 43))) else (if k ≤ 41 then (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 17 else 14) else 26) else (if k ≤ 40 then (if k ≤ 39 then 41 else 20) else 39)) else (if k ≤ 44 then (if k ≤ 43 then (if k ≤ 42 then 28 else 35) else 31) else (if k ≤ 45 then 23 else 46)))))
private def col1Tab47 (k : ℕ) : ℕ := (if k ≤ 23 then (if k ≤ 11 then (if k ≤ 5 then (if k ≤ 2 then (if k ≤ 1 then (if k ≤ 0 then 0 else 0) else 3) else (if k ≤ 4 then (if k ≤ 3 then 2 else 1) else 1)) else (if k ≤ 8 then (if k ≤ 7 then (if k ≤ 6 then 1 else 2) else 1) else (if k ≤ 10 then (if k ≤ 9 then 1 else 1) else 0))) else (if k ≤ 17 then (if k ≤ 14 then (if k ≤ 13 then (if k ≤ 12 then 1 else 1) else 1) else (if k ≤ 16 then (if k ≤ 15 then 0 else 2) else 1)) else (if k ≤ 20 then (if k ≤ 19 then (if k ≤ 18 then 1 else 1) else 1) else (if k ≤ 22 then (if k ≤ 21 then 1 else 0) else 0)))) else (if k ≤ 35 then (if k ≤ 29 then (if k ≤ 26 then (if k ≤ 25 then (if k ≤ 24 then 3 else 2) else 1) else (if k ≤ 28 then (if k ≤ 27 then 2 else 0) else 1)) else (if k ≤ 32 then (if k ≤ 31 then (if k ≤ 30 then 0 else 0) else 2) else (if k ≤ 34 then (if k ≤ 33 then 1 else 1) else 0))) else (if k ≤ 41 then (if k ≤ 38 then (if k ≤ 37 then (if k ≤ 36 then 1 else 1) else 1) else (if k ≤ 40 then (if k ≤ 39 then 1 else 1) else 1)) else (if k ≤ 44 then (if k ≤ 43 then (if k ≤ 42 then 0 else 0) else 0) else (if k ≤ 45 then 0 else 0)))))

private def colD (d : ℕ) (invT col1T : ℕ → ℕ) (a b : ℕ) : ℕ :=
  col1T ((b * invT a) % d)

private def addColAndW3 (d : ℕ) (invT col1T : ℕ → ℕ) (x : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | y :: ys =>
      let w := colD d invT col1T y x
      let r := addColAndW3 d invT col1T x ys
      (w + r.1, (if w == 3 then 1 else 0) + r.2)

private def pairSumD (d : ℕ) (invT col1T : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (addColAndW3 d invT col1T x xs).1 + pairSumD d invT col1T xs

private def w3SumD (d : ℕ) (invT col1T : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (addColAndW3 d invT col1T x xs).2 + w3SumD d invT col1T xs

private def sumCol1 (col1T : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => col1T x + sumCol1 col1T xs

private theorem addColAndW3_bounds (d : ℕ) (hd : 0 < d) (invT col1T : ℕ → ℕ)
    (hle3 : ∀ k < d, col1T k ≤ 3) (x : ℕ) (ys : List ℕ) :
    (addColAndW3 d invT col1T x ys).1 ≤
      2 * ys.length + (addColAndW3 d invT col1T x ys).2 ∧
    (addColAndW3 d invT col1T x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [addColAndW3]
  | cons y ys ih =>
    simp only [addColAndW3, List.length_cons]
    have hw : colD d invT col1T y x ≤ 3 := hle3 _ (Nat.mod_lt _ hd)
    by_cases h3 : colD d invT col1T y x = 3
    · simp only [h3, beq_self_eq_true, ↓reduceIte]; omega
    · have hb : (colD d invT col1T y x == 3) = false := beq_false_of_ne h3
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega

private theorem pairSumD_append_bounds (d : ℕ) (hd : 0 < d) (invT col1T : ℕ → ℕ)
    (hle3 : ∀ k < d, col1T k ≤ 3) (L₁ L₂ : List ℕ) :
    w3SumD d invT col1T L₂ ≤ w3SumD d invT col1T (L₁ ++ L₂) ∧
    w3SumD d invT col1T (L₁ ++ L₂) - w3SumD d invT col1T L₂ ≤
      L₁.length * L₂.length + L₁.length * (L₁.length - 1) / 2 ∧
    pairSumD d invT col1T (L₁ ++ L₂) ≤
      pairSumD d invT col1T L₂ +
      2 * (L₁.length * L₂.length + L₁.length * (L₁.length - 1) / 2) +
      (w3SumD d invT col1T (L₁ ++ L₂) - w3SumD d invT col1T L₂) := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, pairSumD, w3SumD, List.length_cons, Nat.add_sub_cancel]
    obtain ⟨hadd1, hadd2⟩ := addColAndW3_bounds d hd invT col1T hle3 x (xs ++ L₂)
    rw [List.length_append] at hadd1 hadd2
    have htri := tri_step_nat xs.length
    have hmul : (xs.length + 1) * L₂.length = xs.length * L₂.length + L₂.length := by ring
    omega

private theorem sumCol1_le_of_le (col1T : ℕ → ℕ) (c0 : ℕ) (L : List ℕ)
    (hle : ∀ x ∈ L, col1T x ≤ c0) : sumCol1 col1T L ≤ L.length * c0 := by
  induction L with
  | nil => simp [sumCol1]
  | cons x xs ih =>
    simp only [sumCol1, List.length_cons, Nat.add_mul, one_mul]
    have hx := hle x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    omega

private theorem sumCol1_append (col1T : ℕ → ℕ) (L₁ L₂ : List ℕ) :
    sumCol1 col1T (L₁ ++ L₂) = sumCol1 col1T L₁ + sumCol1 col1T L₂ := by
  induction L₁ with
  | nil => simp [sumCol1]
  | cons x xs ih => simp [sumCol1, ih, Nat.add_assoc]

private theorem sumCol1_reverse (col1T : ℕ → ℕ) (L : List ℕ) :
    sumCol1 col1T L.reverse = sumCol1 col1T L := by
  induction L with
  | nil => simp [sumCol1]
  | cons x xs ih => simp [List.reverse_cons, sumCol1_append, sumCol1, ih, Nat.add_comm]

private def checkDeg13DFS (d : ℕ) (invT col1T : ℕ → ℕ) :
    ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, chosen, tot, d1, _ =>
      if d1 < 13 || tot < 42 then true else checkList7 d chosen
  | _ + 1, [], _, _, _, _ => true
  | rem + 1, x :: rest, chosen, tot, d1, w3 =>
      let c0 := col1T x
      if d1 + (rem + 1) * c0 < 13 then true
      else
        let remP := (rem + 1) * (7 - (rem + 1)) + (rem + 1) * rem / 2
        if tot + 2 * remP + min (7 - w3) remP < 42 then true
        else
          let r := addColAndW3 d invT col1T x chosen
          let takeOk :=
            if w3 + r.2 ≤ 7 then
              checkDeg13DFS d invT col1T rem rest (x :: chosen) (tot + r.1) (d1 + c0) (w3 + r.2)
            else true
          takeOk && checkDeg13DFS d invT col1T (rem + 1) rest chosen tot d1 w3

private theorem checkDeg13DFS_sound (d : ℕ) (hd : 0 < d) (invT col1T : ℕ → ℕ)
    (hle3 : ∀ k < d, col1T k ≤ 3) (cs : List ℕ) :
    cs.Pairwise (fun a b => col1T b ≤ col1T a) →
    ∀ (rem : ℕ) (chosen : List ℕ) (tot d1 w3 : ℕ),
      chosen.length + rem = 7 →
      tot = pairSumD d invT col1T chosen →
      d1 = sumCol1 col1T chosen →
      w3 = w3SumD d invT col1T chosen →
      checkDeg13DFS d invT col1T rem cs chosen tot d1 w3 = true →
      ∀ (S : List ℕ),
        S.Sublist cs →
        S.length = rem →
        13 ≤ sumCol1 col1T (S.reverse ++ chosen) →
        42 ≤ pairSumD d invT col1T (S.reverse ++ chosen) →
        w3SumD d invT col1T (S.reverse ++ chosen) ≤ 7 →
        checkList7 d (S.reverse ++ chosen) = true := by
  induction cs with
  | nil =>
    intro _ rem chosen tot d1 w3 _ htot hd1 _ hchk S hsub hSlen h13 h42 _
    have hSnil : S = [] := List.sublist_nil.mp hsub
    subst hSnil
    have hrem0 : rem = 0 := by simpa using hSlen.symm
    subst hrem0
    simp only [List.reverse_nil, List.nil_append] at h13 h42 ⊢
    unfold checkDeg13DFS at hchk
    rw [htot, hd1] at hchk
    have hf : (decide (sumCol1 col1T chosen < 13) || decide (pairSumD d invT col1T chosen < 42)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hf] at hchk
    exact hchk
  | cons x rest ih =>
    intro hpw rem chosen tot d1 w3 hlen htot hd1 hw3 hchk S hsub hSlen h13 h42 hw3_7
    cases rem with
    | zero =>
      have hSnil : S = [] := List.eq_nil_of_length_eq_zero hSlen
      subst hSnil
      simp only [List.reverse_nil, List.nil_append] at h13 h42 ⊢
      unfold checkDeg13DFS at hchk
      rw [htot, hd1] at hchk
      have hf : (decide (sumCol1 col1T chosen < 13) || decide (pairSumD d invT col1T chosen < 42)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hf] at hchk
      exact hchk
    | succ rem =>
      obtain ⟨hx_ge, hpw_rest⟩ := List.pairwise_cons.mp hpw
      unfold checkDeg13DFS at hchk
      dsimp only at hchk
      by_cases hpr1 : d1 + (rem + 1) * col1T x < 13
      · exfalso
        have hle_c0 : ∀ y ∈ S, col1T y ≤ col1T x := fun y hy => by
          rcases List.mem_cons.mp (hsub.subset hy) with rfl | hmem
          · exact le_rfl
          · exact hx_ge y hmem
        have hsc := sumCol1_le_of_le col1T (col1T x) S hle_c0
        rw [hSlen] at hsc
        rw [sumCol1_append, sumCol1_reverse] at h13
        omega
      rw [if_neg hpr1] at hchk
      by_cases hpr2 : tot + 2 * ((rem + 1) * (7 - (rem + 1)) + (rem + 1) * rem / 2) +
          min (7 - w3) ((rem + 1) * (7 - (rem + 1)) + (rem + 1) * rem / 2) < 42
      · exfalso
        obtain ⟨hb1, hb2, hb3⟩ := pairSumD_append_bounds d hd invT col1T hle3 S.reverse chosen
        have hcl : chosen.length = 7 - (rem + 1) := by omega
        rw [List.length_reverse, hSlen, hcl] at hb2 hb3
        simp only [Nat.add_sub_cancel] at hb2 hb3
        have hmin : w3SumD d invT col1T (S.reverse ++ chosen) - w3SumD d invT col1T chosen ≤
            min (7 - w3) ((rem + 1) * (7 - (rem + 1)) + (rem + 1) * rem / 2) :=
          le_min (by omega) hb2
        omega
      rw [if_neg hpr2] at hchk
      simp only [Bool.and_eq_true] at hchk
      cases hsub with
      | cons _ hsub_rest =>
        exact ih hpw_rest (rem + 1) chosen tot d1 w3 hlen htot hd1 hw3 hchk.2 S hsub_rest
          hSlen h13 h42 hw3_7
      | cons_cons _ hsub_rest =>
        rename_i S'
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hSlen
        have hrev : (x :: S').reverse ++ chosen = S'.reverse ++ (x :: chosen) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at h13 h42 hw3_7 ⊢
        have hw3_cur : w3 + (addColAndW3 d invT col1T x chosen).2 =
            w3SumD d invT col1T (x :: chosen) := by
          simp only [w3SumD, hw3]; omega
        have hw3_le : w3 + (addColAndW3 d invT col1T x chosen).2 ≤ 7 := by
          rw [hw3_cur]
          exact (pairSumD_append_bounds d hd invT col1T hle3 S'.reverse (x :: chosen)).1.trans hw3_7
        have htake := hchk.1
        rw [if_pos hw3_le] at htake
        have hlen' : (x :: chosen).length + rem = 7 := by simp only [List.length_cons]; omega
        have htot' : tot + (addColAndW3 d invT col1T x chosen).1 =
            pairSumD d invT col1T (x :: chosen) := by
          simp only [pairSumD, htot]; omega
        have hd1' : d1 + col1T x = sumCol1 col1T (x :: chosen) := by
          simp only [sumCol1, hd1]; omega
        exact ih hpw_rest rem (x :: chosen) (tot + (addColAndW3 d invT col1T x chosen).1)
          (d1 + col1T x) (w3 + (addColAndW3 d invT col1T x chosen).2)
          hlen' htot' hd1' hw3_cur htake S' hsub_rest hSlen h13 h42 hw3_7

private def degIn (d : ℕ) (invT col1T : ℕ → ℕ) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => colD d invT col1T u v + degIn d invT col1T v us

private theorem degIn_append (d : ℕ) (invT col1T : ℕ → ℕ) (v : ℕ) (L₁ L₂ : List ℕ) :
    degIn d invT col1T v (L₁ ++ L₂) = degIn d invT col1T v L₁ + degIn d invT col1T v L₂ := by
  induction L₁ with
  | nil => simp [degIn]
  | cons u us ih => simp [degIn, ih, Nat.add_assoc]

private theorem degIn_reverse (d : ℕ) (invT col1T : ℕ → ℕ) (v : ℕ) (L : List ℕ) :
    degIn d invT col1T v L.reverse = degIn d invT col1T v L := by
  induction L with
  | nil => simp [degIn]
  | cons u us ih => simp [List.reverse_cons, degIn_append, degIn, ih, Nat.add_comm]

private def stepDegs (d : ℕ) (invT col1T : ℕ → ℕ) (x maxMore : ℕ) :
    List (ℕ × ℕ) → Option (List (ℕ × ℕ) × ℕ × ℕ)
  | [] => some ([], 0, 0)
  | (y, dy) :: ys =>
      let w := colD d invT col1T y x
      let ny := dy + w
      if ny > 12 || ny + maxMore < 12 then none
      else
        match stepDegs d invT col1T x maxMore ys with
        | none => none
        | some (nds, dx, add3) => some ((y, ny) :: nds, w + dx, (if w == 3 then 1 else 0) + add3)

private theorem stepDegs_local (d : ℕ) (invT col1T : ℕ → ℕ) (x maxMore : ℕ)
    (ls : List (ℕ × ℕ))
    (hbound : ∀ p ∈ ls,
      p.2 + colD d invT col1T p.1 x ≤ 12 ∧ 12 ≤ p.2 + colD d invT col1T p.1 x + maxMore) :
    ∃ nds,
      stepDegs d invT col1T x maxMore ls =
        some (nds, degIn d invT col1T x (ls.map Prod.fst),
              (addColAndW3 d invT col1T x (ls.map Prod.fst)).2) ∧
      nds.map Prod.fst = ls.map Prod.fst ∧
      ∀ p ∈ nds, ∃ dy, (p.1, dy) ∈ ls ∧ p.2 = dy + colD d invT col1T p.1 x := by
  induction ls with
  | nil => exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | cons q qs ih =>
    rcases q with ⟨y, dy⟩
    obtain ⟨hb1, hb2⟩ := hbound (y, dy) (List.mem_cons_self ..)
    dsimp only at hb1 hb2
    obtain ⟨nds, hs, hm, hmem⟩ := ih (fun p hp => hbound p (List.mem_cons_of_mem _ hp))
    refine ⟨(y, dy + colD d invT col1T y x) :: nds, ?_, ?_, ?_⟩
    · simp only [stepDegs, List.map_cons, degIn, addColAndW3]
      have hf : (decide (dy + colD d invT col1T y x > 12) ||
          decide (dy + colD d invT col1T y x + maxMore < 12)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hs]
    · simp [hm]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨dy, List.mem_cons_self .., rfl⟩
      · obtain ⟨dy', hmp, heqp⟩ := hmem p hp'
        exact ⟨dy', List.mem_cons_of_mem _ hmp, heqp⟩

private def checkReg12DFS (d : ℕ) (invT col1T : ℕ → ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | 0, _, chosenDegs, _, _ =>
      if chosenDegs.all (fun p => p.2 == 12) then checkList7 d (chosenDegs.map Prod.fst) else true
  | _ + 1, [], _, _, _ => true
  | rem + 1, x :: rest, chosenDegs, d1, w3 =>
      let c0 := col1T x
      if d1 + (rem + 1) * c0 < 12 then true
      else
        let maxMore := 2 * rem + min 2 rem
        let takeOk :=
          match stepDegs d invT col1T x maxMore chosenDegs with
          | none => true
          | some (nds, dx, add3) =>
              if dx ≤ 12 && 12 ≤ dx + maxMore && w3 + add3 ≤ 7 then
                checkReg12DFS d invT col1T rem rest ((x, dx) :: nds) (d1 + c0) (w3 + add3)
              else true
        takeOk && checkReg12DFS d invT col1T (rem + 1) rest chosenDegs d1 w3

private theorem checkReg12DFS_sound (d : ℕ) (invT col1T : ℕ → ℕ)
    (hdiag : ∀ v, 0 < v → v < d → colD d invT col1T v v = 0)
    (hsymm : ∀ a b, 0 < a → a < d → 0 < b → b < d → colD d invT col1T a b = colD d invT col1T b a)
    (hdeg_ub : ∀ v (R : List ℕ), 0 < v → v < d → R.Nodup → (∀ u ∈ R, 0 < u ∧ u < d) →
      degIn d invT col1T v R ≤ 2 * R.length + min 2 R.length)
    (cs : List ℕ) :
    cs.Pairwise (fun a b => col1T b ≤ col1T a) →
    (∀ u ∈ cs, 0 < u ∧ u < d) →
    ∀ (rem : ℕ) (chosenDegs : List (ℕ × ℕ)) (d1 w3 : ℕ),
      (∀ u ∈ chosenDegs.map Prod.fst, 0 < u ∧ u < d) →
      (∀ p ∈ chosenDegs, p.2 = degIn d invT col1T p.1 (chosenDegs.map Prod.fst)) →
      d1 = sumCol1 col1T (chosenDegs.map Prod.fst) →
      w3 = w3SumD d invT col1T (chosenDegs.map Prod.fst) →
      checkReg12DFS d invT col1T rem cs chosenDegs d1 w3 = true →
      ∀ (S : List ℕ),
        S.Sublist cs →
        S.Nodup →
        S.length = rem →
        12 ≤ sumCol1 col1T (S.reverse ++ chosenDegs.map Prod.fst) →
        (∀ v ∈ S.reverse ++ chosenDegs.map Prod.fst,
          degIn d invT col1T v (S.reverse ++ chosenDegs.map Prod.fst) = 12) →
        w3SumD d invT col1T (S.reverse ++ chosenDegs.map Prod.fst) ≤ 7 →
        checkList7 d (S.reverse ++ chosenDegs.map Prod.fst) = true := by
  induction cs with
  | nil =>
    intro _ _ rem chosenDegs d1 _ _ hdegs _ _ hchk S hsub _ hSlen _ hall12 _
    have hSnil : S = [] := List.sublist_nil.mp hsub
    subst hSnil
    have hrem0 : rem = 0 := by simpa using hSlen.symm
    subst hrem0
    simp only [List.reverse_nil, List.nil_append] at hall12 ⊢
    unfold checkReg12DFS at hchk
    have hall_true : chosenDegs.all (fun p => p.2 == 12) = true := by
      rw [List.all_eq_true]
      intro p hp
      rw [beq_iff_eq, hdegs p hp]
      exact hall12 p.1 (List.mem_map_of_mem hp)
    rw [hall_true] at hchk
    exact hchk
  | cons x rest ih =>
    intro hpw hcs_pos rem chosenDegs d1 w3 hch_pos hdegs hd1 hw3 hchk S hsub hSnd hSlen h12 hall12 hw3_7
    cases rem with
    | zero =>
      have hSnil : S = [] := List.eq_nil_of_length_eq_zero hSlen
      subst hSnil
      simp only [List.reverse_nil, List.nil_append] at hall12 ⊢
      unfold checkReg12DFS at hchk
      have hall_true : chosenDegs.all (fun p => p.2 == 12) = true := by
        rw [List.all_eq_true]
        intro p hp
        rw [beq_iff_eq, hdegs p hp]
        exact hall12 p.1 (List.mem_map_of_mem hp)
      rw [hall_true] at hchk
      exact hchk
    | succ rem =>
      obtain ⟨hx_ge, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hx_pos := hcs_pos x (List.mem_cons_self ..)
      have hrest_pos : ∀ u ∈ rest, 0 < u ∧ u < d := fun u hu => hcs_pos u (List.mem_cons_of_mem _ hu)
      unfold checkReg12DFS at hchk
      dsimp only at hchk
      split_ifs at hchk with hpr1
      · exfalso
        have hle_c0 : ∀ y ∈ S, col1T y ≤ col1T x := fun y hy => by
          rcases List.mem_cons.mp (hsub.subset hy) with rfl | hmem
          · exact le_rfl
          · exact hx_ge y hmem
        have hsc := sumCol1_le_of_le col1T (col1T x) S hle_c0
        rw [hSlen] at hsc
        rw [sumCol1_append, sumCol1_reverse] at h12
        omega
      · simp only [Bool.and_eq_true] at hchk
        cases hsub with
        | cons _ hsub_rest =>
          exact ih hpw_rest hrest_pos (rem + 1) chosenDegs d1 w3 hch_pos hdegs hd1 hw3 hchk.2
            S hsub_rest hSnd hSlen h12 hall12 hw3_7
        | cons_cons _ hsub_rest =>
          rename_i S'
          obtain ⟨_, hS'nd⟩ := List.nodup_cons.mp hSnd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hSlen
          have hrev : (x :: S').reverse ++ chosenDegs.map Prod.fst =
              S'.reverse ++ (x :: chosenDegs.map Prod.fst) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrev] at h12 hall12 hw3_7 ⊢
          have hS'_pos : ∀ u ∈ S', 0 < u ∧ u < d := fun u hu => hrest_pos u (hsub_rest.subset hu)
          have hbound_p : ∀ p ∈ chosenDegs,
              p.2 + colD d invT col1T p.1 x ≤ 12 ∧
              12 ≤ p.2 + colD d invT col1T p.1 x + (2 * rem + min 2 rem) := by
            intro p hp
            have hp_pos := hch_pos p.1 (List.mem_map_of_mem hp)
            have h12p := hall12 p.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)))
            rw [degIn_append, degIn_reverse, degIn, ← hdegs p hp,
              hsymm x p.1 hx_pos.1 hx_pos.2 hp_pos.1 hp_pos.2] at h12p
            have hub := hdeg_ub p.1 S' hp_pos.1 hp_pos.2 hS'nd hS'_pos
            rw [hSlen] at hub
            omega
          obtain ⟨nds, hstep, hmap, hnds_mem⟩ :=
            stepDegs_local d invT col1T x (2 * rem + min 2 rem) chosenDegs hbound_p
          have hnds_degs : ∀ p ∈ nds, p.2 = degIn d invT col1T p.1 (x :: chosenDegs.map Prod.fst) := by
            intro p hp
            obtain ⟨dy', hmp, heqp⟩ := hnds_mem p hp
            have hp_pos := hch_pos p.1 (List.mem_map.mpr ⟨(p.1, dy'), hmp, rfl⟩)
            have hdp := hdegs (p.1, dy') hmp
            dsimp only at hdp
            simp only [degIn, heqp, hdp, hsymm x p.1 hx_pos.1 hx_pos.2 hp_pos.1 hp_pos.2]; omega
          let dx := degIn d invT col1T x (chosenDegs.map Prod.fst)
          let add3 := (addColAndW3 d invT col1T x (chosenDegs.map Prod.fst)).2
          have h12x := hall12 x (List.mem_append_right _ (List.mem_cons_self ..))
          rw [degIn_append, degIn_reverse, degIn, hdiag x hx_pos.1 hx_pos.2, zero_add] at h12x
          have hubx := hdeg_ub x S' hx_pos.1 hx_pos.2 hS'nd hS'_pos
          rw [hSlen] at hubx
          have hw3_cur : w3 + add3 = w3SumD d invT col1T (x :: chosenDegs.map Prod.fst) := by
            simp only [w3SumD, hw3, add3]; omega
          have hw3_le : w3 + add3 ≤ 7 := by
            rw [hw3_cur]
            have hle_w3 : ∀ L₁ L₂ : List ℕ, w3SumD d invT col1T L₂ ≤ w3SumD d invT col1T (L₁ ++ L₂) := by
              intro L₁ L₂; induction L₁ with
              | nil => simp
              | cons a as iha => simp only [List.cons_append, w3SumD]; omega
            exact (hle_w3 S'.reverse _).trans hw3_7
          have htake := hchk.1
          rw [hstep] at htake
          dsimp only at htake
          have hcond : (decide (dx ≤ 12) = true ∧
              decide (12 ≤ dx + (2 * rem + min 2 rem)) = true) ∧
              decide (w3 + add3 ≤ 7) = true :=
            ⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩
          rw [if_pos hcond] at htake
          have hmap_cons : ((x, dx) :: nds).map Prod.fst = x :: chosenDegs.map Prod.fst := by
            simp [hmap]
          have hpos_cons : ∀ u ∈ ((x, dx) :: nds).map Prod.fst, 0 < u ∧ u < d := by
            rw [hmap_cons]; intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hx_pos
            · exact hch_pos u hu'
          have hdegs_cons : ∀ p ∈ (x, dx) :: nds,
              p.2 = degIn d invT col1T p.1 (((x, dx) :: nds).map Prod.fst) := by
            rw [hmap_cons]; intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [degIn, hdiag x hx_pos.1 hx_pos.2, dx]
            · exact hnds_degs p hp'
          have hd1_cons : d1 + col1T x = sumCol1 col1T (((x, dx) :: nds).map Prod.fst) := by
            rw [hmap_cons]; simp only [sumCol1, hd1]; omega
          have hw3_cons : w3 + add3 = w3SumD d invT col1T (((x, dx) :: nds).map Prod.fst) := by
            rw [hmap_cons]; exact hw3_cur
          rw [← hmap_cons] at h12 hall12 hw3_7 ⊢
          exact ih hpw_rest hrest_pos rem ((x, dx) :: nds) (d1 + col1T x) (w3 + add3)
            hpos_cons hdegs_cons hd1_cons hw3_cons htake S' hsub_rest hS'nd hSlen h12 hall12 hw3_7

set_option maxHeartbeats 600000 in
private theorem exists_perm_seven_deg_core {G : Type*} [CommGroup G] [Finite G]
    (d : ℕ) (hd31 : 31 ≤ d) (cands : List ℕ) (invT col1T : ℕ → ℕ)
    (hinv : ∀ k : Fin d, 0 < k.val → (k.val * invT k.val) % d = 1 ∧ 0 < invT k.val ∧ invT k.val < d)
    (hcol1 : ∀ k : Fin d, 0 < k.val → col1T k.val = col7Count d 1 k.val)
    (hcol1_le3 : ∀ k : Fin d, col1T k.val ≤ 3)
    (hcol1_eq3 : ∀ k : Fin d, 0 < k.val → (col1T k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % d = 1))
    (hcands_mem : ∀ k : Fin d, 1 < k.val → k.val ∈ cands)
    (hcands_pos : ∀ u ∈ cands, 1 < u ∧ u < d)
    (hcands_nodup : cands.Nodup)
    (hcands_sorted : cands.Pairwise (fun a b => col1T b ≤ col1T a))
    (hcertA : checkDeg13DFS d invT col1T 6 cands [1] 0 0 0 = true)
    (hcertB : checkReg12DFS d invT col1T 6 cands [(1, 0)] 0 0 = true)
    (a : Fin 7 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) (hord : orderOf (a 0) = d) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hd_pos : 0 < d := by omega
  have hmem (i : Fin 7) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx; have := orderOf_eq_one_iff.mpr hx; omega
  let slots (q : Fin 7 × Fin 7) : Finset (Fin 7 × Fin 7) :=
    univ.filter fun s => s.1 ≠ s.2 ∧ a q.1 ^ (s.1.val + 1) = a q.2 ^ (s.2.val + 1)
  let incPairs : Finset (Fin 7 × Fin 7) := univ.filter fun q => q.1 < q.2
  by_cases hle41 : ∑ q ∈ incPairs, (slots q).card ≤ 41
  · exact exists_perm_seven_of_sum_le_41 a hle41
  have hge42 : 42 ≤ ∑ q ∈ incPairs, (slots q).card := by omega
  -- Pick a vertex v0 of maximum degree in the collision-count weighted graph
  let degV (u : Fin 7) : ℕ := ∑ v : Fin 7, (slots (u, v)).card
  obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image (univ : Finset (Fin 7)) degV univ_nonempty
  have hslot_diag (u : Fin 7) : (slots (u, u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ ⟨hne, heq⟩
    have hm := pow_eq_pow_iff_modEq.mp heq
    have hord_u : orderOf (a u) = d := by
      have he : orderOf (a u) = orderOf (a 0) := Nat.dvd_antisymm
        (orderOf_dvd_of_mem_zpowers (hmem u))
        (orderOf_dvd_of_mem_zpowers ((hclass u).symm ▸ mem_zpowers (a 0)))
      exact he.trans hord
    rw [hord_u] at hm
    have h1 : s.1.val + 1 < d := by have := s.1.isLt; omega
    have h2 : s.2.val + 1 < d := by have := s.2.isLt; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    exact hne (Fin.ext (by omega))
  have hslot_symm (u v : Fin 7) : (slots (u, v)).card = (slots (v, u)).card := by
    refine Finset.card_bij (fun s _ => (s.2, s.1)) ?_ ?_ ?_
    · intro s hs; have hs' := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _, hs'.1.symm, hs'.2.symm⟩
    · intro s₁ _ s₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro s hs; have hs' := (mem_filter.mp hs).2
      exact ⟨(s.2, s.1), mem_filter.mpr ⟨mem_univ _, hs'.1.symm, hs'.2.symm⟩, rfl⟩
  have hsum_deg : ∑ u : Fin 7, degV u = 2 * ∑ q ∈ incPairs, (slots q).card := by
    have h1 : ∑ u : Fin 7, degV u = ∑ p : Fin 7 × Fin 7, (slots p).card := by
      rw [Fintype.sum_prod_type]
    rw [h1]
    have hpart : (univ : Finset (Fin 7 × Fin 7)) =
        incPairs ∪ (univ.filter fun p => p.2 < p.1) ∪ (univ.filter fun p => p.1 = p.2) := by
      ext p; simp only [incPairs, mem_union, mem_filter, mem_univ, true_and, true_iff]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint incPairs (univ.filter fun p : Fin 7 × Fin 7 => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (incPairs ∪ univ.filter fun p : Fin 7 × Fin 7 => p.2 < p.1)
        (univ.filter fun p : Fin 7 × Fin 7 => p.1 = p.2) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have he := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h | h
      · have := (mem_filter.mp h).2; omega
      · have := (mem_filter.mp h).2; omega
    rw [hpart, sum_union hd2, sum_union hd1]
    have hzero : ∑ p ∈ univ.filter (fun p : Fin 7 × Fin 7 => p.1 = p.2), (slots p).card = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have he : p.1 = p.2 := (mem_filter.mp hp).2
        rcases p with ⟨u, v⟩; dsimp at he; subst he; exact hslot_diag u
    have hgt_eq : ∑ p ∈ univ.filter (fun p : Fin 7 × Fin 7 => p.2 < p.1), (slots p).card =
        ∑ p ∈ incPairs, (slots p).card := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq; exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩, rfl⟩
      · intro p _; exact hslot_symm p.1 p.2
    rw [hzero, hgt_eq, add_zero, two_mul]
  -- Normalize a v0 as the generator of zpowers (a 0)
  have hclass_v0 (i : Fin 7) : zpowers (a i) = zpowers (a v0) := (hclass i).trans (hclass v0).symm
  have hord_v0 : orderOf (a v0) = d := by
    have he : orderOf (a v0) = orderOf (a 0) := Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem v0))
      (orderOf_dvd_of_mem_zpowers ((hclass v0).symm ▸ mem_zpowers (a 0)))
    exact he.trans hord
  let eqZ : Fin d ≃ zpowers (a v0) :=
    (finCongr hord_v0.symm).trans (finEquivZPowers (isOfFinOrder_of_finite (a v0)))
  let r : Fin 7 → Fin d := fun i => eqZ.symm ⟨a i, (hclass_v0 i) ▸ mem_zpowers (a i)⟩
  have hrep (i : Fin 7) : a v0 ^ (r i).val = a i :=
    congrArg Subtype.val (eqZ.apply_symm_apply ⟨a i, (hclass_v0 i) ▸ mem_zpowers (a i)⟩)
  have hr_inj : Function.Injective (fun i : Fin 7 => (r i).val) := fun i j h => by
    dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
  have hr_v0 : (r v0).val = 1 := by
    have : r v0 = ⟨1, by omega⟩ := by
      apply eqZ.injective; apply Subtype.ext
      change a v0 ^ (r v0).val = a v0 ^ (1 : ℕ); rw [hrep, pow_one]
    exact congrArg Fin.val this
  have hr_pos (i : Fin 7) : 0 < (r i).val := by
    by_contra h0
    have hv : (r i).val = 0 := by omega
    have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
    have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
    rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
    exact hbase h0m
  -- Properties of colD
  have hcolD_eq (x y : ℕ) (hx0 : 0 < x) (hxd : x < d) (hy0 : 0 < y) (hyd : y < d) :
      colD d invT col1T x y = col7Count d x y := by
    obtain ⟨hxi, hi0, hid⟩ := hinv ⟨x, hxd⟩ hx0
    have h1 : (invT x * x) % d = 1 := by rw [Nat.mul_comm]; exact hxi
    have hmul := col7Count_mul_unit (d := d) (u := invT x) (uinv := x) (a := x) (b := y) h1
    rw [h1, Nat.mul_comm (invT x) y] at hmul
    have hpos_prod : 0 < (y * invT x) % d := by
      by_contra h0
      have hz : (y * invT x) % d = 0 := by omega
      have h2 := mul_unit_mod_iff (d := d) (u := invT x) (uinv := x) (x := y) (y := 0) h1
      rw [Nat.mul_comm (invT x) y, hz, mul_zero, Nat.zero_mod] at h2
      have := h2.mp rfl
      rw [Nat.mod_eq_of_lt hyd] at this
      omega
    rw [← hmul]
    exact hcol1 ⟨(y * invT x) % d, Nat.mod_lt _ hd_pos⟩ hpos_prod
  have hcolD_symm (x y : ℕ) (hx0 : 0 < x) (hxd : x < d) (hy0 : 0 < y) (hyd : y < d) :
      colD d invT col1T x y = colD d invT col1T y x := by
    rw [hcolD_eq x y hx0 hxd hy0 hyd, hcolD_eq y x hy0 hyd hx0 hxd, col7Count_symm]
  have hcolD_diag (x : ℕ) (hx0 : 0 < x) (hxd : x < d) : colD d invT col1T x x = 0 := by
    rw [hcolD_eq x x hx0 hxd hx0 hxd, col7Count_eq_card, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro q _ ⟨hne, heq⟩
    obtain ⟨hxi, _, _⟩ := hinv ⟨x, hxd⟩ hx0
    have hm := (mul_unit_mod_iff (d := d) (u := x) (uinv := invT x) hxi).mp heq
    have h1 : q.1.val + 1 < d := by have := q.1.isLt; omega
    have h2 : q.2.val + 1 < d := by have := q.2.isLt; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    exact hne (Fin.ext (by omega))
  -- At most 2 weight-3 neighbors per vertex
  have hcolD_eq3_imp (v u : ℕ) (hv0 : 0 < v) (hvd : v < d) (hu0 : 0 < u) (hud : u < d)
      (h3 : colD d invT col1T u v = 3) :
      u = (2 * v) % d ∨ u = (v * invT 2) % d := by
    rw [hcolD_symm u v hu0 hud hv0 hvd] at h3
    obtain ⟨hvi, _, _⟩ := hinv ⟨v, hvd⟩ hv0
    have hpos_p : 0 < (u * invT v) % d := by
      by_contra h0
      have hz : (u * invT v) % d = 0 := by omega
      have h1 : (invT v * v) % d = 1 := by rw [Nat.mul_comm]; exact hvi
      have h2 := (mul_unit_mod_iff (d := d) (u := invT v) (uinv := v) (x := u) (y := 0) h1).mp
        (by rw [Nat.mul_comm, hz, mul_zero, Nat.zero_mod])
      rw [Nat.mod_eq_of_lt hud, Nat.zero_mod] at h2; omega
    have hor := (hcol1_eq3 ⟨(u * invT v) % d, Nat.mod_lt _ hd_pos⟩ hpos_p).mp h3
    dsimp only at hor
    rcases hor with heq2 | heq1
    · left
      have h1 : (v * ((u * invT v) % d)) % d = (v * 2) % d := by rw [heq2]
      rw [Nat.mul_mod_mod, Nat.mul_left_comm, Nat.mul_mod u (v * invT v), hvi, mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt hud, Nat.mul_comm v 2] at h1
      exact h1
    · right
      obtain ⟨h2i, _, _⟩ := hinv ⟨2, by omega⟩ (by simp)
      have h1 : ((invT 2 * v) * ((2 * ((u * invT v) % d)) % d)) % d = ((invT 2 * v) * 1) % d := by
        rw [heq1]
      have hmul_lhs : ((invT 2 * v) * ((2 * ((u * invT v) % d)) % d)) % d = u := by
        rw [Nat.mul_mod_mod, Nat.mul_mod (invT 2 * v) _, Nat.mul_mod 2 ((u * invT v) % d),
          Nat.mod_mod, ← Nat.mul_mod 2 (u * invT v), ← Nat.mul_mod (invT 2 * v) (2 * (u * invT v))]
        have hring : (invT 2 * v) * (2 * (u * invT v)) = (2 * invT 2) * ((v * invT v) * u) := by ring
        rw [hring, Nat.mul_mod (2 * invT 2), h2i, one_mul, Nat.mod_mod,
          Nat.mul_mod (v * invT v), hvi, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hud]
      rw [hmul_lhs, mul_one, Nat.mul_comm] at h1
      exact h1
  have hdeg_w3_le2 (v : ℕ) (hv0 : 0 < v) (hvd : v < d) (R : List ℕ) (hRnd : R.Nodup)
      (hRpos : ∀ u ∈ R, 0 < u ∧ u < d) :
      (R.filter fun u => colD d invT col1T u v == 3).length ≤ 2 := by
    let F := R.filter fun u => colD d invT col1T u v == 3
    have hFnd : F.Nodup := hRnd.filter _
    have hFsub : F.toFinset ⊆ {(2 * v) % d, (v * invT 2) % d} := by
      intro u hu
      have hm := List.mem_toFinset.mp hu
      obtain ⟨huR, hu3⟩ := List.mem_filter.mp hm
      have h3 : colD d invT col1T u v = 3 := beq_iff_eq.mp hu3
      obtain ⟨hu0, hud⟩ := hRpos u huR
      simp only [mem_insert, mem_singleton]
      exact hcolD_eq3_imp v u hv0 hvd hu0 hud h3
    rw [← List.toFinset_card_of_nodup hFnd]
    exact (card_le_card hFsub).trans card_le_two
  have hdeg_ub (v : ℕ) (R : List ℕ) (hv0 : 0 < v) (hvd : v < d) (hRnd : R.Nodup)
      (hRpos : ∀ u ∈ R, 0 < u ∧ u < d) :
      degIn d invT col1T v R ≤ 2 * R.length + min 2 R.length := by
    have haux : ∀ L : List ℕ, degIn d invT col1T v L ≤
        2 * L.length + (L.filter fun u => colD d invT col1T u v == 3).length := by
      intro L; induction L with
      | nil => simp [degIn]
      | cons u us ih =>
        simp only [degIn, List.length_cons, List.filter_cons]
        have hw : colD d invT col1T u v ≤ 3 := hcol1_le3 ⟨(v * invT u) % d, Nat.mod_lt _ hd_pos⟩
        by_cases h3 : colD d invT col1T u v = 3
        · simp only [h3, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
        · have hb : (colD d invT col1T u v == 3) = false := beq_false_of_ne h3
          simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
    have h1 := haux R
    have h2 := hdeg_w3_le2 v hv0 hvd R hRnd hRpos
    have h3 : (R.filter fun u => colD d invT col1T u v == 3).length ≤ R.length :=
      List.length_filter_le _ _
    omega
  -- Build sublist S of cands consisting of the 6 elements {r i | i ≠ v0}
  let T6 : Finset ℕ := ((univ : Finset (Fin 7)).erase v0).image (fun i => (r i).val)
  have hT6_card : T6.card = 6 := by
    rw [card_image_of_injective _ hr_inj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have hT6_mem (u : ℕ) (hu : u ∈ T6) : 1 < u ∧ u < d := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hne : i ≠ v0 := (mem_erase.mp hi).1
    have hne1 : (r i).val ≠ 1 := by rw [← hr_v0]; exact hr_inj.ne hne
    have hpos := hr_pos i; have hlt := (r i).isLt
    omega
  let S : List ℕ := cands.filter (fun u => decide (u ∈ T6))
  have hS_sub : S.Sublist cands := List.filter_sublist
  have hS_nd : S.Nodup := hcands_nodup.filter _
  have hS_mem (u : ℕ) : u ∈ S ↔ u ∈ T6 := by
    simp only [S, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hu
    obtain ⟨h1, hd⟩ := hT6_mem u hu
    exact hcands_mem ⟨u, hd⟩ h1
  have hS_len : S.length = 6 := by
    rw [← List.toFinset_card_of_nodup hS_nd]
    have hto : S.toFinset = T6 := by ext u; simp [hS_mem]
    rw [hto, hT6_card]
  let L : List ℕ := S.reverse ++ [1]
  have hL_len : L.length = 7 := by simp [L, hS_len]
  have hL_nd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hS_nd, List.nodup_singleton 1, ?_⟩
    intro u hu1 v hv1 heq
    rw [List.mem_singleton.mp hv1] at heq
    subst heq
    have := hT6_mem 1 ((hS_mem 1).mp (List.mem_reverse.mp hu1))
    omega
  have hL_mem_iff (u : ℕ) : u ∈ L ↔ ∃ i : Fin 7, (r i).val = u := by
    simp only [L, List.mem_append, List.mem_reverse, hS_mem, List.mem_singleton, T6, mem_image,
      mem_erase, mem_univ, and_true]
    constructor
    · rintro (⟨i, _, rfl⟩ | rfl)
      · exact ⟨i, rfl⟩
      · exact ⟨v0, hr_v0⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i = v0
      · exact Or.inr (hi ▸ hr_v0)
      · exact Or.inl ⟨i, hi, rfl⟩
  -- Build bijection πL : Fin 7 ≃ Fin 7 such that L[k] = (r (πL k)).val
  have hL_ex (k : Fin 7) : ∃ i : Fin 7, (r i).val = L[k.val]'(by omega) :=
    (hL_mem_iff _).mp (List.getElem_mem _)
  let fL : Fin 7 → Fin 7 := fun k => (hL_ex k).choose
  have hfL_spec (k : Fin 7) : (r (fL k)).val = L[k.val]'(by omega) := (hL_ex k).choose_spec
  have hfL_inj : Function.Injective fL := by
    intro k₁ k₂ h
    have heq : L[k₁.val]'(by omega) = L[k₂.val]'(by omega) := by
      rw [← hfL_spec k₁, ← hfL_spec k₂, h]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
  let πL : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj, rfl⟩)
  have hL_pos (u : ℕ) (hu : u ∈ L) : 0 < u ∧ u < d := by
    obtain ⟨i, rfl⟩ := (hL_mem_iff u).mp hu
    exact ⟨hr_pos i, (r i).isLt⟩
  -- Express slots, pairSumD, w3SumD, sumCol1, degIn in terms of L and slots
  have hslot_colD (i j : Fin 7) :
      (slots (i, j)).card = colD d invT col1T (r i).val (r j).val := by
    rw [hcolD_eq _ _ (hr_pos i) (r i).isLt (hr_pos j) (r j).isLt, col7Count_eq_card]
    congr 1; ext s
    simp only [slots, mem_filter, mem_univ, true_and]
    apply and_congr_right; intro _
    rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hord_v0]
    rfl
  have hL_eq_list : L = [L[(0 : Fin 7).val]'(by omega), L[(1 : Fin 7).val]'(by omega),
      L[(2 : Fin 7).val]'(by omega), L[(3 : Fin 7).val]'(by omega), L[(4 : Fin 7).val]'(by omega),
      L[(5 : Fin 7).val]'(by omega), L[(6 : Fin 7).val]'(by omega)] := by
    apply List.ext_getElem (by simp [hL_len])
    intro k hk1 hk2
    have hk7 : k < 7 := by omega
    interval_cases k <;> rfl
  have hpairSum_eq : pairSumD d invT col1T L = ∑ q ∈ incPairs, (slots q).card := by
    have hperm_sum := sum_incPairs7_perm (fun i j => (slots (i, j)).card) hslot_symm πL
    rw [← hperm_sum, sum_incPairs7 (fun u v => (slots (πL u, πL v)).card)]
    have hterm (u v : Fin 7) :
        (slots (πL u, πL v)).card =
        colD d invT col1T (L[v.val]'(by omega)) (L[u.val]'(by omega)) := by
      rw [hslot_colD, hcolD_symm _ _ (hr_pos _) (r _).isLt (hr_pos _) (r _).isLt]
      change colD d invT col1T (r (fL v)).val (r (fL u)).val = _
      rw [hfL_spec u, hfL_spec v]
    conv_lhs => rw [hL_eq_list]
    simp only [hterm, pairSumD, addColAndW3]
    omega
  -- Total number of weight-3 unordered pairs in L is at most 7
  have hw3_le7 : w3SumD d invT col1T L ≤ 7 := by
    have hdouble : 2 * w3SumD d invT col1T L =
        ∑ k : Fin 7, (L.filter fun u => colD d invT col1T u (L[k.val]'(by omega)) == 3).length := by
      have hcount_f (v : ℕ) :
          (L.filter fun u => colD d invT col1T u v == 3).length =
          ∑ j : Fin 7, if colD d invT col1T (L[j.val]'(by omega)) v == 3 then 1 else 0 := by
        have hlen_f : ∀ (xs : List ℕ) (P : ℕ → Bool),
            (xs.filter P).length = (xs.map fun u => if P u then 1 else 0).sum := by
          intro xs P; induction xs with
          | nil => simp
          | cons a as ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            cases hpa : P a <;> simp [ih, Nat.add_comm]
        rw [hlen_f]
        conv_lhs => rw [hL_eq_list]
        rw [Fin.sum_univ_seven]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
      have hsym_f (i j : Fin 7) :
          colD d invT col1T (L[i.val]'(by omega)) (L[j.val]'(by omega)) =
          colD d invT col1T (L[j.val]'(by omega)) (L[i.val]'(by omega)) :=
        hcolD_symm _ _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
          (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
      have hdiag_f (i : Fin 7) :
          colD d invT col1T (L[i.val]'(by omega)) (L[i.val]'(by omega)) = 0 :=
        hcolD_diag _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2
      have hrhs : ∑ k : Fin 7, (L.filter fun u => colD d invT col1T u (L[k.val]'(by omega)) == 3).length =
          ∑ k : Fin 7, ∑ j : Fin 7,
            if colD d invT col1T (L[j.val]'(by omega)) (L[k.val]'(by omega)) == 3 then 1 else 0 :=
        sum_congr rfl fun k _ => hcount_f _
      rw [hrhs]
      conv_lhs => rw [hL_eq_list]
      simp only [Fin.sum_univ_seven, w3SumD, addColAndW3]
      have h00 := hdiag_f 0; have h11 := hdiag_f 1; have h22 := hdiag_f 2; have h33 := hdiag_f 3
      have h44 := hdiag_f 4; have h55 := hdiag_f 5; have h66 := hdiag_f 6
      have hs01 := hsym_f 0 1; have hs02 := hsym_f 0 2; have hs03 := hsym_f 0 3
      have hs04 := hsym_f 0 4; have hs05 := hsym_f 0 5; have hs06 := hsym_f 0 6
      have hs12 := hsym_f 1 2; have hs13 := hsym_f 1 3; have hs14 := hsym_f 1 4
      have hs15 := hsym_f 1 5; have hs16 := hsym_f 1 6
      have hs23 := hsym_f 2 3; have hs24 := hsym_f 2 4; have hs25 := hsym_f 2 5; have hs26 := hsym_f 2 6
      have hs34 := hsym_f 3 4; have hs35 := hsym_f 3 5; have hs36 := hsym_f 3 6
      have hs45 := hsym_f 4 5; have hs46 := hsym_f 4 6; have hs56 := hsym_f 5 6
      rw [h00, h11, h22, h33, h44, h55, h66, hs01, hs02, hs03, hs04, hs05, hs06, hs12, hs13, hs14,
        hs15, hs16, hs23, hs24, hs25, hs26, hs34, hs35, hs36, hs45, hs46, hs56]
      simp only [show ((0 : ℕ) == 3) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      omega
    have hle14 : ∑ k : Fin 7,
        (L.filter fun u => colD d invT col1T u (L[k.val]'(by omega)) == 3).length ≤ 14 := by
      calc
        _ ≤ ∑ _k : Fin 7, 2 := sum_le_sum fun k _ =>
            hdeg_w3_le2 _ (hL_pos _ (List.getElem_mem _)).1 (hL_pos _ (List.getElem_mem _)).2 L hL_nd hL_pos
        _ = 14 := by simp
    omega
  have hdegIn_eq (i : Fin 7) : degIn d invT col1T (r i).val L = degV i := by
    have hsum_L : degIn d invT col1T (r i).val L = ∑ k : Fin 7, colD d invT col1T (L[k.val]'(by omega)) (r i).val := by
      conv_lhs => rw [hL_eq_list]
      rw [Fin.sum_univ_seven]; simp [degIn]; omega
    rw [hsum_L]
    have hcomp : ∑ k : Fin 7, colD d invT col1T (L[k.val]'(by omega)) (r i).val =
        ∑ k : Fin 7, (slots (i, πL k)).card := by
      refine sum_congr rfl fun k _ => ?_
      rw [hslot_colD, hcolD_symm _ _ (hr_pos _) (r _).isLt (hr_pos _) (r _).isLt]
      change colD d invT col1T (L[k.val]'(by omega)) (r i).val = colD d invT col1T (r (fL k)).val (r i).val
      rw [hfL_spec k]
    rw [hcomp, Equiv.sum_comp πL (fun v => (slots (i, v)).card)]
  have hsumCol1_eq : sumCol1 col1T L = degV v0 := by
    rw [← hdegIn_eq v0, hr_v0]
    have h1inv : invT 1 = 1 := by
      obtain ⟨h1m, _, h1lt⟩ := hinv ⟨1, by omega⟩ (by simp)
      rw [one_mul, Nat.mod_eq_of_lt h1lt] at h1m; exact h1m
    have heq : ∀ xs : List ℕ, (∀ u ∈ xs, 0 < u ∧ u < d) →
        sumCol1 col1T xs = degIn d invT col1T 1 xs := by
      intro xs hxs; induction xs with
      | nil => simp [sumCol1, degIn]
      | cons u us ih =>
        obtain ⟨hu0, hud⟩ := hxs u (List.mem_cons_self ..)
        simp only [sumCol1, degIn, ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]
        rw [hcolD_symm u 1 hu0 hud (by decide) (by omega)]
        simp only [colD, h1inv, mul_one, Nat.mod_eq_of_lt hud]
    exact heq L hL_pos
  have hcol1_one : col1T 1 = 0 := by
    have := hcolD_diag 1 (by decide) (by omega)
    have h1inv : invT 1 = 1 := by
      obtain ⟨h1m, _, h1lt⟩ := hinv ⟨1, by omega⟩ (by simp)
      rw [one_mul, Nat.mod_eq_of_lt h1lt] at h1m; exact h1m
    simpa [colD, h1inv, Nat.mod_eq_of_lt (show 1 < d by omega)] using this
  -- Split on whether max degree degV v0 >= 13 (CaseA) or every vertex has degV u = 12 (CaseB)
  have hchk_L : checkList7 d L = true := by
    by_cases h13 : 13 ≤ degV v0
    · exact checkDeg13DFS_sound d hd_pos invT col1T (fun k hk => hcol1_le3 ⟨k, hk⟩)
        cands hcands_sorted 6 [1] 0 0 0 rfl (by simp [pairSumD, addColAndW3])
        (by simp [sumCol1, hcol1_one]) (by simp [w3SumD, addColAndW3]) hcertA
        S hS_sub hS_len (by rw [hsumCol1_eq]; exact h13) (by rw [hpairSum_eq]; exact hge42) hw3_le7
    · have hall12 : ∀ u : Fin 7, degV u = 12 := by
        intro u
        have hle12 : ∀ w : Fin 7, degV w ≤ 12 := fun w => by
          have := hv0_max w (mem_univ w); omega
        have hsum_le : ∑ w ∈ (univ : Finset (Fin 7)).erase u, degV w ≤ 72 := by
          calc
            _ ≤ ∑ _w ∈ (univ : Finset (Fin 7)).erase u, 12 := sum_le_sum fun w _ => hle12 w
            _ = 72 := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; decide
        have htot84 : 84 ≤ ∑ w : Fin 7, degV w := by omega
        rw [← Finset.add_sum_erase _ _ (mem_univ u)] at htot84
        have hu12 := hle12 u
        omega
      exact checkReg12DFS_sound d invT col1T hcolD_diag hcolD_symm hdeg_ub
        cands hcands_sorted (fun u hu => ⟨by have := (hcands_pos u hu).1; omega, (hcands_pos u hu).2⟩)
        6 [(1, 0)] 0 0
        (by simp; omega)
        (by simp [degIn, hcolD_diag 1 (by decide) (by omega)])
        (by simp [sumCol1, hcol1_one])
        (by simp [w3SumD, addColAndW3])
        hcertB S hS_sub hS_nd hS_len
        (by change 12 ≤ sumCol1 col1T L; rw [hsumCol1_eq, hall12 v0])
        (by
          intro v hv
          change v ∈ L at hv
          obtain ⟨i, rfl⟩ := (hL_mem_iff v).mp hv
          change degIn d invT col1T (r i).val L = 12
          rw [hdegIn_eq i, hall12 i])
        hw3_le7
  obtain ⟨σ, hσ⟩ := checkList7_sound d L hL_len hchk_L
  refine ⟨σ.trans πL, ?_⟩
  intro i j hij
  apply hσ i j
  change (L[(σ i).val]'(by omega) * (i.val + 1)) % d = (L[(σ j).val]'(by omega) * (j.val + 1)) % d
  rw [← hfL_spec (σ i), ← hfL_spec (σ j)]
  change a (πL (σ i)) ^ (i.val + 1) = a (πL (σ j)) ^ (j.val + 1) at hij
  rw [← hrep (πL (σ i)), ← hrep (πL (σ j)), ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq, hord_v0] at hij
  exact hij

private theorem deg_tables_31 :
    (∀ k : Fin 31, 0 < k.val → (k.val * invTab31 k.val) % 31 = 1 ∧ 0 < invTab31 k.val ∧ invTab31 k.val < 31) ∧
    (∀ k : Fin 31, 0 < k.val → col1Tab31 k.val = col7Count 31 1 k.val) ∧
    (∀ k : Fin 31, col1Tab31 k.val ≤ 3) ∧
    (∀ k : Fin 31, 0 < k.val → (col1Tab31 k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % 31 = 1)) ∧
    (∀ k : Fin 31, 1 < k.val → k.val ∈ cands31) ∧
    (∀ u ∈ cands31, 1 < u ∧ u < 31) ∧
    cands31.Nodup ∧
    cands31.Pairwise (fun a b => col1Tab31 b ≤ col1Tab31 a) := by decide +kernel

private theorem deg_tables_37 :
    (∀ k : Fin 37, 0 < k.val → (k.val * invTab37 k.val) % 37 = 1 ∧ 0 < invTab37 k.val ∧ invTab37 k.val < 37) ∧
    (∀ k : Fin 37, 0 < k.val → col1Tab37 k.val = col7Count 37 1 k.val) ∧
    (∀ k : Fin 37, col1Tab37 k.val ≤ 3) ∧
    (∀ k : Fin 37, 0 < k.val → (col1Tab37 k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % 37 = 1)) ∧
    (∀ k : Fin 37, 1 < k.val → k.val ∈ cands37) ∧
    (∀ u ∈ cands37, 1 < u ∧ u < 37) ∧
    cands37.Nodup ∧
    cands37.Pairwise (fun a b => col1Tab37 b ≤ col1Tab37 a) := by decide +kernel

private theorem deg_tables_41 :
    (∀ k : Fin 41, 0 < k.val → (k.val * invTab41 k.val) % 41 = 1 ∧ 0 < invTab41 k.val ∧ invTab41 k.val < 41) ∧
    (∀ k : Fin 41, 0 < k.val → col1Tab41 k.val = col7Count 41 1 k.val) ∧
    (∀ k : Fin 41, col1Tab41 k.val ≤ 3) ∧
    (∀ k : Fin 41, 0 < k.val → (col1Tab41 k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % 41 = 1)) ∧
    (∀ k : Fin 41, 1 < k.val → k.val ∈ cands41) ∧
    (∀ u ∈ cands41, 1 < u ∧ u < 41) ∧
    cands41.Nodup ∧
    cands41.Pairwise (fun a b => col1Tab41 b ≤ col1Tab41 a) := by decide +kernel

private theorem deg_tables_43 :
    (∀ k : Fin 43, 0 < k.val → (k.val * invTab43 k.val) % 43 = 1 ∧ 0 < invTab43 k.val ∧ invTab43 k.val < 43) ∧
    (∀ k : Fin 43, 0 < k.val → col1Tab43 k.val = col7Count 43 1 k.val) ∧
    (∀ k : Fin 43, col1Tab43 k.val ≤ 3) ∧
    (∀ k : Fin 43, 0 < k.val → (col1Tab43 k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % 43 = 1)) ∧
    (∀ k : Fin 43, 1 < k.val → k.val ∈ cands43) ∧
    (∀ u ∈ cands43, 1 < u ∧ u < 43) ∧
    cands43.Nodup ∧
    cands43.Pairwise (fun a b => col1Tab43 b ≤ col1Tab43 a) := by decide +kernel

private theorem deg_tables_47 :
    (∀ k : Fin 47, 0 < k.val → (k.val * invTab47 k.val) % 47 = 1 ∧ 0 < invTab47 k.val ∧ invTab47 k.val < 47) ∧
    (∀ k : Fin 47, 0 < k.val → col1Tab47 k.val = col7Count 47 1 k.val) ∧
    (∀ k : Fin 47, col1Tab47 k.val ≤ 3) ∧
    (∀ k : Fin 47, 0 < k.val → (col1Tab47 k.val = 3 ↔ k.val = 2 ∨ (2 * k.val) % 47 = 1)) ∧
    (∀ k : Fin 47, 1 < k.val → k.val ∈ cands47) ∧
    (∀ u ∈ cands47, 1 < u ∧ u < 47) ∧
    cands47.Nodup ∧
    cands47.Pairwise (fun a b => col1Tab47 b ≤ col1Tab47 a) := by decide +kernel

private theorem deg_certA_31 : checkDeg13DFS 31 invTab31 col1Tab31 6 cands31 [1] 0 0 0 = true := by
  decide +kernel
private theorem deg_certB_31 : checkReg12DFS 31 invTab31 col1Tab31 6 cands31 [(1, 0)] 0 0 = true := by
  decide +kernel
private theorem deg_certA_37 : checkDeg13DFS 37 invTab37 col1Tab37 6 cands37 [1] 0 0 0 = true := by
  decide +kernel
private theorem deg_certB_37 : checkReg12DFS 37 invTab37 col1Tab37 6 cands37 [(1, 0)] 0 0 = true := by
  decide +kernel
private theorem deg_certA_41 : checkDeg13DFS 41 invTab41 col1Tab41 6 cands41 [1] 0 0 0 = true := by
  decide +kernel
private theorem deg_certB_41 : checkReg12DFS 41 invTab41 col1Tab41 6 cands41 [(1, 0)] 0 0 = true := by
  decide +kernel
private theorem deg_certA_43 : checkDeg13DFS 43 invTab43 col1Tab43 6 cands43 [1] 0 0 0 = true := by
  decide +kernel
private theorem deg_certB_43 : checkReg12DFS 43 invTab43 col1Tab43 6 cands43 [(1, 0)] 0 0 = true := by
  decide +kernel
private theorem deg_certA_47 : checkDeg13DFS 47 invTab47 col1Tab47 6 cands47 [1] 0 0 0 = true := by
  decide +kernel
private theorem deg_certB_47 : checkReg12DFS 47 invTab47 col1Tab47 6 cands47 [(1, 0)] 0 0 = true := by
  decide +kernel

private theorem exists_perm_seven_small_order {G : Type*} [CommGroup G] [Finite G]
    (a : Fin 7 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) (hsmall_ord : orderOf (a 0) ∈ smallPrimes7) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  simp only [smallPrimes7, List.mem_cons, List.not_mem_nil, or_false] at hsmall_ord
  rcases hsmall_ord with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_11
    exact exists_perm_seven_prim_core 11 10 5 rfl (by decide) powTab11 logTab11 colExpTab11
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => gap_range_extract prim_cert_11 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_13
    exact exists_perm_seven_prim_core 13 12 4 rfl (by decide) powTab13 logTab13 colExpTab13
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => gap_range_extract prim_cert_13 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_17
    exact exists_perm_seven_prim_core 17 16 4 rfl (by decide) powTab17 logTab17 colExpTab17
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => gap_range_extract prim_cert_17 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_19
    exact exists_perm_seven_prim_core 19 18 3 rfl (by decide) powTab19 logTab19 colExpTab19
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => gap_range_extract prim_cert_19 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_23
    exact exists_perm_seven_prim_core 23 22 3 rfl (by decide) powTab23 logTab23 colExpTab23
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => gap_range_extract prim_cert_23 (by omega) (by omega) h6 h6G)
      a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5⟩ := prim_tables_29
    refine exists_perm_seven_prim_core 29 28 3 rfl (by decide) powTab29 logTab29 colExpTab29
      t1 t2 t3 t4 t5 (fun G hG h6 h6G => ?_) a ha hclass h
    by_cases h1 : G < 9
    · exact gap_range_extract prim_cert_29a (by omega) (by omega) h6 h6G
    · by_cases h2 : G < 12
      · exact gap_range_extract prim_cert_29b (by omega) (by omega) h6 h6G
      · exact gap_range_extract prim_cert_29c (by omega) (by omega) h6 h6G
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := deg_tables_31
    exact exists_perm_seven_deg_core 31 (by decide) cands31 invTab31 col1Tab31
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_31 deg_certB_31 a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := deg_tables_37
    exact exists_perm_seven_deg_core 37 (by decide) cands37 invTab37 col1Tab37
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_37 deg_certB_37 a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := deg_tables_41
    exact exists_perm_seven_deg_core 41 (by decide) cands41 invTab41 col1Tab41
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_41 deg_certB_41 a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := deg_tables_43
    exact exists_perm_seven_deg_core 43 (by decide) cands43 invTab43 col1Tab43
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_43 deg_certB_43 a ha hclass h
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := deg_tables_47
    exact exists_perm_seven_deg_core 47 (by decide) cands47 invTab47 col1Tab47
      t1 t2 t3 t4 t5 t6 t7 t8 deg_certA_47 deg_certB_47 a ha hclass h

/- Part 5: Large orders `48 < d` (pure algebraic A/B/C path-component proof, zero DFS) -/

private theorem ratioSlots7_card_le :
    let rs := fun p : Fin 7 × Fin 7 =>
      (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 → (rs p).card ≤ 3 := by
  dsimp only
  decide +kernel

private theorem ratioSlots7_triple :
    let rs := fun p : Fin 7 × Fin 7 =>
      (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 → 3 ≤ (rs p).card →
      ((0, 1) : Fin 7 × Fin 7) ∈ rs p ∨ ((1, 0) : Fin 7 × Fin 7) ∈ rs p := by
  dsimp only
  decide +kernel

private theorem ratioSlots7_double :
    let rs := fun p : Fin 7 × Fin 7 =>
      (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 → 2 ≤ (rs p).card →
      ((0, 1) : Fin 7 × Fin 7) ∈ rs p ∨ ((1, 0) : Fin 7 × Fin 7) ∈ rs p ∨
      ((0, 2) : Fin 7 × Fin 7) ∈ rs p ∨ ((2, 0) : Fin 7 × Fin 7) ∈ rs p ∨
      ((1, 2) : Fin 7 × Fin 7) ∈ rs p ∨ ((2, 1) : Fin 7 × Fin 7) ∈ rs p := by
  dsimp only
  decide +kernel

private theorem ratioSlots7_sets :
    let rs := fun p : Fin 7 × Fin 7 =>
      (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 7 × Fin 7, p.1 ≠ p.2 →
      (((0, 1) : Fin 7 × Fin 7) ∈ rs p → rs p = {(0, 1), (1, 3), (2, 5)}) ∧
      (((1, 0) : Fin 7 × Fin 7) ∈ rs p → rs p = {(1, 0), (3, 1), (5, 2)}) ∧
      (((0, 2) : Fin 7 × Fin 7) ∈ rs p → (rs p).card = 2) ∧
      (((2, 0) : Fin 7 × Fin 7) ∈ rs p → (rs p).card = 2) ∧
      (((1, 2) : Fin 7 × Fin 7) ∈ rs p → (rs p).card = 2) ∧
      (((2, 1) : Fin 7 × Fin 7) ∈ rs p → (rs p).card = 2) := by
  dsimp only
  decide +kernel

private theorem collisionSlots7_classify {G : Type*} [Group G] [DecidableEq G] {x y : G}
    (hx : 48 < orderOf x) :
    let cols := (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
      q.1 ≠ q.2 ∧ x ^ (q.1.val + 1) = y ^ (q.2.val + 1)
    cols.card ≤ 3 ∧
    (3 ≤ cols.card → x ^ 2 = y ∨ y ^ 2 = x) ∧
    (2 ≤ cols.card → x ^ 2 = y ∨ y ^ 2 = x ∨ x ^ 3 = y ∨ y ^ 3 = x ∨
      x ^ 3 = y ^ 2 ∨ y ^ 3 = x ^ 2) := by
  dsimp only
  let cols := (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
    q.1 ≠ q.2 ∧ x ^ (q.1.val + 1) = y ^ (q.2.val + 1)
  let rs := fun p : Fin 7 × Fin 7 =>
    (univ : Finset (Fin 7 × Fin 7)).filter fun q =>
      q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
  change cols.card ≤ 3 ∧ (3 ≤ cols.card → _) ∧ (2 ≤ cols.card → _)
  by_cases hc : cols.Nonempty
  · obtain ⟨p, hp⟩ := hc
    have hp' := (mem_filter.mp hp).2
    have hsub : cols ⊆ rs p := by
      intro q hq
      have hq' := (mem_filter.mp hq).2
      have hpow : x ^ ((p.1.val + 1) * (q.2.val + 1)) = x ^ ((q.1.val + 1) * (p.2.val + 1)) := by
        calc
          _ = (x ^ (p.1.val + 1)) ^ (q.2.val + 1) := pow_mul ..
          _ = (y ^ (p.2.val + 1)) ^ (q.2.val + 1) := congrArg (· ^ _) hp'.2
          _ = (y ^ (q.2.val + 1)) ^ (p.2.val + 1) := pow_right_comm ..
          _ = (x ^ (q.1.val + 1)) ^ (p.2.val + 1) := congrArg (· ^ _) hq'.2.symm
          _ = _ := (pow_mul ..).symm
      have hm := pow_eq_pow_iff_modEq.mp hpow
      have hL : 1 ≤ (p.1.val + 1) * (q.2.val + 1) ∧ (p.1.val + 1) * (q.2.val + 1) ≤ 49 := by
        have := p.1.isLt; have := q.2.isLt; constructor <;> nlinarith
      have hR : 1 ≤ (q.1.val + 1) * (p.2.val + 1) ∧ (q.1.val + 1) * (p.2.val + 1) ≤ 49 := by
        have := q.1.isLt; have := p.2.isLt; constructor <;> nlinarith
      refine mem_filter.mpr ⟨mem_univ _, hq'.1, ?_⟩
      rcases lt_trichotomy ((p.1.val + 1) * (q.2.val + 1)) ((q.1.val + 1) * (p.2.val + 1)) with
        hlt | heq | hgt
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
      · exact heq
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
    have hrc : (rs p).card ≤ 3 := ratioSlots7_card_le p hp'.1
    have hmem_col : ∀ q ∈ cols, x ^ (q.1.val + 1) = y ^ (q.2.val + 1) := fun q hq =>
      (mem_filter.mp hq).2.2
    obtain ⟨hs01, hs10, hs02, hs20, hs12, hs21⟩ := ratioSlots7_sets p hp'.1
    dsimp only at hs01 hs10 hs02 hs20 hs12 hs21
    refine ⟨(card_le_card hsub).trans hrc, fun h3 => ?_, fun h2 => ?_⟩
    · have heq := eq_of_subset_of_card_le hsub (hrc.trans h3)
      rcases ratioSlots7_triple p hp'.1 (h3.trans (card_le_card hsub)) with h | h
      · change (0, 1) ∈ rs p at h; rw [← heq] at h
        exact Or.inr (by simpa using (hmem_col _ h).symm)
      · change (1, 0) ∈ rs p at h; rw [← heq] at h
        exact Or.inl (by simpa using hmem_col _ h)
    · rcases ratioSlots7_double p hp'.1 (h2.trans (card_le_card hsub)) with
        h | h | h | h | h | h
      · right; left
        by_cases hm01 : ((0, 1) : Fin 7 × Fin 7) ∈ cols
        · simpa using (hmem_col _ hm01).symm
        · have hsub2 : cols ⊆ ({(1, 3), (2, 5)} : Finset (Fin 7 × Fin 7)) := by
            intro q hq
            have hrq := hsub hq
            dsimp only [rs] at hrq
            rw [hs01 h] at hrq
            simp only [mem_insert, mem_singleton] at hrq ⊢
            rcases hrq with rfl | rfl | rfl
            · exact (hm01 hq).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq2 := eq_of_subset_of_card_le hsub2 (by
            have : ({(1, 3), (2, 5)} : Finset (Fin 7 × Fin 7)).card ≤ 2 := card_le_two
            omega)
          have hm13 : ((1, 3) : Fin 7 × Fin 7) ∈ cols := by rw [heq2]; simp
          have hm25 : ((2, 5) : Fin 7 × Fin 7) ∈ cols := by rw [heq2]; simp
          have h24 : x ^ 2 = y ^ 4 := by simpa using hmem_col _ hm13
          have h36 : x ^ 3 = y ^ 6 := by simpa using hmem_col _ hm25
          have hstep : y ^ 2 * y ^ 4 = x * x ^ 2 := by
            rw [← pow_add y 2 4, ← pow_succ' x 2]; exact h36.symm
          rw [← h24] at hstep
          exact mul_right_cancel hstep
      · left
        by_cases hm10 : ((1, 0) : Fin 7 × Fin 7) ∈ cols
        · simpa using hmem_col _ hm10
        · have hsub2 : cols ⊆ ({(3, 1), (5, 2)} : Finset (Fin 7 × Fin 7)) := by
            intro q hq
            have hrq := hsub hq
            dsimp only [rs] at hrq
            rw [hs10 h] at hrq
            simp only [mem_insert, mem_singleton] at hrq ⊢
            rcases hrq with rfl | rfl | rfl
            · exact (hm10 hq).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq2 := eq_of_subset_of_card_le hsub2 (by
            have : ({(3, 1), (5, 2)} : Finset (Fin 7 × Fin 7)).card ≤ 2 := card_le_two
            omega)
          have hm31 : ((3, 1) : Fin 7 × Fin 7) ∈ cols := by rw [heq2]; simp
          have hm52 : ((5, 2) : Fin 7 × Fin 7) ∈ cols := by rw [heq2]; simp
          have h42 : x ^ 4 = y ^ 2 := by simpa using hmem_col _ hm31
          have h63 : x ^ 6 = y ^ 3 := by simpa using hmem_col _ hm52
          have hstep : x ^ 2 * x ^ 4 = y * y ^ 2 := by
            rw [← pow_add x 2 4, ← pow_succ' y 2]; exact h63
          rw [h42] at hstep
          exact mul_right_cancel hstep
      · have heq := eq_of_subset_of_card_le hsub (by rw [hs02 h]; exact h2)
        change (0, 2) ∈ rs p at h; rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using (hmem_col _ h).symm))))
      · have heq := eq_of_subset_of_card_le hsub (by rw [hs20 h]; exact h2)
        change (2, 0) ∈ rs p at h; rw [← heq] at h
        exact Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))
      · have heq := eq_of_subset_of_card_le hsub (by rw [hs12 h]; exact h2)
        change (1, 2) ∈ rs p at h; rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using (hmem_col _ h).symm)))))
      · have heq := eq_of_subset_of_card_le hsub (by rw [hs21 h]; exact h2)
        change (2, 1) ∈ rs p at h; rw [← heq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa using hmem_col _ h)))))
  · rw [not_nonempty_iff_eq_empty.mp hc]; simp

private def stripFactor (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % q = 0 then stripFactor q fuel (n / q) else n

private theorem dvd_stripFactor {d q fuel n : ℕ} (_hq : 1 < q) (hcop : d.Coprime q) (hdvd : d ∣ n) :
    d ∣ stripFactor q fuel n := by
  induction fuel generalizing n with
  | zero => exact hdvd
  | succ fuel ih =>
    unfold stripFactor
    split_ifs with h0
    · apply ih
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      rw [← hmul] at hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact hdvd

private def strip2357 (n : ℕ) : ℕ :=
  stripFactor 7 8 (stripFactor 5 8 (stripFactor 3 8 (stripFactor 2 12 n)))

private def smallRelList7 : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 22, 23, 29, 31, 46, 47, 63, 94, 95, 125, 190]

private theorem smallRelList7_check :
    ∀ n ∈ smallRelList7, 0 < strip2357 n ∧ strip2357 n ≤ 48 := by
  decide +kernel

private theorem no_dvd_small_rel7 {d n : ℕ} (hd48 : 48 < d)
    (h2 : d.Coprime 2) (h3 : d.Coprime 3) (h5 : d.Coprime 5) (h7 : d.Coprime 7)
    (hn : n ∈ smallRelList7) (hdvd : d ∣ n) : False := by
  obtain ⟨hpos, hle⟩ := smallRelList7_check n hn
  have h1 : d ∣ stripFactor 2 12 n := dvd_stripFactor (by decide) h2 hdvd
  have h2' : d ∣ stripFactor 3 8 (stripFactor 2 12 n) := dvd_stripFactor (by decide) h3 h1
  have h3' : d ∣ stripFactor 5 8 (stripFactor 3 8 (stripFactor 2 12 n)) :=
    dvd_stripFactor (by decide) h5 h2'
  have h4' : d ∣ strip2357 n := dvd_stripFactor (by decide) h7 h3'
  have := Nat.le_of_dvd hpos h4'
  omega

private theorem mod127_dvd_eq : ∀ d : Fin 128, 48 < d.val → d.val ∣ 127 → d.val = 127 := by
  decide +kernel

private theorem mod127_no_B : ∀ i j : Fin 7, (3 * 2 ^ i.val) % 127 ≠ (2 ^ j.val) % 127 := by
  decide +kernel

private theorem mod127_no_C : ∀ i j : Fin 7, (3 * 2 ^ i.val) % 127 ≠ (2 * 2 ^ j.val) % 127 := by
  decide +kernel

private def iterPrev (prev : Fin 7 → Option (Fin 7)) : ℕ → Fin 7 → Fin 7
  | 0, u => u
  | k + 1, u => match prev (iterPrev prev k u) with | some w => w | none => iterPrev prev k u

set_option maxHeartbeats 800000 in
private theorem exists_perm_seven_large_order {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 7 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) (hbig : 48 < orderOf (a 0)) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hmem (i : Fin 7) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hord_eq (i : Fin 7) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  set d := orderOf (a 0)
  have hd2 : d.Coprime 2 := order_coprime_eight hsmall (a 0) (u := 2) (by decide) (by decide)
  have hd3 : d.Coprime 3 := order_coprime_eight hsmall (a 0) (u := 3) (by decide) (by decide)
  have hd5 : d.Coprime 5 := order_coprime_eight hsmall (a 0) (u := 5) (by decide) (by decide)
  have hd7 : d.Coprime 7 := order_coprime_eight hsmall (a 0) (u := 7) (by decide) (by decide)
  have hpow2_inj := pow_injective_of_coprime hsmall (k := 2) (by decide) (by decide)
  have hpow3_inj := pow_injective_of_coprime hsmall (k := 3) (by decide) (by decide)
  have hpow2k_inj (k : ℕ) : Function.Injective (fun x : G => x ^ (2 ^ k)) := by
    induction k with
    | zero => intro x y h; simpa using h
    | succ k ih =>
      intro x y h
      apply ih; apply hpow2_inj
      change (x ^ (2 ^ k)) ^ 2 = (y ^ (2 ^ k)) ^ 2
      rw [← pow_mul, ← pow_mul, ← pow_succ]; exact h
  have hkill_pow (u : Fin 7) {p q : ℕ} (hdiff : (if p < q then q - p else p - q) ∈ smallRelList7)
      (heq : a u ^ p = a u ^ q) : False := by
    have hm := pow_eq_pow_iff_modEq.mp heq
    rw [hord_eq u] at hm
    split_ifs at hdiff with hlt
    · exact no_dvd_small_rel7 hbig hd2 hd3 hd5 hd7 hdiff hm.dvd'
    · have hgt : q < p := by
        by_contra hle
        have heqpq : p = q := by omega
        subst heqpq; simp [smallRelList7] at hdiff
      exact no_dvd_small_rel7 hbig hd2 hd3 hd5 hd7 hdiff hm.symm.dvd'
  -- Step 1: Bound total collision slots by 21 + 2*cntA + cntB + cntC
  apply exists_perm_seven_of_sum_le_41 a
  let slots (p : Fin 7 × Fin 7) : Finset (Fin 7 × Fin 7) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let incPairs : Finset (Fin 7 × Fin 7) := univ.filter fun p => p.1 < p.2
  let relA (u v : Fin 7) : Prop := a u ^ 2 = a v
  let relB (u v : Fin 7) : Prop := a u ^ 3 = a v
  let relC (u v : Fin 7) : Prop := a u ^ 3 = a v ^ 2
  have hno_selfA (u : Fin 7) : ¬ relA u u := fun h =>
    hkill_pow u (p := 2) (q := 1) (by decide) (by simpa [relA] using h)
  have hno_selfB (u : Fin 7) : ¬ relB u u := fun h =>
    hkill_pow u (p := 3) (q := 1) (by decide) (by simpa [relB] using h)
  have hno_selfC (u : Fin 7) : ¬ relC u u := fun h =>
    hkill_pow u (p := 3) (q := 2) (by decide) h
  let SA : Finset (Fin 7) := univ.filter fun u => ∃ v, relA u v
  let SB : Finset (Fin 7) := univ.filter fun u => ∃ v, relB u v
  let SC : Finset (Fin 7) := univ.filter fun u => ∃ v, relC u v
  have hslot_ub (p : Fin 7 × Fin 7) :
      (slots p).card ≤
        1 + 2 * ((if relA p.1 p.2 then 1 else 0) + (if relA p.2 p.1 then 1 else 0)) +
            ((if relB p.1 p.2 then 1 else 0) + (if relB p.2 p.1 then 1 else 0)) +
            ((if relC p.1 p.2 then 1 else 0) + (if relC p.2 p.1 then 1 else 0)) := by
    obtain ⟨h3, htrip, hdub⟩ := collisionSlots7_classify (x := a p.1) (y := a p.2)
      ((hord_eq p.1).symm ▸ hbig)
    change (slots p).card ≤ 3 at h3
    by_cases hc3 : 3 ≤ (slots p).card
    · rcases htrip hc3 with h | h
      · have : relA p.1 p.2 := h
        rw [if_pos this]; omega
      · have : relA p.2 p.1 := h
        rw [if_pos this]; omega
    · by_cases hc2 : 2 ≤ (slots p).card
      · rcases hdub hc2 with h | h | h | h | h | h
        · have : relA p.1 p.2 := h; rw [if_pos this]; omega
        · have : relA p.2 p.1 := h; rw [if_pos this]; omega
        · have : relB p.1 p.2 := h; rw [if_pos this]; omega
        · have : relB p.2 p.1 := h; rw [if_pos this]; omega
        · have : relC p.1 p.2 := h; rw [if_pos this]; omega
        · have : relC p.2 p.1 := h; rw [if_pos this]; omega
      · omega
  have hsum_rel (R : Fin 7 → Fin 7 → Prop) (hno_self : ∀ u, ¬ R u u)
      (hfun : ∀ u v₁ v₂, R u v₁ → R u v₂ → v₁ = v₂) :
      ∑ p ∈ incPairs, ((if R p.1 p.2 then 1 else 0) + (if R p.2 p.1 then 1 else 0)) =
      (univ.filter fun u : Fin 7 => ∃ v, R u v).card := by
    have hsplit :
        ∑ p ∈ incPairs, ((if R p.1 p.2 then 1 else 0) + (if R p.2 p.1 then 1 else 0)) =
        ∑ p : Fin 7 × Fin 7, if R p.1 p.2 then 1 else 0 := by
      rw [Finset.sum_add_distrib]
      let gtPairs : Finset (Fin 7 × Fin 7) := univ.filter fun p => p.2 < p.1
      let eqPairs : Finset (Fin 7 × Fin 7) := univ.filter fun p => p.1 = p.2
      have hgt : ∑ p ∈ incPairs, (if R p.2 p.1 then 1 else 0) =
          ∑ p ∈ gtPairs, if R p.1 p.2 then 1 else 0 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · intro q hq; exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩, rfl⟩
        · intro p _; rfl
      rw [hgt]
      have hpart : (univ : Finset (Fin 7 × Fin 7)) = incPairs ∪ gtPairs ∪ eqPairs := by
        ext p; simp only [incPairs, gtPairs, eqPairs, mem_union, mem_filter, mem_univ, true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint incPairs gtPairs := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (incPairs ∪ gtPairs) eqPairs := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have he := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h
        · have := (mem_filter.mp h).2; omega
        · have := (mem_filter.mp h).2; omega
      have hz : ∑ p ∈ eqPairs, (if R p.1 p.2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have he : p.1 = p.2 := (mem_filter.mp hp).2
          rw [if_neg (he ▸ hno_self p.1)]
      symm
      rw [hpart, sum_union hd2, sum_union hd1, hz, add_zero]
    rw [hsplit, Fintype.sum_prod_type, Finset.card_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hex : ∃ v, R u v
    · rw [if_pos hex]
      obtain ⟨v₀, hv₀⟩ := hex
      rw [Finset.sum_eq_single v₀]
      · exact if_pos hv₀
      · intro v _ hne; exact if_neg fun h => hne (hfun u v v₀ h hv₀)
      · intro h; exact (h (mem_univ v₀)).elim
    · rw [if_neg hex]
      exact Finset.sum_eq_zero fun v _ => if_neg fun h => hex ⟨v, h⟩
  have hsumA : ∑ p ∈ incPairs, ((if relA p.1 p.2 then 1 else 0) + (if relA p.2 p.1 then 1 else 0)) = SA.card :=
    hsum_rel relA hno_selfA (fun u v₁ v₂ h1 h2 => ha (h1.symm.trans h2))
  have hsumB : ∑ p ∈ incPairs, ((if relB p.1 p.2 then 1 else 0) + (if relB p.2 p.1 then 1 else 0)) = SB.card :=
    hsum_rel relB hno_selfB (fun u v₁ v₂ h1 h2 => ha (h1.symm.trans h2))
  have hsumC : ∑ p ∈ incPairs, ((if relC p.1 p.2 then 1 else 0) + (if relC p.2 p.1 then 1 else 0)) = SC.card :=
    hsum_rel relC hno_selfC (fun u v₁ v₂ h1 h2 => ha (hpow2_inj (h1.symm.trans h2)))
  have hmain_ub : ∑ p ∈ incPairs, (slots p).card ≤ 21 + 2 * SA.card + SB.card + SC.card := by
    have h1 := sum_le_sum fun p (_ : p ∈ incPairs) => hslot_ub p
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsumA, hsumB, hsumC] at h1
    have hc21 : ∑ _p ∈ incPairs, (1 : ℕ) = 21 := by
      rw [sum_const, smul_eq_mul, mul_one]; decide +kernel
    omega
  -- Step 2: Prove 2 * SA.card + SB.card + SC.card <= 20
  suffices hbound : 2 * SA.card + SB.card + SC.card ≤ 20 by
    change ∑ p ∈ incPairs, (slots p).card ≤ 41
    omega
  have hSA_le7 : SA.card ≤ 7 := by
    calc SA.card ≤ (univ : Finset (Fin 7)).card := card_le_card (subset_univ _)
      _ = 7 := by simp
  by_cases hA4 : SA.card ≤ 4
  · -- Case 1: |A| <= 4 -> #(SB ∩ SC) <= |A|, so |B| + |C| <= 7 + |A|
    have hmap_ex (u : Fin 7) (hu : u ∈ SB ∩ SC) : ∃ w : Fin 7, relC u w ∧ w ∈ SA := by
      obtain ⟨huB, huC⟩ := mem_inter.mp hu
      obtain ⟨w₁, hw₁⟩ := (mem_filter.mp huB).2
      obtain ⟨w₂, hw₂⟩ := (mem_filter.mp huC).2
      exact ⟨w₂, hw₂, mem_filter.mpr ⟨mem_univ _, w₁, hw₂.symm.trans hw₁⟩⟩
    have hinter_le : (SB ∩ SC).card ≤ SA.card := by
      refine Finset.card_le_card_of_injOn
        (fun u => if h : u ∈ SB ∩ SC then (hmap_ex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu' : u ∈ SB ∩ SC := Finset.mem_coe.mp hu
        simp only [Finset.mem_coe, dif_pos hu']
        exact (hmap_ex u hu').choose_spec.2
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' : u₁ ∈ SB ∩ SC := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ SB ∩ SC := Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁', dif_pos hu₂'] at heq
        have h1 : a u₁ ^ 3 = a (hmap_ex u₁ hu₁').choose ^ 2 := (hmap_ex u₁ hu₁').choose_spec.1
        have h2 : a u₂ ^ 3 = a (hmap_ex u₂ hu₂').choose ^ 2 := (hmap_ex u₂ hu₂').choose_spec.1
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hunion_le : (SB ∪ SC).card ≤ 7 := by
      calc (SB ∪ SC).card ≤ (univ : Finset (Fin 7)).card := card_le_card (subset_univ _)
        _ = 7 := by simp
    have hadd := card_union_add_card_inter SB SC
    omega
  by_cases hA7 : SA.card = 7
  · -- Case 2: |A| = 7 -> A is a 7-cycle, d = 127, |B| = |C| = 0
    have hallA : ∀ u : Fin 7, ∃ v : Fin 7, relA u v := by
      have heq : SA = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hA7])
      intro u
      have hm : u ∈ SA := heq ▸ mem_univ u
      exact (mem_filter.mp hm).2
    let nextA : Fin 7 → Fin 7 := fun u => (hallA u).choose
    have hnextA (u : Fin 7) : a u ^ 2 = a (nextA u) := (hallA u).choose_spec
    have hnextA_inj : Function.Injective nextA := fun u₁ u₂ h =>
      ha (hpow2_inj ((hnextA u₁).trans ((congrArg a h).trans (hnextA u₂).symm)))
    have hiter (u : Fin 7) (k : ℕ) : a (nextA^[k] u) = a u ^ (2 ^ k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← hnextA, ih, ← pow_mul, ← pow_succ]
    have hno_cyc (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) : nextA^[k] 0 ≠ 0 := by
      intro h
      have hp : a 0 ^ (2 ^ k) = a 0 ^ 1 := by
        rw [← hiter 0 k, h, pow_one]
      have hmem_s : (if 2 ^ k < 1 then 1 - 2 ^ k else 2 ^ k - 1) ∈ smallRelList7 := by
        interval_cases k <;> decide
      exact hkill_pow 0 hmem_s hp
    have horb_inj : Function.Injective (fun k : Fin 7 => nextA^[k.val] 0) := by
      intro i j hij
      dsimp only at hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso
        have hdiff : nextA^[j.val - i.val] 0 = 0 := by
          apply hnextA_inj.iterate i.val
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hij]
        exact hno_cyc (j.val - i.val) (by omega) (by omega) hdiff
      · exact Fin.ext heq
      · exfalso
        have hdiff : nextA^[i.val - j.val] 0 = 0 := by
          apply hnextA_inj.iterate j.val
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le, hij.symm]
        exact hno_cyc (i.val - j.val) (by omega) (by omega) hdiff
    have horb_surj : Function.Surjective (fun k : Fin 7 => nextA^[k.val] 0) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨horb_inj, rfl⟩).2
    have hcyc7 : nextA^[7] 0 = 0 := by
      obtain ⟨k, hk⟩ := horb_surj (nextA^[7] 0)
      dsimp only at hk
      by_cases hk0 : k.val = 0
      · simpa [hk0] using hk.symm
      · exfalso
        have hdiff : nextA^[7 - k.val] 0 = 0 := by
          apply hnextA_inj.iterate k.val
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega), hk]
        exact hno_cyc (7 - k.val) (by omega) (by omega) hdiff
    have hd127_dvd : d ∣ 127 := by
      have hp : a 0 ^ 128 = a 0 ^ 1 := by
        have := hiter 0 7; rw [hcyc7] at this; simpa using this.symm
      have hm := pow_eq_pow_iff_modEq.mp hp
      exact hm.symm.dvd'
    have hd127 : d = 127 :=
      mod127_dvd_eq ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd127_dvd)⟩ hbig hd127_dvd
    have hSB0 : SB = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨v, hv⟩ := (mem_filter.mp hu).2
      obtain ⟨i, hi⟩ := horb_surj u
      obtain ⟨j, hj⟩ := horb_surj v
      dsimp only at hi hj
      rw [← hi, ← hj] at hv
      change a (nextA^[i.val] 0) ^ 3 = a (nextA^[j.val] 0) at hv
      rw [hiter 0 i.val, hiter 0 j.val, ← pow_mul, Nat.mul_comm] at hv
      have hm := pow_eq_pow_iff_modEq.mp hv
      rw [show orderOf (a 0) = 127 from hd127] at hm
      exact mod127_no_B i j hm
    have hSC0 : SC = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨v, hv⟩ := (mem_filter.mp hu).2
      obtain ⟨i, hi⟩ := horb_surj u
      obtain ⟨j, hj⟩ := horb_surj v
      dsimp only at hi hj
      rw [← hi, ← hj] at hv
      change a (nextA^[i.val] 0) ^ 3 = a (nextA^[j.val] 0) ^ 2 at hv
      rw [hiter 0 i.val, hiter 0 j.val, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ i.val) 3,
        Nat.mul_comm (2 ^ j.val) 2] at hv
      have hm := pow_eq_pow_iff_modEq.mp hv
      rw [show orderOf (a 0) = 127 from hd127] at hm
      exact mod127_no_C i j hm
    rw [hSB0, hSC0, card_empty]; omega
  -- Cases 3 & 4: SA.card ∈ {5, 6}, decompose A into Starts.card = 7 - SA.card directed paths
  have hA56 : SA.card = 6 ∨ SA.card = 5 := by omega
  let prevA (u : Fin 7) : Option (Fin 7) :=
    if h : ∃ w, relA w u then some h.choose else none
  have hprev_some (u w : Fin 7) (h : prevA u = some w) : relA w u := by
    dsimp only [prevA] at h
    by_cases hex : ∃ z, relA z u
    · rw [dif_pos hex] at h
      have heq := Option.some.inj h; rw [← heq]; exact hex.choose_spec
    · rw [dif_neg hex] at h; cases h
  have hprev_none (u : Fin 7) (h : prevA u = none) : ∀ w, ¬ relA w u := by
    dsimp only [prevA] at h
    by_cases hex : ∃ z, relA z u
    · rw [dif_pos hex] at h; cases h
    · intro w hw; exact hex ⟨w, hw⟩
  have hprev_unique (u w : Fin 7) (hw : relA w u) : prevA u = some w := by
    have hex : ∃ z, relA z u := ⟨w, hw⟩
    dsimp only [prevA]; rw [dif_pos hex]
    exact congrArg Option.some (ha (hpow2_inj (hex.choose_spec.trans hw.symm)))
  let Starts : Finset (Fin 7) := univ.filter fun u => prevA u = none
  have hIn_card : (univ.filter fun u : Fin 7 => ∃ w, relA w u).card = SA.card := by
    refine Finset.card_bij (fun u hu => (mem_filter.mp hu).2.choose) ?_ ?_ ?_
    · intro u hu; exact mem_filter.mpr ⟨mem_univ _, u, (mem_filter.mp hu).2.choose_spec⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (mem_filter.mp hu₁).2.choose_spec
      have h2 := (mem_filter.mp hu₂).2.choose_spec
      rw [h] at h1; exact ha (h1.symm.trans h2)
    · intro w hw
      obtain ⟨u, hu⟩ := (mem_filter.mp hw).2
      have hm : u ∈ univ.filter fun z : Fin 7 => ∃ w, relA w z := mem_filter.mpr ⟨mem_univ _, w, hu⟩
      refine ⟨u, hm, ?_⟩
      have hs := (mem_filter.mp hm).2.choose_spec
      exact ha (hpow2_inj (hs.trans hu.symm))
  have hStarts_card : Starts.card = 7 - SA.card := by
    have hdisj : Disjoint Starts (univ.filter fun u : Fin 7 => ∃ w, relA w u) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨w, hw⟩ := (mem_filter.mp h2).2
      exact hprev_none u (mem_filter.mp h1).2 w hw
    have hunion : Starts ∪ (univ.filter fun u : Fin 7 => ∃ w, relA w u) = univ := by
      ext u; simp only [Starts, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : ∃ w, relA w u
      · exact Or.inr h
      · left; dsimp only [prevA]; rw [dif_neg h]
    have hsum := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin, hIn_card] at hsum
    omega
  let back : ℕ → Fin 7 → Fin 7 := iterPrev prevA
  have hback_pow (u : Fin 7) : ∀ k, (∀ j < k, prevA (back j u) ≠ none) →
      a u = a (back k u) ^ (2 ^ k) := by
    intro k hk
    induction k with
    | zero => simp [back, iterPrev]
    | succ k ih =>
      have hk' := ih (fun j hj => hk j (by omega))
      have hne := hk k (Nat.lt_succ_self k)
      cases hp : prevA (back k u) with
      | none => exact (hne hp).elim
      | some w =>
        have hrel : a w ^ 2 = a (back k u) := hprev_some _ _ hp
        have hstep : back (k + 1) u = w := by simp only [back, iterPrev, hp]
        rw [hstep, hk', ← hrel, ← pow_mul, Nat.mul_comm 2 (2 ^ k), ← pow_succ]
  have hback_reach (u : Fin 7) : ∃ k, k < 7 ∧ prevA (back k u) = none := by
    by_contra hno
    push Not at hno
    have hpow_all (k : ℕ) (hk : k ≤ 7) : a u = a (back k u) ^ (2 ^ k) :=
      hback_pow u k (fun j hj => hno j (by omega))
    have hno_eq_le6 : ∀ i j : ℕ, i < j → j ≤ 7 → j - i ≤ 6 → back i u ≠ back j u := by
      intro i j hij hj7 hdiff heq
      have h1 : (a (back i u) ^ 1) ^ (2 ^ i) = (a (back i u) ^ (2 ^ (j - i))) ^ (2 ^ i) := by
        rw [pow_one, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le, ← hpow_all i (by omega),
          hpow_all j hj7, heq]
      have h2 : a (back i u) ^ 1 = a (back i u) ^ (2 ^ (j - i)) := hpow2k_inj i h1
      have hmem_s : (if 1 < 2 ^ (j - i) then 2 ^ (j - i) - 1 else 1 - 2 ^ (j - i)) ∈ smallRelList7 := by
        set t := j - i
        have ht1 : 1 ≤ t := by omega
        have ht6 : t ≤ 6 := by omega
        interval_cases t <;> decide
      exact hkill_pow (back i u) hmem_s h2
    -- All 7 values back 0 u, ..., back 6 u are pairwise distinct, hence cover Fin 7
    have hinj7 : Function.Injective (fun k : Fin 7 => back k.val u) := by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (hno_eq_le6 i.val j.val hlt (by omega) (by omega) hij).elim
      · exact Fin.ext heq
      · exact (hno_eq_le6 j.val i.val hgt (by omega) (by omega) hij.symm).elim
    have hsurj7 : Function.Surjective (fun k : Fin 7 => back k.val u) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj7, rfl⟩).2
    have hStarts_empty : Starts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨k, hk⟩ := hsurj7 s
      dsimp only at hk
      rw [← hk] at hs
      exact hno k.val k.isLt (mem_filter.mp hs).2
    rw [hStarts_empty, card_empty] at hStarts_card
    omega
  let off (u : Fin 7) : ℕ := Nat.find (hback_reach u)
  let comp (u : Fin 7) : Fin 7 := back (off u) u
  have hoff_lt (u : Fin 7) : off u < 7 := (Nat.find_spec (hback_reach u)).1
  have hcomp_mem (u : Fin 7) : comp u ∈ Starts :=
    mem_filter.mpr ⟨mem_univ _, (Nat.find_spec (hback_reach u)).2⟩
  have hoff_min (u : Fin 7) (j : ℕ) (hj : j < off u) : prevA (back j u) ≠ none := by
    intro h
    exact Nat.find_min (hback_reach u) hj ⟨by have := hoff_lt u; omega, h⟩
  have ha_comp_off (u : Fin 7) : a u = a (comp u) ^ (2 ^ (off u)) :=
    hback_pow u (off u) (hoff_min u)
  have hback_prev (u w : Fin 7) (hp : prevA u = some w) : ∀ k, back (k + 1) u = back k w := by
    intro k; induction k with
    | zero => simp only [back, iterPrev, hp]
    | succ k ih =>
      change (match prevA (back (k + 1) u) with | some z => z | none => back (k + 1) u) =
        (match prevA (back k w) with | some z => z | none => back k w)
      rw [ih]
  have hoff_prev (u w : Fin 7) (hp : prevA u = some w) : off u = off w + 1 ∧ comp u = comp w := by
    have h1 : off u ≤ off w + 1 := by
      apply Nat.find_le
      refine ⟨?_, ?_⟩
      · by_contra hge
        -- off w = 6 would mean w has 7 distinct predecessors, impossible since comp w ∈ Starts
        have hlt_w := hoff_lt w
        have heq6 : off w = 6 := by omega
        -- Actually back 0 u, ..., back 7 u: check directly below!
        -- Wait: if off w = 6 then 7 distinct elements back 0 w..back 6 w PLUS u (distinct from all!) gives 8 > 7!
        have hpow_w (j : ℕ) (hj : j ≤ 6) : a w = a (back j w) ^ (2 ^ j) :=
          hback_pow w j (fun i hi => hoff_min w i (by omega))
        have hpow_u (j : ℕ) (hj : j ≤ 7) : a u = a (back j u) ^ (2 ^ j) := by
          cases j with
          | zero => simp [back, iterPrev]
          | succ j =>
            rw [hback_prev u w hp j, ← hprev_some u w hp, hpow_w j (by omega), ← pow_mul, ← pow_succ]
        have hdistinct : ∀ i j : ℕ, i < j → j ≤ 7 → back i u ≠ back j u := by
          intro i j hij hj7 heq
          have he : (a (back i u) ^ 1) ^ (2 ^ i) = (a (back i u) ^ (2 ^ (j - i))) ^ (2 ^ i) := by
            rw [pow_one, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le, ← hpow_u i (by omega),
              hpow_u j hj7, heq]
          have h2 : a (back i u) ^ 1 = a (back i u) ^ (2 ^ (j - i)) := hpow2k_inj i he
          by_cases hle6 : j - i ≤ 6
          · have hmem_s : (if 1 < 2 ^ (j - i) then 2 ^ (j - i) - 1 else 1 - 2 ^ (j - i)) ∈ smallRelList7 := by
              set t := j - i
              have ht1 : 1 ≤ t := by omega
              have ht6 : t ≤ 6 := by omega
              interval_cases t <;> decide
            exact hkill_pow (back i u) hmem_s h2
          · have hi0 : i = 0 := by omega
            have hj7' : j = 7 := by omega
            subst hi0 hj7'
            have : back 7 u = back 6 w := hback_prev u w hp 6
            rw [← heq] at this
            change u = back 6 w at this
            have hnone_u : prevA u = none := by
              rw [this, ← heq6]; exact (Nat.find_spec (hback_reach w)).2
            rw [hp] at hnone_u; cases hnone_u
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin 8 => back k.val u) (by simp)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hdistinct i.val j.val hlt (by omega) heq
        · exact hdistinct j.val i.val hgt (by omega) heq.symm
      · rw [hback_prev u w hp (off w)]; exact (Nat.find_spec (hback_reach w)).2
    have h2 : off w + 1 ≤ off u := by
      have hpos : 0 < off u := by
        by_contra h0
        have hz : off u = 0 := by omega
        have hn : prevA (back (off u) u) = none := (Nat.find_spec (hback_reach u)).2
        rw [hz] at hn
        change prevA u = none at hn
        rw [hp] at hn; cases hn
      have hle : off w ≤ off u - 1 := by
        apply Nat.find_le
        refine ⟨by have := hoff_lt u; omega, ?_⟩
        have hspec : prevA (back (off u) u) = none := (Nat.find_spec (hback_reach u)).2
        rw [← Nat.sub_add_cancel hpos, hback_prev u w hp (off u - 1)] at hspec
        exact hspec
      omega
    have heq_off : off u = off w + 1 := le_antisymm h1 h2
    refine ⟨heq_off, ?_⟩
    change back (off u) u = back (off w) w
    rw [heq_off, hback_prev u w hp (off w)]
  have hcomp_off_inj : ∀ u v : Fin 7, comp u = comp v → off u = off v → u = v := fun u v hc ho =>
    ha (by rw [ha_comp_off u, ha_comp_off v, hc, ho])
  let Comp (s : Fin 7) : Finset (Fin 7) := univ.filter fun u => comp u = s
  have hComp_off_lt (s : Fin 7) (u : Fin 7) (hu : u ∈ Comp s) : off u < (Comp s).card := by
    have hdown : ∀ k ≤ off u, ∃ z ∈ Comp s, off z = k := by
      intro k hk
      have hstep_ex : ∀ m, m ≤ off u → ∃ z ∈ Comp s, off z = off u - m := by
        intro m; induction m with
        | zero => intro _; exact ⟨u, hu, by omega⟩
        | succ m ih =>
          intro hm
          obtain ⟨z, hz, hoz⟩ := ih (by omega)
          have hpos : 0 < off z := by omega
          have hne : prevA z ≠ none := hoff_min z 0 hpos
          cases hp : prevA z with
          | none => exact (hne hp).elim
          | some w =>
            obtain ⟨ho_eq, hc_eq⟩ := hoff_prev z w hp
            refine ⟨w, mem_filter.mpr ⟨mem_univ _, hc_eq.symm.trans (mem_filter.mp hz).2⟩, by omega⟩
      obtain ⟨z, hz, hoz⟩ := hstep_ex (off u - k) (by omega)
      exact ⟨z, hz, by omega⟩
    have hsub : Finset.range (off u + 1) ⊆ (Comp s).image off := by
      intro k hk
      obtain ⟨z, hz, rfl⟩ := hdown k (by rw [Finset.mem_range] at hk; omega)
      exact mem_image_of_mem off hz
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have himg : ((Comp s).image off).card ≤ (Comp s).card := card_image_le
    omega
  have hComp_off_surj (s : Fin 7) (k : ℕ) (hk : k < (Comp s).card) :
      ∃ u ∈ Comp s, off u = k := by
    have hsub : (Comp s).image off ⊆ Finset.range (Comp s).card := by
      intro m hm
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
      exact Finset.mem_range.mpr (hComp_off_lt s u hu)
    have hcard_eq : ((Comp s).image off).card = (Comp s).card := by
      refine card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq =>
        hcomp_off_inj u₁ u₂
          ((mem_filter.mp (Finset.mem_coe.mp hu₁)).2.trans (mem_filter.mp (Finset.mem_coe.mp hu₂)).2.symm) heq
    have heq := eq_of_subset_of_card_le hsub (by rw [card_range, hcard_eq])
    have hmem : k ∈ (Comp s).image off := by rw [heq]; exact Finset.mem_range.mpr hk
    exact mem_image.mp hmem
  -- Same-component B and C edge classification
  have hsame_B (u w : Fin 7) (hc : comp u = comp w) (hB : relB u w) :
      (off u = 0 ∧ off w = 6) ∨ (off u = 6 ∧ off w = 0) := by
    have hku := hoff_lt u; have hkw := hoff_lt w
    have hp : a (comp u) ^ (3 * 2 ^ (off u)) = a (comp u) ^ (2 ^ (off w)) := by
      have h1 : a u ^ 3 = a w := hB
      rw [ha_comp_off u, ha_comp_off w, ← hc, ← pow_mul, Nat.mul_comm] at h1
      exact h1
    by_cases hle : off u ≤ off w
    · have hp' : (a (comp u) ^ 3) ^ (2 ^ (off u)) =
          (a (comp u) ^ (2 ^ (off w - off u))) ^ (2 ^ (off u)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]; exact hp
      have h2 : a (comp u) ^ 3 = a (comp u) ^ (2 ^ (off w - off u)) := hpow2k_inj (off u) hp'
      by_cases h5 : off w - off u ≤ 5
      · exfalso
        have hmem_s : (if 3 < 2 ^ (off w - off u) then 2 ^ (off w - off u) - 3
            else 3 - 2 ^ (off w - off u)) ∈ smallRelList7 := by
          set t := off w - off u
          have ht5 : t ≤ 5 := by omega
          interval_cases t <;> decide
        exact hkill_pow (comp u) hmem_s h2
      · left; omega
    · have hlt : off w < off u := by omega
      have hp' : (a (comp u) ^ (3 * 2 ^ (off u - off w))) ^ (2 ^ (off w)) =
          (a (comp u) ^ 1) ^ (2 ^ (off w)) := by
        rw [pow_one, ← pow_mul, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]; exact hp
      have h2 : a (comp u) ^ (3 * 2 ^ (off u - off w)) = a (comp u) ^ 1 := hpow2k_inj (off w) hp'
      by_cases h5 : off u - off w ≤ 5
      · exfalso
        have hmem_s : (if 3 * 2 ^ (off u - off w) < 1 then 1 - 3 * 2 ^ (off u - off w)
            else 3 * 2 ^ (off u - off w) - 1) ∈ smallRelList7 := by
          set t := off u - off w
          have ht1 : 1 ≤ t := by omega
          have ht5 : t ≤ 5 := by omega
          interval_cases t <;> decide
        exact hkill_pow (comp u) hmem_s h2
      · right; omega
  have hsame_C (u w : Fin 7) (hc : comp u = comp w) (hC : relC u w) :
      (off u = 0 ∧ off w = 5) ∨ (off u = 1 ∧ off w = 6) := by
    have hku := hoff_lt u; have hkw := hoff_lt w
    have hp : a (comp u) ^ (3 * 2 ^ (off u)) = a (comp u) ^ (2 ^ (off w + 1)) := by
      have h1 : a u ^ 3 = a w ^ 2 := hC
      rw [ha_comp_off u, ha_comp_off w, ← hc, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ off u) 3,
        ← pow_succ] at h1
      exact h1
    by_cases hle : off u ≤ off w + 1
    · have hp' : (a (comp u) ^ 3) ^ (2 ^ (off u)) =
          (a (comp u) ^ (2 ^ (off w + 1 - off u))) ^ (2 ^ (off u)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]; exact hp
      have h2 : a (comp u) ^ 3 = a (comp u) ^ (2 ^ (off w + 1 - off u)) := hpow2k_inj (off u) hp'
      by_cases h6 : off w + 1 - off u = 6
      · omega
      · exfalso
        have hmem_s : (if 3 < 2 ^ (off w + 1 - off u) then 2 ^ (off w + 1 - off u) - 3
            else 3 - 2 ^ (off w + 1 - off u)) ∈ smallRelList7 := by
          set t := off w + 1 - off u
          have ht7 : t ≤ 7 := by omega
          interval_cases t <;> first | omega | decide
        exact hkill_pow (comp u) hmem_s h2
    · exfalso
      have hlt : off w + 1 < off u := by omega
      have hp' : (a (comp u) ^ (3 * 2 ^ (off u - (off w + 1)))) ^ (2 ^ (off w + 1)) =
          (a (comp u) ^ 1) ^ (2 ^ (off w + 1)) := by
        rw [pow_one, ← pow_mul, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]; exact hp
      have h2 : a (comp u) ^ (3 * 2 ^ (off u - (off w + 1))) = a (comp u) ^ 1 :=
        hpow2k_inj (off w + 1) hp'
      have hmem_s : (if 3 * 2 ^ (off u - (off w + 1)) < 1 then 1 - 3 * 2 ^ (off u - (off w + 1))
          else 3 * 2 ^ (off u - (off w + 1)) - 1) ∈ smallRelList7 := by
        set t := off u - (off w + 1)
        have ht1 : 1 ≤ t := by omega
        have ht5 : t ≤ 5 := by omega
        interval_cases t <;> decide
      exact hkill_pow (comp u) hmem_s h2
  rcases hA56 with hA6 | hA5
  · -- Case 3: |A| = 6 -> single start s0, |B| <= 2, |C| <= 2 -> 12 + 2 + 2 = 16 <= 20
    have hS1 : Starts.card = 1 := by omega
    obtain ⟨s0, hs0_eq⟩ := Finset.card_eq_one.mp hS1
    have hcomp_all (u : Fin 7) : comp u = s0 := by
      have hm := hcomp_mem u; rw [hs0_eq, mem_singleton] at hm; exact hm
    have hSB_le2 : SB.card ≤ 2 := by
      have hsub : SB.image off ⊆ {0, 6} := by
        intro k hk
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
        obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
        rcases hsame_B u w ((hcomp_all u).trans (hcomp_all w).symm) hw with ⟨h0, _⟩ | ⟨h6, _⟩
        · simp [h0]
        · simp [h6]
      have hinj : (SB : Set (Fin 7)).InjOn off := fun u₁ _ u₂ _ heq =>
        hcomp_off_inj u₁ u₂ ((hcomp_all u₁).trans (hcomp_all u₂).symm) heq
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans card_le_two
    have hSC_le2 : SC.card ≤ 2 := by
      have hsub : SC.image off ⊆ {0, 1} := by
        intro k hk
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
        obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
        rcases hsame_C u w ((hcomp_all u).trans (hcomp_all w).symm) hw with ⟨h0, _⟩ | ⟨h1, _⟩
        · simp [h0]
        · simp [h1]
      have hinj : (SC : Set (Fin 7)).InjOn off := fun u₁ _ u₂ _ heq =>
        hcomp_off_inj u₁ u₂ ((hcomp_all u₁).trans (hcomp_all u₂).symm) heq
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans card_le_two
    omega
  · -- Case 4: |A| = 5 -> two starts {s0, s1}, sizes (6, 1), (5, 2), or (4, 3)
    have hS2 : Starts.card = 2 := by omega
    obtain ⟨t0, t1, htne, hteq⟩ := Finset.card_eq_two.mp hS2
    have horder : ∃ s0 s1 : Fin 7, s0 ≠ s1 ∧ Starts = {s0, s1} ∧ (Comp s1).card ≤ (Comp s0).card := by
      by_cases hle : (Comp t1).card ≤ (Comp t0).card
      · exact ⟨t0, t1, htne, hteq, hle⟩
      · exact ⟨t1, t0, htne.symm, by rw [hteq, Finset.pair_comm], by omega⟩
    obtain ⟨s0, s1, hsne, hSeq, hle_comp⟩ := horder
    let C0 := Comp s0
    let C1 := Comp s1
    have hle_C : C1.card ≤ C0.card := hle_comp
    have hC0_off_lt (u : Fin 7) (hu : u ∈ C0) : off u < C0.card := hComp_off_lt s0 u hu
    have hC1_off_lt (u : Fin 7) (hu : u ∈ C1) : off u < C1.card := hComp_off_lt s1 u hu
    have hC0_off_surj (k : ℕ) (hk : k < C0.card) : ∃ u ∈ C0, off u = k := hComp_off_surj s0 k hk
    have hC1_off_surj (k : ℕ) (hk : k < C1.card) : ∃ u ∈ C1, off u = k := hComp_off_surj s1 k hk
    have hC_disj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      exact hsne ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
    have hC_union : C0 ∪ C1 = univ := by
      ext u; simp only [C0, C1, Comp, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have hm := hcomp_mem u; rw [hSeq, mem_insert, mem_singleton] at hm; exact hm
    have hC_sum : C0.card + C1.card = 7 := by
      rw [← card_union_of_disjoint hC_disj, hC_union, card_univ, Fintype.card_fin]
    have hC0_pos : 1 ≤ C0.card := by
      have hm : s0 ∈ C0 := mem_filter.mpr ⟨mem_univ _, by
        have h0 : off s0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_le ⟨by decide,
          (mem_filter.mp (by rw [hSeq]; simp : s0 ∈ Starts)).2⟩)
        change back (off s0) s0 = s0; rw [h0]; rfl⟩
      exact Finset.card_pos.mpr ⟨s0, hm⟩
    have hC1_pos : 1 ≤ C1.card := by
      have hm : s1 ∈ C1 := mem_filter.mpr ⟨mem_univ _, by
        have h0 : off s1 = 0 := Nat.eq_zero_of_le_zero (Nat.find_le ⟨by decide,
          (mem_filter.mp (by rw [hSeq]; simp : s1 ∈ Starts)).2⟩)
        change back (off s1) s1 = s1; rw [h0]; rfl⟩
      exact Finset.card_pos.mpr ⟨s1, hm⟩
    have hoff_le5 (u : Fin 7) : off u ≤ 5 := by
      have hm : u ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ u
      rcases mem_union.mp hm with h0 | h1
      · have := hC0_off_lt u h0; omega
      · have := hC1_off_lt u h1; omega
    -- No same-component B edges since every off u <= 5
    have hB_cross (u w : Fin 7) (hB : relB u w) : comp u ≠ comp w := by
      intro hc
      rcases hsame_B u w hc hB with ⟨_, h6⟩ | ⟨h6, _⟩
      · have := hoff_le5 w; omega
      · have := hoff_le5 u; omega
    -- Cross-component B edges: #(SB ∩ C0) <= C1.card and #(SB ∩ C1) <= C1.card
    have hSB_C0_le : (SB ∩ C0).card ≤ C1.card := by
      have hex (u : Fin 7) (hu : u ∈ SB ∩ C0) : ∃ w ∈ C1, relB u w := by
        obtain ⟨huB, hu0⟩ := mem_inter.mp hu
        obtain ⟨w, hw⟩ := (mem_filter.mp huB).2
        have hne := hB_cross u w hw
        have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exact (hne ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
        · exact ⟨w, hw1, hw⟩
      refine Finset.card_le_card_of_injOn
        (fun u => if h : u ∈ SB ∩ C0 then (hex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu' : u ∈ SB ∩ C0 := Finset.mem_coe.mp hu
        simp only [Finset.mem_coe, dif_pos hu']; exact (hex u hu').choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' : u₁ ∈ SB ∩ C0 := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ SB ∩ C0 := Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁', dif_pos hu₂'] at heq
        have h1 : a u₁ ^ 3 = a (hex u₁ hu₁').choose := (hex u₁ hu₁').choose_spec.2
        have h2 : a u₂ ^ 3 = a (hex u₂ hu₂').choose := (hex u₂ hu₂').choose_spec.2
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hSB_C1_le : (SB ∩ C1).card ≤ C1.card := card_le_card Finset.inter_subset_right
    have hSB_split : SB.card = (SB ∩ C0).card + (SB ∩ C1).card := by
      rw [← card_union_of_disjoint (hC_disj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, hC_union, Finset.inter_univ]
    -- Cross-component C edges from C0 to C1 (plus at most 1 same-comp C edge if C0.card = 6)
    let SC_cross0 : Finset (Fin 7) := C0.filter fun u => ∃ w ∈ C1, relC u w
    have hSC_cross0_le : SC_cross0.card ≤ C1.card := by
      have hex (u : Fin 7) (hu : u ∈ SC_cross0) : ∃ w ∈ C1, relC u w := (mem_filter.mp hu).2
      refine Finset.card_le_card_of_injOn
        (fun u => if h : u ∈ SC_cross0 then (hex u h).choose else 0) ?_ ?_
      · intro u hu
        have hu' : u ∈ SC_cross0 := Finset.mem_coe.mp hu
        simp only [Finset.mem_coe, dif_pos hu']; exact (hex u hu').choose_spec.1
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' : u₁ ∈ SC_cross0 := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ SC_cross0 := Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁', dif_pos hu₂'] at heq
        have h1 : a u₁ ^ 3 = a (hex u₁ hu₁').choose ^ 2 := (hex u₁ hu₁').choose_spec.2
        have h2 : a u₂ ^ 3 = a (hex u₂ hu₂').choose ^ 2 := (hex u₂ hu₂').choose_spec.2
        rw [heq] at h1
        exact ha (hpow3_inj (h1.trans h2.symm))
    have hSC_C1_le : (SC ∩ C1).card ≤ C1.card := card_le_card Finset.inter_subset_right
    have hSC_split : SC.card = (SC ∩ C0).card + (SC ∩ C1).card := by
      rw [← card_union_of_disjoint (hC_disj.mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, hC_union, Finset.inter_univ]
    rcases (show (C0.card = 6 ∧ C1.card = 1) ∨ (C0.card = 5 ∧ C1.card = 2) ∨
        (C0.card = 4 ∧ C1.card = 3) by omega) with ⟨h6, h1⟩ | ⟨h5, h2⟩ | ⟨h4, h3⟩
    · -- (6, 1): |B| <= 2, |C| <= 3
      have hSC_C0_le : (SC ∩ C0).card ≤ SC_cross0.card + 1 := by
        obtain ⟨u0, hu0, hou0⟩ := hC0_off_surj 0 (by omega)
        have hsub : SC ∩ C0 ⊆ insert u0 SC_cross0 := by
          intro u hu
          obtain ⟨huC, hu0'⟩ := mem_inter.mp hu
          obtain ⟨w, hw⟩ := (mem_filter.mp huC).2
          have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · have hsame := hsame_C u w ((mem_filter.mp hu0').2.trans (mem_filter.mp hw0).2.symm) hw
            have hwf := hoff_le5 w
            have hou : off u = 0 := by omega
            have heq : u = u0 := hcomp_off_inj u u0
              ((mem_filter.mp hu0').2.trans (mem_filter.mp hu0).2.symm) (hou.trans hou0.symm)
            exact mem_insert.mpr (Or.inl heq)
          · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hu0', w, hw1, hw⟩))
        exact (card_le_card hsub).trans (card_insert_le _ _)
      omega
    · -- (5, 2): no same-comp C edges (off <= 4), |B| <= 4, |C| <= 4
      have hSC_C0_sub : SC ∩ C0 ⊆ SC_cross0 := by
        intro u hu
        obtain ⟨huC, hu0⟩ := mem_inter.mp hu
        obtain ⟨w, hw⟩ := (mem_filter.mp huC).2
        have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exfalso
          have hsame := hsame_C u w ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm) hw
          have hwf := hC0_off_lt w hw0
          omega
        · exact mem_filter.mpr ⟨hu0, w, hw1, hw⟩
      have := card_le_card hSC_C0_sub
      omega
    · -- (4, 3): prove SB.card <= 5 and SC.card <= 5 via A-commutation
      have hC_cross (u w : Fin 7) (hC : relC u w) : comp u ≠ comp w := by
        intro hc
        have hsame := hsame_C u w hc hC
        have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · have := hC0_off_lt w hw0; omega
        · have := hC1_off_lt w hw1; omega
      have hSC_C0_sub : SC ∩ C0 ⊆ SC_cross0 := by
        intro u hu
        obtain ⟨huC, hu0⟩ := mem_inter.mp hu
        obtain ⟨w, hw⟩ := (mem_filter.mp huC).2
        have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
        rcases mem_union.mp hmw with hw0 | hw1
        · exact (hC_cross u w hw ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
        · exact mem_filter.mpr ⟨hu0, w, hw1, hw⟩
      obtain ⟨v0, hv0, hov0⟩ := hC1_off_surj 0 (by omega)
      obtain ⟨v1, hv1, hov1⟩ := hC1_off_surj 1 (by omega)
      obtain ⟨v2, hv2, hov2⟩ := hC1_off_surj 2 (by omega)
      have hv0_eq : a v0 = a s1 := by rw [ha_comp_off v0, (mem_filter.mp hv0).2, hov0]; simp
      have hv1_eq : a v1 = a s1 ^ 2 := by rw [ha_comp_off v1, (mem_filter.mp hv1).2, hov1]; simp
      have hv2_eq : a v2 = a s1 ^ 4 := by rw [ha_comp_off v2, (mem_filter.mp hv2).2, hov2]; norm_num
      have hSB_le5 : SB.card ≤ 5 := by
        by_contra h6
        have hB0 : (SB ∩ C0).card = 3 := by omega
        have hB1 : (SB ∩ C1).card = 3 := by omega
        -- Every v ∈ C1 is hit by some u ∈ C0 via relB
        have hex0 (u : Fin 7) (hu : u ∈ SB ∩ C0) : ∃ w ∈ C1, relB u w := by
          obtain ⟨huB, hu0⟩ := mem_inter.mp hu
          obtain ⟨w, hw⟩ := (mem_filter.mp huB).2
          have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact (hB_cross u w hw ((mem_filter.mp hu0).2.trans (mem_filter.mp hw0).2.symm)).elim
          · exact ⟨w, hw1, hw⟩
        let fB : Fin 7 → Fin 7 := fun u => if h : u ∈ SB ∩ C0 then (hex0 u h).choose else 0
        have hfB_mem : ∀ u ∈ SB ∩ C0, fB u ∈ C1 := fun u hu => by
          simp only [fB, dif_pos hu]; exact (hex0 u hu).choose_spec.1
        have hfB_inj : ((SB ∩ C0 : Finset (Fin 7)) : Set (Fin 7)).InjOn fB := fun u₁ hu₁ u₂ hu₂ heq => by
          have hu₁' : u₁ ∈ SB ∩ C0 := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ SB ∩ C0 := Finset.mem_coe.mp hu₂
          simp only [fB, dif_pos hu₁', dif_pos hu₂'] at heq
          have h1 : a u₁ ^ 3 = a (hex0 u₁ hu₁').choose := (hex0 u₁ hu₁').choose_spec.2
          have h2 : a u₂ ^ 3 = a (hex0 u₂ hu₂').choose := (hex0 u₂ hu₂').choose_spec.2
          rw [heq] at h1; exact ha (hpow3_inj (h1.trans h2.symm))
        have hfB_img : (SB ∩ C0).image fB = C1 := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro w hw; obtain ⟨u, hu, rfl⟩ := mem_image.mp hw; exact hfB_mem u hu
          · rw [card_image_of_injOn hfB_inj, hB0, h3]
        have hhit (v : Fin 7) (hv : v ∈ C1) : ∃ u ∈ C0, relB u v := by
          rw [← hfB_img] at hv
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          refine ⟨u, (mem_inter.mp hu).2, ?_⟩
          simp only [fB, dif_pos hu]; exact (hex0 u hu).choose_spec.2
        obtain ⟨u0, hu0, hBu0⟩ := hhit v0 hv0
        obtain ⟨u1, hu1, hBu1⟩ := hhit v1 hv1
        obtain ⟨u2, hu2, hBu2⟩ := hhit v2 hv2
        have hu01 : relA u0 u1 := hpow3_inj (by
          change (a u0 ^ 2) ^ 3 = a u1 ^ 3
          rw [pow_right_comm, hBu0, hv0_eq, hBu1, hv1_eq])
        have hu12 : relA u1 u2 := hpow3_inj (by
          change (a u1 ^ 2) ^ 3 = a u2 ^ 3
          rw [pow_right_comm, hBu1, hv1_eq, hBu2, hv2_eq, ← pow_mul])
        have ho_u1 : off u1 = off u0 + 1 := (hoff_prev u1 u0 (hprev_unique u1 u0 hu01)).1
        have ho_u2 : off u2 = off u1 + 1 := (hoff_prev u2 u1 (hprev_unique u2 u1 hu12)).1
        have ho_u2_lt : off u2 < 4 := by have := hC0_off_lt u2 hu2; omega
        -- Every v ∈ C1 has a B-image in C0
        have hC1_sub : C1 ⊆ SB := by
          have heq : SB ∩ C1 = C1 := eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hB1, h3])
          intro v hv; rw [← heq] at hv; exact (mem_inter.mp hv).1
        have hout (v : Fin 7) (hv : v ∈ C1) : ∃ w ∈ C0, relB v w := by
          obtain ⟨w, hw⟩ := (mem_filter.mp (hC1_sub hv)).2
          have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact ⟨w, hw0, hw⟩
          · exact (hB_cross v w hw ((mem_filter.mp hv).2.trans (mem_filter.mp hw1).2.symm)).elim
        obtain ⟨w0, hw0, hBw0⟩ := hout v0 hv0
        obtain ⟨w1, hw1, hBw1⟩ := hout v1 hv1
        obtain ⟨w2, hw2, hBw2⟩ := hout v2 hv2
        have hw01 : relA w0 w1 := by
          change a w0 ^ 2 = a w1
          rw [← hBw0, ← hBw1, hv0_eq, hv1_eq, pow_right_comm]
        have hw12 : relA w1 w2 := by
          change a w1 ^ 2 = a w2
          rw [← hBw1, ← hBw2, hv1_eq, hv2_eq, ← pow_mul, ← pow_mul, ← pow_mul]
        have ho_w1 : off w1 = off w0 + 1 := (hoff_prev w1 w0 (hprev_unique w1 w0 hw01)).1
        have ho_w2 : off w2 = off w1 + 1 := (hoff_prev w2 w1 (hprev_unique w2 w1 hw12)).1
        have ho_w2_lt : off w2 < 4 := by have := hC0_off_lt w2 hw2; omega
        have hrel_pow : a s0 ^ (9 * 2 ^ (off u0)) = a s0 ^ (2 ^ (off w0)) := by
          have h1 : a u0 ^ 3 = a s1 := hBu0.trans hv0_eq
          have h2 : a s1 ^ 3 = a w0 := hv0_eq ▸ hBw0
          have h3' : a u0 ^ 9 = a w0 := by
            calc a u0 ^ 9 = (a u0 ^ 3) ^ 3 := by rw [← pow_mul]
              _ = a s1 ^ 3 := by rw [h1]
              _ = a w0 := h2
          rw [ha_comp_off u0, (mem_filter.mp hu0).2, ← pow_mul, Nat.mul_comm (2 ^ off u0) 9,
            ha_comp_off w0, (mem_filter.mp hw0).2] at h3'
          exact h3'
        have hmem_s : (if 9 * 2 ^ (off u0) < 2 ^ (off w0) then 2 ^ (off w0) - 9 * 2 ^ (off u0)
            else 9 * 2 ^ (off u0) - 2 ^ (off w0)) ∈ smallRelList7 := by
          set ku := off u0; set kw := off w0
          have : ku ≤ 1 := by omega
          have : kw ≤ 1 := by omega
          interval_cases ku <;> interval_cases kw <;> decide
        exact hkill_pow s0 hmem_s hrel_pow
      have hSC_le5 : SC.card ≤ 5 := by
        by_contra h6
        have hC0_le := card_le_card hSC_C0_sub
        have hC0_eq : SC_cross0.card = 3 := by omega
        have hC1_eq : (SC ∩ C1).card = 3 := by omega
        have hex0 (u : Fin 7) (hu : u ∈ SC_cross0) : ∃ w ∈ C1, relC u w := (mem_filter.mp hu).2
        let fC : Fin 7 → Fin 7 := fun u => if h : u ∈ SC_cross0 then (hex0 u h).choose else 0
        have hfC_mem : ∀ u ∈ SC_cross0, fC u ∈ C1 := fun u hu => by
          simp only [fC, dif_pos hu]; exact (hex0 u hu).choose_spec.1
        have hfC_inj : (SC_cross0 : Set (Fin 7)).InjOn fC := fun u₁ hu₁ u₂ hu₂ heq => by
          have hu₁' : u₁ ∈ SC_cross0 := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ SC_cross0 := Finset.mem_coe.mp hu₂
          simp only [fC, dif_pos hu₁', dif_pos hu₂'] at heq
          have h1 : a u₁ ^ 3 = a (hex0 u₁ hu₁').choose ^ 2 := (hex0 u₁ hu₁').choose_spec.2
          have h2 : a u₂ ^ 3 = a (hex0 u₂ hu₂').choose ^ 2 := (hex0 u₂ hu₂').choose_spec.2
          rw [heq] at h1; exact ha (hpow3_inj (h1.trans h2.symm))
        have hfC_img : SC_cross0.image fC = C1 := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro w hw; obtain ⟨u, hu, rfl⟩ := mem_image.mp hw; exact hfC_mem u hu
          · rw [card_image_of_injOn hfC_inj, hC0_eq, h3]
        have hhit (v : Fin 7) (hv : v ∈ C1) : ∃ u ∈ C0, relC u v := by
          rw [← hfC_img] at hv
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          refine ⟨u, (mem_filter.mp hu).1, ?_⟩
          simp only [fC, dif_pos hu]; exact (hex0 u hu).choose_spec.2
        obtain ⟨u0, hu0, hCu0⟩ := hhit v0 hv0
        obtain ⟨u1, hu1, hCu1⟩ := hhit v1 hv1
        obtain ⟨u2, hu2, hCu2⟩ := hhit v2 hv2
        have hu01 : relA u0 u1 := hpow3_inj (by
          change (a u0 ^ 2) ^ 3 = a u1 ^ 3
          rw [pow_right_comm, hCu0, hv0_eq, hCu1, hv1_eq, pow_right_comm])
        have hu12 : relA u1 u2 := hpow3_inj (by
          change (a u1 ^ 2) ^ 3 = a u2 ^ 3
          rw [pow_right_comm, hCu1, hv1_eq, hCu2, hv2_eq, ← pow_mul, ← pow_mul, ← pow_mul])
        have ho_u1 : off u1 = off u0 + 1 := (hoff_prev u1 u0 (hprev_unique u1 u0 hu01)).1
        have ho_u2 : off u2 = off u1 + 1 := (hoff_prev u2 u1 (hprev_unique u2 u1 hu12)).1
        have ho_u2_lt : off u2 < 4 := by have := hC0_off_lt u2 hu2; omega
        have hC1_sub : C1 ⊆ SC := by
          have heq : SC ∩ C1 = C1 := eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hC1_eq, h3])
          intro v hv; rw [← heq] at hv; exact (mem_inter.mp hv).1
        have hout (v : Fin 7) (hv : v ∈ C1) : ∃ w ∈ C0, relC v w := by
          obtain ⟨w, hw⟩ := (mem_filter.mp (hC1_sub hv)).2
          have hmw : w ∈ C0 ∪ C1 := by rw [hC_union]; exact mem_univ w
          rcases mem_union.mp hmw with hw0 | hw1
          · exact ⟨w, hw0, hw⟩
          · exact (hC_cross v w hw ((mem_filter.mp hv).2.trans (mem_filter.mp hw1).2.symm)).elim
        obtain ⟨w0, hw0, hCw0⟩ := hout v0 hv0
        obtain ⟨w1, hw1, hCw1⟩ := hout v1 hv1
        obtain ⟨w2, hw2, hCw2⟩ := hout v2 hv2
        have hw01 : relA w0 w1 := hpow2_inj (by
          change (a w0 ^ 2) ^ 2 = a w1 ^ 2
          rw [← hCw0, ← hCw1, hv0_eq, hv1_eq, pow_right_comm])
        have hw12 : relA w1 w2 := hpow2_inj (by
          change (a w1 ^ 2) ^ 2 = a w2 ^ 2
          rw [← hCw1, ← hCw2, hv1_eq, hv2_eq, ← pow_mul, ← pow_mul, ← pow_mul])
        have ho_w1 : off w1 = off w0 + 1 := (hoff_prev w1 w0 (hprev_unique w1 w0 hw01)).1
        have ho_w2 : off w2 = off w1 + 1 := (hoff_prev w2 w1 (hprev_unique w2 w1 hw12)).1
        have ho_w2_lt : off w2 < 4 := by have := hC0_off_lt w2 hw2; omega
        have hrel_pow : a s0 ^ (9 * 2 ^ (off u0)) = a s0 ^ (2 ^ (off w0 + 2)) := by
          have h1 : a u0 ^ 3 = a s1 ^ 2 := by rw [hCu0, hv0_eq]
          have h2 : a s1 ^ 3 = a w0 ^ 2 := by rw [← hv0_eq, hCw0]
          have h3' : a u0 ^ 9 = a w0 ^ 4 := by
            calc a u0 ^ 9 = (a u0 ^ 3) ^ 3 := by rw [← pow_mul]
              _ = (a s1 ^ 2) ^ 3 := by rw [h1]
              _ = (a s1 ^ 3) ^ 2 := pow_right_comm ..
              _ = (a w0 ^ 2) ^ 2 := by rw [h2]
              _ = a w0 ^ 4 := by rw [← pow_mul]
          rw [ha_comp_off u0, (mem_filter.mp hu0).2, ← pow_mul, Nat.mul_comm (2 ^ off u0) 9,
            ha_comp_off w0, (mem_filter.mp hw0).2, ← pow_mul] at h3'
          have hexp : 2 ^ off w0 * 4 = 2 ^ (off w0 + 2) := by
            rw [pow_add]; norm_num
          rw [hexp] at h3'
          exact h3'
        have hmem_s : (if 9 * 2 ^ (off u0) < 2 ^ (off w0 + 2) then 2 ^ (off w0 + 2) - 9 * 2 ^ (off u0)
            else 9 * 2 ^ (off u0) - 2 ^ (off w0 + 2)) ∈ smallRelList7 := by
          set ku := off u0; set kw := off w0
          have : ku ≤ 1 := by omega
          have : kw ≤ 1 := by omega
          interval_cases ku <;> interval_cases kw <;> decide
        exact hkill_pow s0 hmem_s hrel_pow
      omega

/- Part 6: Single-class assembly and main theorem for H3 -/

private theorem exists_perm_seven_single_class {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 8) (a : Fin 7 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 7), Function.Injective (fun i : Fin 7 => a (σ i) ^ (i.val + 1)) := by
  have hbase : a 0 ≠ 1 := by
    intro hx
    have hmem1 : a 1 ∈ zpowers (a 0) := (hclass 1) ▸ mem_zpowers (a 1)
    rw [hx, zpowers_one_eq_bot, mem_bot] at hmem1
    exact ha.ne (show (0 : Fin 7) ≠ 1 by decide) (hx.trans hmem1.symm)
  rcases order_cases_seven hsmall hbase with hsmall_ord | hbig
  · exact exists_perm_seven_small_order a ha hclass hsmall_ord
  · exact exists_perm_seven_large_order hsmall a ha hclass hbig

theorem main_H3 : OMA.R_arxiv_1811_10503_R2_H1_R1.H3 := by
  intro G _ _ hsmall A hcard hblocked
  classical
  let e : Fin 7 ≃ A := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let a : Fin 7 → G := fun i => (e i).val
  have ha : Function.Injective a := fun i j h => e.injective (Subtype.ext h)
  have harange : Set.range a = (A : Set G) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hg; exact ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)⟩
  have hcomp : ∀ i : Fin 7, ∃ j : Fin 7, i ≠ j ∧ zpowers (a i) = zpowers (a j) := by
    intro i
    obtain ⟨x, hxA, hne, k, hk1, hk7, hpow⟩ := hblocked (a i) (e i).property
    let j : Fin 7 := e.symm ⟨x, hxA⟩
    have hj : a j = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxA⟩)
    refine ⟨j, fun h => hne (hj.symm.trans (congrArg a h.symm)), ?_⟩
    exact zpowers_eq_of_small_power_collision hsmall (n := 7) (by decide) (by decide)
      hk1 (by omega) (hj ▸ hpow)
  rcases partition_seven (fun i => zpowers (a i)) hcomp with
    hall | ⟨τ, h01, h23, h34, h45, h56, hsep⟩ |
    ⟨τ, h01, h12, h34, h45, h56, hsep⟩ |
    ⟨τ, h01, h23, h45, h56, hsep02, hsep04, hsep24⟩
  · -- Case (7): single cyclic class
    obtain ⟨σ, hσ⟩ := exists_perm_seven_single_class hsmall a ha hall
    refine ⟨a ∘ σ, ha.comp σ.injective, ?_, hσ⟩
    rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, harange]
  · -- Case (5, 2): pair in slots {1, 7}, 5-tuple in slots {2, 3, 4, 5, 6}
    let x := a (τ 0)
    let y := a (τ 1)
    have hxy : x ≠ y := (ha.comp τ.injective).ne (by decide)
    have hpair := either_pair_orientation hsmall (n := 7) hxy (r := 1) (s := 7) (by decide) (by decide)
    let p1 : G := if x ^ 1 ≠ y ^ 7 then x else y
    let p7 : G := if x ^ 1 ≠ y ^ 7 then y else x
    have hp17 : p1 ^ 1 ≠ p7 ^ 7 := by
      by_cases h : x ^ 1 ≠ y ^ 7
      · dsimp only [p1, p7]; rw [if_pos h, if_pos h]; exact h
      · dsimp only [p1, p7]; rw [if_neg h, if_neg h]; exact hpair.resolve_left h
    have hp_pair : (p1 = x ∧ p7 = y) ∨ (p1 = y ∧ p7 = x) := by
      dsimp [p1, p7]; split_ifs <;> simp
    let a5 : Fin 5 → G := fun k => a (τ ⟨k.val + 2, by omega⟩)
    have ha5_inj : Function.Injective a5 := fun i j h => by
      have := congrArg Fin.val (τ.injective (ha h)); dsimp at this; exact Fin.ext (by omega)
    have ha5_class (k : Fin 5) : zpowers (a5 k) = zpowers (a5 0) := by
      fin_cases k
      · rfl
      · exact h23.symm
      · exact (h23.trans h34).symm
      · exact ((h23.trans h34).trans h45).symm
      · exact (((h23.trans h34).trans h45).trans h56).symm
    obtain ⟨σ5, hσ5⟩ := exists_perm_five_slots23456 hsmall a5 ha5_inj ha5_class
    let b : Fin 7 → G := fun i =>
      if i.val = 0 then p1
      else if h : i.val < 6 then a5 (σ5 ⟨i.val - 1, by omega⟩)
      else p7
    have hb_class (i : Fin 7) :
        (i.val = 0 ∨ i.val = 6) ∧ zpowers (b i) = zpowers (a (τ 0)) ∨
        (1 ≤ i.val ∧ i.val ≤ 5) ∧ zpowers (b i) = zpowers (a (τ 2)) := by
      by_cases h0 : i.val = 0
      · left; refine ⟨Or.inl h0, ?_⟩
        simp only [b, h0, ↓reduceIte]
        rcases hp_pair with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
        · rw [h1]; exact h01.symm
      · by_cases h6 : i.val < 6
        · right; refine ⟨⟨by omega, by omega⟩, ?_⟩
          simp only [b, h0, ↓reduceIte, h6, ↓reduceDIte]
          exact ha5_class _
        · left; refine ⟨Or.inr (by omega), ?_⟩
          simp only [b, h0, ↓reduceIte, h6, ↓reduceDIte]
          rcases hp_pair with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact h01.symm
          · rw [h2]
    have hb_inj : Function.Injective b := by
      intro i j hij
      rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
      rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 < 6) by decide,
            ↓reduceDIte] at hij
          rcases hp_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy hij
          · exact hxy hij.symm
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 < 6) by decide,
            ↓reduceDIte] at hij
          rcases hp_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy hij.symm
          · exact hxy hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b, show ¬ (i.val = 0) by omega, show ¬ (j.val = 0) by omega, ↓reduceIte,
          show i.val < 6 by omega, show j.val < 6 by omega, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (σ5.injective (ha5_inj hij))
        dsimp at heq; exact Fin.ext (by omega)
    have hb_range : Set.range b = (A : Set G) := by
      have hr : Set.range (a ∘ τ) = (A : Set G) := by
        rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, harange]
      rw [← hr]; ext g
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h0 : i.val = 0
        · simp only [b, h0, ↓reduceIte]
          rcases hp_pair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · by_cases h6 : i.val < 6
          · simp only [b, h0, ↓reduceIte, h6, ↓reduceDIte]
            exact ⟨⟨(σ5 ⟨i.val - 1, by omega⟩).val + 2, by omega⟩, rfl⟩
          · simp only [b, h0, ↓reduceIte, h6, ↓reduceDIte]
            rcases hp_pair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
            · exact ⟨1, rfl⟩
            · exact ⟨0, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0
          rcases hp_pair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨0, by simp [b, h1, x]⟩
          · exact ⟨6, by simp [b, h2, x]⟩
        · by_cases hk1 : k = 1
          · subst hk1
            rcases hp_pair with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨6, by simp [b, h2, y]⟩
            · exact ⟨0, by simp [b, h1, y]⟩
          · let j5 : Fin 5 := ⟨k.val - 2, by omega⟩
            let s5 : Fin 5 := σ5.symm j5
            refine ⟨⟨s5.val + 1, by omega⟩, ?_⟩
            have hne0 : ¬ (s5.val + 1 = 0) := by omega
            have hlt6 : s5.val + 1 < 6 := by omega
            simp only [b, hne0, ↓reduceIte, hlt6, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
              s5, Equiv.apply_symm_apply, a5, j5, Function.comp_apply]
            congr 2; ext; dsimp; omega
    refine ⟨b, hb_inj, hb_range, ?_⟩
    intro i j hij
    have hz : zpowers (b i) = zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n := 7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
    rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 < 6) by decide,
          ↓reduceDIte] at hij
        exact hp17 hij
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 < 6) by decide,
          ↓reduceDIte] at hij
        exact hp17 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b, show ¬ (i.val = 0) by omega, show ¬ (j.val = 0) by omega, ↓reduceIte,
        show i.val < 6 by omega, show j.val < 6 by omega, ↓reduceDIte] at hij
      have h1 : i.val + 1 = (i.val - 1) + 2 := by omega
      have h2 : j.val + 1 = (j.val - 1) + 2 := by omega
      rw [h1, h2] at hij
      have heq := congrArg Fin.val (hσ5 (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩) hij)
      dsimp at heq; exact Fin.ext (by omega)
  · -- Case (4, 3): triple in slots {1, 2, 3}, quad in slots {4, 5, 6, 7}
    let a3 : Fin 3 → G := fun k => a (τ ⟨k.val, by omega⟩)
    have ha3_inj : Function.Injective a3 := fun i j h => by
      have := congrArg Fin.val (τ.injective (ha h)); dsimp at this; exact Fin.ext this
    have ha3_class (k : Fin 3) : zpowers (a3 k) = zpowers (a3 0) := by
      fin_cases k
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    obtain ⟨σ3, hσ3⟩ := exists_perm_three_slots123 hsmall a3 ha3_inj ha3_class
    let a4 : Fin 4 → G := fun k => a (τ ⟨k.val + 3, by omega⟩)
    have ha4_inj : Function.Injective a4 := fun i j h => by
      have := congrArg Fin.val (τ.injective (ha h)); dsimp at this; exact Fin.ext (by omega)
    have ha4_class (k : Fin 4) : zpowers (a4 k) = zpowers (a4 0) := by
      fin_cases k
      · rfl
      · exact h34.symm
      · exact (h34.trans h45).symm
      · exact ((h34.trans h45).trans h56).symm
    obtain ⟨σ4, hσ4⟩ := exists_perm_four_slots4567 hsmall a4 ha4_inj ha4_class
    let b : Fin 7 → G := fun i =>
      if h : i.val < 3 then a3 (σ3 ⟨i.val, h⟩) else a4 (σ4 ⟨i.val - 3, by omega⟩)
    have hb_class (i : Fin 7) :
        (i.val < 3 ∧ zpowers (b i) = zpowers (a (τ 0))) ∨
        (3 ≤ i.val ∧ zpowers (b i) = zpowers (a (τ 3))) := by
      by_cases h3 : i.val < 3
      · left; exact ⟨h3, by simp only [b, h3, ↓reduceDIte]; exact ha3_class _⟩
      · right; exact ⟨by omega, by simp only [b, h3, ↓reduceDIte]; exact ha4_class _⟩
    have hb_inj : Function.Injective b := by
      intro i j hij
      rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
      rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
      · simp only [b, hi, hj, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (σ3.injective (ha3_inj hij))
        dsimp at heq; exact Fin.ext heq
      · exact (hsep (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b, show ¬ (i.val < 3) by omega, show ¬ (j.val < 3) by omega, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (σ4.injective (ha4_inj hij))
        dsimp at heq; exact Fin.ext (by omega)
    have hb_range : Set.range b = (A : Set G) := by
      have hr : Set.range (a ∘ τ) = (A : Set G) := by
        rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, harange]
      rw [← hr]; ext g
      constructor
      · rintro ⟨i, rfl⟩
        by_cases h3 : i.val < 3
        · simp only [b, h3, ↓reduceDIte]; exact ⟨⟨(σ3 ⟨i.val, h3⟩).val, by omega⟩, rfl⟩
        · simp only [b, h3, ↓reduceDIte]; exact ⟨⟨(σ4 ⟨i.val - 3, by omega⟩).val + 3, by omega⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk3 : k.val < 3
        · let s3 : Fin 3 := σ3.symm ⟨k.val, hk3⟩
          refine ⟨⟨s3.val, by omega⟩, ?_⟩
          simp only [b, s3.isLt, ↓reduceDIte, Fin.eta, s3, Equiv.apply_symm_apply, a3,
            Function.comp_apply]
        · let s4 : Fin 4 := σ4.symm ⟨k.val - 3, by omega⟩
          refine ⟨⟨s4.val + 3, by omega⟩, ?_⟩
          simp only [b, show ¬ (s4.val + 3 < 3) by omega, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
            s4, Equiv.apply_symm_apply, a4, Function.comp_apply]
          congr 2; ext; dsimp; omega
    refine ⟨b, hb_inj, hb_range, ?_⟩
    intro i j hij
    have hz : zpowers (b i) = zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n := 7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
    rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
    · simp only [b, hi, hj, ↓reduceDIte] at hij
      have heq := congrArg Fin.val (hσ3 (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hij)
      dsimp at heq; exact Fin.ext heq
    · exact (hsep (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b, show ¬ (i.val < 3) by omega, show ¬ (j.val < 3) by omega, ↓reduceDIte] at hij
      have h1 : i.val + 1 = (i.val - 3) + 4 := by omega
      have h2 : j.val + 1 = (j.val - 3) + 4 := by omega
      rw [h1, h2] at hij
      have heq := congrArg Fin.val (hσ4 (a₁ := ⟨i.val - 3, by omega⟩) (a₂ := ⟨j.val - 3, by omega⟩) hij)
      dsimp at heq; exact Fin.ext (by omega)
  · -- Case (3, 2, 2): pair1 in {1, 7}, pair2 in {2, 6}, triple in {3, 4, 5}
    let x1 := a (τ 0); let y1 := a (τ 1)
    have hxy1 : x1 ≠ y1 := (ha.comp τ.injective).ne (by decide)
    have hpair1 := either_pair_orientation hsmall (n := 7) hxy1 (r := 1) (s := 7) (by decide) (by decide)
    let p1 : G := if x1 ^ 1 ≠ y1 ^ 7 then x1 else y1
    let p7 : G := if x1 ^ 1 ≠ y1 ^ 7 then y1 else x1
    have hp17 : p1 ^ 1 ≠ p7 ^ 7 := by
      by_cases h : x1 ^ 1 ≠ y1 ^ 7
      · dsimp only [p1, p7]; rw [if_pos h, if_pos h]; exact h
      · dsimp only [p1, p7]; rw [if_neg h, if_neg h]; exact hpair1.resolve_left h
    have hp1_pair : (p1 = x1 ∧ p7 = y1) ∨ (p1 = y1 ∧ p7 = x1) := by
      dsimp [p1, p7]; split_ifs <;> simp
    let x2 := a (τ 2); let y2 := a (τ 3)
    have hxy2 : x2 ≠ y2 := (ha.comp τ.injective).ne (by decide)
    have hpair2 := either_pair_orientation hsmall (n := 7) hxy2 (r := 2) (s := 6) (by decide) (by decide)
    let p2 : G := if x2 ^ 2 ≠ y2 ^ 6 then x2 else y2
    let p6 : G := if x2 ^ 2 ≠ y2 ^ 6 then y2 else x2
    have hp26 : p2 ^ 2 ≠ p6 ^ 6 := by
      by_cases h : x2 ^ 2 ≠ y2 ^ 6
      · dsimp only [p2, p6]; rw [if_pos h, if_pos h]; exact h
      · dsimp only [p2, p6]; rw [if_neg h, if_neg h]; exact hpair2.resolve_left h
    have hp2_pair : (p2 = x2 ∧ p6 = y2) ∨ (p2 = y2 ∧ p6 = x2) := by
      dsimp [p2, p6]; split_ifs <;> simp
    let a3 : Fin 3 → G := fun k => a (τ ⟨k.val + 4, by omega⟩)
    have ha3_inj : Function.Injective a3 := fun i j h => by
      have := congrArg Fin.val (τ.injective (ha h)); dsimp at this; exact Fin.ext (by omega)
    have ha3_class (k : Fin 3) : zpowers (a3 k) = zpowers (a3 0) := by
      fin_cases k
      · rfl
      · exact h45.symm
      · exact (h45.trans h56).symm
    obtain ⟨σ3, hσ3⟩ := exists_perm_three_slots345 hsmall a3 ha3_inj ha3_class
    let b : Fin 7 → G := fun i =>
      if i.val = 0 then p1
      else if i.val = 1 then p2
      else if h : i.val < 5 then a3 (σ3 ⟨i.val - 2, by omega⟩)
      else if i.val = 5 then p6
      else p7
    have hb_class (i : Fin 7) :
        ((i.val = 0 ∨ i.val = 6) ∧ zpowers (b i) = zpowers (a (τ 0))) ∨
        ((i.val = 1 ∨ i.val = 5) ∧ zpowers (b i) = zpowers (a (τ 2))) ∨
        ((2 ≤ i.val ∧ i.val ≤ 4) ∧ zpowers (b i) = zpowers (a (τ 4))) := by
      by_cases h0 : i.val = 0
      · left; refine ⟨Or.inl h0, ?_⟩; simp only [b, h0, ↓reduceIte]
        rcases hp1_pair with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h]; exact h01.symm
      · by_cases h1 : i.val = 1
        · right; left; refine ⟨Or.inl h1, ?_⟩; simp only [b, h1, show ¬ (1 = 0) by decide, ↓reduceIte]
          rcases hp2_pair with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]
          · rw [h]; exact h23.symm
        · by_cases h5 : i.val < 5
          · right; right; refine ⟨⟨by omega, by omega⟩, ?_⟩
            simp only [b, h0, h1, ↓reduceIte, h5, ↓reduceDIte]; exact ha3_class _
          · by_cases h5e : i.val = 5
            · right; left; refine ⟨Or.inr h5e, ?_⟩
              simp only [b, h5e, ↓reduceIte, show ¬ (5 = 0) by decide, show ¬ (5 = 1) by decide,
                show ¬ (5 < 5) by decide, ↓reduceDIte]
              rcases hp2_pair with ⟨_, h⟩ | ⟨_, h⟩
              · rw [h]; exact h23.symm
              · rw [h]
            · left; refine ⟨Or.inr (by omega), ?_⟩
              simp only [b, h0, h1, ↓reduceIte, h5, ↓reduceDIte, h5e]
              rcases hp1_pair with ⟨_, h⟩ | ⟨_, h⟩
              · rw [h]; exact h01.symm
              · rw [h]
    have hb_inj : Function.Injective b := by
      intro i j hij
      rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
      rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩ | ⟨hj, hcj⟩
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide,
            show ¬ (6 < 5) by decide, show ¬ (6 = 5) by decide, ↓reduceDIte] at hij
          rcases hp1_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy1 hij
          · exact hxy1 hij.symm
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide,
            show ¬ (6 < 5) by decide, show ¬ (6 = 5) by decide, ↓reduceDIte] at hij
          rcases hp1_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy1 hij.symm
          · exact hxy1 hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep02 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep04 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep02 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · rcases hi with hi | hi <;> rcases hj with hj | hj
        · exact Fin.ext (hi.trans hj.symm)
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (5 = 0) by decide,
            show ¬ (5 = 1) by decide, show ¬ (5 < 5) by decide, ↓reduceDIte] at hij
          rcases hp2_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy2 hij
          · exact hxy2 hij.symm
        · exfalso
          simp only [b, hi, hj, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (5 = 0) by decide,
            show ¬ (5 = 1) by decide, show ¬ (5 < 5) by decide, ↓reduceDIte] at hij
          rcases hp2_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hij
          · exact hxy2 hij.symm
          · exact hxy2 hij
        · exact Fin.ext (hi.trans hj.symm)
      · exact (hsep24 (hci.symm.trans ((congrArg zpowers hij).trans hcj))).elim
      · exact (hsep04 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · exact (hsep24 (hcj.symm.trans ((congrArg zpowers hij.symm).trans hci))).elim
      · simp only [b, show ¬ (i.val = 0) by omega, show ¬ (j.val = 0) by omega,
          show ¬ (i.val = 1) by omega, show ¬ (j.val = 1) by omega,
          show i.val < 5 by omega, show j.val < 5 by omega, ↓reduceIte, ↓reduceDIte] at hij
        have heq := congrArg Fin.val (σ3.injective (ha3_inj hij))
        dsimp at heq; exact Fin.ext (by omega)
    have hb_range : Set.range b = (A : Set G) := by
      have hr : Set.range (a ∘ τ) = (A : Set G) := by
        rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, harange]
      rw [← hr]; ext g
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · simp only [b, ↓reduceIte]
          rcases hp1_pair with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact ⟨0, rfl⟩
          · rw [h]; exact ⟨1, rfl⟩
        · simp only [b, show ¬ (1 = 0) by decide, ↓reduceIte]
          rcases hp2_pair with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact ⟨2, rfl⟩
          · rw [h]; exact ⟨3, rfl⟩
        · simp only [b, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
            show 2 < 5 by decide, ↓reduceIte, ↓reduceDIte]
          exact ⟨⟨(σ3 0).val + 4, by omega⟩, rfl⟩
        · simp only [b, show ¬ (3 = 0) by decide,
            show ¬ (3 = 1) by decide, show 3 < 5 by decide, ↓reduceIte, ↓reduceDIte]
          exact ⟨⟨(σ3 1).val + 4, by omega⟩, rfl⟩
        · simp only [b, show ¬ (4 = 0) by decide,
            show ¬ (4 = 1) by decide, show 4 < 5 by decide, ↓reduceIte, ↓reduceDIte]
          exact ⟨⟨(σ3 2).val + 4, by omega⟩, rfl⟩
        · simp only [b, show ¬ (5 = 0) by decide,
            show ¬ (5 = 1) by decide, show ¬ (5 < 5) by decide, ↓reduceIte, ↓reduceDIte]
          rcases hp2_pair with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact ⟨3, rfl⟩
          · rw [h]; exact ⟨2, rfl⟩
        · simp only [b, show ¬ (6 = 0) by decide,
            show ¬ (6 = 1) by decide, show ¬ (6 < 5) by decide, show ¬ (6 = 5) by decide,
            ↓reduceIte, ↓reduceDIte]
          rcases hp1_pair with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact ⟨1, rfl⟩
          · rw [h]; exact ⟨0, rfl⟩
      · rintro ⟨k, rfl⟩
        fin_cases k
        · rcases hp1_pair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨0, by simp [b, h1, x1]⟩
          · exact ⟨6, by simp [b, h2, x1]⟩
        · rcases hp1_pair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨6, by simp [b, h2, y1]⟩
          · exact ⟨0, by simp [b, h1, y1]⟩
        · rcases hp2_pair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨1, by simp [b, h1, x2]⟩
          · exact ⟨5, by simp [b, h2, x2]⟩
        · rcases hp2_pair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact ⟨5, by simp [b, h2, y2]⟩
          · exact ⟨1, by simp [b, h1, y2]⟩
        · let s3 := σ3.symm 0
          refine ⟨⟨s3.val + 2, by omega⟩, ?_⟩
          simp only [b, show ¬ (s3.val + 2 = 0) by omega, show ¬ (s3.val + 2 = 1) by omega,
            show s3.val + 2 < 5 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
            s3, Equiv.apply_symm_apply, a3, Function.comp_apply]; rfl
        · let s3 := σ3.symm 1
          refine ⟨⟨s3.val + 2, by omega⟩, ?_⟩
          simp only [b, show ¬ (s3.val + 2 = 0) by omega, show ¬ (s3.val + 2 = 1) by omega,
            show s3.val + 2 < 5 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
            s3, Equiv.apply_symm_apply, a3, Function.comp_apply]; rfl
        · let s3 := σ3.symm 2
          refine ⟨⟨s3.val + 2, by omega⟩, ?_⟩
          simp only [b, show ¬ (s3.val + 2 = 0) by omega, show ¬ (s3.val + 2 = 1) by omega,
            show s3.val + 2 < 5 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
            s3, Equiv.apply_symm_apply, a3, Function.comp_apply]; rfl
    refine ⟨b, hb_inj, hb_range, ?_⟩
    intro i j hij
    have hz : zpowers (b i) = zpowers (b j) :=
      zpowers_eq_of_small_power_collision hsmall (n := 7) (by omega) (by omega)
        (by omega) (by omega) hij
    rcases hb_class i with ⟨hi, hci⟩ | ⟨hi, hci⟩ | ⟨hi, hci⟩ <;>
    rcases hb_class j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩ | ⟨hj, hcj⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide,
          show ¬ (6 < 5) by decide, show ¬ (6 = 5) by decide, ↓reduceDIte] at hij
        exact hp17 hij
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide,
          show ¬ (6 < 5) by decide, show ¬ (6 = 5) by decide, ↓reduceDIte] at hij
        exact hp17 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep02 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep04 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep02 (hcj.symm.trans (hz.symm.trans hci))).elim
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (5 = 0) by decide,
          show ¬ (5 = 1) by decide, show ¬ (5 < 5) by decide, ↓reduceDIte] at hij
        exact hp26 hij
      · exfalso
        simp only [b, hi, hj, ↓reduceIte, show ¬ (1 = 0) by decide, show ¬ (5 = 0) by decide,
          show ¬ (5 = 1) by decide, show ¬ (5 < 5) by decide, ↓reduceDIte] at hij
        exact hp26 hij.symm
      · exact Fin.ext (hi.trans hj.symm)
    · exact (hsep24 (hci.symm.trans (hz.trans hcj))).elim
    · exact (hsep04 (hcj.symm.trans (hz.symm.trans hci))).elim
    · exact (hsep24 (hcj.symm.trans (hz.symm.trans hci))).elim
    · simp only [b, show ¬ (i.val = 0) by omega, show ¬ (j.val = 0) by omega,
        show ¬ (i.val = 1) by omega, show ¬ (j.val = 1) by omega,
        show i.val < 5 by omega, show j.val < 5 by omega, ↓reduceIte, ↓reduceDIte] at hij
      have h1 : i.val + 1 = (i.val - 2) + 3 := by omega
      have h2 : j.val + 1 = (j.val - 2) + 3 := by omega
      rw [h1, h2] at hij
      have heq := congrArg Fin.val (hσ3 (a₁ := ⟨i.val - 2, by omega⟩) (a₂ := ⟨j.val - 2, by omega⟩) hij)
      dsimp at heq; exact Fin.ext (by omega)

end OMA.SunSeven


theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H1_R1_H3_R1.H1 := by
  intro G _ _ hsmall A hcard hblocked _ _
  exact OMA.SunSeven.main_H3 G hsmall A hcard hblocked
