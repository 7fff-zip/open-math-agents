import FormalConjectures.GreensOpenProblems.«91»

/-!
# Proof of Green's Open Problem 91 (`Green91.green_91.variants.fknss` and `Green91.green_91`)

Original, self-contained proof that w.h.p. $G \sim G(n, 1/2)$ admits a bisection
`s : Finset (Fin n)` with `s.card = n / 2` and at least $n - o(n)$ friendly vertices:

1. **Gauge-symmetric global maximizer (`E1`):** Every graph $G$ has a global maximizer $x^*$ of
   $x \mapsto \sum_{i, j} J_G(i, j) x_i x_j$, satisfying $h_i(G, x^*) \ge 0$ for every vertex $i$.
   Applying a random sign-flip involution $\tau_\sigma$ preserves $G(n, 1/2)$ and maps $x^*$ to
   $y_i = \sigma_i x^*_i$, whose imbalance $|\sum_i y_i|$ is bounded by $n^{3/5}$ with probability
   $1 - O(n^{-1/5})$ by the exact second moment.
2. **Simultaneous anti-concentration (`E2`):** Partitioning the edge set into edges between a
   fixed subset $S$ of size $m$ and $S^c$ (which factor into $m$ independent rows of length $n-m$)
   and the remaining edges, together with the elementary central binomial bound
   $\binom{N}{\lfloor N/2 \rfloor} \le 2^N / \sqrt{N + 1}$, shows that w.h.p. no sign vector $y$
   has $\ge m$ vertices with $h_i(G, y) \in [0, L]$.
3. **Cut discrepancy (`E3`):** An elementary Rademacher Hoeffding bound and union bound over all
   $4^n$ pairs $(U, W)$ gives $|\sum_{i \in U, j \in W} J_G(i, j)| \le 4 n^{3/2}$ w.h.p.
4. **Hypergeometric balancing:** Flipping $y$ to $-y$ if needed so $|A'| \ge \lfloor n/2 \rfloor$,
   averaging $\sum_i |\sum_{j \in S} J_G(i, j)|$ over all $S \subseteq A'$ of size
   $k = |A'| - \lfloor n/2 \rfloor$ produces a bisection $A = A' \setminus S$ with at least
   $n - f(n)$ friendly vertices, where $f(n) = o(n)$.
-/

open Filter Asymptotics MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace Green91Proof

open Green91
open scoped Classical

/- ## Section 1: Bridge between `prob n` and finite counting -/

section Bridge

/-- Non-diagonal unordered pairs of vertices in `Fin n`. -/
abbrev NonDiagSym2 (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

lemma card_nonDiagSym2 (n : ℕ) : Fintype.card (NonDiagSym2 n) = n.choose 2 := by
  have h : Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) = n.choose 2 := by
    have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
    rwa [Fintype.card_fin] at h0
  rw [← h]
  refine Fintype.card_congr
    { toFun := fun ⟨e, he⟩ => ⟨e, he⟩
      invFun := fun ⟨e, he⟩ => ⟨e, he⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Explicit equivalence between `SimpleGraph (Fin n)` and Boolean functions on `NonDiagSym2 n`. -/
noncomputable def simpleGraphEquivEdgeFn (n : ℕ) :
    SimpleGraph (Fin n) ≃ (NonDiagSym2 n → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun f := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, huv⟩, _⟩; exact huv
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      refine ⟨⟨?_, huv⟩, hne⟩
      simpa [Sym2.mk_isDiag_iff] using hne
  right_inv f := by
    funext ⟨e, he⟩
    have hnd : e ∉ (Sym2.diagSet : Set (Sym2 (Fin n))) := he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      hnd, not_false_eq_true, and_true]
    cases hf : f ⟨e, he⟩ <;> simp [he, hf]

lemma card_simpleGraph (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  rw [Fintype.card_congr (simpleGraphEquivEdgeFn n), Fintype.card_fun, Fintype.card_bool,
    card_nonDiagSym2]

lemma prob_eq_card_mul (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ((Finset.univ.filter P).card : ENNReal) * ((1 / 2 : ENNReal) ^ n.choose 2) := by
  unfold prob
  set μ := SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
  have hsingle : ∀ G : SimpleGraph (Fin n), μ {G} = (1 / 2 : ENNReal) ^ n.choose 2 := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton]
    have hp : (unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    have hsp : (unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) : ENNReal) = 1 / 2 := by
      have hnn : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = (2 : NNReal)⁻¹ := by
        apply NNReal.coe_injective
        change (1 - 1 / 2 : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
        norm_num
      rw [hnn, ENNReal.coe_inv two_ne_zero, one_div]
      rfl
    rw [hp, hsp, ← pow_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have hsub : G.edgeSet ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ :=
        SimpleGraph.edgeSet_subset_compl_diagSet G
      calc G.edgeSet.ncard ≤ ((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = Nat.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := Nat.card_coe_set_eq _
        _ = Fintype.card (↥((Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ)) := (Fintype.card_eq_nat_card).symm
        _ = n.choose 2 := by
            have h0 := @Sym2.card_diagSet_compl (Fin n) _ _
            rwa [Fintype.card_fin] at h0
    rw [Nat.add_sub_of_le hle]
  have hset : {G : SimpleGraph (Fin n) | P G} =
      ⋃ G ∈ (Finset.univ.filter P : Finset (SimpleGraph (Fin n))),
        ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hset, measure_biUnion_finset]
  · simp [hsingle]
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 hne
  · intro G _
    have h1 : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.edgeSet ⁻¹' ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) := by
      ext H
      simp
    rw [h1]
    apply SimpleGraph.measurable_edgeSet
    have h2 : ({G.edgeSet} : Set (Set (Sym2 (Fin n)))) =
        ⋂ e : Sym2 (Fin n), {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} := by
      ext s
      simp [Set.ext_iff]
    rw [h2]
    refine MeasurableSet.iInter fun e => ?_
    by_cases he : e ∈ G.edgeSet
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s} := by ext s; simp [he]
      rw [h3]
      exact measurableSet_mem e
    · have h3 : {s : Set (Sym2 (Fin n)) | (e ∈ s) ↔ (e ∈ G.edgeSet)} =
          {s : Set (Sym2 (Fin n)) | e ∈ s}ᶜ := by ext s; simp [he]
      rw [h3]
      exact (measurableSet_mem e).compl

lemma prob_eq_ofReal_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal
      (((Finset.univ.filter P).card : ℝ) / (2 ^ n.choose 2 : ℝ)) := by
  rw [prob_eq_card_mul]
  symm
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  congr 1
  rw [← inv_pow, ENNReal.ofReal_pow (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

lemma card_filter_add_card_filter_not' {α : Type*} [Fintype α] (P : α → Prop) :
    (Finset.univ.filter P).card + (Finset.univ.filter (fun x => ¬ P x)).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; exact h2 h1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : Finset.univ.filter P ∪ Finset.univ.filter (fun x => ¬ P x) = Finset.univ := by
    ext x
    simp [em]
  rw [hunion, Finset.card_univ]

lemma tendsto_prob_one_of_bad_le
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hbad : ∀ᶠ n in atTop,
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ P n G)).card : ℝ) /
        (2 ^ n.choose 2 : ℝ) ≤ ε n) :
    Tendsto (fun n : ℕ => prob n (P n)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (P n)).card : ℝ) / (2 ^ n.choose 2 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - ε n)
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hε
    · filter_upwards [hbad] with n hn
      have hsum : (Finset.univ.filter (P n)).card +
          (Finset.univ.filter (fun G => ¬ P n G)).card = 2 ^ n.choose 2 := by
        rw [card_filter_add_card_filter_not', card_simpleGraph]
      have hpos : (0 : ℝ) < (2 ^ n.choose 2 : ℝ) := by positivity
      have hcast : ((Finset.univ.filter (P n)).card : ℝ) +
          ((Finset.univ.filter (fun G => ¬ P n G)).card : ℝ) = (2 ^ n.choose 2 : ℝ) := by
        exact_mod_cast hsum
      have hdiv : ((Finset.univ.filter (P n)).card : ℝ) / (2 ^ n.choose 2 : ℝ) =
          1 - ((Finset.univ.filter (fun G => ¬ P n G)).card : ℝ) / (2 ^ n.choose 2 : ℝ) := by
        field_simp [hpos.ne']
        linarith
      linarith
    · refine Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (2 ^ n.choose 2 : ℝ) := by positivity
      rw [div_le_one hpos]
      have hle : (Finset.univ.filter (P n)).card ≤ 2 ^ n.choose 2 := by
        calc (Finset.univ.filter (P n)).card ≤ (Finset.univ : Finset (SimpleGraph (Fin n))).card :=
              Finset.card_filter_le _ _
          _ = 2 ^ n.choose 2 := by rw [Finset.card_univ, card_simpleGraph]
      exact_mod_cast hle
  have hcont : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (((Finset.univ.filter (P n)).card : ℝ) / (2 ^ n.choose 2 : ℝ)))
      atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  simpa [prob_eq_ofReal_card_div] using hcont

end Bridge

/- ## Section 2: Sign matrix `J`, local field `locField`, and friendliness -/

section SignMatrix

/-- Sign representation of a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Multiplication on `Bool` matching multiplication in `{-1, +1}`: `bmul a b = (a == b)`. -/
def bmul (a b : Bool) : Bool := a == b

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> decide

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> decide

lemma sgn_bmul (a b : Bool) : sgn (bmul a b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

lemma bmul_self_right (a b : Bool) : bmul (bmul a b) b = a := by
  cases a <;> cases b <;> rfl

lemma abs_sgn_real (b : Bool) : |(sgn b : ℝ)| = 1 := by
  cases b <;> simp [sgn]

/-- Centered adjacency matrix `J G i j ∈ {-1, 0, +1}` with `0` on the diagonal. -/
noncomputable def J {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then 0 else if G.Adj i j then 1 else -1

lemma J_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : J G i i = 0 := by
  simp [J]

lemma J_symm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : J G i j = J G j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [J, hij, hji, ↓reduceIte, G.adj_comm]

lemma abs_J_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    |(J G i j : ℝ)| ≤ 1 := by
  unfold J
  split_ifs <;> norm_num

/-- Local field `h_i(G, y) = y_i * ∑_j J_G(i, j) y_j`. -/
noncomputable def locField {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → Bool) (i : Fin n) : ℤ :=
  sgn (y i) * ∑ j : Fin n, J G i j * sgn (y j)

lemma locField_not {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → Bool) (i : Fin n) :
    locField G (fun j => !(y j)) i = locField G y i := by
  simp only [locField, sgn_not, mul_neg, Finset.sum_neg_distrib]
  ring

lemma sum_sgn_decide_mem {n : ℕ} (A : Finset (Fin n)) :
    (∑ j : Fin n, sgn (decide (j ∈ A))) = 2 * (A.card : ℤ) - (n : ℤ) := by
  have h1 : (∑ j : Fin n, sgn (decide (j ∈ A))) =
      ∑ j : Fin n, ((if j ∈ A then (2 : ℤ) else 0) - 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ A <;> simp [sgn, hj]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_comm]

lemma two_mul_friendliness_eq {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (i : Fin n) :
    2 * friendliness G A i =
      locField G (fun j => decide (j ∈ A)) i +
        sgn (decide (i ∈ A)) * (2 * (A.card : ℤ) - (n : ℤ)) - 1 := by
  set x : Fin n → Bool := fun j => decide (j ∈ A)
  have hterm : ∀ j : Fin n,
      (if G.Adj i j ∧ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0) -
        (if G.Adj i j ∧ ¬ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0) =
      (if i = j then 0 else (1 + J G i j) * (sgn (x i) * sgn (x j))) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hadj : G.Adj i j
      · by_cases hsame : (j ∈ A ↔ i ∈ A)
        · have hsgn : sgn (x i) * sgn (x j) = 1 := by
            by_cases hi : i ∈ A <;> simp [x, sgn, hi, hsame.mpr, hsame]
          simp [J, hij, hadj, hsame, hsgn]
        · have hsgn : sgn (x i) * sgn (x j) = -1 := by
            by_cases hi : i ∈ A
            · have hj : j ∉ A := fun h => hsame ⟨fun _ => hi, fun _ => h⟩
              simp [x, sgn, hi, hj]
            · have hj : j ∈ A := by
                by_contra h
                exact hsame ⟨fun h' => (h h').elim, fun h' => (hi h').elim⟩
              simp [x, sgn, hi, hj]
          simp [J, hij, hadj, hsame, hsgn]
      · simp [J, hij, hadj]
  have hlhs : 2 * friendliness G A i =
      ∑ j : Fin n, ((if G.Adj i j ∧ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0) -
        (if G.Adj i j ∧ ¬ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0)) := by
    unfold friendliness
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hlhs]
  have hsum : (∑ j : Fin n, ((if G.Adj i j ∧ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0) -
        (if G.Adj i j ∧ ¬ (j ∈ A ↔ i ∈ A) then (2 : ℤ) else 0))) =
      ∑ j : Fin n, (if i = j then 0 else (1 + J G i j) * (sgn (x i) * sgn (x j))) :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum]
  have hsplit : (∑ j : Fin n, (if i = j then 0 else (1 + J G i j) * (sgn (x i) * sgn (x j)))) =
      (∑ j : Fin n, (sgn (x i) * (J G i j * sgn (x j)))) +
      (∑ j : Fin n, (if i = j then 0 else sgn (x i) * sgn (x j))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [J_self]
    · simp only [hij, ↓reduceIte]; ring
  rw [hsplit, ← Finset.mul_sum]
  have hsecond : (∑ j : Fin n, (if i = j then 0 else sgn (x i) * sgn (x j))) =
      sgn (x i) * (∑ j : Fin n, sgn (x j)) - 1 := by
    have herase := Finset.add_sum_erase Finset.univ (fun j => sgn (x i) * sgn (x j)) (Finset.mem_univ i)
    have hite : (∑ j : Fin n, (if i = j then 0 else sgn (x i) * sgn (x j))) =
        ∑ j ∈ Finset.univ.erase i, sgn (x i) * sgn (x j) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [ne_comm]
    rw [hite]
    have hsub : (∑ j ∈ Finset.univ.erase i, sgn (x i) * sgn (x j)) =
        (∑ j : Fin n, sgn (x i) * sgn (x j)) - sgn (x i) * sgn (x i) := by linarith
    rw [hsub, ← Finset.mul_sum, sgn_mul_self]
  rw [hsecond, sum_sgn_decide_mem A]
  unfold locField
  ring

lemma two_mul_friendliness_sdiff_ge {n : ℕ} (G : SimpleGraph (Fin n)) (y : Fin n → Bool)
    (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ.filter (fun j => y j = true))
    (hcard : ((Finset.univ.filter (fun j => y j = true)) \ S).card = n / 2)
    {i : Fin n} (hi : i ∉ S) :
    locField G y i - 2 * |∑ j ∈ S, J G i j| - 2 ≤
      2 * friendliness G ((Finset.univ.filter (fun j => y j = true)) \ S) i := by
  set A' := Finset.univ.filter (fun j => y j = true)
  set A := A' \ S
  set x : Fin n → Bool := fun j => decide (j ∈ A)
  have h2f := two_mul_friendliness_eq G A i
  have hbal : -1 ≤ sgn (x i) * (2 * (A.card : ℤ) - (n : ℤ)) := by
    rw [hcard]
    have h1 : (-1 : ℤ) ≤ 2 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) := by omega
    have h2 : 2 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) ≤ 0 := by omega
    cases x i
    · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; linarith
    · simp only [sgn, ↓reduceIte, one_mul]; linarith
  have hxi : x i = y i := by
    simp only [x, A, A', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hi,
      not_false_eq_true, and_true]
    cases y i <;> rfl
  have hloc : locField G x i = locField G y i - 2 * sgn (y i) * ∑ j ∈ S, J G i j := by
    unfold locField
    rw [hxi]
    have hdiff : (∑ j : Fin n, J G i j * sgn (x j)) =
        (∑ j : Fin n, J G i j * sgn (y j)) - 2 * ∑ j ∈ S, J G i j := by
      have hterm : ∀ j : Fin n,
          J G i j * sgn (x j) = J G i j * sgn (y j) - (if j ∈ S then 2 * J G i j else 0) := by
        intro j
        by_cases hj : j ∈ S
        · have hjA' : j ∈ A' := hS hj
          have hyj : y j = true := by simpa [A'] using hjA'
          have hxj : x j = false := by simp [x, A, hj]
          simp [hj, hyj, hxj, sgn]
          ring
        · have hxj : x j = y j := by
            simp only [x, A, A', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              hj, not_false_eq_true, and_true]
            cases y j <;> rfl
          simp [hj, hxj]
      calc (∑ j : Fin n, J G i j * sgn (x j))
          = ∑ j : Fin n, (J G i j * sgn (y j) - (if j ∈ S then 2 * J G i j else 0)) :=
              Finset.sum_congr rfl fun j _ => hterm j
        _ = (∑ j : Fin n, J G i j * sgn (y j)) - ∑ j ∈ S, 2 * J G i j := by
              rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ j : Fin n, J G i j * sgn (y j)) - 2 * ∑ j ∈ S, J G i j := by
              rw [Finset.mul_sum]
    rw [hdiff]
    ring
  have habs : sgn (y i) * ∑ j ∈ S, J G i j ≤ |∑ j ∈ S, J G i j| := by
    cases y i
    · simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      exact neg_le_abs _
    · simp only [sgn, ↓reduceIte, one_mul]
      exact le_abs_self _
  linarith

end SignMatrix

/- ## Section 3: Step 1 — Gauge symmetry & second moment (`E1`) -/

section Step1

/-- Event `E1`: there is a sign vector `y` with `locField G y i ≥ 0` for all `i` and
    imbalance `|∑_i sgn (y i)| ≤ t`. -/
def E1 (n : ℕ) (t : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ y : Fin n → Bool, (∀ i : Fin n, 0 ≤ locField G y i) ∧
    (|(∑ i : Fin n, sgn (y i) : ℤ)| : ℝ) ≤ t

/-- Gauge flip involution on `SimpleGraph (Fin n)` multiplying `J_G(i, j)` by `σ_i σ_j`. -/
def gaugeFlip {n : ℕ} (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (G.Adj i j ↔ σ i = σ j)
  symm := ⟨fun i j ⟨hne, hiff⟩ => ⟨hne.symm, by rw [G.adj_comm, eq_comm]; exact hiff⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

lemma gaugeFlip_involutive {n : ℕ} (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    gaugeFlip σ (gaugeFlip σ G) = G := by
  ext i j
  simp only [gaugeFlip]
  constructor
  · rintro ⟨hne, hiff⟩
    by_cases hσ : σ i = σ j
    · exact (hiff.mpr hσ).2.mpr hσ
    · by_contra hna
      exact hσ (hiff.mp ⟨hne, ⟨fun h => (hna h).elim, fun h => (hσ h).elim⟩⟩)
  · intro hadj
    have hne : i ≠ j := G.ne_of_adj hadj
    refine ⟨hne, ?_⟩
    simp [hne, hadj]

lemma J_gaugeFlip {n : ℕ} (σ : Fin n → Bool) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    J (gaugeFlip σ G) i j = sgn (σ i) * sgn (σ j) * J G i j := by
  by_cases hij : i = j
  · subst hij; simp [J_self]
  · simp only [J, hij, ↓reduceIte, gaugeFlip, ne_eq, not_false_eq_true, true_and]
    by_cases hadj : G.Adj i j <;> cases σ i <;> cases σ j <;> simp [sgn, hadj]

lemma locField_gaugeFlip {n : ℕ} (σ : Fin n → Bool) (G : SimpleGraph (Fin n))
    (x : Fin n → Bool) (i : Fin n) :
    locField (gaugeFlip σ G) (fun j => bmul (σ j) (x j)) i = locField G x i := by
  unfold locField
  simp only [sgn_bmul, J_gaugeFlip]
  have hsum : (∑ j : Fin n, sgn (σ i) * sgn (σ j) * J G i j * (sgn (σ j) * sgn (x j))) =
      sgn (σ i) * ∑ j : Fin n, J G i j * sgn (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : sgn (σ j) * sgn (σ j) = 1 := sgn_mul_self (σ j)
    calc sgn (σ i) * sgn (σ j) * J G i j * (sgn (σ j) * sgn (x j))
        = sgn (σ i) * (sgn (σ j) * sgn (σ j)) * (J G i j * sgn (x j)) := by ring
      _ = sgn (σ i) * (J G i j * sgn (x j)) := by rw [hsq, mul_one]
  rw [hsum]
  have hsqi : sgn (σ i) * sgn (σ i) = 1 := sgn_mul_self (σ i)
  calc sgn (σ i) * sgn (x i) * (sgn (σ i) * ∑ j : Fin n, J G i j * sgn (x j))
      = (sgn (σ i) * sgn (σ i)) * (sgn (x i) * ∑ j : Fin n, J G i j * sgn (x j)) := by ring
    _ = sgn (x i) * ∑ j : Fin n, J G i j * sgn (x j) := by rw [hsqi, one_mul]

/-- Every graph admits a global maximizer of `∑_{a, b} J_G(a, b) x_a x_b`, which has
    `locField G x i ≥ 0` for every vertex `i`. -/
lemma exists_nonneg_locField {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ x : Fin n → Bool, ∀ i : Fin n, 0 ≤ locField G x i := by
  let H : (Fin n → Bool) → ℤ := fun x =>
    ∑ a : Fin n, ∑ b : Fin n, J G a b * sgn (x a) * sgn (x b)
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  refine ⟨x, fun i => ?_⟩
  let x' : Fin n → Bool := Function.update x i (!x i)
  have hle : H x' ≤ H x := hx x' (Finset.mem_univ _)
  have hdiff : H x' - H x = -4 * locField G x i := by
    have hstep : H x' - H x =
        ∑ a : Fin n, ∑ b : Fin n, J G a b * (sgn (x' a) * sgn (x' b) - sgn (x a) * sgn (x b)) := by
      simp only [H, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hstep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrow : (∑ b : Fin n, J G i b * (sgn (x' i) * sgn (x' b) - sgn (x i) * sgn (x b))) =
        -2 * locField G x i := by
      unfold locField
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbi : b = i
      · subst hbi; simp [J_self]
      · have hx'i : x' i = !x i := Function.update_self i (!x i) x
        have hx'b : x' b = x b := Function.update_of_ne hbi (!x i) x
        rw [hx'i, hx'b, sgn_not]
        ring
    have hcol : (∑ a ∈ Finset.univ.erase i,
        ∑ b : Fin n, J G a b * (sgn (x' a) * sgn (x' b) - sgn (x a) * sgn (x b))) =
        -2 * locField G x i := by
      have hinner : ∀ a ∈ Finset.univ.erase i,
          (∑ b : Fin n, J G a b * (sgn (x' a) * sgn (x' b) - sgn (x a) * sgn (x b))) =
          -2 * sgn (x i) * (J G i a * sgn (x a)) := by
        intro a ha
        have hai : a ≠ i := (Finset.mem_erase.mp ha).1
        rw [Finset.sum_eq_single i]
        · have hx'a : x' a = x a := Function.update_of_ne hai (!x i) x
          have hx'i : x' i = !x i := Function.update_self i (!x i) x
          rw [hx'a, hx'i, sgn_not, J_symm G a i]
          ring
        · intro b _ hbi
          have hx'a : x' a = x a := Function.update_of_ne hai (!x i) x
          have hx'b : x' b = x b := Function.update_of_ne hbi (!x i) x
          rw [hx'a, hx'b]
          ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hadd : (∑ a ∈ Finset.univ.erase i, J G i a * sgn (x a)) =
          ∑ a : Fin n, J G i a * sgn (x a) := by
        have := Finset.add_sum_erase Finset.univ (fun a => J G i a * sgn (x a)) (Finset.mem_univ i)
        rw [J_self, zero_mul, zero_add] at this
        exact this
      rw [hadd]
      unfold locField
      ring
    rw [hrow, hcol]
    ring
  linarith

lemma sum_sq_sum_sgn (n : ℕ) :
    (∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ) ^ 2) = (n : ℝ) * (2 : ℝ) ^ n := by
  have h1 : ∀ σ : Fin n → Bool,
      ((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (sgn (σ i) : ℝ) * (sgn (σ j) : ℝ) := by
    intro σ
    rw [sq, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ σ : Fin n → Bool, ∑ j : Fin n, (sgn (σ i) : ℝ) * (sgn (σ j) : ℝ)) = (2 : ℝ) ^ n := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hsq : ∀ σ : Fin n → Bool, (sgn (σ i) : ℝ) * (sgn (σ i) : ℝ) = 1 := by
        intro σ
        exact_mod_cast sgn_mul_self (σ i)
      simp [hsq, Fintype.card_fin]
    · intro j _ hji
      let flip : (Fin n → Bool) → (Fin n → Bool) := fun σ => Function.update σ j (!σ j)
      have hinv : Function.Involutive flip := by
        intro σ
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [flip]
        · simp [flip, hkj]
      have hneg : ∀ σ : Fin n → Bool,
          (sgn (flip σ i) : ℝ) * (sgn (flip σ j) : ℝ) =
          -((sgn (σ i) : ℝ) * (sgn (σ j) : ℝ)) := by
        intro σ
        have hi : flip σ i = σ i := Function.update_of_ne (Ne.symm hji) (!σ j) σ
        have hj : flip σ j = !σ j := Function.update_self j (!σ j) σ
        rw [hi, hj, sgn_not, Int.cast_neg]
        ring
      have hsum_eq : (∑ σ : Fin n → Bool, (sgn (σ i) : ℝ) * (sgn (σ j) : ℝ)) =
          ∑ σ : Fin n → Bool, (sgn (flip σ i) : ℝ) * (sgn (flip σ j) : ℝ) := by
        refine (Fintype.sum_equiv (Equiv.ofBijective flip hinv.bijective) _ _ fun σ => rfl).symm
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
      linarith
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp [hinner]

lemma bad1_bound {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ) /
      (2 ^ n.choose 2 : ℝ) ≤ (n : ℝ) / t ^ 2 := by
  have hdouble : ((2 : ℝ) ^ n) *
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ) =
      ∑ G : SimpleGraph (Fin n),
        ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) := by
    have h1 : ∀ σ : Fin n → Bool,
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ) =
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) := by
      intro σ
      congr 1
      refine Finset.card_bij (fun G _ => gaugeFlip σ G) ?_ ?_ ?_
      · intro G hG
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
        rwa [gaugeFlip_involutive]
      · intro G₁ _ G₂ _ h
        have := congrArg (gaugeFlip σ) h
        simpa [gaugeFlip_involutive] using this
      · intro G hG
        refine ⟨gaugeFlip σ G, ?_, gaugeFlip_involutive σ G⟩
        simpa using hG
    calc ((2 : ℝ) ^ n) *
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ)
        = ∑ _σ : Fin n → Bool,
            ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ) := by
          simp [Fintype.card_fin]
      _ = ∑ σ : Fin n → Bool,
            ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) :=
          Finset.sum_congr rfl fun σ _ => h1 σ
      _ = ∑ σ : Fin n → Bool, ∑ G : SimpleGraph (Fin n),
            (if ¬ E1 n t (gaugeFlip σ G) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_boole]
      _ = ∑ G : SimpleGraph (Fin n), ∑ σ : Fin n → Bool,
            (if ¬ E1 n t (gaugeFlip σ G) then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ G : SimpleGraph (Fin n),
            ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) := by
          refine Finset.sum_congr rfl fun G _ => ?_
          rw [Finset.sum_boole]
  have hperG : ∀ G : SimpleGraph (Fin n),
      ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) ≤
      ((n : ℝ) / t ^ 2) * (2 : ℝ) ^ n := by
    intro G
    obtain ⟨x, hx⟩ := exists_nonneg_locField G
    have hsub : Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G)) ⊆
        Finset.univ.filter (fun σ : Fin n → Bool =>
          t < (|(∑ i : Fin n, sgn (bmul (σ i) (x i)) : ℤ)| : ℝ)) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      by_contra hle
      push Not at hle
      exact hσ ⟨fun i => bmul (σ i) (x i),
        fun i => by rw [locField_gaugeFlip]; exact hx i, hle⟩
    have hcard_le : ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ) ≤
        ((Finset.univ.filter (fun σ : Fin n → Bool =>
          t < (|(∑ i : Fin n, sgn (σ i) : ℤ)| : ℝ))).card : ℝ) := by
      have hcard_bij : (Finset.univ.filter (fun σ : Fin n → Bool =>
            t < (|(∑ i : Fin n, sgn (bmul (σ i) (x i)) : ℤ)| : ℝ))).card =
          (Finset.univ.filter (fun σ : Fin n → Bool =>
            t < (|(∑ i : Fin n, sgn (σ i) : ℤ)| : ℝ))).card := by
        refine Finset.card_bij (fun σ _ => fun i => bmul (σ i) (x i)) ?_ ?_ ?_
        · intro σ hσ; simpa using hσ
        · intro σ₁ _ σ₂ _ h
          funext i
          have hi := congrFun h i
          have h1 := congrArg (fun b => bmul b (x i)) hi
          simpa [bmul_self_right] using h1
        · intro τ hτ
          refine ⟨fun i => bmul (τ i) (x i), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            simpa [bmul_self_right] using hτ
          · funext i
            exact bmul_self_right (τ i) (x i)
      calc ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ)
          ≤ ((Finset.univ.filter (fun σ : Fin n → Bool =>
              t < (|(∑ i : Fin n, sgn (bmul (σ i) (x i)) : ℤ)| : ℝ))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = ((Finset.univ.filter (fun σ : Fin n → Bool =>
              t < (|(∑ i : Fin n, sgn (σ i) : ℤ)| : ℝ))).card : ℝ) := by
            exact_mod_cast hcard_bij
    set B := Finset.univ.filter (fun σ : Fin n → Bool =>
      t < (|(∑ i : Fin n, sgn (σ i) : ℤ)| : ℝ))
    have hmarkov : t ^ 2 * (B.card : ℝ) ≤
        ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ) ^ 2 := by
      calc t ^ 2 * (B.card : ℝ)
          = ∑ _σ ∈ B, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ σ ∈ B, ((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            have hlt : t < |((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ)| := by
              have := (Finset.mem_filter.mp hσ).2
              simpa [Int.cast_abs] using this
            exact sq_le_sq.mpr (by rw [abs_of_pos ht]; exact le_of_lt hlt)
        _ ≤ ∑ σ : Fin n → Bool, ((∑ i : Fin n, sgn (σ i) : ℤ) : ℝ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun σ => sq_nonneg _
    rw [sum_sq_sum_sgn] at hmarkov
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht
    have hB : (B.card : ℝ) ≤ ((n : ℝ) / t ^ 2) * (2 : ℝ) ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht2]
      linarith
    exact hcard_le.trans hB
  have hsum_le : ((2 : ℝ) ^ n) *
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n t G)).card : ℝ) ≤
      (2 ^ n.choose 2 : ℝ) * (((n : ℝ) / t ^ 2) * (2 : ℝ) ^ n) := by
    rw [hdouble]
    calc (∑ G : SimpleGraph (Fin n),
            ((Finset.univ.filter (fun σ : Fin n → Bool => ¬ E1 n t (gaugeFlip σ G))).card : ℝ))
        ≤ ∑ _G : SimpleGraph (Fin n), ((n : ℝ) / t ^ 2) * (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun G _ => hperG G
      _ = (2 ^ n.choose 2 : ℝ) * (((n : ℝ) / t ^ 2) * (2 : ℝ) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, card_simpleGraph, nsmul_eq_mul]
          push_cast; rfl
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos2 : (0 : ℝ) < (2 ^ n.choose 2 : ℝ) := by positivity
  rw [div_le_iff₀ hpos2]
  nlinarith

end Step1

/- ## Section 4: Step 2 — Central binomial bound & simultaneous anti-concentration (`E2`) -/

section Step2

lemma mul_choose_two_mul_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have heq : 2 * k + 1 - k = k + 1 := by omega
    rw [heq] at this
    exact this
  rw [hsym] at h2
  have h3 : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
    calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
        = (k + 1) * (Nat.choose (2 * k + 2) (k + 1) * (k + 1)) := by ring
      _ = (k + 1) * ((2 * k + 2) * Nat.choose (2 * k + 1) k) := by rw [← h1]
      _ = 2 * (k + 1) * (Nat.choose (2 * k + 1) k * (k + 1)) := by ring
      _ = 2 * (k + 1) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h2]
      _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3
  simpa [Nat.mul_succ, Nat.add_assoc] using hcancel

lemma choose_two_mul_sq_mul_le (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) ≤ (16 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast mul_choose_two_mul_succ k
    have hkpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hmul : ((k : ℝ) + 1) ^ 2 *
        ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≤
        ((k : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (k + 1) := by
      have hsq : (((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ^ 2 =
          (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) ^ 2 := by rw [hrec]
      have hrew : ((k : ℝ) + 1) ^ 2 *
            ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) =
          4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) *
            ((Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by
        push_cast
        linear_combination (2 * (k : ℝ) + 3) * hsq
      rw [hrew]
      have h1 : 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
        nlinarith
      have hnonneg : 0 ≤ 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
      calc 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) *
            ((Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ) + 1))
          ≤ 4 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (16 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left ih hnonneg
        _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * (16 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((k : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_left hmul hkpos

lemma choose_half_div_two_pow_le (N : ℕ) :
    (Nat.choose N (N / 2) : ℝ) / (2 : ℝ) ^ N ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsqpos : (0 : ℝ) < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ h2pos hsqpos, one_mul]
  have hsq : ((Nat.choose N (N / 2) : ℝ) * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h2k : (k + k) / 2 = k := by omega
      rw [h2k]
      have hpow : ((2 : ℝ) ^ (k + k)) ^ 2 = (16 : ℝ) ^ k := by
        rw [← pow_mul, show (k + k) * 2 = 4 * k by omega, pow_mul]
        norm_num
      rw [hpow]
      have := choose_two_mul_sq_mul_le k
      simpa [two_mul] using this
    · subst hk
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      have hdouble : 2 * Nat.choose (2 * k + 1) k = Nat.choose (2 * (k + 1)) (k + 1) := by
        have h1 := Nat.choose_succ_succ (2 * k + 1) k
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          have heq : 2 * k + 1 - k = k + 1 := by omega
          rw [heq] at this
          exact this
        rw [hsym] at h1
        have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [this, h1]; omega
      have hdoubleR : 2 * (Nat.choose (2 * k + 1) k : ℝ) =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by exact_mod_cast hdouble
      have hbound := choose_two_mul_sq_mul_le (k + 1)
      have h4 : 4 * ((Nat.choose (2 * k + 1) k : ℝ) ^ 2 * ((2 * k + 1 : ℕ) + 1 : ℝ)) ≤
          4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
        have hpow : 4 * ((2 : ℝ) ^ (2 * k + 1)) ^ 2 = (16 : ℝ) ^ (k + 1) := by
          rw [← pow_mul, show (2 * k + 1) * 2 = 2 + 4 * k by omega, pow_add, pow_mul, pow_succ]
          norm_num; ring
        rw [hpow]
        have hle : ((2 * k + 1 : ℕ) + 1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        have hsq2 : 4 * (Nat.choose (2 * k + 1) k : ℝ) ^ 2 =
            (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 := by
          rw [← hdoubleR]; ring
        calc 4 * ((Nat.choose (2 * k + 1) k : ℝ) ^ 2 * ((2 * k + 1 : ℕ) + 1 : ℝ))
            = (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * ((2 * k + 1 : ℕ) + 1 : ℝ) := by
                rw [← hsq2]; ring
          _ ≤ (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ ≤ (16 : ℝ) ^ (k + 1) := hbound
      linarith
  exact le_of_sq_le_sq hsq (by positivity)

lemma card_sum_sgn_eq_le {α : Type*} [Fintype α] (r : ℤ) :
    (Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)).card ≤
      (Fintype.card α).choose (Fintype.card α / 2) := by
  by_cases hnonempty : (Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hnonempty
    have hr₀ : (∑ j : α, sgn (g₀ j)) = r := (Finset.mem_filter.mp hg₀).2
    set k := (Finset.univ.filter (fun j : α => g₀ j = true)).card
    have hsum_eq : ∀ g : α → Bool,
        (∑ j : α, sgn (g j)) =
          2 * ((Finset.univ.filter (fun j : α => g j = true)).card : ℤ) - (Fintype.card α : ℤ) := by
      intro g
      have h1 : (∑ j : α, sgn (g j)) =
          ∑ j : α, ((if g j = true then (2 : ℤ) else 0) - 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        cases g j <;> simp [sgn]
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_comm]
    have hcard_le : (Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)).card ≤
        ((Finset.univ : Finset α).powersetCard k).card := by
      refine Finset.card_le_card_of_injOn (fun g => Finset.univ.filter (fun j : α => g j = true))
        ?_ ?_
      · intro g hg
        have hgr : (∑ j : α, sgn (g j)) = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        dsimp only
        have h1 := hsum_eq g
        have h2 := hsum_eq g₀
        omega
      · intro g₁ _ g₂ _ heq
        funext j
        have hmem : j ∈ Finset.univ.filter (fun x => g₁ x = true) ↔
            j ∈ Finset.univ.filter (fun x => g₂ x = true) := by simp [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases h1 : g₁ j <;> cases h2 : g₂ j <;> simp_all
    calc (Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)).card
        ≤ ((Finset.univ : Finset α).powersetCard k).card := hcard_le
      _ = (Fintype.card α).choose k := by rw [Finset.card_powersetCard, Finset.card_univ]
      _ ≤ (Fintype.card α).choose (Fintype.card α / 2) := Nat.choose_le_middle k (Fintype.card α)
  · rw [Finset.not_nonempty_iff_eq_empty] at hnonempty
    rw [hnonempty, Finset.card_empty]
    exact Nat.zero_le _

lemma card_sum_sgn_in_interval_le {α : Type*} [Fintype α] (a : ℤ) (L : ℕ) :
    ((Finset.univ.filter (fun g : α → Bool =>
      a ≤ (∑ j : α, sgn (g j)) ∧ (∑ j : α, sgn (g j)) ≤ a + (L : ℤ))).card : ℝ) ≤
    ((L : ℝ) + 1) * ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by
  have hsub : Finset.univ.filter (fun g : α → Bool =>
      a ≤ (∑ j : α, sgn (g j)) ∧ (∑ j : α, sgn (g j)) ≤ a + (L : ℤ)) ⊆
      (Finset.Icc a (a + (L : ℤ))).biUnion
        (fun r => Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc] at hg ⊢
    exact ⟨∑ j : α, sgn (g j), hg, rfl⟩
  have hnat : (Finset.univ.filter (fun g : α → Bool =>
      a ≤ (∑ j : α, sgn (g j)) ∧ (∑ j : α, sgn (g j)) ≤ a + (L : ℤ))).card ≤
      (L + 1) * (Fintype.card α).choose (Fintype.card α / 2) := by
    calc (Finset.univ.filter (fun g : α → Bool =>
            a ≤ (∑ j : α, sgn (g j)) ∧ (∑ j : α, sgn (g j)) ≤ a + (L : ℤ))).card
        ≤ ((Finset.Icc a (a + (L : ℤ))).biUnion
            (fun r => Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Finset.Icc a (a + (L : ℤ)),
            (Finset.univ.filter (fun g : α → Bool => (∑ j : α, sgn (g j)) = r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.Icc a (a + (L : ℤ)), (Fintype.card α).choose (Fintype.card α / 2) :=
          Finset.sum_le_sum fun r _ => card_sum_sgn_eq_le r
      _ = (Finset.Icc a (a + (L : ℤ))).card * (Fintype.card α).choose (Fintype.card α / 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (L + 1) * (Fintype.card α).choose (Fintype.card α / 2) := by
          congr 1
          rw [Int.card_Icc]
          omega
  exact_mod_cast hnat

/-- Predicate that a non-diagonal edge crosses between `S` and `Sᶜ`. -/
def isCutEdge {n : ℕ} (S : Finset (Fin n)) (e : NonDiagSym2 n) : Prop :=
  ∃ i ∈ S, ∃ j ∉ S, e.1 = s(i, j)

/-- Non-diagonal edges not crossing between `S` and `Sᶜ`. -/
abbrev RestEdges (n : ℕ) (S : Finset (Fin n)) := {e : NonDiagSym2 n // ¬ isCutEdge S e}

/-- Decomposition of `NonDiagSym2 n` into non-cut edges and cut edges `S × Sᶜ`. -/
noncomputable def edgeEquivCut {n : ℕ} (S : Finset (Fin n)) :
    NonDiagSym2 n ≃ RestEdges n S ⊕ ({i : Fin n // i ∈ S} × {j : Fin n // j ∉ S}) where
  toFun e :=
    if h : isCutEdge S e then
      let i := Classical.choose h
      let hi := (Classical.choose_spec h).1
      let hjex := (Classical.choose_spec h).2
      let j := Classical.choose hjex
      let hj := (Classical.choose_spec hjex).1
      Sum.inr (⟨i, hi⟩, ⟨j, hj⟩)
    else
      Sum.inl ⟨e, h⟩
  invFun
    | Sum.inl e => e.1
    | Sum.inr (⟨i, hi⟩, ⟨j, hj⟩) =>
        ⟨s(i, j), by
          rw [Sym2.mk_isDiag_iff]
          intro h; subst h; exact hj hi⟩
  left_inv e := by
    by_cases h : isCutEdge S e
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext
      exact ((Classical.choose_spec (Classical.choose_spec h).2).2).symm
    · simp [h]
  right_inv x := by
    rcases x with ⟨e, he⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · simp [he]
    · have hcut : isCutEdge S ⟨s(i, j), by
          rw [Sym2.mk_isDiag_iff]; intro h; subst h; exact hj hi⟩ :=
        ⟨i, hi, j, hj, rfl⟩
      simp only [hcut, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]
      have hspec := (Classical.choose_spec (Classical.choose_spec hcut).2).2
      have hi' := (Classical.choose_spec hcut).1
      have hj' := (Classical.choose_spec (Classical.choose_spec hcut).2).1
      rcases Sym2.eq_iff.mp hspec.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1] at hi'; exact hj hi'

/-- Decomposition of `SimpleGraph (Fin n)` into non-cut edges and independent rows `S → (Sᶜ → Bool)`. -/
noncomputable def graphEquivCut {n : ℕ} (S : Finset (Fin n)) :
    SimpleGraph (Fin n) ≃
      (RestEdges n S → Bool) × ({i : Fin n // i ∈ S} → ({j : Fin n // j ∉ S} → Bool)) :=
  (simpleGraphEquivEdgeFn n).trans
    ((Equiv.arrowCongr (edgeEquivCut S) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ Bool))))

lemma fixed_S_y_bound {n m L : ℕ} (y : Fin n → Bool) (S : Finset (Fin n)) (hS : S.card = m) :
    ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ) /
      (2 ^ n.choose 2 : ℝ) ≤
    (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
  set e := graphEquivCut S
  -- Express `J (e.symm (g_rest, g_cut)) i j` explicitly for `i ∈ S`
  have hJ_in : ∀ (g_rest : RestEdges n S → Bool)
      (g_cut : {i : Fin n // i ∈ S} → ({j : Fin n // j ∉ S} → Bool))
      (i : {i : Fin n // i ∈ S}) (j : Fin n) (hj : j ∈ S),
      J (e.symm (g_rest, g_cut)) i.1 j =
        if hij : i.1 = j then 0
        else sgn (g_rest ⟨⟨s(i.1, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, by
          rintro ⟨a, ha, b, hb, hab⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb hj
          · exact hb i.2⟩) := by
    intro g_rest g_cut i j hj
    by_cases hij : i.1 = j
    · subst hij; simp [J_self]
    · simp only [hij, ↓reduceDIte]
      have hnd : ¬ (s(i.1, j)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
      have hnc : ¬ isCutEdge S ⟨s(i.1, j), hnd⟩ := by
        rintro ⟨a, ha, b, hb, hab⟩
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb hj
        · exact hb i.2
      have hadj : (e.symm (g_rest, g_cut)).Adj i.1 j ↔
          g_rest ⟨⟨s(i.1, j), hnd⟩, hnc⟩ = true := by
        have hmem : (e.symm (g_rest, g_cut)).Adj i.1 j ↔
            (simpleGraphEquivEdgeFn n) (e.symm (g_rest, g_cut)) ⟨s(i.1, j), hnd⟩ = true := by
          simp [simpleGraphEquivEdgeFn, SimpleGraph.mem_edgeSet]
        rw [hmem]
        have heq : (simpleGraphEquivEdgeFn n) (e.symm (g_rest, g_cut)) ⟨s(i.1, j), hnd⟩ =
            g_rest ⟨⟨s(i.1, j), hnd⟩, hnc⟩ := by
          simp [e, graphEquivCut, edgeEquivCut, hnc]
        rw [heq]
      unfold J
      simp only [hij, ↓reduceIte, hadj]
      cases g_rest ⟨⟨s(i.1, j), hnd⟩, hnc⟩ <;> simp [sgn]
  have hJ_out : ∀ (g_rest : RestEdges n S → Bool)
      (g_cut : {i : Fin n // i ∈ S} → ({j : Fin n // j ∉ S} → Bool))
      (i : {i : Fin n // i ∈ S}) (j : {j : Fin n // j ∉ S}),
      J (e.symm (g_rest, g_cut)) i.1 j.1 = sgn (g_cut i j) := by
    intro g_rest g_cut i j
    have hij : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
    have hnd : ¬ (s(i.1, j.1)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
    have hadj : (e.symm (g_rest, g_cut)).Adj i.1 j.1 ↔ g_cut i j = true := by
      have hmem : (e.symm (g_rest, g_cut)).Adj i.1 j.1 ↔
          (simpleGraphEquivEdgeFn n) (e.symm (g_rest, g_cut)) ⟨s(i.1, j.1), hnd⟩ = true := by
        simp [simpleGraphEquivEdgeFn, SimpleGraph.mem_edgeSet]
      rw [hmem]
      have hcut_eq : edgeEquivCut S ⟨s(i.1, j.1), hnd⟩ = Sum.inr (i, j) := by
        have hinv := (edgeEquivCut S).right_inv (Sum.inr (i, j))
        exact hinv
      have heq : (simpleGraphEquivEdgeFn n) (e.symm (g_rest, g_cut)) ⟨s(i.1, j.1), hnd⟩ =
          g_cut i j := by
        simp [e, graphEquivCut, hcut_eq]
      rw [heq]
    unfold J
    simp only [hij, ↓reduceIte, hadj]
    cases g_cut i j <;> simp [sgn]
  -- Define `R g_rest i` = contribution of `S` to `locField` at `i`
  let R : (RestEdges n S → Bool) → {i : Fin n // i ∈ S} → ℤ := fun g_rest i =>
    sgn (y i.1) * ∑ j : {j : Fin n // j ∈ S},
      (if hij : i.1 = j.1 then (0 : ℤ)
       else sgn (g_rest ⟨⟨s(i.1, j.1), by simpa [Sym2.mk_isDiag_iff] using hij⟩, by
         rintro ⟨a, ha, b, hb, hab⟩
         rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · exact hb j.2
         · exact hb i.2⟩)) * sgn (y j.1)
  have hloc_split : ∀ (g_rest : RestEdges n S → Bool)
      (g_cut : {i : Fin n // i ∈ S} → ({j : Fin n // j ∉ S} → Bool))
      (i : {i : Fin n // i ∈ S}),
      locField (e.symm (g_rest, g_cut)) y i.1 =
        R g_rest i + ∑ j : {j : Fin n // j ∉ S},
          sgn (bmul (bmul (y i.1) (y j.1)) (g_cut i j)) := by
    intro g_rest g_cut i
    unfold locField
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ S)]
    rw [mul_add]
    congr 1
    · simp only [R]
      congr 1
      have hflt : Finset.univ.filter (fun j : Fin n => j ∈ S) = S := by ext j; simp
      rw [hflt, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hJ_in g_rest g_cut i j.1 j.2]
    · rw [Finset.mul_sum]
      have hsub := Finset.sum_subtype (Finset.univ.filter (fun j : Fin n => j ∉ S))
        (p := fun j => j ∉ S) (F := inferInstance) (by intro j; simp)
        (fun j => sgn (y i.1) * (J (e.symm (g_rest, g_cut)) i.1 j * sgn (y j)))
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hJ_out g_rest g_cut i j, sgn_bmul, sgn_bmul]
      ring
  -- Count via the equivalence `e`
  set N := n - m
  have hcard_Sc : Fintype.card {j : Fin n // j ∉ S} = N := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hcard_S : Fintype.card {i : Fin n // i ∈ S} = m := by
    rw [Fintype.card_coe, hS]
  -- Card of valid `G` equals sum over `g_rest` of product over `i : S` of row counts
  let rowPred (g_rest : RestEdges n S → Bool) (i : {i : Fin n // i ∈ S})
      (row : {j : Fin n // j ∉ S} → Bool) : Prop :=
    0 ≤ R g_rest i + ∑ j : {j : Fin n // j ∉ S},
        sgn (bmul (bmul (y i.1) (y j.1)) (row j)) ∧
    R g_rest i + ∑ j : {j : Fin n // j ∉ S},
        sgn (bmul (bmul (y i.1) (y j.1)) (row j)) ≤ (L : ℤ)
  have hrow_card : ∀ (g_rest : RestEdges n S → Bool) (i : {i : Fin n // i ∈ S}),
      ((Finset.univ.filter (rowPred g_rest i)).card : ℝ) ≤
        ((L : ℝ) + 1) * (N.choose (N / 2) : ℝ) := by
    intro g_rest i
    have hbij : (Finset.univ.filter (rowPred g_rest i)).card =
        (Finset.univ.filter (fun g : {j : Fin n // j ∉ S} → Bool =>
          (-R g_rest i) ≤ ∑ j, sgn (g j) ∧ ∑ j, sgn (g j) ≤ (-R g_rest i) + (L : ℤ))).card := by
      refine Finset.card_bij
        (fun row _ => fun j => bmul (bmul (y i.1) (y j.1)) (row j)) ?_ ?_ ?_
      · intro row hrow
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPred] at hrow ⊢
        omega
      · intro r₁ _ r₂ _ heq
        funext j
        have hj := congrFun heq j
        cases h1 : bmul (y i.1) (y j.1) <;> cases h2 : r₁ j <;> cases h3 : r₂ j <;>
          simp_all [bmul]
      · intro g hg
        refine ⟨fun j => bmul (bmul (y i.1) (y j.1)) (g j), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPred] at hg ⊢
          have hsimp : (∑ j : {j : Fin n // j ∉ S},
              sgn (bmul (bmul (y i.1) (y j.1)) (bmul (bmul (y i.1) (y j.1)) (g j)))) =
              ∑ j, sgn (g j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases bmul (y i.1) (y j.1) <;> cases g j <;> rfl
          rw [hsimp]; omega
        · funext j
          dsimp only
          cases bmul (y i.1) (y j.1) <;> cases g j <;> rfl
    rw [hbij]
    have hbound := card_sum_sgn_in_interval_le (α := {j : Fin n // j ∉ S}) (-R g_rest i) L
    rw [hcard_Sc] at hbound
    convert hbound using 2
    congr 1
    ext g
    simp
  have htotal_card :
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ) ≤
      (Fintype.card (RestEdges n S → Bool) : ℝ) *
        (((L : ℝ) + 1) * (N.choose (N / 2) : ℝ)) ^ m := by
    let CutType := {i : Fin n // i ∈ S} → ({j : Fin n // j ∉ S} → Bool)
    have hcard_eq : (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card =
        ∑ g_rest : RestEdges n S → Bool,
          (Finset.univ.filter (fun g_cut : CutType =>
            ∀ i : {i : Fin n // i ∈ S}, rowPred g_rest i (g_cut i))).card := by
      have h1 : (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card =
          (Finset.univ.filter (fun p : (RestEdges n S → Bool) × CutType =>
            ∀ i : {i : Fin n // i ∈ S}, rowPred p.1 i (p.2 i))).card := by
        refine Finset.card_bij (fun G _ => e G) ?_ ?_ ?_
        · intro G hG
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
          intro i
          have hloc := hloc_split (e G).1 (e G).2 i
          rw [Equiv.symm_apply_apply] at hloc
          have hi := hG i.1 i.2
          rw [hloc] at hi
          exact hi
        · intro G₁ _ G₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro i hi
          have hloc := hloc_split p.1 p.2 ⟨i, hi⟩
          rw [hloc]
          exact hp ⟨i, hi⟩
      rw [h1]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g_rest _ => ?_
      rw [Finset.card_filter]
    rw [hcard_eq, Nat.cast_sum]
    calc (∑ g_rest : RestEdges n S → Bool,
            ((Finset.univ.filter (fun g_cut : CutType =>
              ∀ i : {i : Fin n // i ∈ S}, rowPred g_rest i (g_cut i))).card : ℝ))
        = ∑ g_rest : RestEdges n S → Bool,
            ∏ i : {i : Fin n // i ∈ S}, ((Finset.univ.filter (rowPred g_rest i)).card : ℝ) := by
          refine Finset.sum_congr rfl fun g_rest _ => ?_
          have hpi : Finset.univ.filter (fun g_cut : CutType =>
              ∀ i : {i : Fin n // i ∈ S}, rowPred g_rest i (g_cut i)) =
              Fintype.piFinset (fun i : {i : Fin n // i ∈ S} =>
                Finset.univ.filter (rowPred g_rest i)) := by
            ext g_cut
            rw [Finset.mem_filter, Fintype.mem_piFinset]
            simp
          rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∑ _g_rest : RestEdges n S → Bool,
            ∏ _i : {i : Fin n // i ∈ S}, (((L : ℝ) + 1) * (N.choose (N / 2) : ℝ)) := by
          refine Finset.sum_le_sum fun g_rest _ => ?_
          refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hrow_card g_rest i)
      _ = (Fintype.card (RestEdges n S → Bool) : ℝ) *
            (((L : ℝ) + 1) * (N.choose (N / 2) : ℝ)) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, hcard_S, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  -- Factor `2 ^ n.choose 2` using `e : SimpleGraph (Fin n) ≃ ...`
  have hdenom : (2 ^ n.choose 2 : ℝ) =
      (Fintype.card (RestEdges n S → Bool) : ℝ) * ((2 : ℝ) ^ N) ^ m := by
    have hnat : 2 ^ n.choose 2 =
        Fintype.card (RestEdges n S → Bool) * (2 ^ N) ^ m := by
      rw [← card_simpleGraph, Fintype.card_congr e, Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, Fintype.card_bool, hcard_Sc, hcard_S]
    exact_mod_cast hnat
  rw [hdenom]
  have hrest_pos : (0 : ℝ) < (Fintype.card (RestEdges n S → Bool) : ℝ) := by
    have : 0 < Fintype.card (RestEdges n S → Bool) := Fintype.card_pos
    exact_mod_cast this
  have h2Nm_pos : (0 : ℝ) < ((2 : ℝ) ^ N) ^ m := by positivity
  calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ) /
        ((Fintype.card (RestEdges n S → Bool) : ℝ) * ((2 : ℝ) ^ N) ^ m)
      ≤ ((Fintype.card (RestEdges n S → Bool) : ℝ) *
          (((L : ℝ) + 1) * (N.choose (N / 2) : ℝ)) ^ m) /
        ((Fintype.card (RestEdges n S → Bool) : ℝ) * ((2 : ℝ) ^ N) ^ m) := by
          gcongr
    _ = ((((L : ℝ) + 1) * (N.choose (N / 2) : ℝ)) / ((2 : ℝ) ^ N)) ^ m := by
          rw [mul_div_mul_left _ _ hrest_pos.ne', div_pow]
    _ = (((L : ℝ) + 1) * ((N.choose (N / 2) : ℝ) / ((2 : ℝ) ^ N))) ^ m := by
          rw [mul_div_assoc]
    _ ≤ (((L : ℝ) + 1) * (1 / Real.sqrt ((N : ℝ) + 1))) ^ m := by
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (choose_half_div_two_pow_le N) (by positivity)) m
    _ = (((L : ℝ) + 1) / Real.sqrt ((N : ℝ) + 1)) ^ m := by
          rw [mul_one_div]

/-- Event `E2`: no sign vector `y` has `≥ m` vertices with `0 ≤ locField G y i ≤ L`. -/
def E2 (n m L : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ y : Fin n → Bool,
    (Finset.univ.filter (fun i : Fin n => 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card < m

lemma bad2_bound (n m L : ℕ) :
    ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G)).card : ℝ) /
      (2 ^ n.choose 2 : ℝ) ≤
    (4 : ℝ) ^ n * (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G) ⊆
      (Finset.univ : Finset (Fin n → Bool)).biUnion fun y =>
        ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fun S =>
          Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ)) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, E2, not_forall, not_lt] at hG
    obtain ⟨y, hy⟩ := hG
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hy
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_powersetCard, Finset.mem_filter,
      true_and]
    refine ⟨y, S, ⟨Finset.subset_univ _, hScard⟩, fun i hi => ?_⟩
    exact (Finset.mem_filter.mp (hSsub hi)).2
  have hpos : (0 : ℝ) < (2 ^ n.choose 2 : ℝ) := by positivity
  have hcard : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G)).card : ℝ) ≤
      ∑ y : Fin n → Bool, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ) := by
    have hnat : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G)).card ≤
        ∑ y : Fin n → Bool, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card := by
      calc (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G)).card
          ≤ ((Finset.univ : Finset (Fin n → Bool)).biUnion fun y =>
              ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fun S =>
                Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
                  ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y : Fin n → Bool,
              (((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fun S =>
                Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
                  ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ y : Fin n → Bool, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
                ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card :=
            Finset.sum_le_sum fun y _ => Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n m L G)).card : ℝ) /
        (2 ^ n.choose 2 : ℝ)
      ≤ (∑ y : Fin n → Bool, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ)) /
          (2 ^ n.choose 2 : ℝ) := by gcongr
    _ = ∑ y : Fin n → Bool, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ∀ i ∈ S, 0 ≤ locField G y i ∧ locField G y i ≤ (L : ℤ))).card : ℝ) /
            (2 ^ n.choose 2 : ℝ) := by
          simp_rw [Finset.sum_div]
    _ ≤ ∑ _y : Fin n → Bool, ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun S hS => ?_
          exact fixed_S_y_bound y S (Finset.mem_powersetCard.mp hS).2
    _ = ((2 : ℝ) ^ n * (n.choose m : ℝ)) *
          (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
          simp [Finset.sum_const, Finset.card_powersetCard, Fintype.card_fin]
          ring
    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
          (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
          have hchoose : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by
            have hle : n.choose m ≤ ∑ k ∈ Finset.range (n + 1), n.choose k := by
              by_cases hm : m ≤ n
              · exact Finset.single_le_sum (f := fun k => n.choose k)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
              · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]; exact Nat.zero_le _
            rw [Nat.sum_range_choose] at hle
            exact_mod_cast hle
          gcongr
    _ = (4 : ℝ) ^ n * (((L : ℝ) + 1) / Real.sqrt (((n - m : ℕ) : ℝ) + 1)) ^ m := by
          rw [← mul_pow]; norm_num

end Step2

/- ## Section 5: Step 3 — Rademacher Hoeffding & cut discrepancy (`E3`) -/

section Step3

lemma rademacher_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (lam : ℝ) :
    (∑ f : ι → Bool, Real.exp (lam * ∑ e : ι, c e * (sgn (f e) : ℝ))) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 / 2 * ∑ e : ι, (c e) ^ 2) := by
  have hexp : ∀ f : ι → Bool,
      Real.exp (lam * ∑ e : ι, c e * (sgn (f e) : ℝ)) =
        ∏ e : ι, Real.exp (lam * c e * (sgn (f e) : ℝ)) := by
    intro f
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    ring_nf
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun e b => Real.exp (lam * c e * (sgn b : ℝ)))]
  have hfactor : ∀ e : ι,
      (∑ b : Bool, Real.exp (lam * c e * (sgn b : ℝ))) ≤
        2 * Real.exp ((lam * c e) ^ 2 / 2) := by
    intro e
    have hsum : (∑ b : Bool, Real.exp (lam * c e * (sgn b : ℝ))) =
        2 * Real.cosh (lam * c e) := by
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp only [sgn, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
      ring
    rw [hsum]
    linarith [Real.cosh_le_exp_half_sq (lam * c e)]
  calc (∏ e : ι, ∑ b : Bool, Real.exp (lam * c e * (sgn b : ℝ)))
      ≤ ∏ e : ι, (2 * Real.exp ((lam * c e) ^ 2 / 2)) :=
        Finset.prod_le_prod (fun e _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (fun e _ => hfactor e)
    _ = (∏ _e : ι, (2 : ℝ)) * (∏ e : ι, Real.exp ((lam * c e) ^ 2 / 2)) :=
        Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 / 2 * ∑ e : ι, (c e) ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring

lemma rademacher_upper_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) {t V : ℝ}
    (ht : 0 < t) (hV : 0 < V) (hcV : ∑ e : ι, (c e) ^ 2 ≤ V) :
    ((Finset.univ.filter (fun f : ι → Bool => t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ))).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
  set lam : ℝ := t / V
  have hlam : 0 < lam := div_pos ht hV
  set B := Finset.univ.filter (fun f : ι → Bool => t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ))
  have hmarkov : (B.card : ℝ) * Real.exp (lam * t) ≤
      (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 / 2 * V) := by
    calc (B.card : ℝ) * Real.exp (lam * t)
        = ∑ _f ∈ B, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ B, Real.exp (lam * ∑ e : ι, c e * (sgn (f e) : ℝ)) := by
          refine Finset.sum_le_sum fun f hf => ?_
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hf).2 hlam.le
      _ ≤ ∑ f : ι → Bool, Real.exp (lam * ∑ e : ι, c e * (sgn (f e) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun f => (Real.exp_pos _).le
      _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 / 2 * ∑ e : ι, (c e) ^ 2) :=
          rademacher_mgf_le c lam
      _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 / 2 * V) := by
          gcongr
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hexp_pos : (0 : ℝ) < Real.exp (lam * t) := Real.exp_pos _
  have hdiv : (B.card : ℝ) / (2 : ℝ) ^ Fintype.card ι ≤
      Real.exp (lam ^ 2 / 2 * V) / Real.exp (lam * t) := by
    rw [div_le_div_iff₀ h2pos hexp_pos]
    linarith
  calc (B.card : ℝ) / (2 : ℝ) ^ Fintype.card ι
      ≤ Real.exp (lam ^ 2 / 2 * V - lam * t) := by rwa [← Real.exp_sub] at hdiv
    _ = Real.exp (-(t ^ 2) / (2 * V)) := by
        congr 1
        simp only [lam]
        field_simp [hV.ne']
        ring

lemma rademacher_two_sided_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) {t V : ℝ}
    (ht : 0 < t) (hV : 0 < V) (hcV : ∑ e : ι, (c e) ^ 2 ≤ V) :
    ((Finset.univ.filter (fun f : ι → Bool => t ≤ |∑ e : ι, c e * (sgn (f e) : ℝ)|)).card : ℝ) /
      (2 : ℝ) ^ Fintype.card ι ≤ 2 * Real.exp (-(t ^ 2) / (2 * V)) := by
  have hsub : Finset.univ.filter (fun f : ι → Bool => t ≤ |∑ e : ι, c e * (sgn (f e) : ℝ)|) ⊆
      Finset.univ.filter (fun f : ι → Bool => t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ)) ∪
      Finset.univ.filter (fun f : ι → Bool => t ≤ ∑ e : ι, (-c e) * (sgn (f e) : ℝ)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hf ⊢
    rcases le_abs.mp hf with h1 | h2
    · exact Or.inl h1
    · right
      have : (∑ e : ι, (-c e) * (sgn (f e) : ℝ)) = -(∑ e : ι, c e * (sgn (f e) : ℝ)) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have h1 := rademacher_upper_tail c ht hV hcV
  have h2 := rademacher_upper_tail (fun e => -c e) ht hV (by simpa using hcV)
  have hcard : ((Finset.univ.filter (fun f : ι → Bool =>
        t ≤ |∑ e : ι, c e * (sgn (f e) : ℝ)|)).card : ℝ) ≤
      ((Finset.univ.filter (fun f : ι → Bool =>
        t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ))).card : ℝ) +
      ((Finset.univ.filter (fun f : ι → Bool =>
        t ≤ ∑ e : ι, (-c e) * (sgn (f e) : ℝ))).card : ℝ) := by
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  calc ((Finset.univ.filter (fun f : ι → Bool =>
          t ≤ |∑ e : ι, c e * (sgn (f e) : ℝ)|)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι
      ≤ (((Finset.univ.filter (fun f : ι → Bool =>
            t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ))).card : ℝ) +
          ((Finset.univ.filter (fun f : ι → Bool =>
            t ≤ ∑ e : ι, (-c e) * (sgn (f e) : ℝ))).card : ℝ)) /
          (2 : ℝ) ^ Fintype.card ι := by gcongr
    _ = ((Finset.univ.filter (fun f : ι → Bool =>
            t ≤ ∑ e : ι, c e * (sgn (f e) : ℝ))).card : ℝ) / (2 : ℝ) ^ Fintype.card ι +
        ((Finset.univ.filter (fun f : ι → Bool =>
            t ≤ ∑ e : ι, (-c e) * (sgn (f e) : ℝ))).card : ℝ) / (2 : ℝ) ^ Fintype.card ι :=
        add_div _ _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * V)) + Real.exp (-(t ^ 2) / (2 * V)) := add_le_add h1 h2
    _ = 2 * Real.exp (-(t ^ 2) / (2 * V)) := by ring

/-- Weight of edge `e` in `∑ i ∈ U, ∑ j ∈ W, J G i j` (always `0`, `1`, or `2`). -/
noncomputable def pairWeight {n : ℕ} (U W : Finset (Fin n)) (e : NonDiagSym2 n) : ℝ :=
  ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ p.2 ∈ W ∧ s(p.1, p.2) = e.1)).card : ℝ)

lemma pairWeight_le_two {n : ℕ} (U W : Finset (Fin n)) (e : NonDiagSym2 n) :
    pairWeight U W e ≤ 2 := by
  unfold pairWeight
  rcases e with ⟨e, he⟩
  refine Quot.inductionOn e (fun p => ?_) he
  intro _
  have hsub : Finset.univ.filter (fun q : Fin n × Fin n =>
      q.1 ∈ U ∧ q.2 ∈ W ∧ s(q.1, q.2) = s(p.1, p.2)) ⊆ {(p.1, p.2), (p.2, p.1)} := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hq ⊢
    rcases Sym2.eq_iff.mp hq.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  have hnat : (Finset.univ.filter (fun q : Fin n × Fin n =>
      q.1 ∈ U ∧ q.2 ∈ W ∧ s(q.1, q.2) = s(p.1, p.2))).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  exact_mod_cast hnat

lemma sum_J_eq_sum_pairWeight {n : ℕ} (G : SimpleGraph (Fin n)) (U W : Finset (Fin n)) :
    (∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ)) =
      ∑ e : NonDiagSym2 n, pairWeight U W e * (sgn (simpleGraphEquivEdgeFn n G e) : ℝ) := by
  have h1 : (∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ)) =
      ∑ p : Fin n × Fin n, if p.1 ∈ U ∧ p.2 ∈ W then (J G p.1 p.2 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    have hU : (∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ)) =
        ∑ i : Fin n, if i ∈ U then (∑ j ∈ W, (J G i j : ℝ)) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hU]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U
    · simp only [hi, ↓reduceIte, true_and]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hi]
  rw [h1]
  have h2 : ∀ p : Fin n × Fin n,
      (if p.1 ∈ U ∧ p.2 ∈ W then (J G p.1 p.2 : ℝ) else 0) =
      ∑ e : NonDiagSym2 n,
        if p.1 ∈ U ∧ p.2 ∈ W ∧ s(p.1, p.2) = e.1
        then (sgn (simpleGraphEquivEdgeFn n G e) : ℝ) else 0 := by
    intro p
    by_cases hp : p.1 ∈ U ∧ p.2 ∈ W
    · by_cases heq : p.1 = p.2
      · simp only [hp, ↓reduceIte, true_and]
        rw [heq, J_self, Int.cast_zero]
        have hzero : (∑ e : NonDiagSym2 n,
            if s(p.2, p.2) = e.1 then (sgn (simpleGraphEquivEdgeFn n G e) : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          split_ifs with hs
          · exfalso; exact e.2 (hs ▸ Sym2.mk_isDiag_iff.mpr rfl)
          · rfl
        exact hzero.symm
      · have hnd : ¬ (s(p.1, p.2)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using heq
        let e₀ : NonDiagSym2 n := ⟨s(p.1, p.2), hnd⟩
        rw [Finset.sum_eq_single e₀]
        · simp only [hp, ↓reduceIte, true_and, e₀]
          unfold J simpleGraphEquivEdgeFn
          simp only [heq, ↓reduceIte, Equiv.coe_fn_mk, SimpleGraph.mem_edgeSet]
          by_cases hadj : G.Adj p.1 p.2 <;> simp [hadj, sgn]
        · intro e _ hne
          have hs : s(p.1, p.2) ≠ e.1 := fun h => hne (Subtype.ext h.symm)
          simp [hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hp, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with h
      · exact (hp ⟨h.1, h.2.1⟩).elim
      · rfl
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Event `E3`: uniform cut discrepancy bound `|∑_{i ∈ U, j ∈ W} J_G(i, j)| ≤ 4 n^(3/2)`. -/
def E3 (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ U W : Finset (Fin n),
    |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))| ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ)

lemma bad3_bound {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ) /
      (2 ^ n.choose 2 : ℝ) ≤
    2 * (4 * Real.exp (-4)) ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set t : ℝ := 4 * (n : ℝ) ^ (3 / 2 : ℝ)
  set V : ℝ := 2 * (n : ℝ) ^ 2
  have ht : 0 < t := by positivity
  have hV : 0 < V := by positivity
  have hperPair : ∀ U W : Finset (Fin n),
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ) /
        (2 ^ n.choose 2 : ℝ) ≤ 2 * Real.exp (-4 * (n : ℝ)) := by
    intro U W
    have hcV : ∑ e : NonDiagSym2 n, (pairWeight U W e) ^ 2 ≤ V := by
      calc ∑ e : NonDiagSym2 n, (pairWeight U W e) ^ 2
          ≤ ∑ _e : NonDiagSym2 n, (4 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            have h0 : 0 ≤ pairWeight U W e := Nat.cast_nonneg _
            have h2 : pairWeight U W e ≤ 2 := pairWeight_le_two U W e
            nlinarith
        _ = (n.choose 2 : ℝ) * 4 := by
            rw [Finset.sum_const, Finset.card_univ, card_nonDiagSym2, nsmul_eq_mul]
        _ ≤ V := by
            have hch : 2 * n.choose 2 ≤ n * n := by
              rw [Nat.choose_two_right]
              have := Nat.mul_div_le (n * (n - 1)) 2
              have hle : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
              omega
            have hchR : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast hch
            simp only [V]; linarith
    have hcard_le : (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card ≤
        (Finset.univ.filter (fun f : NonDiagSym2 n → Bool =>
          t ≤ |∑ e : NonDiagSym2 n, pairWeight U W e * (sgn (f e) : ℝ)|)).card := by
      refine Finset.card_le_card_of_injOn (simpleGraphEquivEdgeFn n) ?_ ?_
      · intro G hG
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
        rw [← sum_J_eq_sum_pairWeight G U W]
        exact le_of_lt hG
      · intro G₁ _ G₂ _ h; exact (simpleGraphEquivEdgeFn n).injective h
    have htail := rademacher_two_sided_tail (pairWeight U W) ht hV hcV
    rw [card_nonDiagSym2] at htail
    have hexp_eq : -(t ^ 2) / (2 * V) = -4 * (n : ℝ) := by
      have ht2 : t ^ 2 = 16 * (n : ℝ) ^ 3 := by
        simp only [t, mul_pow]
        have hr : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
          norm_num
        rw [hr]; norm_num
      rw [ht2]
      simp only [V]
      field_simp [hnR.ne']
      ring
    rw [hexp_eq] at htail
    have hcard_leR : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ) ≤
        ((Finset.univ.filter (fun f : NonDiagSym2 n → Bool =>
          t ≤ |∑ e : NonDiagSym2 n, pairWeight U W e * (sgn (f e) : ℝ)|)).card : ℝ) := by
      exact_mod_cast hcard_le
    calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ) / (2 : ℝ) ^ n.choose 2
        ≤ ((Finset.univ.filter (fun f : NonDiagSym2 n → Bool =>
            t ≤ |∑ e : NonDiagSym2 n, pairWeight U W e * (sgn (f e) : ℝ)|)).card : ℝ) /
            (2 : ℝ) ^ n.choose 2 := by gcongr
      _ ≤ 2 * Real.exp (-4 * (n : ℝ)) := by convert htail using 2
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G) ⊆
      (Finset.univ : Finset (Finset (Fin n))).biUnion fun U =>
        (Finset.univ : Finset (Finset (Fin n))).biUnion fun W =>
          Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, E3, not_forall, not_le] at hG
    obtain ⟨U, W, hUW⟩ := hG
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨U, W, hUW⟩
  have hcard : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ) ≤
      ∑ U : Finset (Fin n), ∑ W : Finset (Fin n),
        ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ) := by
    have hnat : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card ≤
        ∑ U : Finset (Fin n), ∑ W : Finset (Fin n),
          (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast hnat
  calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ) /
        (2 ^ n.choose 2 : ℝ)
      ≤ (∑ U : Finset (Fin n), ∑ W : Finset (Fin n),
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ)) /
          (2 ^ n.choose 2 : ℝ) := by gcongr
    _ = ∑ U : Finset (Fin n), ∑ W : Finset (Fin n),
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            t < |(∑ i ∈ U, ∑ j ∈ W, (J G i j : ℝ))|)).card : ℝ) /
            (2 ^ n.choose 2 : ℝ) := by simp_rw [Finset.sum_div]
    _ ≤ ∑ _U : Finset (Fin n), ∑ _W : Finset (Fin n), (2 * Real.exp (-4 * (n : ℝ))) :=
          Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun W _ => hperPair U W
    _ = (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 * Real.exp (-4 * (n : ℝ))) := by
          simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]
          ring
    _ = 2 * (4 * Real.exp (-4)) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          rw [h4]
          have : (n : ℝ) * (-4) = -4 * (n : ℝ) := by ring
          rw [this]; ring

end Step3

/- ## Section 6: Step 4 — Hypergeometric averaging & deterministic bisection -/

section Step4

lemma mul_choose_sub_two_le (M k : ℕ) (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    M * (M - 2).choose (k - 1) ≤ k * M.choose k := by
  have h1 : k * M.choose k = M * (M - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
    have hM1 : M - 1 + 1 = M := by omega
    have hk1' : k - 1 + 1 = k := by omega
    rw [hM1, hk1'] at this
    linarith
  have h2 : (M - 1) * (M - 2).choose (k - 1) = (M - k) * (M - 1).choose (k - 1) := by
    by_cases hkm : k = M
    · subst hkm
      have hgt : k - 2 < k - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    · have hlt : k - 1 ≤ M - 2 := by omega
      have hsym1 : (M - 2).choose (k - 1) = (M - 2).choose (M - k - 1) := by
        have := Nat.choose_symm hlt
        have heq : M - 2 - (k - 1) = M - k - 1 := by omega
        rw [heq] at this
        exact this.symm
      have hsym2 : (M - 1).choose (k - 1) = (M - 1).choose (M - k) := by
        have := Nat.choose_symm (show k - 1 ≤ M - 1 by omega)
        have heq : M - 1 - (k - 1) = M - k := by omega
        rw [heq] at this
        exact this.symm
      rw [hsym1, hsym2]
      have hsucc := Nat.add_one_mul_choose_eq (M - 2) (M - k - 1)
      have ha : M - 2 + 1 = M - 1 := by omega
      have hb : M - k - 1 + 1 = M - k := by omega
      rw [ha, hb] at hsucc
      linarith
  have hle : (M - 1) * (M * (M - 2).choose (k - 1)) ≤ (M - 1) * (k * M.choose k) := by
    calc (M - 1) * (M * (M - 2).choose (k - 1))
        = M * ((M - 1) * (M - 2).choose (k - 1)) := by ring
      _ = M * ((M - k) * (M - 1).choose (k - 1)) := by rw [h2]
      _ ≤ M * ((M - 1) * (M - 1).choose (k - 1)) := by
            have hmk : M - k ≤ M - 1 := by omega
            gcongr
      _ = (M - 1) * (M * (M - 1).choose (k - 1)) := by ring
      _ = (M - 1) * (k * M.choose k) := by rw [h1]
  exact Nat.le_of_mul_le_mul_left hle (by omega)

lemma card_powersetCard_mem {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) {j : α}
    (hj : j ∈ A) (hk : 1 ≤ k) :
    ((A.powersetCard k).filter (fun S => j ∈ S)).card = (A.card - 1).choose (k - 1) := by
  have hbij : ((A.powersetCard k).filter (fun S => j ∈ S)).card =
      ((A.erase j).powersetCard (k - 1)).card := by
    refine Finset.card_bij (fun S _ => S.erase j) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨Finset.erase_subset_erase j hS.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ h
      have hj1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hj2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, h]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hjT : j ∉ T := fun h => (Finset.notMem_erase j A) (hT.1 h)
      refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
      refine ⟨Finset.insert_subset hj (hT.1.trans (Finset.erase_subset j A)), ?_⟩
      rw [Finset.card_insert_of_notMem hjT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj]

lemma card_powersetCard_mem_pair {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) {j l : α}
    (hj : j ∈ A) (hl : l ∈ A.erase j) (hk : 2 ≤ k) :
    ((A.powersetCard k).filter (fun S => j ∈ S ∧ l ∈ S)).card = (A.card - 2).choose (k - 2) := by
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  have hlA : l ∈ A := (Finset.mem_erase.mp hl).2
  have hbij : ((A.powersetCard k).filter (fun S => j ∈ S ∧ l ∈ S)).card =
      (((A.erase j).erase l).powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun S _ => (S.erase j).erase l) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      refine ⟨Finset.erase_subset_erase l (Finset.erase_subset_erase j hS.1.1), ?_⟩
      have hlS' : l ∈ S.erase j := Finset.mem_erase.mpr ⟨hlj, hS.2.2⟩
      rw [Finset.card_erase_of_mem hlS', Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ h
      have hj1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2.1
      have hl1 : l ∈ S₁.erase j := Finset.mem_erase.mpr ⟨hlj, (Finset.mem_filter.mp hS₁).2.2⟩
      have hj2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2.1
      have hl2 : l ∈ S₂.erase j := Finset.mem_erase.mpr ⟨hlj, (Finset.mem_filter.mp hS₂).2.2⟩
      have heq1 : S₁.erase j = S₂.erase j := by
        rw [← Finset.insert_erase hl1, ← Finset.insert_erase hl2, h]
      rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hlT : l ∉ T := fun h => (Finset.notMem_erase l _) (hT.1 h)
      have hjT : j ∉ T := fun h => (Finset.notMem_erase j A) ((Finset.erase_subset l _) (hT.1 h))
      have hjT' : j ∉ insert l T := by simp [hlj.symm, hjT]
      refine ⟨insert j (insert l T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self,
          Finset.mem_insert, or_true, and_true]
        refine ⟨Finset.insert_subset hj (Finset.insert_subset hlA
          (hT.1.trans ((Finset.erase_subset l _).trans (Finset.erase_subset j A)))), ?_⟩
        rw [Finset.card_insert_of_notMem hjT', Finset.card_insert_of_notMem hlT, hT.2]
        omega
      · rw [Finset.erase_insert hjT', Finset.erase_insert hlT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hl, Finset.card_erase_of_mem hj,
    Nat.sub_sub]

lemma hypergeom_sq_sum_le {n : ℕ} (A' : Finset (Fin n)) (k : ℕ)
    (hM : 2 ≤ A'.card) (hk : k ≤ A'.card) (a : Fin n → ℝ)
    (ha : ∀ j ∈ A', |a j| ≤ 1) :
    (∑ S ∈ A'.powersetCard k,
      ((∑ j ∈ S, a j) - (k : ℝ) * ((∑ j ∈ A', a j) / (A'.card : ℝ))) ^ 2) ≤
    (A'.card.choose k : ℝ) * (k : ℝ) := by
  set M := A'.card
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set μ : ℝ := (∑ j ∈ A', a j) / (M : ℝ)
  set b : Fin n → ℝ := fun j => a j - μ
  have hb_sum : ∑ j ∈ A', b j = 0 := by
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, μ]
    field_simp [hMpos.ne']
    ring
  have hb_sq_le : ∑ j ∈ A', (b j) ^ 2 ≤ (M : ℝ) := by
    have hexp : ∑ j ∈ A', (b j) ^ 2 = (∑ j ∈ A', (a j) ^ 2) - (M : ℝ) * μ ^ 2 := by
      have h1 : ∀ j ∈ A', (b j) ^ 2 = (a j) ^ 2 - 2 * μ * a j + μ ^ 2 := fun j _ => by
        simp only [b]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hsum_a : ∑ j ∈ A', a j = (M : ℝ) * μ := by
        simp only [μ]; field_simp [hMpos.ne']
      rw [hsum_a]; ring
    rw [hexp]
    have ha2 : ∑ j ∈ A', (a j) ^ 2 ≤ (M : ℝ) := by
      calc ∑ j ∈ A', (a j) ^ 2
          ≤ ∑ _j ∈ A', (1 : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have := ha j hj
            nlinarith [abs_nonneg (a j), sq_abs (a j)]
        _ = (M : ℝ) := by simp [M]
    nlinarith [sq_nonneg μ]
  have hterm_eq : ∀ S ∈ A'.powersetCard k,
      (∑ j ∈ S, a j) - (k : ℝ) * μ = ∑ j ∈ S, b j := by
    intro S hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, hSc, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S hS => by rw [hterm_eq S hS]]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  · rcases lt_or_ge k 2 with hklt | hk2
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Finset.sum_singleton, Nat.choose_one_right,
        Nat.cast_one, mul_one]
      exact hb_sq_le
    · -- General case `2 ≤ k ≤ M`: expand `(∑_{j ∈ S} b_j)^2`
      have hsq_exp : ∀ S ∈ A'.powersetCard k,
          (∑ j ∈ S, b j) ^ 2 =
            (∑ j ∈ S, (b j) ^ 2) + (∑ j ∈ S, ∑ l ∈ S.erase j, b j * b l) := by
        intro S _
        rw [sq, Finset.sum_mul]
        have h1 : ∀ j ∈ S, b j * (∑ l ∈ S, b l) = (b j) ^ 2 + ∑ l ∈ S.erase j, b j * b l := by
          intro j hj
          rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hj, sq]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hsq_exp, Finset.sum_add_distrib]
      have hdiag : (∑ S ∈ A'.powersetCard k, ∑ j ∈ S, (b j) ^ 2) =
          ((M - 1).choose (k - 1) : ℝ) * ∑ j ∈ A', (b j) ^ 2 := by
        have hswap : (∑ S ∈ A'.powersetCard k, ∑ j ∈ S, (b j) ^ 2) =
            ∑ S ∈ A'.powersetCard k, ∑ j ∈ A', if j ∈ S then (b j) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
        rw [hswap, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_mem A' k hj hk1]
      have hoff : (∑ S ∈ A'.powersetCard k, ∑ j ∈ S, ∑ l ∈ S.erase j, b j * b l) =
          ((M - 2).choose (k - 2) : ℝ) * ∑ j ∈ A', ∑ l ∈ A'.erase j, b j * b l := by
        have hswap1 : ∀ S ∈ A'.powersetCard k,
            (∑ j ∈ S, ∑ l ∈ S.erase j, b j * b l) =
            ∑ j ∈ A', ∑ l ∈ A'.erase j, if j ∈ S ∧ l ∈ S then b j * b l else 0 := by
          intro S hS
          have hSA : S ⊆ A' := (Finset.mem_powersetCard.mp hS).1
          have houter : (∑ j ∈ S, ∑ l ∈ S.erase j, b j * b l) =
              ∑ j ∈ A', if j ∈ S then (∑ l ∈ S.erase j, b j * b l) else 0 := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSA]
          rw [houter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte, true_and]
            rw [Finset.sum_ite_mem]
            have hinter : A'.erase j ∩ S = S.erase j := by
              ext l
              simp only [Finset.mem_inter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hlj, _⟩, hlS⟩; exact ⟨hlj, hlS⟩
              · rintro ⟨hlj, hlS⟩; exact ⟨⟨hlj, hSA hlS⟩, hlS⟩
            rw [hinter]
          · simp [hj]
        rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_powersetCard_mem_pair A' k hj hl hk2]
      have hoff_sum : (∑ j ∈ A', ∑ l ∈ A'.erase j, b j * b l) = -(∑ j ∈ A', (b j) ^ 2) := by
        have hzero : (∑ j ∈ A', b j) ^ 2 = 0 := by rw [hb_sum, zero_pow two_ne_zero]
        have hexp : (∑ j ∈ A', b j) ^ 2 =
            (∑ j ∈ A', (b j) ^ 2) + ∑ j ∈ A', ∑ l ∈ A'.erase j, b j * b l := by
          rw [sq, Finset.sum_mul]
          have h1 : ∀ j ∈ A', b j * (∑ l ∈ A', b l) = (b j) ^ 2 + ∑ l ∈ A'.erase j, b j * b l := by
            intro j hj
            rw [Finset.mul_sum, ← Finset.add_sum_erase A' _ hj, sq]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        linarith
      rw [hdiag, hoff, hoff_sum]
      have hpascal : ((M - 1).choose (k - 1) : ℝ) - ((M - 2).choose (k - 2) : ℝ) =
          ((M - 2).choose (k - 1) : ℝ) := by
        have hnat : (M - 2).choose (k - 2) + (M - 2).choose (k - 1) = (M - 1).choose (k - 1) := by
          have := Nat.choose_succ_succ (M - 2) (k - 2)
          have h1 : (M - 2).succ = M - 1 := by omega
          have h2 : (k - 2).succ = k - 1 := by omega
          rw [h1, h2] at this
          exact this.symm
        have hR : ((M - 2).choose (k - 2) : ℝ) + ((M - 2).choose (k - 1) : ℝ) =
            ((M - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat
        linarith
      have hcomb : ((M - 1).choose (k - 1) : ℝ) * (∑ j ∈ A', (b j) ^ 2) +
          ((M - 2).choose (k - 2) : ℝ) * -(∑ j ∈ A', (b j) ^ 2) =
          ((M - 2).choose (k - 1) : ℝ) * (∑ j ∈ A', (b j) ^ 2) := by
        rw [← hpascal]; ring
      rw [hcomb]
      have hbin : (M : ℝ) * ((M - 2).choose (k - 1) : ℝ) ≤ (k : ℝ) * (M.choose k : ℝ) := by
        exact_mod_cast mul_choose_sub_two_le M k hM hk1 hk
      calc ((M - 2).choose (k - 1) : ℝ) * (∑ j ∈ A', (b j) ^ 2)
          ≤ ((M - 2).choose (k - 1) : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hb_sq_le (Nat.cast_nonneg _)
        _ = (M : ℝ) * ((M - 2).choose (k - 1) : ℝ) := mul_comm _ _
        _ ≤ (k : ℝ) * (M.choose k : ℝ) := hbin
        _ = (M.choose k : ℝ) * (k : ℝ) := mul_comm _ _

lemma exists_balanced_subset_sum_abs_le {n : ℕ} (G : SimpleGraph (Fin n))
    (A' : Finset (Fin n)) (k : ℕ) (hM : 2 ≤ A'.card) (hk : k ≤ A'.card) :
    ∃ S ∈ A'.powersetCard k,
      (∑ i : Fin n, |(∑ j ∈ S, (J G i j : ℝ))|) ≤
        ((k : ℝ) / (A'.card : ℝ)) * (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) +
          (n : ℝ) * Real.sqrt (k : ℝ) := by
  set F := A'.powersetCard k
  have hFne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 := congrArg Finset.card hemp
    rw [Finset.card_powersetCard, Finset.card_empty] at h0
    exact (Nat.choose_pos hk).ne' h0
  have hFcard : (F.card : ℝ) = (A'.card.choose k : ℝ) := by
    rw [Finset.card_powersetCard]
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFne.card_pos
  have hper_i : ∀ i : Fin n,
      (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ))|) ≤
      (F.card : ℝ) * (((k : ℝ) / (A'.card : ℝ)) * |(∑ j ∈ A', (J G i j : ℝ))| +
        Real.sqrt (k : ℝ)) := by
    intro i
    set μ : ℝ := (∑ j ∈ A', (J G i j : ℝ)) / (A'.card : ℝ)
    have htri : (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ))|) ≤
        (∑ _S ∈ F, |(k : ℝ) * μ|) +
          (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      calc |(∑ j ∈ S, (J G i j : ℝ))|
          = |(k : ℝ) * μ + ((∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ)| := by ring_nf
        _ ≤ |(k : ℝ) * μ| + |(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ| := abs_add_le _ _
    have hcs : (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ|) ≤
        (F.card : ℝ) * Real.sqrt (k : ℝ) := by
      have hsq : (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ|) ^ 2 ≤
          ((F.card : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
        calc (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ|) ^ 2
            ≤ (F.card : ℝ) * ∑ S ∈ F, (|(∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ|) ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ = (F.card : ℝ) * ∑ S ∈ F, ((∑ j ∈ S, (J G i j : ℝ)) - (k : ℝ) * μ) ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun S _ => sq_abs _
          _ ≤ (F.card : ℝ) * ((A'.card.choose k : ℝ) * (k : ℝ)) := by
              gcongr
              exact hypergeom_sq_sum_le A' k hM hk (fun j => (J G i j : ℝ))
                (fun j _ => abs_J_le_one G i j)
          _ = ((F.card : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← hFcard]; ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hmu : |(k : ℝ) * μ| = ((k : ℝ) / (A'.card : ℝ)) * |(∑ j ∈ A', (J G i j : ℝ))| := by
      simp only [μ, abs_mul, abs_div]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A'.card)]
      ring
    calc (∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ))|)
        ≤ (F.card : ℝ) * |(k : ℝ) * μ| + (F.card : ℝ) * Real.sqrt (k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul] at htri
          linarith
      _ = (F.card : ℝ) * (((k : ℝ) / (A'.card : ℝ)) * |(∑ j ∈ A', (J G i j : ℝ))| +
            Real.sqrt (k : ℝ)) := by rw [hmu]; ring
  have hsum_total : (∑ S ∈ F, ∑ i : Fin n, |(∑ j ∈ S, (J G i j : ℝ))|) ≤
      ∑ _S ∈ F, (((k : ℝ) / (A'.card : ℝ)) * (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) +
        (n : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [Finset.sum_comm]
    calc (∑ i : Fin n, ∑ S ∈ F, |(∑ j ∈ S, (J G i j : ℝ))|)
        ≤ ∑ i : Fin n, (F.card : ℝ) *
            (((k : ℝ) / (A'.card : ℝ)) * |(∑ j ∈ A', (J G i j : ℝ))| + Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum fun i _ => hper_i i
      _ = (F.card : ℝ) * (((k : ℝ) / (A'.card : ℝ)) *
            (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) + (n : ℝ) * Real.sqrt (k : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ _S ∈ F, (((k : ℝ) / (A'.card : ℝ)) *
            (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) + (n : ℝ) * Real.sqrt (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact Finset.exists_le_of_sum_le hFne hsum_total

/- Explicit asymptotic parameters for `fknss`. -/

noncomputable def tParam (n : ℕ) : ℝ := (n : ℝ) ^ (3 / 5 : ℝ)
noncomputable def zParam (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 5 : ℝ)
noncomputable def LParam (n : ℕ) : ℕ := Nat.floor (3 * (n : ℝ) ^ (2 / 5 : ℝ))
noncomputable def mParam (n : ℕ) : ℕ := Nat.ceil (100 * (n : ℝ) / Real.log ((n : ℝ) + 2))
noncomputable def fParam (n : ℕ) : ℝ :=
  100 * (n : ℝ) / Real.log ((n : ℝ) + 2) + 28 * (n : ℝ) ^ (9 / 10 : ℝ)

lemma deterministic_bisection {n : ℕ} (hn : 32 ≤ n) (G : SimpleGraph (Fin n))
    (h1 : E1 n (tParam n) G)
    (h2 : E2 n (mParam n) (LParam n) G)
    (h3 : E3 n G) :
    ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ (numFriendly G s : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨y₀, hy₀_nonneg, hy₀_bal⟩ := h1
  -- Replace `y₀` by `!y₀` if needed so that `A' = {j | y j = true}` has `|A'| ≥ n / 2`.
  have hex_y : ∃ y : Fin n → Bool,
      (∀ i : Fin n, 0 ≤ locField G y i) ∧
      (|(∑ i : Fin n, sgn (y i) : ℤ)| : ℝ) ≤ tParam n ∧
      n / 2 ≤ (Finset.univ.filter (fun j : Fin n => y j = true)).card := by
    by_cases hge : n / 2 ≤ (Finset.univ.filter (fun j : Fin n => y₀ j = true)).card
    · exact ⟨y₀, hy₀_nonneg, hy₀_bal, hge⟩
    · refine ⟨fun j => !(y₀ j), fun i => by rw [locField_not]; exact hy₀_nonneg i, ?_, ?_⟩
      · have hneg : (∑ i : Fin n, sgn (!(y₀ i))) = -(∑ i : Fin n, sgn (y₀ i)) := by
          simp [sgn_not, Finset.sum_neg_distrib]
        rw [hneg]
        simpa [Int.cast_neg, abs_neg] using hy₀_bal
      · have hsum : (Finset.univ.filter (fun j : Fin n => y₀ j = true)).card +
            (Finset.univ.filter (fun j : Fin n => (fun j => !(y₀ j)) j = true)).card = n := by
          have h := card_filter_add_card_filter_not' (fun j : Fin n => y₀ j = true)
          rw [Fintype.card_fin] at h
          have hflt : Finset.univ.filter (fun j : Fin n => (fun j => !(y₀ j)) j = true) =
              Finset.univ.filter (fun j : Fin n => ¬ (y₀ j = true)) := by
            ext j; cases y₀ j <;> simp
          rw [hflt]
          convert h using 2
          · congr 1; ext j; simp
          · congr 1; ext j; simp
        omega
  obtain ⟨y, hy_nonneg, hy_bal, hA'_ge⟩ := hex_y
  set A' := Finset.univ.filter (fun j : Fin n => y j = true)
  set k := A'.card - n / 2
  have hM2 : 2 ≤ A'.card := by omega
  have hk_le_A' : k ≤ A'.card := Nat.sub_le _ _
  have hA'_sum : (∑ i : Fin n, sgn (y i)) = 2 * (A'.card : ℤ) - (n : ℤ) := by
    have h1 := sum_sgn_decide_mem A'
    have h2 : (∑ i : Fin n, sgn (y i)) = ∑ j : Fin n, sgn (decide (j ∈ A')) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
      cases y j <;> rfl
    rw [h2, h1]
  have ht3 : 3 ≤ tParam n := by
    unfold tParam
    have h32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (32 : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
    have hval : (32 : ℝ) ^ (3 / 5 : ℝ) = 8 := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith [hpow, hval]
  have hk_le_t : (k : ℝ) ≤ tParam n := by
    have h2k : (2 * (k : ℝ)) ≤ tParam n + 1 := by
      have hbal' : |(2 * (A'.card : ℝ) - (n : ℝ))| ≤ tParam n := by
        rw [hA'_sum] at hy_bal
        simpa [Int.cast_abs] using hy_bal
      have hupper : 2 * (A'.card : ℝ) - (n : ℝ) ≤ tParam n := (abs_le.mp hbal').2
      have hk_cast : (k : ℝ) = (A'.card : ℝ) - ((n / 2 : ℕ) : ℝ) := by
        simp only [k]
        exact Nat.cast_sub hA'_ge
      have hdiv : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
      linarith
    linarith
  -- Apply `E3` to bound `∑ i, |∑ j ∈ A', J G i j|`
  have hsum_abs_A' : (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) ≤ 8 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    set Upos := Finset.univ.filter (fun i : Fin n => 0 ≤ ∑ j ∈ A', (J G i j : ℝ))
    set Uneg := Finset.univ.filter (fun i : Fin n => ¬ (0 ≤ ∑ j ∈ A', (J G i j : ℝ)))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => 0 ≤ ∑ j ∈ A', (J G i j : ℝ))]
    have hpos_part : (∑ i ∈ Upos, |(∑ j ∈ A', (J G i j : ℝ))|) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have heq : (∑ i ∈ Upos, |(∑ j ∈ A', (J G i j : ℝ))|) =
          ∑ i ∈ Upos, ∑ j ∈ A', (J G i j : ℝ) :=
        Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
      rw [heq]
      exact (le_abs_self _).trans (h3 Upos A')
    have hneg_part : (∑ i ∈ Uneg, |(∑ j ∈ A', (J G i j : ℝ))|) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have heq : (∑ i ∈ Uneg, |(∑ j ∈ A', (J G i j : ℝ))|) =
          -(∑ i ∈ Uneg, ∑ j ∈ A', (J G i j : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      rw [heq]
      exact (neg_le_abs _).trans (h3 Uneg A')
    linarith
  -- Choose balanced subset `S ⊆ A'` of size `k`
  obtain ⟨S, hS_mem, hS_sum⟩ := exists_balanced_subset_sum_abs_le G A' k hM2 hk_le_A'
  have hS_sub : S ⊆ A' := (Finset.mem_powersetCard.mp hS_mem).1
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
  set A := A' \ S
  have hA_card : A.card = n / 2 := by
    rw [Finset.card_sdiff_of_subset hS_sub, hS_card]
    omega
  -- Bound `∑ i, |∑ j ∈ S, J G i j| ≤ 25 * n^(13/10)`
  have hS_bound : (∑ i : Fin n, |(∑ j ∈ S, (J G i j : ℝ))|) ≤ 25 * (n : ℝ) ^ (13 / 10 : ℝ) := by
    have hM_ge : (n : ℝ) / 3 ≤ (A'.card : ℝ) := by
      have h1 : n ≤ 3 * (n / 2) := by omega
      have h2 : n ≤ 3 * A'.card := le_trans h1 (Nat.mul_le_mul_left 3 hA'_ge)
      have h3 : (n : ℝ) ≤ 3 * (A'.card : ℝ) := by exact_mod_cast h2
      linarith
    have hterm1 : ((k : ℝ) / (A'.card : ℝ)) * (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|) ≤
        24 * (n : ℝ) ^ (11 / 10 : ℝ) := by
      have hdiv_le : (k : ℝ) / (A'.card : ℝ) ≤ tParam n / ((n : ℝ) / 3) := by
        gcongr
      calc ((k : ℝ) / (A'.card : ℝ)) * (∑ i : Fin n, |(∑ j ∈ A', (J G i j : ℝ))|)
          ≤ (tParam n / ((n : ℝ) / 3)) * (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
            gcongr
        _ = 24 * ((n : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) := by
            simp only [tParam, Real.rpow_neg_one]
            field_simp [hnpos.ne']
            ring
        _ = 24 * (n : ℝ) ^ (11 / 10 : ℝ) := by
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
            norm_num
    have hterm2 : (n : ℝ) * Real.sqrt (k : ℝ) ≤ (n : ℝ) ^ (13 / 10 : ℝ) := by
      have hsqrt_le : Real.sqrt (k : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
        calc Real.sqrt (k : ℝ) ≤ Real.sqrt (tParam n) := Real.sqrt_le_sqrt hk_le_t
          _ = ((n : ℝ) ^ (3 / 5 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]; rfl
          _ = (n : ℝ) ^ (3 / 10 : ℝ) := by
              rw [← Real.rpow_mul hnpos.le]; norm_num
      calc (n : ℝ) * Real.sqrt (k : ℝ)
          ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ) := by
            rw [Real.rpow_one]; gcongr
        _ = (n : ℝ) ^ (13 / 10 : ℝ) := by
            rw [← Real.rpow_add hnpos]; norm_num
    have h11_13 : (n : ℝ) ^ (11 / 10 : ℝ) ≤ (n : ℝ) ^ (13 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  -- Count the 3 bad vertex sets
  set Bh := Finset.univ.filter (fun i : Fin n => 0 ≤ locField G y i ∧ locField G y i ≤ (LParam n : ℤ))
  set Bz := Finset.univ.filter (fun i : Fin n => zParam n ≤ |(∑ j ∈ S, (J G i j : ℝ))|)
  have hBh_card : (Bh.card : ℝ) ≤ 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) + 1 := by
    have hlt : Bh.card < mParam n := h2 y
    have hle : (Bh.card : ℝ) ≤ (mParam n : ℝ) := by exact_mod_cast le_of_lt hlt
    have hlogpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    have hceil : (mParam n : ℝ) ≤ 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) + 1 := by
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    linarith
  have hBz_card : (Bz.card : ℝ) ≤ 25 * (n : ℝ) ^ (9 / 10 : ℝ) := by
    have hzpos : 0 < zParam n := by unfold zParam; positivity
    have hmarkov : (Bz.card : ℝ) * zParam n ≤ 25 * (n : ℝ) ^ (13 / 10 : ℝ) := by
      calc (Bz.card : ℝ) * zParam n
          = ∑ _i ∈ Bz, zParam n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Bz, |(∑ j ∈ S, (J G i j : ℝ))| :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, |(∑ j ∈ S, (J G i j : ℝ))| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ ≤ 25 * (n : ℝ) ^ (13 / 10 : ℝ) := hS_bound
    have hdiv : (Bz.card : ℝ) ≤ (25 * (n : ℝ) ^ (13 / 10 : ℝ)) / zParam n := by
      rw [le_div_iff₀ hzpos]; exact hmarkov
    have hpow : (25 * (n : ℝ) ^ (13 / 10 : ℝ)) / zParam n =
        25 * (n : ℝ) ^ (9 / 10 : ℝ) := by
      unfold zParam
      rw [mul_div_assoc, ← Real.rpow_sub hnpos]; norm_num
    linarith
  -- Every vertex outside `S ∪ Bh ∪ Bz` is strictly friendly in `A`
  have hgood_sub : Finset.univ \ (S ∪ Bh ∪ Bz) ⊆
      Finset.univ.filter (fun v : Fin n => 0 < friendliness G A v) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and,
      Finset.mem_filter] at hi ⊢
    rcases hi with ⟨⟨hiS, hiBh⟩, hiBz⟩
    have hhi_gt : (LParam n : ℤ) < locField G y i := by
      have h0 := hy_nonneg i
      simp only [Bh, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hiBh
      exact hiBh h0
    have hhi_real : 3 * (n : ℝ) ^ (2 / 5 : ℝ) < (locField G y i : ℝ) := by
      have h1 : 3 * (n : ℝ) ^ (2 / 5 : ℝ) < (LParam n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (LParam n : ℝ) + 1 ≤ (locField G y i : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hhi_gt)
      linarith
    have hzi_lt : |(∑ j ∈ S, (J G i j : ℝ))| < zParam n := by
      simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiBz
      exact hiBz
    have h2f := two_mul_friendliness_sdiff_ge G y S hS_sub hA_card hiS
    have h2fR : (locField G y i : ℝ) - 2 * |(∑ j ∈ S, (J G i j : ℝ))| - 2 ≤
        2 * (friendliness G A i : ℝ) := by
      have hcast : ((locField G y i - 2 * |∑ j ∈ S, J G i j| - 2 : ℤ) : ℝ) ≤
          ((2 * friendliness G A i : ℤ) : ℝ) := by exact_mod_cast h2f
      simpa [Int.cast_abs, Int.cast_sum] using hcast
    have hz2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
      have h32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (32 : ℝ) ^ (2 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h32 (by norm_num)
      have hval : (32 : ℝ) ^ (2 / 5 : ℝ) = 4 := by
        have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hpos2f : (0 : ℝ) < 2 * (friendliness G A i : ℝ) := by
      simp only [zParam] at hzi_lt
      linarith
    have hposf : (0 : ℝ) < (friendliness G A i : ℝ) := by linarith
    exact_mod_cast hposf
  refine ⟨A, hA_card, ?_⟩
  have hbad_card : ((S ∪ Bh ∪ Bz).card : ℝ) ≤ fParam n := by
    have hle : ((S ∪ Bh ∪ Bz).card : ℝ) ≤ (S.card : ℝ) + (Bh.card : ℝ) + (Bz.card : ℝ) := by
      have hnat : (S ∪ Bh ∪ Bz).card ≤ S.card + Bh.card + Bz.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast hnat
    have hS_le : (S.card : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [hS_card]
      exact hk_le_t.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) :=
      Real.one_le_rpow hn1 (by norm_num)
    unfold fParam
    linarith
  have hcard_sdiff : (Finset.univ \ (S ∪ Bh ∪ Bz)).card = n - (S ∪ Bh ∪ Bz).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hnum_ge : (n : ℝ) - ((S ∪ Bh ∪ Bz).card : ℝ) ≤ (numFriendly G A : ℝ) := by
    have h1 : (Finset.univ \ (S ∪ Bh ∪ Bz)).card ≤ numFriendly G A :=
      Finset.card_le_card hgood_sub
    have h2 : n ≤ numFriendly G A + (S ∪ Bh ∪ Bz).card := by
      rw [hcard_sdiff] at h1
      have hle : (S ∪ Bh ∪ Bz).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ Bh ∪ Bz)
      omega
    have h3 : (n : ℝ) ≤ (numFriendly G A : ℝ) + ((S ∪ Bh ∪ Bz).card : ℝ) := by
      exact_mod_cast h2
    linarith
  linarith

end Step4

/- ## Section 7: Asymptotics and main theorems -/

section Asymptotics

lemma fParam_isLittleO : fParam =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h1 : (fun n : ℕ => 100 * (n : ℝ) / Real.log ((n : ℝ) + 2)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hinv : Tendsto (fun n : ℕ => 100 / Real.log ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
          Real.tendsto_log_atTop.comp
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        exact tendsto_const_nhds.div_atTop hlog
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hnpos]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exfalso
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith
  have h2 : (fun n : ℕ => 28 * (n : ℝ) ^ (9 / 10 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hrpow : Tendsto (fun n : ℕ => 28 * (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
        simpa using h0.const_mul (28 : ℝ)
      refine hrpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [mul_div_assoc]
      congr 1
      nth_rw 3 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hnpos]
      norm_num
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exfalso
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith
  exact h1.add h2

lemma tendsto_err1 : Tendsto (fun n : ℕ => (n : ℝ) / (tParam n) ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [tParam]
  rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hnpos.le]
  nth_rw 2 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_sub hnpos]
  norm_num

lemma tendsto_err2 :
    Tendsto (fun n : ℕ =>
      (4 : ℝ) ^ n * (((LParam n : ℝ) + 1) /
        Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1)) ^ (mParam n)) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(1 / 2 : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -(1 / 2 : ℝ) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hneg
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hexp0
  -- Eventually `mParam n ≤ n / 2` and `8 ≤ n^(1/20)`
  have hm_small : ∀ᶠ n : ℕ in atTop, mParam n ≤ n / 2 := by
    have hlim : Tendsto (fun n : ℕ => 100 / Real.log ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hlt : ∀ᶠ n : ℕ in atTop, 100 / Real.log ((n : ℝ) + 2) < 1 / 4 :=
      hlim.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hlt, eventually_ge_atTop 16] with n hlt hn
    have hlogpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hceil : (mParam n : ℝ) ≤ 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h1 : 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) < (1 / 4 : ℝ) * (n : ℝ) := by
      rw [mul_div_right_comm]
      exact mul_lt_mul_of_pos_right hlt hnpos
    have h2 : (mParam n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      have hdiv : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact_mod_cast h2
  have hpow8 : ∀ᶠ n : ℕ in atTop, (8 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 8
  filter_upwards [hm_small, hpow8, eventually_ge_atTop 16] with n hm h8 hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  have hlog2_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  -- Bound the base: `(LParam n + 1) / √(n - mParam n + 1) ≤ n^(-1/20)`
  have hbase : ((LParam n : ℝ) + 1) / Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1) ≤
      (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hnum : (LParam n : ℝ) + 1 ≤ 4 * (n : ℝ) ^ (2 / 5 : ℝ) := by
      have hfl : (LParam n : ℝ) ≤ 3 * (n : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hden : (n : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1) := by
      have hnm : (n : ℝ) / 4 ≤ ((n - mParam n : ℕ) : ℝ) + 1 := by
        have hsub : n / 2 ≤ n - mParam n := by omega
        have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
        have h2 : ((n / 2 : ℕ) : ℝ) ≤ ((n - mParam n : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
      calc (n : ℝ) ^ (1 / 2 : ℝ) / 2
          = Real.sqrt ((n : ℝ) / 4) := by
            rw [Real.sqrt_div hnpos.le, Real.sqrt_eq_rpow]
            norm_num
        _ ≤ Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1) := Real.sqrt_le_sqrt hnm
    have hden_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) / 2 := by positivity
    calc ((LParam n : ℝ) + 1) / Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1)
        ≤ (4 * (n : ℝ) ^ (2 / 5 : ℝ)) / ((n : ℝ) ^ (1 / 2 : ℝ) / 2) := by
          gcongr
      _ = 8 * ((n : ℝ) ^ (2 / 5 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 8 * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_sub hnpos]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
          rw [← Real.rpow_add hnpos]; norm_num
  have hpow_le : (((LParam n : ℝ) + 1) / Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1)) ^ (mParam n) ≤
      ((n : ℝ) ^ (-(1 / 20 : ℝ))) ^ (mParam n) :=
    pow_le_pow_left₀ (by positivity) hbase (mParam n)
  calc (4 : ℝ) ^ n * (((LParam n : ℝ) + 1) /
          Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1)) ^ (mParam n)
      ≤ (4 : ℝ) ^ n * ((n : ℝ) ^ (-(1 / 20 : ℝ))) ^ (mParam n) := by gcongr
    _ = Real.exp ((n : ℝ) * Real.log 4 - (mParam n : ℝ) * (1 / 20) * Real.log (n : ℝ)) := by
        have h4 : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
          ring_nf
        have hn_pow : ((n : ℝ) ^ (-(1 / 20 : ℝ))) ^ (mParam n) =
            Real.exp (-((mParam n : ℝ) * (1 / 20) * Real.log (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, Real.rpow_def_of_pos hnpos]
          congr 1; ring
        rw [h4, hn_pow, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hlog4 : Real.log 4 ≤ 2 := by
          have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
            norm_num [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hexp2
            _ = 2 := Real.log_exp 2
        have hlog_cmp : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
          have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
            have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) :=
                Real.log_le_log (by positivity) hsq
            _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
        have hm_ge : 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) ≤ (mParam n : ℝ) :=
          Nat.le_ceil _
        have hm_prod : (5 / 2 : ℝ) * (n : ℝ) ≤ (mParam n : ℝ) * (1 / 20) * Real.log (n : ℝ) := by
          have h1 : 50 * (n : ℝ) / Real.log (n : ℝ) ≤ (mParam n : ℝ) := by
            calc 50 * (n : ℝ) / Real.log (n : ℝ)
                = 100 * (n : ℝ) / (2 * Real.log (n : ℝ)) := by ring
              _ ≤ 100 * (n : ℝ) / Real.log ((n : ℝ) + 2) := by gcongr
              _ ≤ (mParam n : ℝ) := hm_ge
          calc (5 / 2 : ℝ) * (n : ℝ)
              = (50 * (n : ℝ) / Real.log (n : ℝ)) * (1 / 20) * Real.log (n : ℝ) := by
                field_simp [hlog_pos.ne']; ring
            _ ≤ (mParam n : ℝ) * (1 / 20) * Real.log (n : ℝ) := by
                gcongr
        nlinarith

lemma tendsto_err3 : Tendsto (fun n : ℕ => 2 * (4 * Real.exp (-4)) ^ n) atTop (𝓝 0) := by
  have hlt : 4 * Real.exp (-4) < 1 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 4)]
    linarith
  have h0 : Tendsto (fun n : ℕ => (4 * Real.exp (-4)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  simpa using h0.const_mul (2 : ℝ)

theorem fknss_proof :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
      Tendsto (fun n : ℕ => prob n fun G =>
        ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - f n ≤ numFriendly G s)
        atTop (𝓝 1) := by
  refine ⟨fParam, fParam_isLittleO, ?_⟩
  let err : ℕ → ℝ := fun n =>
    (n : ℝ) / (tParam n) ^ 2 +
    (4 : ℝ) ^ n * (((LParam n : ℝ) + 1) /
      Real.sqrt (((n - mParam n : ℕ) : ℝ) + 1)) ^ (mParam n) +
    2 * (4 * Real.exp (-4)) ^ n
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_err1.add tendsto_err2).add tendsto_err3
  refine tendsto_prob_one_of_bad_le
    (fun n G => ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ numFriendly G s)
    err herr ?_
  filter_upwards [eventually_ge_atTop 32] with n hn
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      ¬ ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ numFriendly G s) ⊆
      Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n (tParam n) G) ∪
      Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n (mParam n) (LParam n) G) ∪
      Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
    by_contra hnone
    push Not at hnone
    exact hG (deterministic_bisection hn G hnone.1.1 hnone.1.2 hnone.2)
  have hcard : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      ¬ ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ numFriendly G s)).card : ℝ) ≤
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n (tParam n) G)).card : ℝ) +
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n (mParam n) (LParam n) G)).card : ℝ) +
      ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ) := by
    have hnat := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have htpos : 0 < tParam n := by
    unfold tParam
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hb1 := bad1_bound (n := n) htpos
  have hb2 := bad2_bound n (mParam n) (LParam n)
  have hb3 := bad3_bound (n := n) (by omega)
  have hmain : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
          ¬ ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ numFriendly G s)).card : ℝ) /
        (2 ^ n.choose 2 : ℝ) ≤ err n :=
    calc ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
            ¬ ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - fParam n ≤ numFriendly G s)).card : ℝ) /
          (2 ^ n.choose 2 : ℝ)
        ≤ (((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n (tParam n) G)).card : ℝ) +
            ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n (mParam n) (LParam n) G)).card : ℝ) +
            ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ)) /
            (2 ^ n.choose 2 : ℝ) := by gcongr
      _ = ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E1 n (tParam n) G)).card : ℝ) /
            (2 ^ n.choose 2 : ℝ) +
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E2 n (mParam n) (LParam n) G)).card : ℝ) /
            (2 ^ n.choose 2 : ℝ) +
          ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => ¬ E3 n G)).card : ℝ) /
            (2 ^ n.choose 2 : ℝ) := by ring
      _ ≤ err n := by
          simp only [err]
          linarith
  convert hmain using 2
  congr 1
  congr 1
  ext G
  simp

end Asymptotics

end Green91Proof

private theorem fknss_oma_helper : type_of% @Green91.green_91.variants.fknss :=
  Green91Proof.fknss_proof

theorem OMA.solution : type_of% @Green91.green_91 := by
  obtain ⟨f, hf_o, hf_tendsto⟩ := Green91Proof.fknss_proof
  have hbound : ∀ᶠ n : ℕ in atTop, f n ≤ (1 / 100 : ℝ) * (n : ℝ) := by
    filter_upwards [hf_o.bound (show (0 : ℝ) < 1 / 100 by norm_num)] with n hn
    have h1 : f n ≤ ‖f n‖ := le_abs_self (f n)
    have h2 : ‖(n : ℝ)‖ = (n : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg n)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hbound] with n hn
    unfold Green91.prob
    refine MeasureTheory.measure_mono ?_
    rintro G ⟨s, hs_card, hs_fr⟩
    exact ⟨s, hs_card, by linarith⟩
  · exact Eventually.of_forall fun n => prob_le_one
