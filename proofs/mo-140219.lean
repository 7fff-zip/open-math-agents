import OMAStatements.S_mo_140219

namespace Proof_S_mo_140219

open Finset
open scoped BigOperators Pointwise

private noncomputable def edgePairs {V : Type*} (B : Finset V) (G : SimpleGraph V) :
    Finset (V × V) := by
  classical
  exact (B ×ˢ B).filter fun x => G.Adj x.1 x.2

private noncomputable def neighbors {V : Type*} (B : Finset V) (G : SimpleGraph V)
    (x : V) : Finset V := by
  classical
  exact B.filter fun y => G.Adj x y

private lemma mem_neighbors {V : Type*} {B : Finset V} {G : SimpleGraph V} {x y : V} :
    y ∈ neighbors B G x ↔ y ∈ B ∧ G.Adj x y := by
  classical
  simp [neighbors]

private lemma edge_count {V : Type*} (B : Finset V) (G : SimpleGraph V) :
    ((edgePairs B G).card : ℝ) = ({x : V × V | x.1 ∈ B ∧ x.2 ∈ B ∧ G.Adj x.1 x.2}.ncard : ℝ) := by
  classical
  have h : (↑(edgePairs B G) : Set (V × V)) =
      {x : V × V | x.1 ∈ B ∧ x.2 ∈ B ∧ G.Adj x.1 x.2} := by
    ext x
    simp [edgePairs, and_assoc]
  rw [← h, Set.ncard_coe_finset]

private lemma cast_card_filter {V : Type*} (A : Finset V) (P : V → Prop)
    [DecidablePred P] :
    ((A.filter P).card : ℝ) = ∑ x ∈ A, if P x then 1 else 0 := by
  rw [← sum_filter]
  simp

private lemma dense_core {V : Type*} (B : Finset V) (G : SimpleGraph V)
    (t : ℝ) (ht : 0 < t) (hB : B.Nonempty)
    (hd : 4 * t * (B.card : ℝ)^2 ≤ (edgePairs B G).card) :
    ∃ H : Finset V, H ⊆ B ∧ H.Nonempty ∧
      ∀ x ∈ H, t * (B.card : ℝ) ≤ (neighbors H G x).card := by
  classical
  let score (H : Finset V) : ℝ := (edgePairs H G).card - 2 * t * B.card * H.card
  obtain ⟨H, hH, hmax⟩ := exists_max_image B.powerset score
    ⟨B, mem_powerset.mpr (Subset.rfl)⟩
  have hsub := mem_powerset.mp hH
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hsB : 0 < score B := by
    dsimp [score]
    nlinarith [mul_pos ht (sq_pos_of_pos hcard)]
  have hsH : 0 < score H := hsB.trans_le (hmax B (mem_powerset.mpr Subset.rfl))
  have hne : H.Nonempty := by
    by_contra! hn
    simp [hn, score, edgePairs] at hsH
  refine ⟨H, hsub, hne, fun x hx => ?_⟩
  let φ (a b : V) : ℝ := if G.Adj a b then 1 else 0
  have he (A : Finset V) : ((edgePairs A G).card : ℝ) =
      ∑ a ∈ A, ∑ b ∈ A, φ a b := by
    rw [edgePairs, cast_card_filter, sum_product]
  have hn : ((neighbors H G x).card : ℝ) = ∑ y ∈ H.erase x, φ x y := by
    calc
      _ = ∑ y ∈ H, φ x y := by
        rw [neighbors, cast_card_filter]
      _ = _ := by rw [← sum_erase_add H (φ x) hx]; simp [φ]
  have hr : ((edgePairs H G).card : ℝ) =
      (edgePairs (H.erase x) G).card + 2 * (neighbors H G x).card := by
    rw [he, he, hn]
    rw [← sum_erase_add H (fun a => ∑ b ∈ H, φ a b) hx]
    have hrow (a : V) : ∑ b ∈ H, φ a b = (∑ b ∈ H.erase x, φ a b) + φ a x :=
      (sum_erase_add H (φ a) hx).symm
    simp_rw [hrow, sum_add_distrib]
    have hsym (a : V) : φ a x = φ x a := by simp [φ, G.adj_comm]
    have hloop : φ x x = 0 := by simp [φ]
    simp only [hsym, hloop]
    ring
  have hcardH : (H.card : ℝ) = (H.erase x).card + 1 := by
    exact_mod_cast (card_erase_add_one hx).symm
  have hh := hmax (H.erase x) (mem_powerset.mpr ((erase_subset x H).trans hsub))
  dsimp [score] at hh
  rw [hr, hcardH] at hh
  nlinarith

/-- Count ordered intersections by summing the squared multiplicity of each point. -/
private lemma overlap_sum {ι V : Type*} [DecidableEq V] (I : Finset ι) (B : Finset V)
    (N : ι → Finset V) (hsub : ∀ i ∈ I, N i ⊆ B) :
    let d (x : V) : ℝ := ∑ i ∈ I, if x ∈ N i then 1 else 0
    ((∑ x ∈ B, d x) = ∑ i ∈ I, ((N i).card : ℝ)) ∧
    ((∑ x ∈ B, d x ^ 2) =
      ∑ ij ∈ I ×ˢ I, (((N ij.1 ∩ N ij.2).card : ℕ) : ℝ)) := by
  classical
  let w (i : ι) (x : V) : ℝ := if x ∈ N i then 1 else 0
  have hcount (A : Finset V) (hA : A ⊆ B) :
      (∑ x ∈ B, if x ∈ A then (1 : ℝ) else 0) = A.card := by
    have hfilter : B.filter (· ∈ A) = A := by
      ext x
      exact mem_filter.trans ⟨And.right, fun hx => ⟨hA hx, hx⟩⟩
    rw [← sum_filter, hfilter]
    simp
  constructor
  · change (∑ x ∈ B, ∑ i ∈ I, w i x) = _
    rw [sum_comm]
    exact sum_congr rfl fun i hi => hcount (N i) (hsub i hi)
  · change (∑ x ∈ B, (∑ i ∈ I, w i x)^2) = _
    simp_rw [pow_two, sum_mul, mul_sum, sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hw (x : V) : w i x * w j x = if x ∈ N i ∩ N j then 1 else 0 := by
      by_cases hxi : x ∈ N i <;> by_cases hxj : x ∈ N j <;> simp [w, hxi, hxj]
    simp_rw [hw]
    exact hcount _ (inter_subset_left.trans (hsub i hi))

private lemma overlap_lower {ι V : Type*} [DecidableEq V] (I : Finset ι) (B : Finset V)
    (N : ι → Finset V) (hsub : ∀ i ∈ I, N i ⊆ B) (hB : B.Nonempty)
    (t : ℝ) (ht : 0 ≤ t) (hdeg : ∀ i ∈ I, t * (B.card : ℝ) ≤ (N i).card) :
    t^2 * (B.card : ℝ) * (I.card : ℝ)^2 ≤
      ∑ ij ∈ I ×ˢ I, ((N ij.1 ∩ N ij.2).card : ℝ) := by
  classical
  let d (x : V) : ℝ := ∑ i ∈ I, if x ∈ N i then 1 else 0
  obtain ⟨h₁, h₂⟩ := overlap_sum I B N hsub
  change (∑ x ∈ B, d x) = _ at h₁
  change (∑ x ∈ B, d x ^ 2) = _ at h₂
  have hsum : (I.card : ℝ) * (t * (B.card : ℝ)) ≤ ∑ x ∈ B, d x := by
    rw [h₁]
    simpa using sum_le_sum hdeg
  have hcs : (∑ x ∈ B, d x)^2 ≤ (B.card : ℝ) * ∑ x ∈ B, d x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) d
  rw [h₂] at hcs
  have hsquared : ((I.card : ℝ) * (t * (B.card : ℝ)))^2 ≤ (∑ x ∈ B, d x)^2 := by
    gcongr
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  apply le_of_mul_le_mul_left _ hcard
  calc
    (B.card : ℝ) * (t^2 * (B.card : ℝ) * (I.card : ℝ)^2) =
        ((I.card : ℝ) * (t * (B.card : ℝ)))^2 := by ring
    _ ≤ _ := hsquared.trans hcs

private noncomputable def popularPairs {ι V : Type*} [DecidableEq V]
    (I : Finset ι) (N : ι → Finset V) (q : ℝ) : Finset (ι × ι) := by
  classical
  exact (I ×ˢ I).filter fun ij => q ≤ ((N ij.1 ∩ N ij.2).card : ℝ)

private lemma mem_popularPairs {ι V : Type*} [DecidableEq V]
    {I : Finset ι} {N : ι → Finset V} {q : ℝ} {ij : ι × ι} :
    ij ∈ popularPairs I N q ↔
      ij.1 ∈ I ∧ ij.2 ∈ I ∧ q ≤ ((N ij.1 ∩ N ij.2).card : ℝ) := by
  classical
  simp [popularPairs, and_assoc]

private lemma popular_pair_count {ι V : Type*} [DecidableEq V]
    (I : Finset ι) (B : Finset V) (N : ι → Finset V)
    (hsub : ∀ i ∈ I, N i ⊆ B) (hB : B.Nonempty)
    (t : ℝ) (ht : 0 ≤ t) (hdeg : ∀ i ∈ I, t * (B.card : ℝ) ≤ (N i).card) :
    (t^2 / 2) * (I.card : ℝ)^2 ≤
      (popularPairs I N ((t^2 / 2) * B.card)).card := by
  classical
  let q : ℝ := t^2 / 2 * B.card
  let good (ij : ι × ι) := q ≤ ((N ij.1 ∩ N ij.2).card : ℝ)
  have hq : 0 ≤ q := by positivity
  have hup (ij) (hij : ij ∈ I ×ˢ I) :
      ((N ij.1 ∩ N ij.2).card : ℝ) ≤ (if good ij then (B.card : ℝ) else 0) + q := by
    by_cases h : good ij
    · have hc : (N ij.1 ∩ N ij.2).card ≤ B.card :=
        card_le_card (inter_subset_left.trans (hsub ij.1 (mem_product.mp hij).1))
      simp only [if_pos h]
      exact (by exact_mod_cast hc : ((N ij.1 ∩ N ij.2).card : ℝ) ≤ B.card).trans
        (le_add_of_nonneg_right hq)
    · simpa [h, good] using le_of_lt (lt_of_not_ge h)
  have hsum := sum_le_sum hup
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_product, Nat.cast_mul] at hsum
  change (∑ ij ∈ I ×ˢ I, ((N ij.1 ∩ N ij.2).card : ℝ)) ≤
    ((popularPairs I N q).card : ℝ) * B.card + ((I.card : ℝ) * I.card) * q at hsum
  have hlower := (overlap_lower I B N hsub hB t ht hdeg).trans hsum
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  apply le_of_mul_le_mul_right _ hcard
  dsimp [q] at hlower
  nlinarith only [hlower]

private lemma large_intersection {ι V : Type*} [DecidableEq V]
    (I : Finset ι) (B : Finset V) (N : ι → Finset V)
    (hsub : ∀ i ∈ I, N i ⊆ B) (hB : B.Nonempty)
    (t : ℝ) (ht : 0 ≤ t) (hdeg : ∀ i ∈ I, t * (B.card : ℝ) ≤ (N i).card)
    (hm : 1 < (t^2 / 2) * (I.card : ℝ)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (t^2 / 2) * B.card ≤ ((N i ∩ N j).card : ℝ) := by
  classical
  by_contra! h
  have hc : (popularPairs I N ((t^2 / 2) * B.card)).card ≤ I.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro ij hij
      exact (mem_popularPairs.mp hij).1
    · intro ij hij kl hkl e
      obtain ⟨hi, hj, hg⟩ := mem_popularPairs.mp hij
      obtain ⟨hk, hl, hg'⟩ := mem_popularPairs.mp hkl
      have h₁ : ij.1 = ij.2 := by
        by_contra ne
        exact (h _ hi _ hj ne).not_ge hg
      have h₂ : kl.1 = kl.2 := by
        by_contra ne
        exact (h _ hk _ hl ne).not_ge hg'
      exact Prod.ext e (h₁.symm.trans (e.trans h₂))
  have hpc := popular_pair_count I B N hsub hB t ht hdeg
  have hI : 0 < (I.card : ℝ) := by
    by_contra! h0
    have hz : (I.card : ℝ) = 0 := le_antisymm h0 (by positivity)
    norm_num [hz] at hm
  have hlt := mul_lt_mul_of_pos_right hm hI
  have hc' : ((popularPairs I N ((t^2 / 2) * B.card)).card : ℝ) ≤ I.card := by
    exact_mod_cast hc
  nlinarith only [hpc, hc', hlt]


private lemma large_fiber {ι V : Type*} [DecidableEq V]
    (T : Finset ι) (f : ι → V) (q : ℝ)
    (hq : q * ((T.image f).card : ℝ) < T.card) :
    ∃ z, q < ((T.filter fun v => f v = z).card : ℝ) := by
  classical
  by_contra! h
  have he := card_eq_sum_card_image f T
  have he' : (T.card : ℝ) =
      ∑ z ∈ T.image f, ((T.filter fun v => f v = z).card : ℝ) := by
    exact_mod_cast he
  have hu : (∑ z ∈ T.image f, ((T.filter fun v => f v = z).card : ℝ)) ≤
      ∑ _z ∈ T.image f, q := sum_le_sum fun z _ => h z
  rw [sum_const, nsmul_eq_mul, mul_comm] at hu
  exact hq.not_ge (he'.le.trans hu)

private noncomputable def equalPairs {ι V : Type*} (T : Finset ι) (f : ι → V) :
    Finset (ι × ι) := by
  classical
  exact (T ×ˢ T).filter fun z => f z.1 = f z.2

private lemma mem_equalPairs {ι V : Type*} {T : Finset ι} {f : ι → V} {z : ι × ι} :
    z ∈ equalPairs T f ↔ z ∈ T ×ˢ T ∧ f z.1 = f z.2 := by
  classical
  simp [equalPairs]

private lemma projection_cs {ι V : Type*} [DecidableEq V] (T : Finset ι) (f : ι → V) :
    (T.card : ℝ)^2 ≤ ((T.image f).card : ℝ) * (equalPairs T f).card := by
  classical
  let d (x : V) : ℝ := ∑ i ∈ T, if x ∈ ({f i} : Finset V) then 1 else 0
  obtain ⟨h₁, h₂⟩ := overlap_sum T (T.image f) (fun i => {f i})
    (fun i hi => singleton_subset_iff.mpr (mem_image_of_mem f hi))
  change (∑ x ∈ T.image f, d x) = _ at h₁
  change (∑ x ∈ T.image f, d x ^ 2) = _ at h₂
  have hsum : (∑ x ∈ T.image f, d x) = (T.card : ℝ) := by simpa using h₁
  have hsquares : (∑ x ∈ T.image f, d x ^ 2) = (equalPairs T f).card := by
    rw [h₂, equalPairs, cast_card_filter]
    refine sum_congr rfl fun ij _ => ?_
    by_cases he : f ij.1 = f ij.2 <;> simp [he]
  have hcs : (∑ x ∈ T.image f, d x)^2 ≤
      ((T.image f).card : ℝ) * ∑ x ∈ T.image f, d x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (T.image f) (fun _ => (1 : ℝ)) d
  rwa [hsum, hsquares] at hcs

private def project {F : Type*} [Field F] (r : F) (x : F × F) : F :=
  x.1 - r * x.2

private lemma slope_of_collision {F : Type*} [Field F] {r : F} {x y : F × F}
    (hne : x ≠ y) (h : project r x = project r y) :
    x.2 ≠ y.2 ∧ r = (x.1 - y.1) / (x.2 - y.2) := by
  have hn : x.2 ≠ y.2 := by
    intro he
    have hx : x.1 = y.1 := by simpa [project, he] using h
    exact hne (Prod.ext hx he)
  refine ⟨hn, (eq_div_iff (sub_ne_zero.mpr hn)).mpr ?_⟩
  unfold project at h
  linear_combination -h

/-- Over all slopes, each pair of distinct points contributes at most one collision. -/
private lemma average_projection {p : ℕ} [Fact p.Prime] [NeZero p] (B : Finset (ZMod p))
    (hp : B.card^2 ≤ p) :
    ∃ r : ZMod p, ∀ T : Finset (ZMod p × ZMod p), T ⊆ B ×ˢ B →
      (equalPairs T (project r)).card ≤ 2 * B.card^2 := by
  classical
  let U := B ×ˢ B
  let C (r : ZMod p) := (equalPairs U (project r)).filter fun z => z.1 ≠ z.2
  let D := (univ : Finset (ZMod p)).sigma C
  have hD : D.card ≤ (U ×ˢ U).card := by
    apply card_le_card_of_injOn (fun z => z.2)
    · intro z hz
      exact (mem_equalPairs.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
    · intro i hi j hj e
      rcases i with ⟨r, x, y⟩
      rcases j with ⟨s, x', y'⟩
      change (x, y) = (x', y') at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨hr, hne⟩ := mem_filter.mp (mem_sigma.mp hi).2
      obtain ⟨hs, _⟩ := mem_filter.mp (mem_sigma.mp hj).2
      have er := (slope_of_collision hne (mem_equalPairs.mp hr).2).2
      have es := (slope_of_collision hne (mem_equalPairs.mp hs).2).2
      have h : r = s := er.trans es.symm
      cases h
      rfl
  have hU : U.card = B.card^2 := by simp [U, pow_two]
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, (C r).card ≤ U.card := by
    by_contra! h
    have ht := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
      (fun r _ => h r)
    have hsum : p * U.card < D.card := by
      simpa [D, card_sigma, ZMod.card] using ht
    rw [card_product] at hD
    exact (hsum.trans_le hD).not_ge (Nat.mul_le_mul_right _ (hU.trans_le hp))
  refine ⟨r, fun T hT => ?_⟩
  let diag := T.image fun x => (x, x)
  have hcover : equalPairs T (project r) ⊆ C r ∪ diag := by
    intro z hz
    obtain ⟨hm, he⟩ := mem_equalPairs.mp hz
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    by_cases hn : z.1 = z.2
    · exact mem_union_right _ (mem_image.mpr ⟨z.1, hx, Prod.ext rfl hn⟩)
    · exact mem_union_left _
        (mem_filter.mpr ⟨mem_equalPairs.mpr ⟨mem_product.mpr ⟨hT hx, hT hy⟩, he⟩, hn⟩)
  have hc := (card_le_card hcover).trans (card_union_le (C r) diag)
  have hd : diag.card ≤ U.card := card_image_le.trans (card_le_card hT)
  calc
    _ ≤ U.card + U.card := hc.trans (Nat.add_le_add hr hd)
    _ = _ := by rw [hU, two_mul]

private noncomputable def common {V : Type*} [DecidableEq V] (H : Finset V)
    (G : SimpleGraph V) (a : V × V) : Finset V :=
  neighbors H G a.1 ∩ neighbors H G a.2

private lemma mem_common {V : Type*} [DecidableEq V] {H : Finset V}
    {G : SimpleGraph V} {a : V × V} {x : V} :
    x ∈ common H G a ↔ x ∈ H ∧ G.Adj a.1 x ∧ G.Adj a.2 x := by
  simp only [common, mem_inter, mem_neighbors]
  tauto

private noncomputable def sixSet {p : ℕ} [NeZero p] (B : Finset (ZMod p))
    (G : SimpleGraph (ZMod p)) : Finset (ZMod p) :=
  (Set.toFinite (OMA.S_mo_140219.sixfold p B G)).toFinset

private lemma mem_sixSet {p : ℕ} [NeZero p] {B : Finset (ZMod p)}
    {G : SimpleGraph (ZMod p)} {z : ZMod p} :
    z ∈ sixSet B G ↔ z ∈ OMA.S_mo_140219.sixfold p B G := by
  simp [sixSet]

private lemma project_le_sixSet {p : ℕ} [Fact p.Prime] [NeZero p]
    {B H : Finset (ZMod p)} (hH : H ⊆ B) (G : SimpleGraph (ZMod p))
    {a b : ZMod p × ZMod p} (ha : a ∈ H ×ˢ H) (hb : b ∈ H ×ˢ H)
    (hn : a.2 ≠ b.2) (T : Finset (ZMod p × ZMod p))
    (hT : T ⊆ (common H G a ∩ common H G b) ×ˢ (common H G a ∩ common H G b))
    (k : ZMod p) (hk : k = 0 ∨ k = 1) :
    (T.image (project ((a.1 - b.1) / (a.2 - b.2) + k))).card ≤ (sixSet B G).card := by
  classical
  let d := a.2 - b.2
  have hd : d ≠ 0 := sub_ne_zero.mpr hn
  apply card_le_card_of_injOn (fun z => d * z)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp (hT hx)
    obtain ⟨hxa, hxb⟩ := mem_inter.mp hx₁
    obtain ⟨hya, hyb⟩ := mem_inter.mp hx₂
    obtain ⟨hxh, hax₁, hax₂⟩ := mem_common.mp hxa
    obtain ⟨_, hbx₁, hbx₂⟩ := mem_common.mp hxb
    obtain ⟨hyh, hay₁, hay₂⟩ := mem_common.mp hya
    obtain ⟨_, hby₁, hby₂⟩ := mem_common.mp hyb
    have hp {c e : ZMod p} (hc : c ∈ H) (he : e ∈ H) (hg : G.Adj c e) :
        c * e ∈ OMA.S_mo_140219.partialProd p B G :=
      ⟨c, hH hc, e, hH he, hg, rfl⟩
    have pa := mem_product.mp ha
    have pb := mem_product.mp hb
    have hcancel : d * ((a.1 - b.1) / d) = a.1 - b.1 := by
      rw [mul_comm, div_mul_cancel₀ _ hd]
    have he : d * project ((a.1 - b.1) / d + k) x =
        d * x.1 - ((a.1 - b.1) + k * d) * x.2 := by
      unfold project
      rw [mul_sub, ← mul_assoc, mul_add, hcancel, mul_comm d k]
    apply mem_sixSet.mpr
    change d * project ((a.1 - b.1) / d + k) x ∈ _
    rw [he]
    rcases hk with rfl | rfl
    · exact ⟨_, hp pa.2 hxh hax₂, _, hp pb.1 hyh hby₁, _, hp pa.2 hxh hax₂,
        _, hp pb.2 hxh hbx₂, _, hp pa.1 hyh hay₁, _, hp pa.2 hxh hax₂, by dsimp [d]; ring⟩
    · exact ⟨_, hp pa.2 hxh hax₂, _, hp pb.1 hyh hby₁, _, hp pb.2 hyh hby₂,
        _, hp pb.2 hxh hbx₂, _, hp pa.1 hyh hay₁, _, hp pa.2 hyh hay₂, by dsimp [d]; ring⟩
  · intro x _ y _ hxy
    exact mul_left_cancel₀ hd hxy

private noncomputable def lowerConstant (t : ℝ) : ℝ :=
  let α := t^2 / 2
  let β := α^2 / 2
  let q := α * β^2
  min ((t * β)^2) (min (q * β) (q^2 / 2))

private lemma lowerConstant_pos {t : ℝ} (ht : 0 < t) : 0 < lowerConstant t := by
  unfold lowerConstant
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

set_option maxHeartbeats 600000 in
private lemma growth {p : ℕ} [Fact p.Prime] [NeZero p] (B : Finset (ZMod p))
    (G : SimpleGraph (ZMod p)) (hB : B.Nonempty) (hp : B.card^2 ≤ p)
    (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hd : 4 * t * (B.card : ℝ)^2 ≤ (edgePairs B G).card) :
    lowerConstant t * (B.card : ℝ)^2 ≤ (sixSet B G).card := by
  classical
  let α : ℝ := t^2 / 2
  let β : ℝ := α^2 / 2
  let q : ℝ := α * β^2
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hαt : α ≤ t := by
    dsimp [α]
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁), ht.le]
  have hc₁ : lowerConstant t ≤ (t * β)^2 := min_le_left _ _
  have hc₂ : lowerConstant t ≤ q * β := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : lowerConstant t ≤ q^2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  obtain ⟨H, hH, hHne, hdegree⟩ := dense_core B G t ht hB hd
  let N := neighbors H G
  let M := common H G
  have hN (x : ZMod p) : N x ⊆ B := fun _ hy => hH (mem_neighbors.mp hy).1
  have hM (x : ZMod p × ZMod p) : M x ⊆ B := fun _ hy => hH (mem_common.mp hy).1
  by_cases hsize : 1 < β * (H.card : ℝ)
  swap
  · obtain ⟨x, hx⟩ := hHne
    have hncard : (N x).card ≤ H.card := card_le_card fun _ hy => (mem_neighbors.mp hy).1
    have hnc : (0 : ℝ) < (N x).card := (mul_pos ht hn).trans_le (hdegree x hx)
    obtain ⟨y, hy⟩ := card_pos.mp (by exact_mod_cast hnc : 0 < (N x).card)
    have hp' : x * y ∈ OMA.S_mo_140219.partialProd p B G :=
      ⟨x, hH hx, y, hN x hy, (mem_neighbors.mp hy).2, rfl⟩
    have hzero : 0 ∈ sixSet B G :=
      mem_sixSet.mpr ⟨_, hp', _, hp', _, hp', _, hp', _, hp', _, hp', by ring⟩
    have hS : (1 : ℝ) ≤ (sixSet B G).card := by
      exact_mod_cast card_pos.mpr (show (sixSet B G).Nonempty from ⟨0, hzero⟩)
    have hb : t * β * (B.card : ℝ) ≤ 1 := calc
      _ = (t * (B.card : ℝ)) * β := by ring
      _ ≤ (H.card : ℝ) * β := mul_le_mul_of_nonneg_right
        ((hdegree x hx).trans (by exact_mod_cast hncard)) hβ.le
      _ ≤ _ := by simpa [mul_comm] using le_of_not_gt hsize
    have hs : (t * β * (B.card : ℝ))^2 ≤ 1^2 := by gcongr
    calc
      _ ≤ (t * β)^2 * (B.card : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)
      _ ≤ 1 := by simpa [mul_pow] using hs
      _ ≤ _ := hS
  by_contra! hsmall
  let R (r : ZMod p) : Prop :=
    ∃ a ∈ H ×ˢ H, ∃ b ∈ H ×ˢ H,
      a.2 ≠ b.2 ∧ β * B.card ≤ ((M a ∩ M b).card : ℝ) ∧
      r = (a.1 - b.1) / (a.2 - b.2)
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := large_intersection H B N
    (fun x _ => hN x) hB α hα.le
    (fun x hx => (mul_le_mul_of_nonneg_right hαt hn.le).trans (hdegree x hx)) hsize
  have hone : R 1 := by
    refine ⟨(x, x), mem_product.mpr ⟨hx, hx⟩, (y, y), mem_product.mpr ⟨hy, hy⟩,
      hne, ?_, ?_⟩
    · simpa [M, common, N] using hxy
    · exact (div_self (sub_ne_zero.mpr hne)).symm
  have hdomains (r : ZMod p) (hr : R r) :
      ∃ T : Finset (ZMod p × ZMod p), T ⊆ H ×ˢ H ∧
        q * (B.card : ℝ)^2 ≤ T.card ∧
        (∀ v ∈ T, α * (B.card : ℝ) ≤ (M v).card) ∧
        (T.image (project r)).card ≤ (sixSet B G).card ∧
        (T.image (project (r + 1))).card ≤ (sixSet B G).card := by
    obtain ⟨a, ha, b, hb, hab, hXcard, rfl⟩ := hr
    let X := M a ∩ M b
    let T := popularPairs X N (α * B.card)
    have hX : X ⊆ H := fun _ hz => (mem_common.mp (mem_inter.mp hz).1).1
    have hT : T ⊆ X ×ˢ X := fun _ hz =>
      mem_product.mpr ⟨(mem_popularPairs.mp hz).1, (mem_popularPairs.mp hz).2.1⟩
    refine ⟨T, fun _ hz => ?_, ?_, fun v hv => (mem_popularPairs.mp hv).2.2, ?_, ?_⟩
    · obtain ⟨hz₁, hz₂⟩ := mem_product.mp (hT hz)
      exact mem_product.mpr ⟨hX hz₁, hX hz₂⟩
    · calc
        q * (B.card : ℝ)^2 = α * (β * (B.card : ℝ))^2 := by dsimp [q]; ring
        _ ≤ α * (X.card : ℝ)^2 := by
          gcongr
        _ ≤ T.card := popular_pair_count X B N (fun x _ => hN x) hB t ht.le
          (fun x hx => hdegree x (hX hx))
    · simpa using project_le_sixSet hH G ha hb hab T hT 0 (Or.inl rfl)
    · exact project_le_sixSet hH G ha hb hab T hT 1 (Or.inr rfl)
  have hclosed (r : ZMod p) (hr : R r) : R (r + 1) := by
    obtain ⟨T, hT, hcard, hdeg, _, him⟩ := hdomains r hr
    let f := project (r + 1)
    have him' : ((T.image f).card : ℝ) ≤ (sixSet B G).card := by exact_mod_cast him
    have hdiv : ((T.image f).card : ℝ) / β < T.card := by
      apply (div_lt_iff₀ hβ).mpr
      calc
        _ < lowerConstant t * (B.card : ℝ)^2 := him'.trans_lt hsmall
        _ ≤ (q * β) * (B.card : ℝ)^2 := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)
        _ = (q * (B.card : ℝ)^2) * β := by ring
        _ ≤ (T.card : ℝ) * β := mul_le_mul_of_nonneg_right hcard hβ.le
    obtain ⟨z, hz⟩ := large_fiber T f (1 / β)
      (by simpa [div_eq_mul_inv, mul_comm] using hdiv)
    let U := T.filter fun v => f v = z
    have hu : 1 < β * (U.card : ℝ) := by
      have hh := (div_lt_iff₀ hβ).mp hz
      simpa only [mul_comm] using hh
    obtain ⟨a, ha, b, hb, hab, hinter⟩ := large_intersection U B M
      (fun a _ => hM a) hB α hα.le
      (fun a ha => hdeg a (mem_filter.mp ha).1) hu
    obtain ⟨haT, haf⟩ := mem_filter.mp ha
    obtain ⟨hbT, hbf⟩ := mem_filter.mp hb
    obtain ⟨hden, hr'⟩ := slope_of_collision hab (haf.trans hbf.symm)
    exact ⟨a, hT haT, b, hT hbT, hden, hinter, hr'⟩
  have hall (r : ZMod p) : R r := by
    have hiter (m : ℕ) : R (1 + (m : ZMod p)) := by
      induction m with
      | zero => simpa using hone
      | succ m hm => simpa only [Nat.cast_succ, add_assoc] using hclosed _ hm
    obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (r - 1)
    simpa [hm, add_comm] using hiter m
  obtain ⟨r, hr⟩ := average_projection B hp
  obtain ⟨T, hT, hcard, _, him, _⟩ := hdomains r (hall r)
  have hTB : T ⊆ B ×ˢ B := fun _ h => by
    obtain ⟨h₁, h₂⟩ := mem_product.mp (hT h)
    exact mem_product.mpr ⟨hH h₁, hH h₂⟩
  have hE : ((equalPairs T (project r)).card : ℝ) ≤ 2 * (B.card : ℝ)^2 := by
    exact_mod_cast hr T hTB
  have him' : ((T.image (project r)).card : ℝ) ≤ (sixSet B G).card := by exact_mod_cast him
  have hfinal : (q * (B.card : ℝ)^2)^2 ≤ (sixSet B G).card * (2 * (B.card : ℝ)^2) := calc
    _ ≤ (T.card : ℝ)^2 := by gcongr
    _ ≤ ((T.image (project r)).card : ℝ) * (equalPairs T (project r)).card :=
      projection_cs T (project r)
    _ ≤ _ := by gcongr
  have hbound : (q^2 / 2) * (B.card : ℝ)^2 ≤ (sixSet B G).card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * (B.card : ℝ)^2)
    calc
      _ = (q * (B.card : ℝ)^2)^2 := by ring
      _ ≤ _ := hfinal
  exact hsmall.not_ge ((mul_le_mul_of_nonneg_right hc₃ (sq_nonneg _)).trans hbound)

private lemma solve (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
      ∀ B : Finset (ZMod p), ((B.card : ℝ)^2 < p) →
      ∀ G : SimpleGraph (ZMod p),
        ε * (B.card : ℝ)^2 ≤
          ({x : ZMod p × ZMod p | x.1 ∈ B ∧ x.2 ∈ B ∧ G.Adj x.1 x.2}.ncard : ℝ) →
        c * (B.card : ℝ)^2 ≤ ((OMA.S_mo_140219.sixfold p B G).ncard : ℝ) := by
  let t := min (ε / 4) (1 : ℝ)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨lowerConstant t, lowerConstant_pos ht, fun p hp B hB G hG => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  classical
  by_cases hb : B.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  have htε : 4 * t ≤ ε := by
    have h : t ≤ ε / 4 := min_le_left _ _
    linarith
  have hd : 4 * t * (B.card : ℝ)^2 ≤ (edgePairs B G).card := by
    rw [edge_count]
    exact (mul_le_mul_of_nonneg_right htε (sq_nonneg _)).trans hG
  have hcard : (sixSet B G).card = (OMA.S_mo_140219.sixfold p B G).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    rfl
  rw [← hcard]
  exact growth B G hb (by exact_mod_cast hB.le) t ht (min_le_right _ _) hd

end Proof_S_mo_140219

theorem OMA.solution : type_of% @OMA.S_mo_140219.main := by
  exact Proof_S_mo_140219.solve
