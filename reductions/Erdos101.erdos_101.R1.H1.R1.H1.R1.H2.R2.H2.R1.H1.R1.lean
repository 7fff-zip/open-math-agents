import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-!
# Heavy First-Part Base-Pair Extraction and Pinned Non-Vanishing Menelaus Pencils

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1` by exploiting the heavy first-part
condition `(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card`:

1. Unconditionally proves `9 * W2.card * W3.card ≤ (W1 ∪ W2 ∪ W3).card ^ 2` from pairwise
   disjointness and `(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card`.
2. Unconditionally extracts a dense family `Q ⊆ W2 × W3` of at least `(δ / 2) * n ^ 2` base pairs,
   each having a boosted fiber in `W1` of size at least `(9 * δ / 2) * n`.
3. Unconditionally converts any noncollinear side-witness triple into explicit non-degenerate
   `AffineMap.lineMap` parameters `(u, v, w)` avoiding `{0, 1}` with non-vanishing Menelaus
   expression `w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0`.
4. Splits the remaining proof cleanly into:
   - `H1`: a self-contained finite combinatorial-geometric lemma pinning a single witness
     `x ∈ W1` on `line[ℝ, b, c]` serving at least half of any nonempty `W1`-fiber using
     `NonCollinearFor 5`.
   - `H2`: bounded-degree curve capture from the resulting dense family of pinned
     non-vanishing Menelaus pencils with boosted `(9 * δ / 4) * n` fibers in `W1`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- From disjoint parts and `n ≤ 3 * W1.card`, the product of the remaining two parts satisfies
`9 * W2.card * W3.card ≤ n ^ 2`. -/
lemma prod_bound_from_heavy_first {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (hheavy : (W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card) :
    9 * (W2.card : ℝ) * (W3.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 := by
  have hu : (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
    have d123 : Disjoint (W1 ∪ W2) W3 := by simp [d13, d23]
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12]
  have hsumN : 3 * (W2.card + W3.card) ≤ 2 * (W1 ∪ W2 ∪ W3).card := by omega
  have hsumR : (3 : ℝ) * ((W2.card : ℝ) + (W3.card : ℝ)) ≤ 2 * ((W1 ∪ W2 ∪ W3).card : ℝ) := by
    exact_mod_cast hsumN
  have hnn : (0 : ℝ) ≤ (W2.card : ℝ) + (W3.card : ℝ) := by positivity
  have h1 : (9 : ℝ) * ((W2.card : ℝ) + (W3.card : ℝ)) ^ 2 ≤ 4 * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg ((W2.card : ℝ) - (W3.card : ℝ))]

/-- Fiberwise averaging over `W2 × W3` using `9 * W2.card * W3.card ≤ n ^ 2` yields at least
`(δ / 2) * n ^ 2` base pairs `(b, c) ∈ W2 × W3` whose `W1`-fibers have size at least
`(9 * δ / 2) * n`. -/
lemma heavy_W2W3_base_pairs {W1 W2 W3 : Finset ℝ²} {C : Finset (W1 × W2 × W3)} {δ : ℝ}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (hδ : 0 < δ) (hn : 1 ≤ (W1 ∪ W2 ∪ W3).card)
    (hheavy : (W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card)
    (hdense : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ C.card) :
    (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤
      ((Finset.univ : Finset (W2 × W3)).filter (fun bc =>
        (9 * δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
          ((Finset.univ : Finset W1).filter (fun a => (a, bc.1, bc.2) ∈ C)).card)).card := by
  let n : ℝ := (W1 ∪ W2 ∪ W3).card
  have hn0 : 0 < n := by
    dsimp [n]
    exact_mod_cast (by omega : 0 < (W1 ∪ W2 ∪ W3).card)
  let fib := fun bc : W2 × W3 =>
    (Finset.univ : Finset W1).filter (fun a => (a, bc.1, bc.2) ∈ C)
  let Q := (Finset.univ : Finset (W2 × W3)).filter (fun bc => (9 * δ / 2) * n ≤ ((fib bc).card : ℝ))
  have hmaps : Set.MapsTo (fun e : W1 × W2 × W3 => (e.2.1, e.2.2)) (C : Set (W1 × W2 × W3))
      ((Finset.univ : Finset (W2 × W3)) : Set (W2 × W3)) := fun _ _ => Finset.mem_univ _
  have hfibeq : ∀ bc : W2 × W3,
      (C.filter (fun e => (e.2.1, e.2.2) = bc)).card = (fib bc).card := by
    intro bc
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ eq => ?_)
      (fun a ha => ?_)
    · obtain ⟨heC, heq⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases e with ⟨a, b, c⟩
      change (b, c) = bc at heq
      subst heq
      exact heC
    · obtain ⟨_, he₁q⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, he₂q⟩ := Finset.mem_filter.mp he₂
      rcases e₁ with ⟨a₁, b₁, c₁⟩
      rcases e₂ with ⟨a₂, b₂, c₂⟩
      change (b₁, c₁) = bc at he₁q
      change (b₂, c₂) = bc at he₂q
      change a₁ = a₂ at eq
      have hbc : (b₁, c₁) = (b₂, c₂) := he₁q.trans he₂q.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      rw [eq]
    · obtain ⟨_, haC⟩ := Finset.mem_filter.mp ha
      exact ⟨(a, bc.1, bc.2), Finset.mem_filter.mpr ⟨haC, rfl⟩, rfl⟩
  have hsum : (∑ bc ∈ (Finset.univ : Finset (W2 × W3)), ((fib bc).card : ℝ)) = (C.card : ℝ) := by
    have hnat : (∑ bc ∈ (Finset.univ : Finset (W2 × W3)), (fib bc).card) = C.card := by
      calc
        _ = ∑ bc ∈ (Finset.univ : Finset (W2 × W3)), (C.filter (fun e => (e.2.1, e.2.2) = bc)).card :=
          Finset.sum_congr rfl fun bc _ => (hfibeq bc).symm
        _ = C.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    exact_mod_cast hnat
  have hcap (bc : W2 × W3) : ((fib bc).card : ℝ) ≤ n := by
    have h1 : (fib bc).card ≤ Fintype.card W1 := Finset.card_le_univ _
    have h2 : Fintype.card W1 = W1.card := Fintype.card_coe W1
    have h3 : W1.card ≤ (W1 ∪ W2 ∪ W3).card :=
      Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    dsimp [n]
    exact_mod_cast h1.trans (h2 ▸ h3)
  have huniv : ((Finset.univ : Finset (W2 × W3)).card : ℝ) ≤ n ^ 2 / 9 := by
    have hc : (Finset.univ : Finset (W2 × W3)).card = W2.card * W3.card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    have hprod := prod_bound_from_heavy_first d12 d13 d23 hheavy
    rw [hc, Nat.cast_mul]
    dsimp [n]
    linarith
  have hQsum : (∑ bc ∈ Q, ((fib bc).card : ℝ)) ≤ (Q.card : ℝ) * n := by
    calc
      _ ≤ ∑ _bc ∈ Q, n := Finset.sum_le_sum fun bc _ => hcap bc
      _ = _ := by simp
  have hlight : (∑ bc ∈ (Finset.univ : Finset (W2 × W3)) \ Q, ((fib bc).card : ℝ)) ≤
      (δ / 2) * n ^ 3 := by
    calc
      _ ≤ ∑ _bc ∈ (Finset.univ : Finset (W2 × W3)) \ Q, (9 * δ / 2) * n := by
        apply Finset.sum_le_sum
        intro bc hbc
        have hnot := (Finset.mem_sdiff.mp hbc).2
        exact le_of_not_ge fun hge => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      _ = (((Finset.univ : Finset (W2 × W3)) \ Q).card : ℝ) * ((9 * δ / 2) * n) := by simp
      _ ≤ (n ^ 2 / 9) * ((9 * δ / 2) * n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans huniv
      _ = (δ / 2) * n ^ 3 := by ring
  have hsplit := Finset.sum_sdiff
    (Finset.filter_subset (fun bc => (9 * δ / 2) * n ≤ ((fib bc).card : ℝ))
      (Finset.univ : Finset (W2 × W3)))
    (f := fun bc => ((fib bc).card : ℝ))
  rw [hsum] at hsplit
  change δ * n ^ 3 ≤ (C.card : ℝ) at hdense
  have hmul : (δ / 2) * n ^ 2 * n ≤ (Q.card : ℝ) * n := by
    nlinarith only [hsplit, hQsum, hlight, hdense]
  exact le_of_mul_le_mul_right hmul hn0

/-- A witness `x ∈ W1` on `line[ℝ, b, c]` with disjoint parts has an `AffineMap.lineMap` parameter
avoiding `0` and `1`. -/
lemma pinned_lineMap_param {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3)
    {x : W1} {b : W2} {c : W3}
    (hx : (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)]) :
    ∃ u : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ (x : ℝ²) = AffineMap.lineMap (b : ℝ²) (c : ℝ²) u := by
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  have hu0 : u ≠ 0 := by
    rintro rfl
    have hxb : (x : ℝ²) = (b : ℝ²) := by simpa using hu.symm
    exact Finset.disjoint_left.mp d12 x.property (hxb ▸ b.property)
  have hu1 : u ≠ 1 := by
    rintro rfl
    have hxc : (x : ℝ²) = (c : ℝ²) := by simpa using hu.symm
    exact Finset.disjoint_left.mp d13 x.property (hxc ▸ c.property)
  exact ⟨u, hu0, hu1, hu.symm⟩

/-- Given a pinned witness `x = AffineMap.lineMap b c u` with `u ∉ {0, 1}`, any side witnesses
`y ∈ line[ℝ, a, c]` and `z ∈ line[ℝ, a, b]` with `z ∉ line[ℝ, x, y]` yield non-degenerate
`lineMap` parameters `(v, w)` satisfying the non-vanishing Menelaus condition. -/
lemma pinned_noncollinear_menelaus_witness {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    {a x : W1} {b y : W2} {c z : W3} {u : ℝ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hxu : (x : ℝ²) = AffineMap.lineMap (b : ℝ²) (c : ℝ²) u)
    (hy : (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)])
    (hz : (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)])
    (hxy : (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)]) :
    ∃ v w : ℝ, v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      (y : ℝ²) = AffineMap.lineMap (a : ℝ²) (c : ℝ²) v ∧
      (z : ℝ²) = AffineMap.lineMap (a : ℝ²) (b : ℝ²) w ∧
      w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0 := by
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨w, hw⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hv0 : v ≠ 0 := by
    rintro rfl
    have hya : (y : ℝ²) = (a : ℝ²) := by simpa using hv.symm
    exact Finset.disjoint_left.mp d12 a.property (hya ▸ y.property)
  have hv1 : v ≠ 1 := by
    rintro rfl
    have hyc : (y : ℝ²) = (c : ℝ²) := by simpa using hv.symm
    exact Finset.disjoint_left.mp d23 y.property (hyc ▸ c.property)
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hza : (z : ℝ²) = (a : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp d13 a.property (hza ▸ z.property)
  have hw1 : w ≠ 1 := by
    rintro rfl
    have hzb : (z : ℝ²) = (b : ℝ²) := by simpa using hw.symm
    exact Finset.disjoint_left.mp d23 b.property (hzb ▸ z.property)
  refine ⟨v, w, hv0, hv1, hw0, hw1, hv.symm, hw.symm, ?_⟩
  intro hmen
  have huv : u ≠ v := by
    rintro rfl
    have hmul : u * (1 - u) = 0 := by linear_combination hmen
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact hu0 h0
    · exact hu1 (sub_eq_zero.mp h1).symm
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  let s : ℝ := u / (u - v)
  have hs_uv : (1 - s) * u + s * v = 0 := by
    dsimp [s]
    field_simp [huv0]
    ring
  have hs_w : w - (1 - s) * (1 - u) = 0 := by
    dsimp [s]
    field_simp [huv0]
    linear_combination hmen
  apply hxy
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨s, ?_⟩
  ext i
  have hxi : (x : ℝ²) i = (AffineMap.lineMap (b : ℝ²) (c : ℝ²) u) i := by rw [hxu]
  have hyi : (y : ℝ²) i = (AffineMap.lineMap (a : ℝ²) (c : ℝ²) v) i := by rw [hv]
  have hzi : (z : ℝ²) i = (AffineMap.lineMap (a : ℝ²) (b : ℝ²) w) i := by rw [hw]
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at hxi hyi hzi ⊢
  rw [hxi, hyi, hzi]
  linear_combination -(((b : ℝ²) i - (a : ℝ²) i) * hs_w) + ((c : ℝ²) i - (a : ℝ²) i) * hs_uv

/-- Pinned witness extraction along a `(W2, W3)` base line: under `NonCollinearFor 5`, at most two
points of `W1` lie on `line[ℝ, b, c]`, so a single witness `x ∈ W1` serves at least half of any
nonempty fiber `F ⊆ W1`. -/
def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ²,
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
    ∀ b : W2, ∀ c : W3, ∀ F : Finset W1,
      (∀ a ∈ F, ∃ x : W1, (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)] ∧
        ∃ y : W2, ∃ z : W3,
          (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)] ∧
          (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)] ∧
          (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)]) →
      F.Nonempty →
      ∃ x : W1, (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)] ∧
        ∃ S : Finset W1, S ⊆ F ∧ F.card ≤ 2 * S.card ∧
          ∀ a ∈ S, ∃ y : W2, ∃ z : W3,
            (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)]

/-- Bounded-degree curve capture from a dense `(W2 × W3)` family of pinned non-vanishing Menelaus
pencils with boosted `(9 * δ / 4) * n` fibers in the heavy first part `W1`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
      (W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ Q : Finset (W2 × W3),
        (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ Q.card →
        (∀ bc ∈ Q, ∃ x : W1, ∃ u : ℝ, u ≠ 0 ∧ u ≠ 1 ∧
          (x : ℝ²) = AffineMap.lineMap (bc.1 : ℝ²) (bc.2 : ℝ²) u ∧
          ∃ S : Finset W1, (9 * δ / 4) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ S.card ∧
            ∀ a ∈ S, (bc.2 : ℝ²) ∉ line[ℝ, (a : ℝ²), (bc.1 : ℝ²)] ∧
              ∃ y : W2, ∃ z : W3, ∃ v w : ℝ,
                v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
                (y : ℝ²) = AffineMap.lineMap (a : ℝ²) (bc.2 : ℝ²) v ∧
                (z : ℝ²) = AffineMap.lineMap (a : ℝ²) (bc.1 : ℝ²) w ∧
                w * u * (1 - v) + (1 - w) * (1 - u) * v ≠ 0) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 δ hδ hδ27
  obtain ⟨d, c, hc, N, hN⟩ := h2 δ hδ hδ27
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro W1 W2 W3 d12 d13 d23 hNle hW1 hW2 hW3 hheavy hNC C hCcard hCmark
  have hn1 : 1 ≤ (W1 ∪ W2 ∪ W3).card := (le_max_left 1 N).trans hNle
  have hN' : N ≤ (W1 ∪ W2 ∪ W3).card := (le_max_right 1 N).trans hNle
  have hn_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by
    exact_mod_cast (by omega : 0 < (W1 ∪ W2 ∪ W3).card)
  let Q := (Finset.univ : Finset (W2 × W3)).filter (fun bc =>
    (9 * δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
      ((Finset.univ : Finset W1).filter (fun a => (a, bc.1, bc.2) ∈ C)).card)
  have hQdense : (δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ Q.card :=
    heavy_W2W3_base_pairs d12 d13 d23 hδ hn1 hheavy hCcard
  refine hN W1 W2 W3 d12 d13 d23 hN' hW1 hW2 hW3 hheavy hNC Q hQdense ?_
  intro bc hbc
  let F := (Finset.univ : Finset W1).filter (fun a => (a, bc.1, bc.2) ∈ C)
  have hFdense : (9 * δ / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (F.card : ℝ) :=
    (Finset.mem_filter.mp hbc).2
  have hFpos : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (by positivity) hFdense
  have hFne : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast hFpos)
  have hFw : ∀ a ∈ F, ∃ x : W1, (x : ℝ²) ∈ line[ℝ, (bc.1 : ℝ²), (bc.2 : ℝ²)] ∧
      ∃ y : W2, ∃ z : W3,
        (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (bc.2 : ℝ²)] ∧
        (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (bc.1 : ℝ²)] ∧
        (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)] := by
    intro a ha
    have haC : (a, bc.1, bc.2) ∈ C := (Finset.mem_filter.mp ha).2
    obtain ⟨_, x, y, z, hx, hy, hz, hxy⟩ := hCmark (a, bc.1, bc.2) haC
    exact ⟨x, hx, y, z, hy, hz, hxy⟩
  obtain ⟨x, hxline, S, hSsub, hScard, hSprop⟩ := h1 W1 W2 W3 d12 d13 d23 hNC bc.1 bc.2 F hFw hFne
  obtain ⟨u, hu0, hu1, hxu⟩ := pinned_lineMap_param d12 d13 hxline
  have hSdense : (9 * δ / 4) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ (S.card : ℝ) := by
    have hScardR : (F.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hScard
    linarith
  refine ⟨x, u, hu0, hu1, hxu, S, hSdense, ?_⟩
  intro a ha
  have haF : a ∈ F := hSsub ha
  have haC : (a, bc.1, bc.2) ∈ C := (Finset.mem_filter.mp haF).2
  have hnc : (bc.2 : ℝ²) ∉ line[ℝ, (a : ℝ²), (bc.1 : ℝ²)] := (hCmark (a, bc.1, bc.2) haC).1
  obtain ⟨y, z, hy, hz, hxy⟩ := hSprop a ha
  obtain ⟨v, w, hv0, hv1, hw0, hw1, hyv, hzw, hmen⟩ :=
    pinned_noncollinear_menelaus_witness d12 d13 d23 hu0 hu1 hxu hy hz hxy
  exact ⟨hnc, y, z, v, w, hv0, hv1, hw0, hw1, hyv, hzw, hmen⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
