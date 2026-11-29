import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős 101 via Melchior's inequality and the exact `(t₂, t₃, t₄)` line-spectrum partition

For any finite five-free planar point set `S ⊆ ℝ²`, every pair of distinct points determines a
unique line meeting `S` in `2`, `3`, or `4` points. Write `t_k(S) := (linesWithPointsFor k S).ncard`
for the number of `k`-point lines spanned by `S`.

Unconditionally proved below:
1. Five-free incidence spectrum (`card_inter_bounds_of_five_free`): every line spanned by two
   distinct points of a five-free `S : Finset ℝ²` contains `2`, `3`, or `4` points of `S`.
2. Exact `(t₂, t₃, t₄)` pair-partition identity (`pair_partition_identity`):
   `2 * t₂(S) + 6 * t₃(S) + 12 * t₄(S) = |S| * (|S| - 1)`.
3. Automatic non-collinearity (`not_collinear_of_five_free`): every five-free `S` with `5 ≤ |S|`
   is non-collinear.

Combining the pair-partition identity with Melchior's inequality (1941) `3 + t₄(S) ≤ t₂(S)` gives
`14 * t₄(S) + 6 * t₃(S) + 6 ≤ |S| * (|S| - 1)`, which immediately closes the range `1 / 14 ≤ ε`
and forces any dense counterexample `t₄(S) ≥ ε |S|²` to carry quadratically many ordinary lines
`t₂(S) ≥ 3 + ε |S|²`.

This splits `Erdos101.erdos_101` into:
- `H1` (Melchior's inequality, 1941): every non-collinear five-free finite set `S ⊆ ℝ²` satisfies
  `3 + t₄(S) ≤ t₂(S)`.
- `H2` (core): subquadratic sparsity `t₄(S) < ε |S|²` for `0 < ε < 1 / 14` on five-free finite
  sets equipped with the exact `(t₂, t₃, t₄)` pair-partition identity and Melchior's lower bound
  `3 + t₄(S) ≤ t₂(S)`.
-/

namespace OMA.R_Erdos101_erdos_101_R22

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Melchior's inequality (1941) for five-free non-collinear planar point sets:
`3 + t₄(S) ≤ t₂(S)`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ¬ Collinear ℝ (S : Set ℝ²) → NonCollinearFor 5 (S : Set ℝ²) →
    3 + (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard

/-- Core: subquadratic sparsity for `0 < ε < 1 / 14` on five-free sets satisfying the exact
`(t₂, t₃, t₄)` pair-partition identity and Melchior's ordinary-line lower bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 14 → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    2 * (linesWithPointsFor 2 (S : Set ℝ²)).ncard +
      6 * (linesWithPointsFor 3 (S : Set ℝ²)).ncard +
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard = S.card * (S.card - 1) →
    3 + (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) < ε * (S.card : ℝ) ^ 2

/-- Any two distinct points on `line[ℝ, p, q]` span the same line `line[ℝ, p, q]`. -/
lemma line_eq_of_mem_of_mem_of_ne {p q u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ line[ℝ, p, q]) (hv : v ∈ line[ℝ, p, q]) :
    line[ℝ, u, v] = line[ℝ, p, q] := by
  obtain ⟨tu, htu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
  obtain ⟨tv, htv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv
  have hne_t : tv ≠ tu := by
    intro heq
    apply huv
    rw [← htu, ← htv, heq]
  have hsub_ne : tv - tu ≠ 0 := sub_ne_zero.mpr hne_t
  ext x
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(1 - s) * tu + s * tv, ?_⟩
    rw [← htu, ← htv]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨(t - tu) / (tv - tu), ?_⟩
    rw [← htu, ← htv]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hsub_ne]
    ring

/-- Every line `line[ℝ, p, q]` is collinear. -/
lemma collinear_subset_line {p q : ℝ²} {A : Set ℝ²} (hA : A ⊆ (line[ℝ, p, q] : Set ℝ²)) :
    Collinear ℝ A := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hA hx)
  refine ⟨t, ?_⟩
  rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]

/-- Every five-free finite set of size `≥ 5` is non-collinear. -/
theorem not_collinear_of_five_free {S : Finset ℝ²} (h5 : NonCollinearFor 5 (S : Set ℝ²))
    (hcard : 5 ≤ S.card) : ¬ Collinear ℝ (S : Set ℝ²) := by
  intro hcol
  obtain ⟨A, hAS, hA5⟩ := Finset.exists_subset_card_eq hcard
  have hAcol : Collinear ℝ (A : Set ℝ²) := hcol.subset (Finset.coe_subset.mpr hAS)
  exact h5 (A : Set ℝ²) (Finset.coe_subset.mpr hAS) A.finite_toSet
    (by rw [Set.ncard_coe_finset, hA5]) hAcol

/-- Every line spanned by two distinct points of a five-free set `S` meets `S` in `2`, `3`, or `4`
points. -/
theorem card_inter_bounds_of_five_free {S : Finset ℝ²} (h5 : NonCollinearFor 5 (S : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    2 ≤ (S.filter (fun x => x ∈ line[ℝ, p, q])).card ∧
    (S.filter (fun x => x ∈ line[ℝ, p, q])).card ≤ 4 := by
  constructor
  · have hpair : ({p, q} : Finset ℝ²) ⊆ S.filter (fun x => x ∈ line[ℝ, p, q]) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ x q⟩
      · exact Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ p x⟩
    calc 2 = ({p, q} : Finset ℝ²).card := (Finset.card_pair hpq).symm
      _ ≤ (S.filter (fun x => x ∈ line[ℝ, p, q])).card := Finset.card_le_card hpair
  · by_contra hgt
    have hge5 : 5 ≤ (S.filter (fun x => x ∈ line[ℝ, p, q])).card := by omega
    obtain ⟨A, hAsub, hA5⟩ := Finset.exists_subset_card_eq hge5
    have hAS : (A : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
      (Finset.mem_filter.mp (hAsub hx)).1
    have hAL : (A : Set ℝ²) ⊆ (line[ℝ, p, q] : Set ℝ²) := fun x hx =>
      (Finset.mem_filter.mp (hAsub hx)).2
    exact h5 (A : Set ℝ²) hAS A.finite_toSet (by rw [Set.ncard_coe_finset, hA5])
      (collinear_subset_line hAL)

/-- Exact `(t₂, t₃, t₄)` pair-partition identity for any five-free finite planar point set `S`:
`2 * t₂(S) + 6 * t₃(S) + 12 * t₄(S) = |S| * (|S| - 1)`. -/
theorem pair_partition_identity {S : Finset ℝ²} (h5 : NonCollinearFor 5 (S : Set ℝ²)) :
    2 * (linesWithPointsFor 2 (S : Set ℝ²)).ncard +
      6 * (linesWithPointsFor 3 (S : Set ℝ²)).ncard +
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard = S.card * (S.card - 1) := by
  let Pairs : Finset (ℝ² × ℝ²) := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  let D : Finset (AffineSubspace ℝ ℝ²) := Pairs.image (fun pq => line[ℝ, pq.1, pq.2])
  have hPairs_card : Pairs.card = S.card * (S.card - 1) := by
    have hdisj : Disjoint Pairs (S.image (fun p => (p, p))) := by
      rw [Finset.disjoint_left]
      intro pq hpq hdiag
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hdiag
      exact (Finset.mem_filter.mp hpq).2 rfl
    have hunion : Pairs ∪ S.image (fun p => (p, p)) = S ×ˢ S := by
      ext ⟨p, q⟩
      simp only [Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨r, hr, rfl, rfl⟩)
        · exact h
        · exact ⟨hr, hr⟩
      · rintro ⟨hp, hq⟩
        by_cases hpq : p = q
        · right; exact ⟨p, hp, rfl, hpq⟩
        · left; exact ⟨⟨hp, hq⟩, hpq⟩
    have hsum : Pairs.card + S.card = S.card * S.card := by
      have hinj : Function.Injective (fun p : ℝ² => (p, p)) := fun _ _ h => congrArg Prod.fst h
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_product, Finset.card_image_of_injective S hinj] at h1
      exact h1.symm
    cases hc : S.card with
    | zero =>
      rw [hc] at hsum; omega
    | succ m =>
      rw [hc] at hsum
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hmemD_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ D ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
    intro L
    simp only [D, Pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩; exact ⟨p, hp, q, hq, hpq, rfl⟩
    · rintro ⟨p, hp, q, hq, hpq, rfl⟩; exact ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩
  have hncard_inter : ∀ L : AffineSubspace ℝ ℝ²,
      ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = (S.filter (fun x => x ∈ L)).card := by
    intro L
    have hset : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [← hset, Set.ncard_coe_finset]
  have hlines_eq : ∀ k : ℕ,
      (linesWithPointsFor k (S : Set ℝ²)).ncard =
      (D.filter (fun L => (S.filter (fun x => x ∈ L)).card = k)).card := by
    intro k
    have hset : ((D.filter (fun L => (S.filter (fun x => x ∈ L)).card = k) :
        Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
        linesWithPointsFor k (S : Set ℝ²) := by
      ext L
      simp only [Finset.mem_coe, Finset.mem_filter, hmemD_iff, linesWithPointsFor,
        Set.mem_setOf_eq, hncard_inter]
      constructor
      · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
        exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
      · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
        exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
    rw [← hset, Set.ncard_coe_finset]
  have hfiber_card : ∀ L ∈ D,
      (Pairs.filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card =
      (S.filter (fun x => x ∈ L)).card * ((S.filter (fun x => x ∈ L)).card - 1) := by
    intro L hL
    obtain ⟨p0, hp0, q0, hq0, hp0q0, rfl⟩ := (hmemD_iff L).mp hL
    let SL := S.filter (fun x => x ∈ line[ℝ, p0, q0])
    have heq : Pairs.filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, p0, q0]) =
        (SL ×ˢ SL).filter (fun pq => pq.1 ≠ pq.2) := by
      ext ⟨u, v⟩
      simp only [Pairs, SL, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨huS, hvS⟩, huv⟩, hline⟩
        have huL : u ∈ line[ℝ, p0, q0] := hline ▸ left_mem_affineSpan_pair ℝ u v
        have hvL : v ∈ line[ℝ, p0, q0] := hline ▸ right_mem_affineSpan_pair ℝ u v
        exact ⟨⟨⟨huS, huL⟩, ⟨hvS, hvL⟩⟩, huv⟩
      · rintro ⟨⟨⟨huS, huL⟩, ⟨hvS, hvL⟩⟩, huv⟩
        exact ⟨⟨⟨huS, hvS⟩, huv⟩, line_eq_of_mem_of_mem_of_ne huv huL hvL⟩
    rw [heq]
    have hdisj : Disjoint ((SL ×ˢ SL).filter (fun pq => pq.1 ≠ pq.2))
        (SL.image (fun p => (p, p))) := by
      rw [Finset.disjoint_left]
      intro pq hpq hdiag
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hdiag
      exact (Finset.mem_filter.mp hpq).2 rfl
    have hunion : ((SL ×ˢ SL).filter (fun pq => pq.1 ≠ pq.2)) ∪ SL.image (fun p => (p, p)) =
        SL ×ˢ SL := by
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨r, hr, rfl, rfl⟩)
        · exact h
        · exact ⟨hr, hr⟩
      · rintro ⟨hu, hv⟩
        by_cases huv : u = v
        · right; exact ⟨u, hu, rfl, huv⟩
        · left; exact ⟨⟨hu, hv⟩, huv⟩
    have hsum : ((SL ×ˢ SL).filter (fun pq => pq.1 ≠ pq.2)).card + SL.card = SL.card * SL.card := by
      have hinj : Function.Injective (fun p : ℝ² => (p, p)) := fun _ _ h => congrArg Prod.fst h
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_product, Finset.card_image_of_injective SL hinj] at h1
      exact h1.symm
    cases hc : SL.card with
    | zero => rw [hc] at hsum; omega
    | succ m => rw [hc] at hsum; simp only [Nat.add_sub_cancel]; nlinarith
  have hfib_sum : Pairs.card = ∑ L ∈ D,
      (S.filter (fun x => x ∈ L)).card * ((S.filter (fun x => x ∈ L)).card - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])
      (fun pq hpq => Finset.mem_image_of_mem (fun r : ℝ² × ℝ² => line[ℝ, r.1, r.2]) hpq)]
    exact Finset.sum_congr rfl hfiber_card
  let D2 := D.filter (fun L => (S.filter (fun x => x ∈ L)).card = 2)
  let D3 := D.filter (fun L => (S.filter (fun x => x ∈ L)).card = 3)
  let D4 := D.filter (fun L => (S.filter (fun x => x ∈ L)).card = 4)
  have hD_part : D = D2 ∪ D3 ∪ D4 := by
    ext L
    simp only [D2, D3, D4, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hL
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := (hmemD_iff L).mp hL
      obtain ⟨hge2, hle4⟩ := card_inter_bounds_of_five_free h5 hp hq hpq
      interval_cases hc : (S.filter (fun x => x ∈ line[ℝ, p, q])).card
      · left; left; exact ⟨hL, rfl⟩
      · left; right; exact ⟨hL, rfl⟩
      · right; exact ⟨hL, rfl⟩
    · rintro ((⟨hL, _⟩ | ⟨hL, _⟩) | ⟨hL, _⟩) <;> exact hL
  have h23 : Disjoint D2 D3 := by
    rw [Finset.disjoint_left]
    intro L h2 h3
    have a := (Finset.mem_filter.mp h2).2
    have b := (Finset.mem_filter.mp h3).2
    omega
  have h24 : Disjoint D2 D4 := by
    rw [Finset.disjoint_left]
    intro L h2 h4
    have a := (Finset.mem_filter.mp h2).2
    have b := (Finset.mem_filter.mp h4).2
    omega
  have h34 : Disjoint D3 D4 := by
    rw [Finset.disjoint_left]
    intro L h3 h4
    have a := (Finset.mem_filter.mp h3).2
    have b := (Finset.mem_filter.mp h4).2
    omega
  have h234 : Disjoint (D2 ∪ D3) D4 := Finset.disjoint_union_left.mpr ⟨h24, h34⟩
  rw [hlines_eq 2, hlines_eq 3, hlines_eq 4, ← hPairs_card, hfib_sum]
  conv_rhs => rw [hD_part]
  rw [Finset.sum_union h234, Finset.sum_union h23]
  have hs2 : ∑ L ∈ D2, (S.filter (fun x => x ∈ L)).card * ((S.filter (fun x => x ∈ L)).card - 1) =
      2 * D2.card := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hs3 : ∑ L ∈ D3, (S.filter (fun x => x ∈ L)).card * ((S.filter (fun x => x ∈ L)).card - 1) =
      6 * D3.card := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hs4 : ∑ L ∈ D4, (S.filter (fun x => x ∈ L)).card * ((S.filter (fun x => x ∈ L)).card - 1) =
      12 * D4.card := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2]),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hs2, hs3, hs4]

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro hmelch hcore
  apply IsLittleO.of_bound
  intro ε hε
  by_cases hbig : 1 / 14 ≤ ε
  · filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hupper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, hUcard, hUfin, hU5, rfl⟩
      let S := hUfin.toFinset
      have hScoe : (S : Set ℝ²) = U := hUfin.coe_toFinset
      have hScard : S.card = n := (Set.ncard_eq_toFinset_card U hUfin).symm.trans hUcard
      have hS5 : NonCollinearFor 5 (S : Set ℝ²) := hScoe.symm ▸ hU5
      have hpart := pair_partition_identity hS5
      have hnc := not_collinear_of_five_free hS5 (by omega)
      have hm := hmelch S hnc hS5
      have h14 : 14 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ n * (n - 1) := by
        rw [hScard] at hpart
        omega
      have h14R : (14 : ℝ) * ((linesWithPointsFor 4 U).ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnat : 14 * (linesWithPointsFor 4 U).ncard ≤ n * n := by
          rw [← hScoe]
          exact h14.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        have hR : (14 : ℝ) * ((linesWithPointsFor 4 U).ncard : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          exact_mod_cast hnat
        linarith
      exact Nat.le_floor (by nlinarith)
    exact (Nat.cast_le.mpr hupper).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))
  · have hεlt : ε < 1 / 14 := not_le.mp hbig
    obtain ⟨N, hN⟩ := hcore ε hε hεlt
    filter_upwards [eventually_ge_atTop (max N 5)] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hupper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, hUcard, hUfin, hU5, rfl⟩
      let S := hUfin.toFinset
      have hScoe : (S : Set ℝ²) = U := hUfin.coe_toFinset
      have hScard : S.card = n := (Set.ncard_eq_toFinset_card U hUfin).symm.trans hUcard
      have hS5 : NonCollinearFor 5 (S : Set ℝ²) := hScoe.symm ▸ hU5
      have hpart := pair_partition_identity hS5
      have hnc := not_collinear_of_five_free hS5 (by rw [hScard]; exact (le_max_right N 5).trans hn)
      have hm := hmelch S hnc hS5
      have hlt := hN S (by rw [hScard]; exact (le_max_left N 5).trans hn) hS5 hpart hm
      rw [hScoe, hScard] at hlt
      exact Nat.le_floor hlt.le
    exact (Nat.cast_le.mpr hupper).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R22
