import OMAReductions.R_Erdos101_erdos_101_R37

/-! Reduce the robust core to a common-secant estimate in four ordered strips. -/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Four ordered blocks in a linear four-uniform hypergraph. For a large vertex set
of size n, close each consecutive block when its size reaches ρn/2, keeping ties
together. Each block has size at most ρn, and there are at most 4/ρ blocks in
the feasible range ρ ≤ 1. Edges using a block twice consume distinct pairs, so
at most ρn²/2 edges are lost. Averaging the rest over ordered block choices gives
the factor ρ⁵/512. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (V I : Type) (S : Finset V) (A : Finset I) (E : I → Finset V) (x : V → ℝ),
      N ≤ S.card → (∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4) →
      (∀ i ∈ A, E i ⊆ S ∧ (E i).card = 4) →
      (∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
        p ≠ q → p ∈ E j → q ∈ E j → i = j) →
      ρ * (S.card : ℝ) ^ 2 ≤ A.card →
      ∃ B : Fin 4 → Finset V, (∀ i, B i ⊆ S) ∧
        (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, x p < x q) ∧
        ∃ F : Finset I, (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ F.card ∧
          ∀ e ∈ F, e ∈ A ∧ ∀ i, ∃ p ∈ B i, p ∈ E e

/-- Common secants of two pairs of separated point sets. Within either pair a
secant joins one point of each set. The estimate concerns the intersection
of the two secant families when the four sets occupy successive vertical strips
and their union inherits the upper density bound on large subsets of the core. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ B : Fin 4 → Finset ℝ², (∀ i, (B i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0) →
      NonCollinearFor 5 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) →
      (∀ C : Finset ℝ², C ⊆ Finset.univ.biUnion B → M ≤ C.card →
        ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (9 * ρ / 8) * (C.card : ℝ) ^ 2) →
      let sec := fun i j : Fin 4 => Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B i) (B j)
      (((sec 0 1 ∩ sec 2 3).card : ℕ) : ℝ) < (ρ ^ 5 / 512) * (n : ℝ) ^ 2

private lemma vertical_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (r : ℝ) :
    (S.filter (fun p => p 0 = r)).card ≤ 4 := by
  by_contra! large
  obtain ⟨T, sub, five⟩ := Finset.exists_subset_card_eq large
  apply cap T (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..))) T.finite_toSet
    (by simpa using five)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨r • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have first : p 0 = r := (Finset.mem_filter.mp (sub hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [first]

private lemma determined_by_two {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (ne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq ne

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37.H2 := by
  intro extract sparse Θ hΘ
  let ρ := Θ - Θ / 17
  have pos : 0 < ρ := by dsimp [ρ]; linarith
  obtain ⟨K, cut⟩ := extract ρ pos
  refine ⟨Θ / 17, by positivity, ?_⟩
  intro M
  obtain ⟨N, bound⟩ := sparse ρ pos M
  refine ⟨max K N, ?_⟩
  intro S size cap _ deletion upper
  let rich := linesWithPointsFor 4 (S : Set ℝ²)
  have finite : rich.Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := finite.toFinset
  let E := fun L : AffineSubspace ℝ ℝ² => S.filter (fun p => p ∈ L)
  have memA (L) : L ∈ A ↔ L ∈ rich := finite.mem_toFinset
  have edges : ∀ L ∈ A, E L ⊆ S ∧ (E L).card = 4 := by
    intro L hL
    refine ⟨Finset.filter_subset .., ?_⟩
    have eq : ((E L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p
      simp [E, and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact ((memA L).mp hL).2
  have dense : ρ * (S.card : ℝ) ^ 2 ≤ A.card := by
    have lower := deletion ∅ (Finset.empty_subset _)
    simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at lower
    have count : rich.ncard = A.card := Set.ncard_eq_toFinset_card rich finite
    rw [← count]
    change (Θ - Θ / 17) * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)
    exact lower.trans (sub_le_self _ (Nat.cast_nonneg _))
  obtain ⟨B, sub, ordered, F, many, cover⟩ := cut ℝ² (AffineSubspace ℝ ℝ²) S A E (fun p => p 0)
    ((le_max_left ..).trans size) (vertical_cap cap) edges (by
      intro L hL J hJ p hp q hq ne hp' hq'
      exact (determined_by_two ((memA L).mp hL) (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2 ne).symm.trans
        (determined_by_two ((memA J).mp hJ) (Finset.mem_filter.mp hp').2
          (Finset.mem_filter.mp hq').2 ne)) dense
  have union_sub : Finset.univ.biUnion B ⊆ S := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact sub i hi
  have few := bound S.card ((le_max_right ..).trans size) B
    (fun i => Finset.card_le_card (sub i)) ordered (cap.subset (Finset.coe_subset.mpr union_sub)) (by
      intro C hC hM
      rw [show 9 * ρ / 8 = Θ + Θ / 17 by dsimp [ρ]; ring]
      exact upper C (hC.trans union_sub) hM)
  let sec := fun i j : Fin 4 => Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B i) (B j)
  have incl : F ⊆ sec 0 1 ∩ sec 2 3 := by
    intro L hL
    obtain ⟨inA, hits⟩ := cover L hL
    have join (i j : Fin 4) (lt : i < j) : L ∈ sec i j := by
      obtain ⟨p, hp, hpL⟩ := hits i
      obtain ⟨q, hq, hqL⟩ := hits j
      have ne : p ≠ q := fun eq => (ordered i j lt p hp q hq).ne (congrArg (fun z : ℝ² => z 0) eq)
      exact Finset.mem_image₂.mpr ⟨p, hp, q, hq, determined_by_two ((memA L).mp inA)
        (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hqL).2 ne⟩
    exact Finset.mem_inter.mpr ⟨join 0 1 (by decide), join 2 3 (by decide)⟩
  exact (not_lt_of_ge (many.trans (Nat.cast_le.mpr (Finset.card_le_card incl)))) few

end OMA.R_Erdos101_erdos_101_R37_H2_R2
