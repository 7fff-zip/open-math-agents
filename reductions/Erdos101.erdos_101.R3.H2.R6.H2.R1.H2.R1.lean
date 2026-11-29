import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1

/-! Four disjoint anchor classes for the four points of a surviving line. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Choose a secant-pair witness at each generated nonanchor. Lines meeting an
anchor cost at most one pair per anchor and point. For a fixed point and one
of its four endpoints, a second point sharing that endpoint lies on one of
at most |B| secants, each containing at most four points. -/
def H1 : Prop :=
  let gen (G : Finset ℝ²) (p : ℝ²) := p ∈ G ∨
    ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ T B G U : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) →
    G ⊆ B → B ⊆ T → U ⊆ T → (∀ p ∈ U, gen G p) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ J ⊆ A, A.card ≤ J.card + 17 * B.card * T.card ∧
        ∃ (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
          (W : AffineSubspace ℝ ℝ² → Fin 4 → Finset ℝ²),
          ∀ L ∈ J, Function.Injective (p L) ∧ L = line[ℝ,p L 0,p L 1] ∧
            Pairwise (fun i j => Disjoint (W L i) (W L j)) ∧
            ∀ i, W L i ⊆ G ∧ (W L i).card ≤ 4 ∧
              p L i ∈ U ∧ p L i ∉ B ∧ p L i ∈ L ∧ gen (W L i) (p L i)

/-- In a uniform four-coloring, any prescribed four disjoint blocks of at
most four anchors each receive their prescribed colors with probability
at least 4 to the power minus sixteen. Average over all colorings. -/
def H2 : Prop :=
  ∀ (J : Finset (AffineSubspace ℝ ℝ²)) (G : Finset ℝ²)
    (W : AffineSubspace ℝ ℝ² → Fin 4 → Finset ℝ²),
    (∀ L ∈ J, Pairwise (fun i j => Disjoint (W L i) (W L j)) ∧
      ∀ i, W L i ⊆ G ∧ (W L i).card ≤ 4) →
    ∃ V : Fin 4 → Finset ℝ², (∀ i, V i ⊆ G) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∃ K ⊆ J, J.card ≤ 4^16 * K.card ∧ ∀ L ∈ K, ∀ i, W L i ⊆ V i

/-- The remaining estimate concerns ordered pairs of nonanchors. Each end
is constructed in its own color class, and the join has two more distinct
points constructed entirely in the third and fourth color classes. -/
def H3 : Prop :=
  let gen (G : Finset ℝ²) (p : ℝ²) := p ∈ G ∨
    ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  let fresh (B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → L ≠ line[ℝ,a,b]
  ∀ s C k : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ C*T.card →
    (∃ F ⊆ B, F.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, gen B p) →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, gen e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧ fresh B e.2) →
    ∃ D ⊆ B, 16*s*(C+1)*D.card ≤ B.card ∧
      ∀ V : Fin 4 → Finset ℝ², (∀ i, V i ⊆ B \ D) →
        Pairwise (fun i j => Disjoint (V i) (V j)) →
        ∀ Q : Finset (ℝ² × ℝ²), (∀ q ∈ Q, fresh B (line[ℝ,q.1,q.2]) ∧
          ∃ p : Fin 4 → ℝ², p 0 = q.1 ∧ p 1 = q.2 ∧ Function.Injective p ∧
            ∀ i, p i ∈ T \ B ∧ p i ∈ line[ℝ,q.1,q.2] ∧ gen (V i) (p i)) →
          k * Q.card < T.card^2

private lemma absorb_collisions {n b C s : ℕ} (budget : b^2 ≤ C*n)
    (large : (68*s)^2*C + 1 ≤ n) : 68*s*b*n ≤ n^2 := by
  have hsquare : (68*s*b)^2 ≤ n^2 := by
    calc
      _ = (68*s)^2*b^2 := by ring
      _ ≤ (68*s)^2*(C*n) := Nat.mul_le_mul_left _ budget
      _ = ((68*s)^2*C)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_two _).symm
  have h : 68*s*b ≤ n := by
    by_contra! hh
    exact (not_lt_of_ge hsquare) (Nat.pow_lt_pow_left hh (by decide))
  simpa [pow_two] using Nat.mul_le_mul_right n h

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1.H2 := by
  classical
  intro clean color sparse s C hs
  obtain ⟨N, cut⟩ := sparse s C (4*s*4^16) hs
  refine ⟨max N ((68*s)^2*C+1), ?_⟩
  intro T B hn cap sub budget dep supported packing
  obtain ⟨D, hD, cost, bound⟩ := cut T B ((le_max_left ..).trans hn)
    cap sub budget dep supported packing
  refine ⟨D, hD, cost, ?_⟩
  intro U _ hUT gen A hA
  obtain ⟨J, hJ, loss, p, W, valid⟩ := clean T B (B \ D) U cap sdiff_subset
    sub hUT gen A (fun L hL => (hA L hL).1)
  obtain ⟨V, hV, apart, K, hK, kept, colored⟩ := color J (B \ D) W
    (fun L hL => ⟨(valid L hL).2.2.1, fun i =>
      ⟨((valid L hL).2.2.2 i).1, ((valid L hL).2.2.2 i).2.1⟩⟩)
  let ends (L : AffineSubspace ℝ ℝ²) := (p L 0, p L 1)
  have join_eq (L) (hL : L ∈ K) : line[ℝ,(ends L).1,(ends L).2] = L :=
    (valid L (hK hL)).2.1.symm
  have inj : Set.InjOn ends (K : Set _) := by
    intro L hL M hM eq
    rw [← join_eq L hL, ← join_eq M hM, eq]
  have few := bound V hV apart (K.image ends) (by
    intro q hq
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hq
    rw [join_eq L hL]
    obtain ⟨pi, _, _, pts⟩ := valid L (hK hL)
    refine ⟨(hA L (hJ (hK hL))).2, p L, rfl, rfl, pi, ?_⟩
    intro i
    obtain ⟨_, _, hp, hb, hl, witness⟩ := pts i
    refine ⟨mem_sdiff.mpr ⟨hUT hp, hb⟩, hl, ?_⟩
    have inc := colored L hL i
    rcases witness with ha | ⟨a,ha,b,hb,c,hc,d,hd,rest⟩
    · exact Or.inl (inc ha)
    · exact Or.inr ⟨a,inc ha,b,inc hb,c,inc hc,d,inc hd,rest⟩)
  rw [card_image_of_injOn inj] at few
  have err := absorb_collisions budget ((le_max_right ..).trans hn)
  nlinarith only [Nat.mul_le_mul_left (4*s) loss, Nat.mul_le_mul_left (4*s) kept, few, err]

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1
