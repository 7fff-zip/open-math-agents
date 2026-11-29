import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1

open scoped Classical

/-- Four-partite clique removal in the pair graph of a linear family of tuples.
Each original tuple supplies an edge-disjoint clique. In the resulting quartic
count one can discard cliques where two sides come from a common tuple:
choosing that tuple fixes at least three coordinates. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (A E : Type) [Fintype A] [Fintype E] (x : E → Fin 4 → A),
      N ≤ Fintype.card A → δ * (Fintype.card A : ℝ) ^ 2 ≤ Fintype.card E →
      (∀ i j, i < j → Function.Injective (fun e => (x e i, x e j))) →
      ∃ Q : Finset (Fin 4 → A), η * (Fintype.card A : ℝ) ^ 4 ≤ Q.card ∧
        ∀ q ∈ Q, ∃ side : Fin 4 → Fin 4 → E,
          (∀ i j, i < j → x (side i j) i = q i ∧ x (side i j) j = q j) ∧
          ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) → side i j ≠ side k l

/-- In a projective point set with at most four points per line, count ordered
quadrangles with six distinct four-point sides. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    N ≤ V.card → (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ Q : Finset (Fin 4 → V),
      (∀ q ∈ Q, Function.Injective q ∧ ∃ s : Fin 4 → Fin 4 → Fin 3 → ℝ,
        (∀ i j, i < j → s i j ≠ 0 ∧ (V.filter (inc (s i j))).card = 4 ∧
          inc (s i j) (q i) ∧ inc (s i j) (q j)) ∧
        ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) → ∀ t : ℝ, s i j ≠ t • s k l) →
      (Q.card : ℝ) < η * (V.card : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1.H2 := by
  classical
  intro count sparse δ hδ
  obtain ⟨η, hη, M, count⟩ := count δ hδ
  obtain ⟨N, sparse⟩ := sparse η hη
  refine ⟨max M N, ?_⟩
  intro V hsize nonzero indep cap P sub disj _ W rich normals _
  by_contra! dense
  let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  have pick (w : W) (i : Fin 4) : ∃ v ∈ P i, inc w v := (rich w w.2).2.2 i
  let x (w : W) (i : Fin 4) : V :=
    ⟨(pick w i).choose, sub i (pick w i).choose_spec.1⟩
  have part (w : W) (i : Fin 4) : (x w i).val ∈ P i := (pick w i).choose_spec.1
  have hit (w : W) (i : Fin 4) : inc w (x w i) := (pick w i).choose_spec.2
  have pairs (i j : Fin 4) (hij : i < j) :
      Function.Injective (fun w : W => (x w i, x w j)) := by
    intro a b hab
    have hi : x a i = x b i := congrArg Prod.fst hab
    have hj : x a j = x b j := congrArg Prod.snd hab
    have hne : (x a i).val ≠ (x a j).val := fun h =>
      Finset.disjoint_left.mp (disj i j hij.ne) (part a i) (h ▸ part a j)
    obtain ⟨t, ht⟩ := R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (nonzero _ (x a j).2) (indep _ (x a i).2 _ (x a j).2 hne) (rich b b.2).1
      (hit a i) (hit a j) (hi ▸ hit b i) (hj ▸ hit b j)
    by_contra h
    exact normals a a.2 b b.2 (fun e => h (Subtype.ext e)) t ht
  obtain ⟨Q, lower, sides⟩ := count V W x (by simpa using (le_max_left M N).trans hsize)
    (by simpa using dense) pairs
  have upper := sparse V ((le_max_right M N).trans hsize) nonzero indep cap Q
  apply (not_lt_of_ge (by simpa using lower)) (upper ?_)
  intro q hq
  obtain ⟨s, ends, diff⟩ := sides q hq
  have belongs (i : Fin 4) : (q i).val ∈ P i := by
    by_cases hi : i < 3
    · rw [← (ends i 3 hi).1]
      exact part _ _
    · have hi' : (0 : Fin 4) < i := by omega
      rw [← (ends 0 i hi').2]
      exact part _ _
  refine ⟨?_, fun i j => (s i j).val, ?_, ?_⟩
  · intro i j heq
    by_contra h
    exact Finset.disjoint_left.mp (disj i j h) (belongs i) (heq ▸ belongs j)
  · intro i j hij
    obtain ⟨hi, hj⟩ := ends i j hij
    exact ⟨(rich _ (s i j).2).1, (rich _ (s i j).2).2.1, hi ▸ hit _ i, hj ▸ hit _ j⟩
  · intro i j k l hij hkl h t
    exact normals _ (s i j).2 _ (s k l).2
      (fun e => diff i j k l hij hkl h (Subtype.ext e)) t

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1
