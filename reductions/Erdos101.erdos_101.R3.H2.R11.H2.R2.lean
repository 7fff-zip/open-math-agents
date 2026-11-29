import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11

/-! A fourth-moment reduction for four-point lines in supported anchor configurations. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2

open EuclideanGeometry
open scoped Classical

/-- In a bipartite graph on two copies of T, count ordered rectangles whose
two left vertices have the same color. Two applications of Cauchy-Schwarz
give the fourth-power lower bound. Repeated vertices cost at most 2 n³. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (f : ℝ² → ℝ²) (D : ℝ² → Finset ℝ²),
    (∀ x ∈ T, f x ∈ B) → (∀ x ∈ T, D x ⊆ T) →
    (∑ x ∈ T, (D x).card) ^ 4 ≤ T.card ^ 4 * B.card *
      (2 * T.card ^ 3 + ∑ yz ∈ T.offDiag, ∑ a ∈ B,
        ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card)

/-- Assign each generated point to an anchor on one of its witnessing
secants. For distinct poles y,z, count ordered pairs of distinct points in
one assigned pencil which see both poles along four-point lines. The desired
scale for their total count is little-o of n⁴ divided by the anchor count. -/
def H2 : Prop :=
  ∀ t C q : ℕ, 0 < t → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    ∀ f : ℝ² → ℝ², (∀ x ∈ T, f x ∈ B ∧
      (f x = x ∨ ∃ b ∈ B, f x ≠ b ∧ x ∈ line[ℝ,f x,b])) →
    let D := fun x : ℝ² => T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)
    t * B.card * (∑ yz ∈ T.offDiag, ∑ a ∈ B,
      ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card) < T.card ^ 4

/-- The colored rectangle estimate holds for arbitrary neighbor sets. -/
lemma rectangle_count : H1 := by
  intro T B f D hf hD
  let P := T ×ˢ T
  let Q := P ×ˢ B
  let F := fun (yz : ℝ² × ℝ²) (a : ℝ²) =>
    T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x
  let k := fun i : (ℝ² × ℝ²) × ℝ² => (F i.1 i.2).card
  have slice (yz : ℝ² × ℝ²) : ∑ a ∈ B, (F yz a).card ≤ T.card := calc
    _ ≤ ∑ a ∈ B, (T.filter fun x => f x = a).card := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx,ha,_,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,ha⟩
    _ = T.card := (Finset.card_eq_sum_card_fiberwise hf).symm
  have kc (yz : ℝ² × ℝ²) (a : ℝ²) : (F yz a).card ≤ T.card :=
    Finset.card_le_card (Finset.filter_subset ..)
  have diagSlice (yz : ℝ² × ℝ²) : (∑ a ∈ B, (F yz a).card ^ 2) ≤ T.card^2 := calc
    _ ≤ ∑ a ∈ B, T.card * (F yz a).card := by
      apply Finset.sum_le_sum
      intro a _
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (kc yz a)
    _ ≤ T.card ^ 2 := by
      rw [← Finset.mul_sum, pow_two]
      exact Nat.mul_le_mul_left _ (slice yz)
  -- Count a point together with two ordered neighbors and its assigned color.
  have mass : (∑ x ∈ T, (D x).card^2) = ∑ i ∈ Q, k i := by
    let r := fun (x : ℝ²) (i : (ℝ² × ℝ²) × ℝ²) =>
      f x = i.2 ∧ i.1.1 ∈ D x ∧ i.1.2 ∈ D x
    have neigh (x : ℝ²) (hx : x ∈ T) :
        Q.bipartiteAbove r x = ((D x ×ˢ D x) ×ˢ {f x}) := by
      ext ⟨⟨y,z⟩,a⟩
      simp only [Q,P,Finset.mem_bipartiteAbove,r,Finset.mem_product,Finset.mem_singleton]
      constructor
      · rintro ⟨_,e,hy,hz⟩
        exact ⟨⟨hy,hz⟩,e.symm⟩
      · rintro ⟨⟨hy,hz⟩,rfl⟩
        exact ⟨⟨⟨hD x hx hy,hD x hx hz⟩,hf x hx⟩,rfl,hy,hz⟩
    calc
      _ = ∑ x ∈ T, (Q.bipartiteAbove r x).card := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [neigh x hx, pow_two]
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have first : (∑ x ∈ T, (D x).card)^2 ≤ T.card * ∑ i ∈ Q, k i := by
    rw [← mass]
    exact sq_sum_le_card_mul_sum_sq
  have second : (∑ i ∈ Q, k i)^2 ≤ Q.card * ∑ i ∈ Q, (k i)^2 :=
    sq_sum_le_card_mul_sum_sq
  -- Repeated right vertices and repeated left vertices each cost at most n³.
  have diag : (∑ yz ∈ T.diag, ∑ a ∈ B, (F yz a).card^2) ≤ T.card^3 := calc
    _ ≤ ∑ _yz ∈ T.diag, T.card^2 := Finset.sum_le_sum fun yz _ => diagSlice yz
    _ = _ := by simp [pow_succ, Nat.mul_comm]
  have repeats : (∑ yz ∈ T.offDiag, ∑ a ∈ B, (F yz a).card) ≤ T.card^3 := calc
    _ ≤ ∑ _yz ∈ T.offDiag, T.card := Finset.sum_le_sum fun yz _ => slice yz
    _ ≤ T.card^3 := by
      simp only [Finset.sum_const, smul_eq_mul, Finset.offDiag_card]
      calc
        _ ≤ T.card*T.card*T.card := Nat.mul_le_mul_right _ (Nat.sub_le ..)
        _ = _ := by ring
  have split (yz : ℝ² × ℝ²) (a : ℝ²) :
      (F yz a).card^2 = (F yz a).card + (F yz a).offDiag.card := by
    rw [Finset.offDiag_card, pow_two]
    have h := Nat.le_mul_self (F yz a).card
    omega
  have energy : (∑ i ∈ Q, (k i)^2) ≤ 2*T.card^3 +
      ∑ yz ∈ T.offDiag, ∑ a ∈ B, (F yz a).offDiag.card := by
    rw [Finset.sum_product]
    change (∑ yz ∈ T ×ˢ T, ∑ a ∈ B, (F yz a).card^2) ≤ _
    rw [← Finset.diag_union_offDiag, Finset.sum_union T.disjoint_diag_offDiag]
    have off : (∑ yz ∈ T.offDiag, ∑ a ∈ B, (F yz a).card^2) =
        (∑ yz ∈ T.offDiag, ∑ a ∈ B, (F yz a).card) +
        ∑ yz ∈ T.offDiag, ∑ a ∈ B, (F yz a).offDiag.card := by
      simp only [split, Finset.sum_add_distrib]
    omega
  calc
    _ = ((∑ x ∈ T, (D x).card)^2)^2 := by ring
    _ ≤ (T.card * ∑ i ∈ Q, k i)^2 := Nat.pow_le_pow_left first 2
    _ ≤ T.card^2 * (Q.card * ∑ i ∈ Q, (k i)^2) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ second
    _ = (T.card^4 * B.card) * ∑ i ∈ Q, (k i)^2 := by
      simp only [Q,P,Finset.card_product]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ energy

private lemma line_count (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
    ∑ x ∈ T, (T.filter fun y => x ≠ y ∧
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)).card := by
  let D := fun x : ℝ² => T.filter fun y => x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)
  let A := (T.sigma D).image fun e => line[ℝ,e.1,e.2]
  have incl : linesWithPointsFor 4 (T : Set ℝ²) ⊆ (A : Set _) := by
    intro L hL
    obtain ⟨x,hx,y,hy,hxy,he⟩ := hL.1
    apply Finset.mem_image.mpr
    exact ⟨⟨x,y⟩,Finset.mem_sigma.mpr ⟨hx,Finset.mem_filter.mpr
      ⟨hy,hxy,he.symm ▸ hL⟩⟩,he⟩
  calc
    _ ≤ (A : Set _).ncard := Set.ncard_le_ncard incl A.finite_toSet
    _ = A.card := Set.ncard_coe_finset _
    _ ≤ (T.sigma D).card := Finset.card_image_le
    _ = _ := Finset.card_sigma _ _

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11.H2 := by
  intro rectangles sparse s C q hs
  let u := s ^ 4
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨M, bound⟩ := sparse (2*u) C q (by omega)
  refine ⟨max M ((4*u)^2*C + 1), ?_⟩
  intro T B size cap sub budget gen supp
  let D := fun x : ℝ² => T.filter fun y => x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)
  have chooseAnchor (x : ℝ²) (hx : x ∈ T) : ∃ a ∈ B,
      a = x ∨ ∃ b ∈ B, a ≠ b ∧ x ∈ line[ℝ,a,b] := by
    rcases gen x hx with ha | ⟨a,ha,b,hb,c,_,d,_,hab,_,_,hp,_⟩
    · exact ⟨x,ha,Or.inl rfl⟩
    · exact ⟨a,ha,Or.inr ⟨b,hb,hab,hp⟩⟩
  let f := fun x => if hx : x ∈ T then (chooseAnchor x hx).choose else x
  have hf (x : ℝ²) (hx : x ∈ T) : f x ∈ B ∧
      (f x = x ∨ ∃ b ∈ B, f x ≠ b ∧ x ∈ line[ℝ,f x,b]) := by
    simpa only [f, dif_pos hx] using (chooseAnchor x hx).choose_spec
  let R := ∑ yz ∈ T.offDiag, ∑ a ∈ B,
    ((T.filter fun x => f x = a ∧ yz.1 ∈ D x ∧ yz.2 ∈ D x).offDiag).card
  have small : 2*u*B.card*R < T.card^4 :=
    bound T B (by omega) cap sub budget gen supp f hf
  have lower : (∑ x ∈ T, (D x).card)^4 ≤ T.card^4*B.card*(2*T.card^3 + R) :=
    rectangles T B f D (fun x hx => (hf x hx).1) (fun _ _ => Finset.filter_subset ..)
  have anchorBound : 4*u*B.card ≤ T.card := by
    have sq : (4*u*B.card)^2 ≤ T.card^2 := calc
      _ = (4*u)^2 * B.card^2 := by ring
      _ ≤ (4*u)^2 * (C*T.card) := Nat.mul_le_mul_left _ budget
      _ = ((4*u)^2*C)*T.card := by ring
      _ ≤ T.card*T.card := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    nlinarith only [sq]
  by_contra! dense
  have edge : T.card^2 ≤ s * (∑ x ∈ T, (D x).card) :=
    dense.trans (Nat.mul_le_mul_left s (line_count T))
  have scaled := Nat.pow_le_pow_left edge 4
  rw [mul_pow] at scaled
  change (T.card^2)^4 ≤ u * (∑ x ∈ T, (D x).card)^4 at scaled
  have cancel : T.card^4 ≤ u*B.card*(2*T.card^3+R) := by
    have ht : 0 < T.card := by omega
    apply Nat.le_of_mul_le_mul_left (c := T.card^4) _ (pow_pos ht _)
    calc
      T.card^4*T.card^4 = (T.card^2)^4 := by ring
      _ ≤ _ := scaled.trans (Nat.mul_le_mul_left u lower)
      _ = _ := by ring
  have diagCost := Nat.mul_le_mul_right (T.card^3) anchorBound
  nlinarith only [cancel, small, diagCost]

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R2
