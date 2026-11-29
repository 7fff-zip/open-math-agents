import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8

/-! Encode each colored line by the first anchor pair at each of its first two
role points. Each pair spans a line containing at most four candidate points,
so the resulting four-coordinate relation loses a factor of at most sixteen. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R8

/-- Four successive common-neighborhood counts in a dense four-partite relation
give positive density of labelled boxes with two different entries per part. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k m : ℕ, 0 < k ∧ ∀ B : Finset ℝ², m ≤ B.card →
    ∀ E : Finset (Fin 4 → ℝ²), (∀ e ∈ E, ∀ i, e i ∈ B) →
    B.card ^ 4 ≤ d * E.card →
    ∃ F : Finset (Fin 4 → Fin 2 → ℝ²), B.card ^ 8 ≤ k * F.card ∧
      ∀ f ∈ F, (∀ i, Function.Injective (f i)) ∧
        ∀ v : Fin 4 → Fin 2, (fun i => f i (v i)) ∈ E

/-- Count anchor boxes whose sixteen transversals extend to colored four-point
lines. Each transversal prescribes the first secant at each of the first two
points. The remaining secants and the two other points may vary by transversal. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ m : ℕ, ∀ T B : Finset ℝ², m ≤ B.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16, ∀ F : Finset (Fin 4 → Fin 2 → ℝ²),
    (∀ f ∈ F, (∀ i, Function.Injective (f i)) ∧ ∀ v : Fin 4 → Fin 2,
      ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²), (∀ a ∈ B, a ∉ L) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
          ∀ i j h, W p i ≠ W p j → W q h ∉ line[ℝ, W p i, W p j]) ∧
        ∃ p : Fin 4 → ℝ², Function.Injective p ∧
          (∀ i, p i ∈ T \ B ∧ p i ∈ L) ∧
          (∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) ∧
          ![W (p 0) 0, W (p 0) 1, W (p 1) 0, W (p 1) 1] = fun i => f i (v i)) →
    k * F.card < B.card ^ 8

lemma anchor_count {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, p ∈ line[ℝ, a, b]) :
    T.card ≤ B.card + 4 * B.card ^ 2 := by
  let hits := fun ab : ℝ² × ℝ² => T.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])
  have sub : T ⊆ B ∪ (B ×ˢ B).biUnion hits := by
    intro p hp
    by_cases hb : p ∈ B
    · exact Finset.mem_union_left _ hb
    · obtain ⟨a, ha, b, hb, h⟩ := gen p (Finset.mem_sdiff.mpr ⟨hp, hb⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, Finset.mem_filter.mpr ⟨hp,h⟩⟩)
  have bound : ((B ×ˢ B).biUnion hits).card ≤ (B ×ˢ B).card * 4 := by
    apply Finset.card_biUnion_le_card_mul
    intro ab _
    exact line_cap_four cap ab.1 ab.2
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product] at bound
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8.H2 := by
  intro boxes sparse s hs
  obtain ⟨k, m, hk, count⟩ := boxes (144 * s) (by positivity)
  obtain ⟨r, exclude⟩ := sparse k hk
  let M := max m r
  refine ⟨M + 4 * M ^ 2 + 1, ?_⟩
  intro T B hN cap sub cheap W gen c A good
  have size := anchor_count cap (B := B) (fun p hp =>
    ⟨W p 0, (gen p hp).1 0, W p 1, (gen p hp).1 1, (gen p hp).2.2.2.2.1⟩)
  have hM : M ≤ B.card := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  choose p inj mem role using fun l : ↥A => (good l l.2).2.2.2
  let code (l : ↥A) : Fin 4 → ℝ² :=
    ![W (p l 0) 0, W (p l 0) 1, W (p l 1) 0, W (p l 1) 1]
  let E := Finset.univ.image code
  have entries : ∀ e ∈ E, ∀ i, e i ∈ B := by
    intro e he i
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
    fin_cases i <;> first | exact (gen _ (mem l 0).1).1 _ | exact (gen _ (mem l 1).1).1 _
  let pts (a b : ℝ²) := T.filter (fun x => x ∈ line[ℝ, a, b])
  let hits (e : Fin 4 → ℝ²) := ((pts (e 0) (e 1)) ×ˢ (pts (e 2) (e 3))).image
    (fun xy => line[ℝ, xy.1, xy.2])
  have cover : A ⊆ E.biUnion hits := by
    intro L hL
    let l : ↥A := ⟨L,hL⟩
    refine Finset.mem_biUnion.mpr ⟨code l, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨(p l 0, p l 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (mem l 0).1).1,
        (gen _ (mem l 0).1).2.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (mem l 1).1).1,
        (gen _ (mem l 1).1).2.2.2.2.1⟩
    · exact line_through (good L hL).1 (mem l 0).2 (mem l 1).2
        (fun he => (by decide : (0 : Fin 4) ≠ 1) (inj l he))
  have mult : A.card ≤ E.card * 16 := by
    apply (Finset.card_le_card cover).trans
    apply Finset.card_biUnion_le_card_mul
    intro e _
    apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (line_cap_four cap _ _) (line_cap_four cap _ _)
  by_contra! dense
  have sq := Nat.pow_le_pow_left cheap 2
  have hd : B.card ^ 4 ≤ (144 * s) * E.card := by
    nlinarith only [sq, dense, Nat.mul_le_mul_left s mult]
  obtain ⟨F, large, allF⟩ := count B ((le_max_left _ _).trans hM) E entries hd
  apply (exclude T B ((le_max_right _ _).trans hM) cap sub cheap W gen c F ?_).not_ge large
  intro f hf
  refine ⟨(allF f hf).1, fun v => ?_⟩
  obtain ⟨l, _, he⟩ := Finset.mem_image.mp ((allF f hf).2 v)
  have h := good l l.2
  exact ⟨l, h.1, h.2.1, h.2.2.1, p l, inj l, mem l, role l, he⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3
