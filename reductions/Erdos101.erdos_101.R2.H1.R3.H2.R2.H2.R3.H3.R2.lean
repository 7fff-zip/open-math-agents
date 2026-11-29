import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R2 of step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3
-- Credit: @jannces
--
-- The gain a x z * d x y / b y z of a closed triangle (x, y, z) with witnesses
-- (x, y, w), (x, w', z), (w'', y, z) is the Menelaus product a₂ (1 - a₁) / (a₁ (1 - a₃))
-- of the triangle x y z with w on xy, w' on xz, w'' on yz.
-- main settles outright: collinear x, y, z (the line injectivity forces the triples to agree,
-- gain 1), and, via the Menelaus lemma H2, collinear w, w', w'' (gain -1).
-- H1 is the residue: boundedly many Menelaus products on the generic triangles.

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2

def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
  ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ x y z w w' w'' : S,
  (x, y, w) ∈ T → (x, w', z) ∈ T → (w'', y, z) ∈ T →
  ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²) →
  ¬ Collinear ℝ ({(w : ℝ²), (w' : ℝ²), (w'' : ℝ²)} : Set ℝ²) →
  ∀ a₁ a₂ a₃ : ℝ, (w : ℝ²) = a₁ • (x : ℝ²) + (1 - a₁) • (y : ℝ²) →
  (z : ℝ²) = a₂ • (x : ℝ²) + (1 - a₂) • (w' : ℝ²) →
  (z : ℝ²) = a₃ • (w'' : ℝ²) + (1 - a₃) • (y : ℝ²) →
  a₂ * (1 - a₁) / (a₁ * (1 - a₃)) ∈ K

def H2 : Prop :=
  ∀ x y z w w' w'' : ℝ², ¬ Collinear ℝ ({x, y, z} : Set ℝ²) →
  Collinear ℝ ({w, w', w''} : Set ℝ²) →
  ∀ a₁ a₂ a₃ : ℝ, w = a₁ • x + (1 - a₁) • y → z = a₂ • x + (1 - a₂) • w' →
  z = a₃ • w'' + (1 - a₃) • y → a₁ ≠ 0 → a₃ ≠ 1 →
  a₂ * (1 - a₁) / (a₁ * (1 - a₃)) = -1

lemma comb_mem_line {p q r : ℝ²} {α β : ℝ} (h : α + β = 1) (hr : α • p + β • q = r) :
    r ∈ line[ℝ, p, q] := by
  have : r = AffineMap.lineMap p q β := by
    rw [AffineMap.lineMap_apply_module, ← hr]
    congr 1; congr 1; linarith
  rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma comb_mem_line' {p q r : ℝ²} {α β : ℝ} (h : α + β = 1) (hβ : β ≠ 0)
    (hr : α • p + β • q = r) : q ∈ line[ℝ, p, r] := by
  apply comb_mem_line (α := -α/β) (β := 1/β)
  · field_simp; linarith
  · rw [← hr, smul_add, smul_smul, smul_smul]
    have : 1 / β * β = 1 := by field_simp
    rw [this, one_smul, ← add_assoc, ← add_smul]
    have : -α / β + 1 / β * α = 0 := by field_simp; ring
    rw [this, zero_smul, zero_add]

lemma line_eq_aux {x y z w : ℝ²} (hcol : Collinear ℝ ({x, y, z} : Set ℝ²)) (hxy : x ≠ y)
    (hxz : x ≠ z) {α β : ℝ} (h : α + β = 1) (hβ : β ≠ 0) (hr : α • x + β • w = z) :
    line[ℝ, x, y] = line[ℝ, x, w] := by
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
    have h1 : y ∈ line[ℝ, x, z] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxz
    have h2 : line[ℝ, x, z] ≤ line[ℝ, x, w] :=
      affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _) (comb_mem_line h hr)
    exact h2 h1
  · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
    have h1 : z ∈ line[ℝ, x, y] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    have h2 : line[ℝ, x, z] ≤ line[ℝ, x, y] :=
      affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _) h1
    exact h2 (comb_mem_line' h hβ hr)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2 _ _ η₀ hη₀
  obtain ⟨k, η, hη, N, hN⟩ := h1 η₀ hη₀
  refine ⟨k + 2, η, hη, N, ?_⟩
  intro S hS hnc T₁ hED hcard hinj hT₁ hc hdeg a b d habd
  obtain ⟨T, hTsub, hTcard, K, hK, hKmem⟩ := hN S hS hnc T₁ hED hcard hinj hT₁ hc hdeg
  have hinjv : Set.InjOn (Units.val : ℝˣ → ℝ) (Units.val ⁻¹' (K : Set ℝ)) :=
    fun u _ v _ huv => Units.ext huv
  refine ⟨T, hTsub, hTcard, insert 1 (insert (-1) (K.preimage Units.val hinjv)), ?_, ?_⟩
  · have hp : (K.preimage Units.val hinjv).card ≤ K.card := by
      apply Finset.card_le_card_of_injOn Units.val
      · intro u hu; simpa using hu
      · intro u _ v _ huv; exact Units.ext huv
    calc _ ≤ (insert (-1) (K.preimage Units.val hinjv)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (K.preimage Units.val hinjv).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ k + 2 := by omega
  · rintro x y z ⟨w, hw⟩ ⟨w', hw'⟩ ⟨w'', hw''⟩
    have e1 := habd _ (hTsub hw)
    have e2 := habd _ (hTsub hw')
    have e3 := habd _ (hTsub hw'')
    have f1 := hT₁ _ (hTsub hw)
    have f2 := hT₁ _ (hTsub hw')
    simp only at e1 e2 e3 f1 f2
    have hval : ((a x z * d x y / b y z : ℝˣ) : ℝ) =
        (a x z : ℝ) * (1 - (a x w : ℝ)) / ((a x w : ℝ) * (1 - (a w'' z : ℝ))) := by
      rw [Units.val_div_eq_div_val, Units.val_mul, e1.2.2, Units.val_div_eq_div_val]
      have h1 : (b y w : ℝ) = 1 - a x w := by linarith [e1.1]
      have h3 : (b y z : ℝ) = 1 - a w'' z := by linarith [e3.1]
      rw [h1, h3, mul_div_assoc', div_div]
    by_cases hcol : Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²)
    · have hxy : (x : ℝ²) ≠ y := fun h => f1.1 (Subtype.ext h)
      have hxz : (x : ℝ²) ≠ z := fun h => f2.2.1 (Subtype.ext h)
      have hl := line_eq_aux hcol hxy hxz e2.1 (b w' z).ne_zero e2.2.1
      have heq := hinj (hTsub hw) (hTsub hw') hl
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl, rfl⟩ := heq
      have : a x w * d x y / b y w = 1 := by
        rw [e1.2.2, mul_div_cancel]; exact div_self' _
      rw [this]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hw1 : (w : ℝ²) = (a x w : ℝ) • (x : ℝ²) + (1 - (a x w : ℝ)) • (y : ℝ²) := by
        rw [← e1.2.1]; congr 2; linarith [e1.1]
      have hw2 : (z : ℝ²) = (a x z : ℝ) • (x : ℝ²) + (1 - (a x z : ℝ)) • (w' : ℝ²) := by
        rw [← e2.2.1]; congr 2; linarith [e2.1]
      have hw3 : (z : ℝ²) = (a w'' z : ℝ) • (w'' : ℝ²) + (1 - (a w'' z : ℝ)) • (y : ℝ²) := by
        rw [← e3.2.1]; congr 2; linarith [e3.1]
      have ha3 : (a w'' z : ℝ) ≠ 1 := by
        intro h; apply (b y z).ne_zero; linarith [e3.1]
      by_cases hcol2 : Collinear ℝ ({(w : ℝ²), (w' : ℝ²), (w'' : ℝ²)} : Set ℝ²)
      · have := h2 _ _ _ _ _ _ hcol hcol2 _ _ _ hw1 hw2 hw3 (a x w).ne_zero ha3
        have hu : a x z * d x y / b y z = -1 := by
          apply Units.ext; rw [hval, this]; simp
        rw [hu]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_preimage, hval]
        exact hKmem x y z w w' w'' hw hw' hw'' hcol hcol2 _ _ _ hw1 hw2 hw3

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2
