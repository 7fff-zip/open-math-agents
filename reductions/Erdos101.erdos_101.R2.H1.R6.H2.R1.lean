import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6

/-!
Each exceptional mixed triangle gives an edge between the marked lines
supplying its first two pairs. An independent set of lines eliminates every
such exception involving distinct lines. If the two lines coincide, the
barycentric identity already gives ratio one.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

/-- Count exceptional mixed triangles. The allowance is linear in the number
of marked lines, with a constant depending only on the density parameter. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ k C : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
    ∀ (S B : Finset ℝ²) (D : ℕ),
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    let deg := fun p : ℝ² => (L ∩ {l : AffineSubspace ℝ ℝ² | p ∈ l}).ncard
    N ≤ S.card → B ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ B.card → η * (S.card : ℝ) ^ 2 ≤ L.ncard →
    η * S.card ≤ D → 3 * D ≤ S.card → (∀ p ∈ S, η * S.card ≤ deg p) →
    (∀ p ∈ B, D ≤ deg p ∧ deg p < 2 * D) →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ σ * (S.card : ℝ) ^ 2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ L) ∧
      ∃ a b d : S → S → ℝˣ,
        (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
          (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
          d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
        ∃ (K : Finset ℝˣ) (F : Finset (S × S × S)), K.card ≤ k ∧ F.card ≤ C * T.card ∧
          ∀ x y z, (∃ w, (x, y, w) ∈ T) → (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) →
            a x z * d x y / b y z ∈ K ∨ (x, y, z) ∈ F

/-- A directed graph with a linear edge count admits an independent set of
positive density. Loops can be discarded and edges can have either orientation. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ (V : Type) (T : Finset V) (E : Finset (V × V)),
    E.card ≤ C * T.card → ∃ U ⊆ T, θ * T.card ≤ U.card ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (u, v) ∉ E

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6.H2 := by
  intro count independent η hη
  by_cases hsmall : η < 1 / 12
  · obtain ⟨k, C, σ, hσ, N, hN⟩ := count η hη hsmall
    obtain ⟨θ, hθ, thin⟩ := independent C
    refine ⟨k + 1, θ * σ, mul_pos hθ hσ, N, ?_⟩
    intro S B D hn hBS h5 hB hL _ hD h3 hmin hreg
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    let pencil := fun p : ℝ² => L ∩ {l : AffineSubspace ℝ ℝ² | p ∈ l}
    have hfin (p : ℝ²) : (pencil p).Finite :=
      (R_Erdos101_erdos_101_R2_H1_R6.four_lines_finite S).subset Set.inter_subset_left
    have hmin' (p : ℝ²) (hp : p ∈ S) : η * S.card ≤ (pencil p).ncard := by
      obtain ⟨A, ha, hA⟩ := hmin p hp
      have hsub : (A : Set (AffineSubspace ℝ ℝ²)) ⊆ pencil p :=
        fun l hl => ⟨(hA l hl).2, (hA l hl).1⟩
      have hh := Set.ncard_le_ncard hsub (hfin p)
      rw [Set.ncard_coe_finset] at hh
      exact ha.trans (by exact_mod_cast hh)
    have hreg' (p : ℝ²) (hp : p ∈ B) : D ≤ (pencil p).ncard ∧ (pencil p).ncard < 2 * D := by
      obtain ⟨A, hA, hlo, hhi⟩ := hreg p hp
      have heq : pencil p = (A : Set (AffineSubspace ℝ ℝ²)) := by
        ext l
        exact and_comm.trans (hA l).symm
      simpa only [heq, Set.ncard_coe_finset] using And.intro hlo hhi
    obtain ⟨T, hd, hsize, hinj, hline, a, b, d, hw, K, F, hk, hF, cover⟩ :=
      hN S B D hn hBS h5 hB hL hD h3 hmin' hreg'
    -- Each exceptional triangle forbids just one pair of marked lines.
    let Z (x y : S) := if h : ∃ z, (x, y, z) ∈ T then h.choose else x
    let Y (x z : S) := if h : ∃ y, (x, y, z) ∈ T then h.choose else x
    have hZ {x y z : S} (h : (x, y, z) ∈ T) : Z x y = z := by
      have hex : ∃ w, (x, y, w) ∈ T := ⟨z, h⟩
      simpa only [Z, dif_pos hex] using hd.inj₂ hex.choose_spec h
    have hY {x y z : S} (h : (x, y, z) ∈ T) : Y x z = y := by
      have hex : ∃ w, (x, w, z) ∈ T := ⟨y, h⟩
      simpa only [Y, dif_pos hex] using hd.inj₁ hex.choose_spec h
    let pair := fun e : S × S × S =>
      ((e.1, e.2.1, Z e.1 e.2.1), (e.1, Y e.1 e.2.2, e.2.2))
    obtain ⟨U, hUT, hU, hfree⟩ := thin _ T (F.image pair) (Finset.card_image_le.trans hF)
    have hdisj : ExplicitDisjoint U :=
      ⟨fun _ _ _ _ h j => hd.inj₀ (hUT h) (hUT j), fun _ _ _ _ h j => hd.inj₁ (hUT h) (hUT j),
       fun _ _ _ _ h j => hd.inj₂ (hUT h) (hUT j)⟩
    refine ⟨U, hdisj, ?_, hinj.mono (Finset.coe_subset.mpr hUT), fun e he => hline e (hUT he),
      a, b, d, fun e he => hw e (hUT he), insert 1 K, (Finset.card_insert_le ..).trans (by omega), ?_⟩
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize hθ.le).trans hU
    · intro x y z ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩
      rcases cover x y z ⟨s, hUT hs⟩ ⟨t, hUT ht⟩ ⟨u, hUT hu⟩ with h | h
      · exact Finset.mem_insert_of_mem h
      · by_cases heq : (x, y, s) = (x, t, z)
        · have hsz : s = z := congrArg (fun e : S × S × S => e.2.2) heq
          subst s
          have hratio := (hw (x, y, z) (hUT hs)).2.2
          apply Finset.mem_insert.mpr (Or.inl ?_)
          simp [hratio, div_eq_mul_inv]
        · apply False.elim (hfree _ hs _ ht heq ?_)
          exact Finset.mem_image.mpr ⟨(x, y, z), h, by simp [pair, hZ (hUT hs), hY (hUT ht)]⟩
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S B D hn _ _ _ hL hcap
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast hn
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hcap' : (12 : ℝ) * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        S.card * ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hcap
    rw [hsub] at hcap'
    have hlow := mul_le_mul_of_nonneg_right (le_of_not_gt hsmall) (sq_nonneg (S.card : ℝ))
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1
