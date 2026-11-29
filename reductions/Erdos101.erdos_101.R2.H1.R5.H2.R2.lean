import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5

/-! Reduce exact logarithmic concentration to a sparse set of exceptional
pairs of records and the finite graph independence bound. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- At a common left endpoint, mark a pair of records if it participates in a
mixed triangle whose ratio misses the chosen finite set. Only a linear budget
of marked pairs in the retained family is required. The ratio uses horizontal
coordinates alone. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k D : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : Finset (S × S × S), ExplicitDisjoint F → δ * (S.card : ℝ)^2 ≤ F.card →
      (F : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ F, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      let t (x y z : S) := ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
      ∃ U : Finset (S × S × S), U ⊆ F ∧ ρ * (S.card : ℝ)^2 ≤ U.card ∧
        ∃ K : Finset ℝ, K.card ≤ k ∧ ∃ B : Finset ((S × S × S) × (S × S × S)),
          B.card ≤ D * U.card ∧ ∀ x y z u v w : S,
            (x,y,u) ∈ U → (x,v,z) ∈ U → (w,y,z) ∈ U → u ≠ z →
            (1 - t x v z) * (t x y u / (1 - t x y u)) / t w y z ∉ K →
            ((x,y,u),(x,v,z)) ∈ B

/-- The average-degree independence bound for a finite set of forbidden
ordered pairs. Loops have no bearing on independence. -/
def H2 : Prop :=
  ∀ (V : Type) (U : Finset V) (B : Finset (V × V)) (D : ℕ),
    B.card ≤ D * U.card →
    ∃ T : Finset V, T ⊆ U ∧ U.card ≤ (2 * D + 1) * T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x,y) ∉ B

lemma weights_from_horizontal {x y z : ℝ²} {a b : ℝ}
    (hx : x 0 < z 0) (hy : z 0 < y 0) (hs : a + b = 1) (hv : a • x + b • y = z) :
    let t := (z 0 - x 0) / (y 0 - x 0)
    a = 1 - t ∧ b = t ∧ z ∈ line[ℝ, x, y] := by
  dsimp only
  have he := congrArg (fun p : ℝ² => p 0) hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he
  have hb : b = (z 0 - x 0) / (y 0 - x 0) := by
    apply (eq_div_iff (by linarith : y 0 - x 0 ≠ 0)).2
    linear_combination he - x 0 * hs
  refine ⟨by linarith, hb, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨b, ?_⟩⟩
  rw [← hv]
  ext i
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  linear_combination -(x i) * hs

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5.H2 := by
  intro geometry independent δ hδ
  obtain ⟨k,D,ρ,hρ,N,hg⟩ := geometry δ hδ
  let c : ℝ := ((2 * D + 1 : ℕ) : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨k + 1, ρ / c, div_pos hρ hc, N, ?_⟩
  intro S hN hcap F hdis hdense hinj hord a b d hpos habd
  let t (x y z : S) := ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
  have coeff (x y z : S) (h : (x,y,z) ∈ F) :
      (a x z : ℝ) = 1 - t x y z ∧ (b y z : ℝ) = t x y z ∧
      (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] :=
    weights_from_horizontal (hord _ h).1 (hord _ h).2.1 (habd _ h).1 (habd _ h).2.1
  obtain ⟨U,hUF,hU,K,hK,B,hB,hmark⟩ := hg S hN hcap F hdis hdense hinj
    (fun e he => ⟨(hord e he).1, (hord e he).2.1, (coeff _ _ _ he).2.2, (hord e he).2.2⟩)
  obtain ⟨T,hTU,hT,hfree⟩ := independent _ U B D hB
  have hcount : (U.card : ℝ) ≤ c * T.card := by
    dsimp only [c]
    exact_mod_cast hT
  refine ⟨T, hTU.trans hUF, ?_, insert 0 (K.image Real.log), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (T.card : ℝ)]
    exact hU.trans hcount
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans hK) 1)
  intro x y z ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
  have huF := hUF (hTU hu)
  have hratio : (d x y : ℝ) = (b y u : ℝ) / (a x u : ℝ) := by
    rw [(habd _ huF).2.2, Units.val_div_eq_div_val]
  have hlog : Real.log ((a x z : ℝ) * (d x y : ℝ) / (b y z : ℝ)) =
      Real.log (a x z : ℝ) + Real.log (d x y : ℝ) - Real.log (b y z : ℝ) := by
    rw [Real.log_div (mul_ne_zero (a x z).ne_zero (d x y).ne_zero) (b y z).ne_zero,
      Real.log_mul (a x z).ne_zero (d x y).ne_zero]
  rw [← hlog]
  by_cases he : u = z
  · subst u
    rw [hratio, mul_div_cancel₀ _ (a x z).ne_zero, div_self (b y z).ne_zero, Real.log_one]
    exact Finset.mem_insert_self ..
  · have hne : (x,y,u) ≠ (x,v,z) := fun h => he (congrArg (fun e : S × S × S => e.2.2) h)
    have hmem : (1 - t x v z) * (t x y u / (1 - t x y u)) / t w y z ∈ K := by
      by_contra hout
      exact hfree _ hu _ hv hne (hmark x y z u v w (hTU hu) (hTU hv) (hTU hw) he hout)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    rw [hratio, (coeff _ _ _ (hUF (hTU hv))).1, (coeff _ _ _ huF).2.1,
      (coeff _ _ _ huF).1, (coeff _ _ _ (hUF (hTU hw))).2.1]
    exact hmem

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R2
