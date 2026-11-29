import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

-- Peeling low-degree vertices in the three coordinate classes costs at most
-- three times the number of vertices times the deletion threshold.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (δ : ℝ) (E : Finset (V × V × V)),
    0 < δ → δ * (Fintype.card V : ℝ)^2 ≤ E.card →
    ∃ U ⊆ E, δ / 2 * (Fintype.card V : ℝ)^2 ≤ U.card ∧
      ∀ e ∈ U, ∀ p ∈ ([Prod.fst, fun t => t.2.1, fun t => t.2.2] : List ((V × V × V) → V)),
        δ / 6 * Fintype.card V ≤ ((U.filter fun t => p t = p e).card : ℝ)

-- The geometric problem on a core with linear minimum degree. Each
-- transversal triangle uses three independently witnessed division ratios.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ U : Finset (S × S × S), δ / 2 * (S.card : ℝ)^2 ≤ U.card →
    (∀ e ∈ U, ∀ p ∈ ([Prod.fst, fun t => t.2.1, fun t => t.2.2] : List ((S × S × S) → S)),
      δ / 6 * S.card ≤ ((U.filter fun t => p t = p e).card : ℝ)) →
    (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ U, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0) →
    let r := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
    ∃ T ⊆ U, η * (S.card : ℝ)^2 ≤ T.card ∧ ∃ K : Finset ℝ, K.card ≤ k ∧
      ∀ x y z u v w : S, (x,y,u) ∈ T → (x,v,z) ∈ T → (w,y,z) ∈ T →
        (1 - r x v z) * (r x y u / (1 - r x y u)) / r w y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5.H2 := by
  intro prune geom δ hδ
  obtain ⟨k, η, hη, N, hg⟩ := geom δ hδ
  refine ⟨k, η, hη, N, ?_⟩
  intro S hn hnc E _ hsize hi ho a b d hp hw
  obtain ⟨U, hU, hcard, hdeg⟩ := prune S δ E hδ (by simpa using hsize)
  have lineMem (e) (he : e ∈ U) : (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    obtain ⟨hs, hc, _⟩ := hw e (hU he)
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(b e.2.1 e.2.2 : ℝ), ?_⟩
    rw [← hc]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    linear_combination -((e.1 : ℝ²) i) * hs
  obtain ⟨T, hT, hTc, K, hK, hcross⟩ := hg S hn hnc U (by simpa using hcard)
    (by simpa using hdeg) (hi.mono (fun _ he => hU he))
    (fun e he => ⟨lineMem e he, (ho e (hU he)).2.2, (ho e (hU he)).1, (ho e (hU he)).2.1⟩)
  let r := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
  have weights (x y z : S) (he : (x,y,z) ∈ T) :
      (a x z : ℝ) = 1 - r x y z ∧ (b y z : ℝ) = r x y z ∧
      (d x y : ℝ) = r x y z / (1 - r x y z) := by
    have hm := hU (hT he)
    obtain ⟨hs, hc, hd⟩ := hw (x,y,z) hm
    have h0 := congrArg (fun p : ℝ² => p 0) hc
    change (a x z : ℝ) * (x : ℝ²) 0 + (b y z : ℝ) * (y : ℝ²) 0 = (z : ℝ²) 0 at h0
    have ord := ho (x,y,z) hm
    have hb : (b y z : ℝ) = r x y z := by
      apply (eq_div_iff (sub_ne_zero.mpr (lt_trans ord.1 ord.2.1).ne')).2
      change (a x z : ℝ) + (b y z : ℝ) = 1 at hs
      linear_combination h0 - (x : ℝ²) 0 * hs
    have ha : (a x z : ℝ) = 1 - r x y z := by rw [← hb]; exact eq_sub_of_add_eq hs
    refine ⟨ha, hb, ?_⟩
    change d x y = b y z / a x z at hd
    rw [hd, Units.val_div_eq_div_val, ha, hb]
  refine ⟨T, hT.trans hU, hTc, K.image Real.log, Finset.card_image_le.trans hK, ?_⟩
  rintro x y z ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw'⟩
  have hm := hcross x y z u v w hu hv hw'
  have hmem : (a x z : ℝ) * (d x y : ℝ) / (b y z : ℝ) ∈ K := by
    rw [(weights x v z hv).1, (weights x y u hu).2.2, (weights w y z hw').2.1]
    exact hm
  refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
  rw [Real.log_div (mul_ne_zero (a x z).ne_zero (d x y).ne_zero) (b y z).ne_zero,
    Real.log_mul (a x z).ne_zero (d x y).ne_zero]

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R3
