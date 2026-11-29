import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

/-!
# Three pencils and a grid of bounded row and column sizes

Averaging in the focal link supplies two more centers off a common line with
the original center. In a chart sending these two centers to infinity, each
marked point lies in a three-point row and a three-point column. The original
center stays finite, so both ends of every retained link edge still lie on
four-point lines through the origin.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical

/-- A dense incidence relation has two compatible left vertices sharing linearly
many right vertices of linear degree. One can discard low-degree right vertices,
then count ordered pairs of neighbors, excluding at most four partners per vertex. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ (X : Type) [DecidableEq X] (S A B : Finset X), N ≤ S.card → A ⊆ S → B ⊆ S →
    ∀ F : X → Finset X, (∀ a ∈ A, (F a).card ≤ 4) →
    ∀ E : Finset (X × X), E ⊆ A ×ˢ B → η * (S.card : ℝ)^2 ≤ E.card →
    ∃ a ∈ A, ∃ b ∈ A, b ∉ F a ∧ ∃ Q ⊆ B, κ * S.card ≤ Q.card ∧
      ∀ z ∈ Q, (a,z) ∈ E ∧ (b,z) ∈ E ∧
        κ * S.card ≤ ((A.filter (fun y => (y,z) ∈ E)).card : ℝ)

/-- Use the line through a and b as the line at infinity, their two pencils as
coordinate directions, and p as origin. At most four points leave the chart.
For a surviving point, only the lines through a deleted point can lose partners.
At most twenty sites are deleted or lie on damaged lines through p. For a
surviving marked point at most sixteen further partners lie on damaged joins. -/
def H2 : Prop :=
  ∀ (S Q : Finset ℝ²) (p a b : ℝ²) (d : ℝ), NonCollinearFor 5 (S : Set ℝ²) →
    p ∈ S → a ∈ S → b ∈ S → p ≠ a → b ∉ line[ℝ,p,a] → Q ⊆ S →
    (∀ z ∈ Q, line[ℝ,p,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ,a,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ,b,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      d ≤ ((S.filter (fun y => line[ℝ,p,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ,y,z] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) →
    ∃ T R : Finset ℝ², R ⊆ T ∧ T.card ≤ S.card ∧ S.card ≤ T.card + 4 ∧
      Q.card ≤ R.card + 20 ∧ (0 : ℝ²) ∈ T ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) ∧
      ∀ z ∈ R, (∀ i : Fin 2, (T.filter (fun x => x i = z i)).card = 3) ∧
        line[ℝ,(0 : ℝ²),z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        d ≤ ((T.filter (fun y => line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ) + 36

/-- The remaining grid incidence estimate. Both coordinate fibers have size at
most three. Count the high-degree points at the intersection of a full row,
a full column, and a four-point line through the origin. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → (0 : ℝ²) ∈ T →
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) →
    ∀ R ⊆ T, (∀ z ∈ R, (∀ i : Fin 2, (T.filter (fun x => x i = z i)).card = 3) ∧
      line[ℝ,(0 : ℝ²),z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ε * T.card ≤ ((T.filter (fun y => line[ℝ,(0 : ℝ²),y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)) →
      (R.card : ℝ) < ε * T.card

private lemma line_cap (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²)) (p a : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,p,a])).card ≤ 4 := by
  by_contra! large
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from large)
  apply h5 (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨p, a -ᵥ p, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hx)).2
  exact ⟨u, hu.symm⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19_H2_R2.H3 := by
  intro extract chart sparse η hη
  obtain ⟨κ, hκ, N, common⟩ := extract η hη
  obtain ⟨M, few⟩ := sparse (κ / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (72 / κ)
  refine ⟨max N (max (M + 4) K), ?_⟩
  intro S hN h5 A B hA hB p hp hpA _ _ E hE rich _ _
  by_contra! dense
  let F := fun a : ℝ² => S.filter (fun x => x ∈ line[ℝ,p,a])
  obtain ⟨a, ha, b, hb, hab, Q, hQB, hQ, shared⟩ :=
    common ℝ² S A B (by omega) hA hB F (fun a _ => line_cap S h5 p a) E hE dense
  have off : b ∉ line[ℝ,p,a] := fun h => hab (Finset.mem_filter.mpr ⟨hA hb, h⟩)
  obtain ⟨T, R, hRT, hTS, hST, hQR, hzero, hcap, haxes, hjoints⟩ :=
    chart S Q p a b (κ * S.card) h5 hp (hA ha) (hA hb) (fun e => hpA (e ▸ ha))
      off (hQB.trans hB) (by
        intro z hz
        obtain ⟨haz, hbz, degree⟩ := shared z hz
        refine ⟨(rich (a,z) haz).2.2.1, (rich (a,z) haz).2.2.2, (rich (b,z) hbz).2.2.2,
          degree.trans ?_⟩
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro y hy
        obtain ⟨hyA, hyz⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hA hyA, (rich (y,z) hyz).2.1, (rich (y,z) hyz).2.2.2⟩)
  have hKS : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
  have big := (div_lt_iff₀ hκ).mp (hK.trans_le hKS)
  have scaled := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hTS : (T.card : ℝ) ≤ S.card) hκ.le
  have small := few T (by omega) hzero hcap haxes R hRT (by
    intro z hz
    obtain ⟨axes, radial, degree⟩ := hjoints z hz
    exact ⟨axes, radial, by linarith⟩)
  have loss : (Q.card : ℝ) ≤ R.card + 20 := by exact_mod_cast hQR
  linarith

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1
