import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Average over ordered pairs of pencil centres. A point of degree at least D
has three choices of a neighbour per incident line. Pairs on lines meeting B
cost only O(|B| |T|), since no five points are collinear. In the common
neighbourhood the two pencil indices form a bipartite graph of maximum
degree three, from which a matching of positive density can be selected. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ c : ℝ, 0 < c → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ T B W : Finset ℝ², ∀ D : ℕ, ∀ A : Finset (AffineSubspace ℝ ℝ²),
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    B ⊆ T → B.card ^ 2 ≤ C * T.card → W ⊆ T →
    c * T.card ≤ W.card → c * T.card ≤ D →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ p ∈ W, D ≤ (A.filter (fun L => p ∈ L)).card) →
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (∀ b ∈ B, b ∉ line[ℝ, u, v]) ∧
    ∃ X ⊆ W, η * T.card ≤ X.card ∧
      (∀ p ∈ X, p ∉ line[ℝ, u, v] ∧ line[ℝ, u, p] ∈ A ∧ line[ℝ, v, p] ∈ A) ∧
      Set.InjOn (fun p => line[ℝ, u, p]) (X : Set ℝ²) ∧
      Set.InjOn (fun p => line[ℝ, v, p]) (X : Set ℝ²)

/-- Send the line of centres to infinity and take the two pencils for the
coordinate directions. Deleting that line loses at most four points, and at
most four rich lines through each surviving point. Every anchor stays finite.
The matching becomes a partial permutation with three points on each of its
occupied rows and columns. -/
def H2 : Prop :=
  ∀ (T B X : Finset ℝ²) (D : ℕ) (A : Finset (AffineSubspace ℝ ℝ²)) (u v : ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → X ⊆ T →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ e ∈ B, ∃ f ∈ B,
      a ≠ b ∧ e ≠ f ∧ line[ℝ, a, b] ≠ line[ℝ, e, f] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, e, f]) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ p ∈ X, D ≤ (A.filter (fun L => p ∈ L)).card) →
    u ∈ T → v ∈ T → u ≠ v → (∀ b ∈ B, b ∉ line[ℝ, u, v]) →
    (∀ p ∈ X, p ∉ line[ℝ, u, v] ∧ line[ℝ, u, p] ∈ A ∧ line[ℝ, v, p] ∈ A) →
    Set.InjOn (fun p => line[ℝ, u, p]) (X : Set ℝ²) →
    Set.InjOn (fun p => line[ℝ, v, p]) (X : Set ℝ²) →
    ∃ S E Y : Finset ℝ², ∃ F : Finset (AffineSubspace ℝ ℝ²),
      S.card ≤ T.card ∧ T.card ≤ S.card + 4 ∧ E.card = B.card ∧ Y.card = X.card ∧
      NonCollinearFor 5 (S : Set ℝ²) ∧ E ⊆ S ∧ Y ⊆ S ∧
      (∀ p ∈ S, p ∈ E ∨ ∃ a ∈ E, ∃ b ∈ E, ∃ e ∈ E, ∃ f ∈ E,
        a ≠ b ∧ e ≠ f ∧ line[ℝ, a, b] ≠ line[ℝ, e, f] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, e, f]) ∧
      (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (Y : Set ℝ²)) ∧
      (∀ p ∈ Y, ∀ i : Fin 2, (S.filter (fun q => q i = p i)).card = 3) ∧
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      ∀ p ∈ Y, D ≤ (F.filter (fun L => p ∈ L)).card + 4

/-- Incidence bound on a partial permutation whose points each have two
companions in their row and two in their column. Only incidences at the
distinguished entries are counted. -/
def H3 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ S E Y : Finset ℝ², ∀ F : Finset (AffineSubspace ℝ ℝ²),
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → E ⊆ S → E.card ^ 2 ≤ K * S.card →
    (∀ p ∈ S, p ∈ E ∨ ∃ a ∈ E, ∃ b ∈ E, ∃ e ∈ E, ∃ f ∈ E,
      a ≠ b ∧ e ≠ f ∧ line[ℝ, a, b] ≠ line[ℝ, e, f] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, e, f]) →
    Y ⊆ S → (∀ i : Fin 2, Set.InjOn (fun p : ℝ² => p i) (Y : Set ℝ²)) →
    (∀ p ∈ Y, ∀ i : Fin 2, (S.filter (fun q => q i = p i)).card = 3) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ Y, ((F.filter (fun L => p ∈ L)).card : ℝ)) < ε * S.card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R12.H2 := by
  intro extract chart sparse s C hs c hc
  obtain ⟨η, hη, N, take⟩ := extract C c hc
  obtain ⟨M, bound⟩ := sparse (2 * C) (η * (c / 2)) (by positivity)
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 / c)
  refine ⟨max N (max (M + 8) J), ?_⟩
  intro T B W D A hN h5 hBT hB hg hA _ _ _ _ hWT hw hd _ _ hdeg
  have hn := (le_max_left _ _).trans hN
  have hmj := (le_max_right _ _).trans hN
  have hm := (le_max_left _ _).trans hmj
  have hj := (le_max_right _ _).trans hmj
  obtain ⟨u, hu, v, hv, huv, hav, X, hx, hxcard, hp, hi, hj'⟩ :=
    take T B W D A hn h5 hBT hB hWT hw hd hA (fun p h => (hdeg p h).1)
  obtain ⟨S, E, Y, F, hst, hts, he, hy, h5s, hes, hys, hgen, hinj, hfib, hf, hmin⟩ :=
    chart T B X D A u v h5 hBT (hx.trans hWT) hg hA (fun p h => (hdeg p (hx h)).1)
      hu hv huv hav hp hi hj'
  have hcost : E.card ^ 2 ≤ 2 * C * S.card := by
    rw [he]
    calc
      B.card ^ 2 ≤ C * T.card := hB
      _ ≤ C * (2 * S.card) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * C * S.card := by ring
  have upper := bound S E Y F (by omega) h5s hes hcost hgen hys hinj hfib hf
  have hcT : 8 ≤ c * T.card := by
    have ht : (J : ℝ) ≤ T.card := by exact_mod_cast hj
    have := (div_lt_iff₀ hc).mp hJ
    nlinarith [mul_le_mul_of_nonneg_left ht hc.le]
  have lower (p : ℝ²) (h : p ∈ Y) :
      (c / 2) * T.card ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
    have h' : (D : ℝ) ≤ (F.filter (fun L => p ∈ L)).card + (4 : ℝ) := by
      exact_mod_cast hmin p h
    linarith
  have hy' : η * T.card ≤ (Y.card : ℝ) := hy ▸ hxcard
  have hsq : (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hst) _
  have contra := calc
    η * (c / 2) * (S.card : ℝ) ^ 2 ≤ η * (c / 2) * (T.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (η * T.card) * ((c / 2) * T.card) := by ring
    _ ≤ (Y.card : ℝ) * ((c / 2) * T.card) :=
      mul_le_mul_of_nonneg_right hy' (by positivity)
    _ = ∑ _p ∈ Y, (c / 2) * T.card := by simp
    _ ≤ ∑ p ∈ Y, ((F.filter (fun L => p ∈ L)).card : ℝ) := Finset.sum_le_sum lower
  exact (upper.not_ge contra).elim

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2
