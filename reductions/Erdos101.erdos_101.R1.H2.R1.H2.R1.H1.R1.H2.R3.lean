import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Slope-One Diagonal Elimination for Mixed-Component Surface Extraction (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1.H2` by discarding slope-`1` diagonal
triples (`(t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1`): since `T` is
line-injective and non-vertical, distinct slope-`1` triples lie on distinct parallel lines of
slope `1` and hence have distinct first points in `S`, so at most `|S| ≤ n` triples have
slope `1`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

/-- A line-injective family `T ⊆ S × S × S` of non-vertical triples contains at most `|S|`
triples of slope `1` (`(t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
    (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    (∀ t ∈ T, (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0) →
    (T.filter (fun t => (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1)).card ≤ S.card

/-- Mixed-component surface extraction assuming every collinear triple in `T` is neither
vertical, horizontal, nor of slope `1`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℝ², S.card ≤ n →
  ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
  2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
  F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
  ∀ T : Finset (S × S × S), δ * (n : ℝ)^2 ≤ T.card →
  (T : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
  (∀ t ∈ T, eval (fun i => (t.1 : ℝ²) i) F = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) G = 0 ∧
    eval (fun i => (t.2.2 : ℝ²) i) H = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
    (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧
    (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1 ∧
    Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
  ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) G = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) H = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
    ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
      ¬ ((p₁ = !₂[x₁, α x₁] ∧ p₂ = !₂[x₂, α x₂] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
         (p₁ = !₂[x₁, β x₁] ∧ p₂ = !₂[x₂, β x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
         (p₁ = !₂[x₁, γ x₁] ∧ p₂ = !₂[x₂, γ x₂] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
    Collinear ℝ ({!₂[x₁, α x₁], !₂[x₂, β x₂], !₂[x₃, γ x₃]} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d δ hδ
  obtain ⟨N₀, hN₀⟩ := h2 d (δ / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (2 / δ) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd T hTcard hTinj hTprop
  let Td := T.filter (fun t => (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1)
  let Tnd := T.filter (fun t => (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1)
  have hTsub : T ⊆ Td ∪ Tnd := by
    intro t ht
    by_cases hd : (t.1 : ℝ²) 0 - (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 0 - (t.2.1 : ℝ²) 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hd⟩)
  have hcard_le : T.card ≤ Td.card + Tnd.card :=
    (Finset.card_le_card hTsub).trans (Finset.card_union_le Td Tnd)
  have hcardR : (T.card : ℝ) ≤ (Td.card : ℝ) + (Tnd.card : ℝ) := by exact_mod_cast hcard_le
  have hTd_le : Td.card ≤ n := (h1 S T hTinj (fun t ht => (hTprop t ht).2.2.2.1)).trans hSn
  have hTdR : (Td.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTd_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 2 / δ ≤ (n : ℝ) := by
    have hc : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (2 / δ) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have h1le : (2 : ℝ) ≤ δ * (n : ℝ) := by
    have := (div_le_iff₀ hδ).mp hn_ge
    linarith
  have hnle : (n : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by nlinarith
  have hTnd_card : (δ / 2) * (n : ℝ) ^ 2 ≤ (Tnd.card : ℝ) := by linarith
  have hTnd_sub : (Tnd : Set (S × S × S)) ⊆ (T : Set (S × S × S)) :=
    Finset.coe_subset.mpr (Finset.filter_subset _ T)
  refine hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn F G H hF hG hH hF2 hG2 hH2 hFd hGd hHd
    Tnd hTnd_card (hTinj.mono hTnd_sub) ?_
  intro t ht
  obtain ⟨htT, hned⟩ := Finset.mem_filter.mp ht
  obtain ⟨hF0, hG0, hH0, h01, h02, h12, h1ne, hcol⟩ := hTprop t htT
  exact ⟨hF0, hG0, hH0, h01, h02, h12, h1ne, hned, hcol⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R3
