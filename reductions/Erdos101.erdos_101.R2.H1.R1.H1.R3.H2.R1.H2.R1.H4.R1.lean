import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H4.R1 of step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R1.H4
-- Credit: @survexman

/-!
# Small anchor sets are impossible; the rest in linear (potential) form

`H1` is a counting bound. Every point of a line of `A` lies on two distinct lines spanned by
`B`; such a line carries at most two points of `W \ B` (no five collinear), so at most
`|B|^2 / 2` points lie on lines of `A`. Lines of `A` have four points and pairwise share at
most one, so `6 |A| ≤ (|B|^2 / 2)^2 / 2`, i.e. `48 |A| ≤ |B|^4`. With `|B|^2 ≤ C |W|` and
`η |W|^2 ≤ |A|` this makes the step vacuous whenever `C^2 < 48 η`.

`H2` is the step for `48 η ≤ C^2`, with the quadratic cross-pair condition replaced by an
equivalent linear one: potentials `κ μ` on centers with `u z = (1 - t) κ x`,
`t u y = (1 - t) μ x`, `u x = κ x - μ x` for each triple `(x, y, z)` of `T`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def H1 : Prop :=
  ∀ W B : Finset ℝ², NonCollinearFor 5 (W : Set ℝ²) → B ⊆ W →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (W \ B).card + B.card = W.card →
  (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((W.filter (fun p => p ∈ L₁)) ∩ (W.filter (fun p => p ∈ L₂))).card ≤ 1) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
    (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
        line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
  (48 : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ)^4

def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → 48 * η ≤ (C : ℝ)^2 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  (W \ B).card + B.card = W.card →
  (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((W.filter (fun p => p ∈ L₁)) ∩ (W.filter (fun p => p ∈ L₂))).card ≤ 1) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
    (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
        line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
    ∃ u κ μ : ℝ² → ℝ, ∃ t : (W × W × W) → ℝ,
      ∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
        u (e.2.2 : ℝ²) = (1 - t e) * κ (e.1 : ℝ²) ∧
        t e * u (e.2.1 : ℝ²) = (1 - t e) * μ (e.1 : ℝ²) ∧
        u (e.1 : ℝ²) = κ (e.1 : ℝ²) - μ (e.1 : ℝ²) ∧
        u (e.1 : ℝ²) ≠ 0 ∧ u (e.2.1 : ℝ²) ≠ 0 ∧ u (e.2.2 : ℝ²) ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1.H4 := by
  intro h1 h2 C η hη
  by_cases hC : 48 * η ≤ (C : ℝ)^2
  · obtain ⟨ρ, hρ, N, hN⟩ := h2 C η hη hC
    refine ⟨ρ, hρ, N, fun W B hWN h5 hBW hBC A hAc hs h4 hp hA => ?_⟩
    obtain ⟨T, hT, hcard, hinj, hdist, u, κ, μ, t, hu⟩ :=
      hN W B hWN h5 hBW hBC A hAc hs h4 hp hA
    obtain ⟨u', hu'⟩ : ∃ u' : ℝ² → ℝˣ, ∀ p, u p ≠ 0 → ((u' p : ℝˣ) : ℝ) = u p :=
      ⟨fun p => if h : u p ≠ 0 then Units.mk0 (u p) h else 1, fun p hp => by simp [hp]⟩
    refine ⟨T, hT, hcard, hinj, hdist, u', t, ?_, ?_⟩
    · intro e he
      obtain ⟨hc, e1, e2, e3, ha, hb, hz⟩ := hu e he
      refine ⟨hc, ?_⟩
      rw [hu' _ ha, hu' _ hb, hu' _ hz]
      linear_combination e1 - (1 - t e) * e3 - e2
    · intro x hx y hy hxy
      obtain ⟨-, x1, x2, -, -, xb, xz⟩ := hu x hx
      obtain ⟨-, y1, y2, -, -, yb, yz⟩ := hu y hy
      rw [← hxy] at y1 y2
      rw [hu' _ xb, hu' _ xz, hu' _ yb, hu' _ yz]
      linear_combination (u (y.2.2 : ℝ²)) * x2 + (1 - t x) * μ (x.1 : ℝ²) * y1
        - (u (x.2.2 : ℝ²)) * y2 - (1 - t y) * μ (x.1 : ℝ²) * x1
  · refine ⟨1, one_pos, 1, fun W B hWN h5 hBW hBC A hAc hs h4 hp hA => ?_⟩
    exfalso
    have hC' : (C : ℝ)^2 < 48 * η := not_le.mp hC
    have hA48 : (48 : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ)^4 := h1 W B h5 hBW A hs h4 hp hA
    have hb4 : (B.card : ℝ)^4 ≤ ((C : ℝ) * W.card)^2 := by
      calc (B.card : ℝ)^4 = ((B.card : ℝ)^2)^2 := by ring
        _ ≤ ((C : ℝ) * W.card)^2 := pow_le_pow_left₀ (sq_nonneg _) hBC 2
    have hn1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hWN
    have hn : (0 : ℝ) < (W.card : ℝ)^2 := pow_pos (by linarith) 2
    have hlt : (C : ℝ)^2 * (W.card : ℝ)^2 < 48 * η * (W.card : ℝ)^2 :=
      mul_lt_mul_of_pos_right hC' hn
    have he : ((C : ℝ) * W.card)^2 = (C : ℝ)^2 * (W.card : ℝ)^2 := by ring
    linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1
