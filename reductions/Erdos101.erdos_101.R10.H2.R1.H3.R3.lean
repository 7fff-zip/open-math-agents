import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1

-- Reduction Erdos101.erdos_101.R10.H2.R1.H3.R3 of step Erdos101.erdos_101.R10.H2.R1.H3
-- Credit: @bennybuoy

/-!
# Stereographic transfer to the planar dyadic-bucket four-rich-line sparsity problem

Stereographic projection from the North Pole, `u ↦ (u 0 / (1 - u 2), u 1 / (1 - u 2))`, sends the
section of `S² \ {N}` by the plane `n 0 * x + n 1 * y + n 2 * (1 - z) = 0` to the affine line
`n 0 * x + n 1 * y + n 2 = 0`.
1. `H1`: the stereographic dictionary: projection is injective on `S² \ {N}` and converts
   North-Pole plane incidences into line incidences with the same normal vector.
2. `H2`: the planar core: `n` points, at most four on any line, every point on at least `η n`
   four-point lines of `C`, with a linear-size near-regular dyadic degree bucket `(W, D)`,
   span fewer than `η n ^ 2` four-point lines (for `n` large).
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3

open scoped Classical

/-- Stereographic dictionary on the punctured sphere. -/
def H1 : Prop :=
  (∀ u v : Fin 3 → ℝ, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 → u 2 < 1 →
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 → v 2 < 1 →
      u 0 / (1 - u 2) = v 0 / (1 - v 2) → u 1 / (1 - u 2) = v 1 / (1 - v 2) → u = v) ∧
  (∀ u n : Fin 3 → ℝ, u 2 < 1 →
      (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ↔
        n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 = 0))

/-- Planar four-rich-line sparsity under minimum degree and a dyadic near-regular bucket. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ P W : Finset (Fin 2 → ℝ), ∀ C : Finset (Fin 3 → ℝ), ∀ D : ℕ, N ≤ P.card →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (P.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card ≤ 4) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (P.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (C.filter (fun n => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card) →
      W ⊆ P → c * (P.card : ℝ) ≤ (W.card : ℝ) →
      c * (P.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ P.card →
      c * (P.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W,
        D ≤ (C.filter (fun n => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card ∧
        (C.filter (fun n => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card < 2 * D) →
      (C.card : ℝ) < η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1.H3 := by
  intro h1 h2 η c hη hc
  obtain ⟨hinj, hinc⟩ := h1
  obtain ⟨N, hN⟩ := h2 η c hη hc
  refine ⟨N, ?_⟩
  intro U C W D hNU hU hle hC hdeg _ _ hWU hW hD1 hD2 hWD hb
  obtain ⟨proj, hproj⟩ : ∃ f : (Fin 3 → ℝ) → Fin 2 → ℝ,
      ∀ u, f u 0 = u 0 / (1 - u 2) ∧ f u 1 = u 1 / (1 - u 2) :=
    ⟨fun u => ![u 0 / (1 - u 2), u 1 / (1 - u 2)], fun u => by simp⟩
  have inj : Set.InjOn proj (U : Set (Fin 3 → ℝ)) := by
    intro u hu v hv h
    have h0 := congrFun h 0
    have h1' := congrFun h 1
    rw [(hproj u).1, (hproj v).1] at h0
    rw [(hproj u).2, (hproj v).2] at h1'
    exact hinj u v (hU u hu).1 (hU u hu).2 (hU v hv).1 (hU v hv).2 h0 h1'
  have key : ∀ u ∈ U, ∀ n : Fin 3 → ℝ,
      (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ↔
        n 0 * proj u 0 + n 1 * proj u 1 + n 2 = 0) := by
    intro u hu n
    rw [(hproj u).1, (hproj u).2]
    exact hinc u n (hU u hu).2
  have hcard : (U.image proj).card = U.card := Finset.card_image_of_injOn inj
  have hWcard : (W.image proj).card = W.card :=
    Finset.card_image_of_injOn (inj.mono (by exact_mod_cast hWU))
  have hfilt : ∀ n : Fin 3 → ℝ,
      ((U.image proj).filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card =
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
    intro n
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (inj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))]
    congr 1
    apply Finset.filter_congr
    intro u hu
    exact (key u hu n).symm
  have hCf : ∀ u ∈ U, C.filter (fun n => n 0 * proj u 0 + n 1 * proj u 1 + n 2 = 0) =
      C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
    intro u hu
    apply Finset.filter_congr
    intro n _
    exact (key u hu n).symm
  have := hN (U.image proj) (W.image proj) C D (by rw [hcard]; exact hNU)
    (fun n hn => by rw [hfilt]; exact hle n hn)
    (fun n hn => by rw [hfilt]; exact hC n hn)
    (by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      rw [hCf u hu, hcard]; exact hdeg u hu)
    (Finset.image_subset_image hWU)
    (by rw [hcard, hWcard]; exact hW)
    (by rw [hcard]; exact hD1)
    (by rw [hcard]; exact hD2)
    (by rw [hcard, hWcard]; exact hWD)
    (by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      rw [hCf u (hWU hu)]; exact hb u hu)
  rw [hcard] at this
  exact this

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3
