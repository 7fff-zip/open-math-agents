import OMAReductions.R_Erdos911_erdos_911_R1

/-!
# Erdős 911, step `R1.H1`: from a pure-`ℕ` bound to the real-valued statement

Pick `C₀ M` for each `M` from the hypothesis and set `g C` to the largest `M ≤ ⌊C⌋₊` with
`C₀ M ≤ C` (`Nat.findGreatest`), and `f C = C * g C`. Then `f C / C = g C → ∞`. For `C ≥ C₀ 0`,
`M = g C` satisfies `C₀ M ≤ C`, so `C n ≤ e` gives `C₀ M * n ≤ e` and hence `M e² < n R̂(G)`;
with `C ≤ e / n` this gives `f C * e = C M e ≤ M e² / n < R̂(G)`.
-/

namespace OMA.E911R1H1

open Filter

/-- `g C` is the largest `M ≤ ⌊C⌋₊` whose threshold `C₀ M` is at most `C`. -/
noncomputable def g (C₀ : ℕ → ℕ) (C : ℝ) : ℕ :=
  Nat.findGreatest (fun M => ((C₀ M : ℕ) : ℝ) ≤ C) ⌊C⌋₊

theorem g_spec (C₀ : ℕ → ℕ) (C : ℝ) (h0 : ((C₀ 0 : ℕ) : ℝ) ≤ C) :
    ((C₀ (g C₀ C) : ℕ) : ℝ) ≤ C :=
  Nat.findGreatest_spec (P := fun M => ((C₀ M : ℕ) : ℝ) ≤ C) (Nat.zero_le _) h0

theorem g_ge (C₀ : ℕ → ℕ) (C : ℝ) (K : ℕ) (hK : (K : ℝ) ≤ C) (hC : ((C₀ K : ℕ) : ℝ) ≤ C) :
    K ≤ g C₀ C :=
  Nat.le_findGreatest (Nat.le_floor hK) hC

theorem g_tendsto (C₀ : ℕ → ℕ) : Tendsto (fun C => (g C₀ C : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  rw [eventually_atTop]
  refine ⟨max (⌈b⌉₊ : ℝ) (C₀ ⌈b⌉₊ : ℝ), fun C hC => ?_⟩
  have h1 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ C := le_trans (le_max_left _ _) hC
  have h2 : ((C₀ ⌈b⌉₊ : ℕ) : ℝ) ≤ C := le_trans (le_max_right _ _) hC
  have := g_ge C₀ C _ h1 h2
  calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    _ ≤ (g C₀ C : ℝ) := by exact_mod_cast this

/-- The bridge, for any `ℕ`-valued edge count `e` and size Ramsey number `s` on graphs. -/
theorem bridge {Gr : ℕ → Type} (e s : ∀ n, Gr n → ℕ)
    (h : ∀ M : ℕ, ∃ C₀ : ℕ, ∀ (n : ℕ) (G : Gr n), 0 < n → C₀ * n ≤ e n G →
      M * (e n G) ^ 2 < n * s n G) :
    ∃ f : ℝ → ℝ, Tendsto (fun x => f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : Gr n), 0 < n →
        C * (n : ℝ) ≤ (e n G : ℝ) → f C * (e n G : ℝ) < (s n G : ℝ) := by
  choose C₀ hC₀ using h
  refine ⟨fun C => C * g C₀ C, ?_, (C₀ 0 : ℝ), ?_⟩
  · refine (g_tendsto C₀).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  · intro C hC n G hn hCn
    set M := g C₀ C
    have hM : ((C₀ M : ℕ) : ℝ) ≤ C := g_spec C₀ C hC
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : C₀ M * n ≤ e n G := by
      have : ((C₀ M : ℕ) : ℝ) * n ≤ e n G :=
        le_trans (mul_le_mul_of_nonneg_right hM hnR.le) hCn
      exact_mod_cast this
    have hlt : ((M * (e n G) ^ 2 : ℕ) : ℝ) < ((n * s n G : ℕ) : ℝ) := by
      exact_mod_cast hC₀ M n G hn hle
    push_cast at hlt
    have hMe : (0 : ℝ) ≤ (M : ℝ) * (e n G : ℝ) := by positivity
    have key := mul_le_mul_of_nonneg_left hCn hMe
    show C * (M : ℝ) * (e n G : ℝ) < (s n G : ℝ)
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hnR.le
    nlinarith

end OMA.E911R1H1

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R1.H1 := fun h =>
  OMA.E911R1H1.bridge (Gr := fun n => SimpleGraph (Fin n))
    (fun _ G => G.edgeSet.ncard) (fun _ G => SimpleGraph.sizeRamsey G G) h
