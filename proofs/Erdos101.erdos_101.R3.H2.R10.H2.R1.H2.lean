import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R10.H2.R1.H2: peeling low-degree points. Call X inside V admissible
-- when n |X| + n ^ 2 <= 2 k |W(X)|, where W(X) is the set of e in F with row e inside X. V itself
-- is admissible because |V| <= n and n ^ 2 <= k |F|. For an admissible X of least size, take
-- V' = X and F' = W(X). If some p in X lay in fewer than n / (2 k) rows of F', deleting p would
-- lose fewer than n / (2 k) members of W(X) and keep X \ {p} admissible, which contradicts
-- minimality; and n ^ 2 <= 2 k |F'| holds by admissibility.

namespace OMAStepE101Peel2

open Finset

theorem peel {P E : Type} [DecidableEq P] (V : Finset P) (F : Finset E) (row : E → Finset P)
    (n k : ℕ) (hVn : V.card ≤ n) (hF : n ^ 2 ≤ k * F.card) (hrow : ∀ e ∈ F, row e ⊆ V) :
    ∃ V' ⊆ V, ∃ F' ⊆ F, (∀ e ∈ F', row e ⊆ V') ∧ n ^ 2 ≤ 2 * k * F'.card ∧
      ∀ p ∈ V', n ≤ 2 * k * (F'.filter (fun e => p ∈ row e)).card := by
  set Fam := V.powerset.filter (fun X : Finset P =>
    n * X.card + n ^ 2 ≤ 2 * k * (F.filter (fun e => row e ⊆ X)).card) with hFam
  have hVF : V ∈ Fam := by
    rw [hFam]
    refine mem_filter.mpr ⟨mem_powerset_self V, ?_⟩
    rw [filter_true_of_mem hrow]
    have h1 := Nat.mul_le_mul_left n hVn
    nlinarith
  obtain ⟨X, hXF, hXmin⟩ := exists_min_image Fam card ⟨V, hVF⟩
  rw [hFam] at hXF
  obtain ⟨hXV, hXpot⟩ := mem_filter.mp hXF
  have hXV' : X ⊆ V := mem_powerset.mp hXV
  refine ⟨X, hXV', F.filter (fun e => row e ⊆ X), filter_subset _ _,
    fun e he => (mem_filter.mp he).2, by omega, fun z hz => ?_⟩
  by_contra hlt
  have hlt' : 2 * k * ((F.filter (fun e => row e ⊆ X)).filter (fun e => z ∈ row e)).card < n :=
    not_le.mp hlt
  have hW' : F.filter (fun e => row e ⊆ X.erase z) =
      (F.filter (fun e => row e ⊆ X)).filter (fun e => ¬ z ∈ row e) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨heF, hsub⟩
      exact ⟨⟨heF, hsub.trans (erase_subset z X)⟩, fun hz' => (notMem_erase z X) (hsub hz')⟩
    · rintro ⟨⟨heF, heX⟩, hz'⟩
      exact ⟨heF, fun x hx => mem_erase.mpr ⟨fun h => hz' (h ▸ hx), heX hx⟩⟩
  have hsplit := card_filter_add_card_filter_not
    (s := F.filter (fun e => row e ⊆ X)) (fun e => z ∈ row e)
  have hX1 : 1 ≤ X.card := card_pos.mpr ⟨z, hz⟩
  obtain ⟨x', hx'⟩ : ∃ x', X.card = x' + 1 := ⟨X.card - 1, by omega⟩
  have hmem : X.erase z ∈ Fam := by
    rw [hFam]
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset z X).trans hXV'), ?_⟩
    rw [hW', card_erase_of_mem hz, hx', Nat.add_sub_cancel]
    rw [hx', ← hsplit] at hXpot
    nlinarith
  have hle2 := hXmin (X.erase z) hmem
  rw [card_erase_of_mem hz] at hle2
  omega

end OMAStepE101Peel2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1.H2 := by
  intro P E _ V F row n k _ hVn hF hrow
  exact OMAStepE101Peel2.peel V F row n k hVn hF hrow
