import OMAStatements.S_mo_404800
import Mathlib

namespace Mo404800
open OMA.S_mo_404800

abbrev Vx (k : ℕ) := Fin 3 × ZMod (k + 1)
def G (k : ℕ) : SimpleGraph (Vx k) := SimpleGraph.comap Prod.fst ⊤
instance (k : ℕ) : DecidableRel (G k).Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))
def tri (k : ℕ) (p : ZMod (k + 1) × ZMod (k + 1)) : Finset (Vx k) :=
  {(0, p.1), (1, p.2), (2, p.1 + p.2)}

end Mo404800

open OMA.S_mo_404800 Mo404800 in
theorem OMA.solution : type_of% @OMA.S_mo_404800.main := by
  rintro ⟨C, hC⟩
  let k := 9 * C
  have hT : IsTriangleDecomposition (G k) (Set.range (tri k)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      refine ⟨by simp [tri], fun x hx y hy hne => ?_⟩
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [G]
    · rintro ⟨a, x⟩ ⟨b, y⟩ (hab : a ≠ b)
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨_, ⟨(x, y), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(x, y - x), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(y, x), rfl⟩, by simp [tri]⟩
      · exact absurd rfl hab
      · exact ⟨_, ⟨(y - x, x), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(y, x - y), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(x - y, y), rfl⟩, by simp [tri]⟩
      · exact absurd rfl hab
    · rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩ u v hne hu1 hv1 hu2 hv2
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hu2 hv2
      rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | simp_all [tri]
  have hb := hC (Vx k) (G k) ⟨Prod.fst, fun _ _ h => by simpa [G] using h⟩ ⟨_, hT⟩
  let f : ZMod (k + 1) × ZMod (k + 1) × ZMod (k + 1) → Vx k × Vx k × Vx k :=
    fun p => ((1, p.1), (0, p.2.1), (2, p.2.2))
  have hf : Function.Injective f := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa [f] using h
  have hge : (k + 1) ^ 3 ≤ cherries (G k) := by
    unfold cherries
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun p : Vx k × Vx k × Vx k =>
        (G k).Adj p.2.1 p.1 ∧ (G k).Adj p.2.1 p.2.2 ∧ p.1 ≠ p.2.2 := by
      intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, SimpleGraph.comap_adj,
        SimpleGraph.top_adj, ne_eq, f]
      exact ⟨by decide, by decide, by simp⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf] at this
    simpa [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using this
  have hc : Fintype.card (Vx k) = 3 * (k + 1) := by simp [Vx, ZMod.card]
  rw [hc] at hb
  have hle := hge.trans hb
  dsimp [k] at hle
  nlinarith [sq_nonneg (9 * C + 1)]
