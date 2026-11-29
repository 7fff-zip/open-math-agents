import OMAReductions.R_Erdos668_erdos_668_parts_i_R1
import Mathlib

-- READY step Erdos668.erdos_668.parts.i.R1.H1 | PR 74757 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e668
open Filter Erdos90
open scoped EuclideanGeometry Classical

theorem two_mul_unitDistNum (s : Finset ℝ²) :
    2 * unitDistNum s = (s.offDiag.filter (fun p => dist p.1 p.2 = 1)).card := by
  unfold unitDistNum
  have hout : ∀ p : Sym2 ℝ², s(p.out.1, p.out.2) = p := fun p => by
    exact p.out_eq
  have hdist : ∀ p : Sym2 ℝ², dist p.out.1 p.out.2 =
      Sym2.lift ⟨fun a b => dist a b, dist_comm⟩ p := by
    intro p
    conv_rhs => rw [← hout p]
    rfl
  have hmem : ∀ x y : ℝ², s(x, y) ∈ ({p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} : Finset (Sym2 ℝ²)) ↔
      x ∈ s ∧ y ∈ s ∧ dist x y = 1 := by
    intro x y
    rw [Finset.mem_filter, hdist, Finset.mk_mem_sym2_iff, and_assoc]
    exact Iff.rfl
  have hf : ∀ a ∈ s.offDiag.filter (fun p => dist p.1 p.2 = 1),
      s(a.1, a.2) ∈ ({p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} : Finset (Sym2 ℝ²)) := by
    rintro ⟨x, y⟩ ha
    obtain ⟨hoff, hd⟩ := Finset.mem_filter.1 ha
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.1 hoff
    exact (hmem x y).2 ⟨hx, hy, hd⟩
  have hfib : ∀ b ∈ ({p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} : Finset (Sym2 ℝ²)),
      ((s.offDiag.filter (fun p => dist p.1 p.2 = 1)).filter (fun a => s(a.1, a.2) = b)).card = 2 := by
    intro b
    refine Sym2.ind (fun x y => ?_) b
    intro hb
    obtain ⟨hx, hy, hd⟩ := (hmem x y).1 hb
    have hne : x ≠ y := by
      intro h
      rw [h, dist_self] at hd
      exact zero_ne_one hd
    have hset : ((s.offDiag.filter (fun p => dist p.1 p.2 = 1)).filter
        (fun a => s(a.1, a.2) = s(x, y))) = {(x, y), (y, x)} := by
      ext ⟨a1, a2⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · subst h1
          subst h2
          exact ⟨⟨⟨hx, hy, hne⟩, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
        · subst h1
          subst h2
          exact ⟨⟨⟨hy, hx, hne.symm⟩, by rw [dist_comm]; exact hd⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset]
    apply Finset.card_pair
    intro h
    exact hne (Prod.ext_iff.1 h).1
  rw [Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl hfib]
  simp [mul_comm]

theorem bridge : (∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ², (∀ i, (A i).card = n ∧ (0 : ℝ²) ∈ A i ∧
      ∀ B : Finset ℝ², B.card = n → (B.offDiag.filter (fun p => dist p.1 p.2 = 1)).card ≤
        ((A i).offDiag.filter (fun p => dist p.1 p.2 = 1)).card) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²)) →
    ∀ m : ℕ, ∀ᶠ n in atTop, ∃ A : Fin m → Finset ℝ², (∀ i, (A i).card = n ∧ unitDistNum (A i) = maxUnitDistances n) ∧
      ∀ i j, i ≠ j → ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' (A i : Set ℝ²) = (A j : Set ℝ²) := by
  intro P m
  filter_upwards [P m] with n hn
  obtain ⟨A, hA, hnc⟩ := hn
  refine ⟨A, fun i => ⟨(hA i).1, ?_⟩, hnc⟩
  have hmem : unitDistNum (A i) ∈ unitDistanceCounts n := ⟨A i, (hA i).1, rfl⟩
  have hub : ∀ x ∈ unitDistanceCounts n, x ≤ unitDistNum (A i) := by
    rintro _ ⟨B, hB, rfl⟩
    have h1 := (hA i).2.2 B hB
    have h2 := two_mul_unitDistNum B
    have h3 := two_mul_unitDistNum (A i)
    omega
  exact le_antisymm (le_csSup (unitDistanceCounts_BddAbove n) hmem)
    (csSup_le ⟨_, hmem⟩ hub)

end LB1e668

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1.H1 := LB1e668.bridge
