import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R3_H4_R31
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R3.H4.R31.H1.
-- Large additive energy of the graph of ξ : ZMod p → ZMod p forces a large Fourier
-- coefficient S(r₀, s₀) = ∑_h e((r₀ h + s₀ ξ h) / p) with s₀ ≠ 0:
--   E(ξ) - p ^ 2 ≤ p * |S(r₀, s₀)| ^ 2.
-- Proof. Put G(r, s) = |S(r, s)| ^ 2. Then ∑ G ^ 2 = p ^ 2 E(ξ) (fourth moment),
-- ∑ G = p ^ 3 (second moment) and G(r, 0) = p ^ 2 [r = 0]. Let (r₀, s₀) maximise G over
-- s ≠ 0 and M = G(r₀, s₀). Pointwise G ^ 2 ≤ p ^ 4 [r = 0, s = 0] + M * G, so
-- p ^ 2 E(ξ) ≤ p ^ 4 + M p ^ 3, which is the claim after division by p ^ 2.

namespace OMA.S43G

open Finset

/-- The phase of the statement is the standard additive character of `ZMod q`. -/
lemma phase {q : ℕ} [Fact q.Prime] (t : ZMod q) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ)) =
      (ZMod.stdAddChar t : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Orthogonality of the characters `x ↦ χ (x * b)`. -/
lemma orth {q : ℕ} [Fact q.Prime] (b : ZMod q) :
    ∑ x : ZMod q, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar q)
  simpa [ZMod.card] using h

/-- The squared modulus of a character sum, expanded as a double sum. -/
lemma nsq {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] (t : ι → ZMod q) :
    ((‖∑ i, (ZMod.stdAddChar (t i) : ℂ)‖ : ℝ) : ℂ) ^ 2 =
      ∑ i, ∑ j, (ZMod.stdAddChar (t i - t j) : ℂ) := by
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

lemma sum4_swap {α β : Type} [Fintype α] [Fintype β] (F : α → α → β → β → ℂ) :
    ∑ r, ∑ s, ∑ i, ∑ j, F r s i j = ∑ i, ∑ j, ∑ r, ∑ s, F r s i j := by
  calc ∑ r, ∑ s, ∑ i, ∑ j, F r s i j = ∑ r, ∑ i, ∑ s, ∑ j, F r s i j :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ s, ∑ j, F r s i j := Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ j, ∑ s, F r s i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ r, ∑ s, F r s i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Second moment on `(ZMod q)^2` for a finite family of points `(a i, b i)`: the second
moment of the Fourier transform of the family is `q ^ 2` times the number of coincidences. -/
theorem graph_sq {q : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι] (a b : ι → ZMod q) :
    ((∑ r : ZMod q, ∑ s : ZMod q,
        ‖∑ i, (ZMod.stdAddChar (r * a i + s * b i) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) ^ 2 * ∑ i, ∑ j, (if a i = a j ∧ b i = b j then (1 : ℂ) else 0) := by
  classical
  have key : ∀ i j : ι, ∑ r : ZMod q, ∑ s : ZMod q,
      (ZMod.stdAddChar ((r * a i + s * b i) - (r * a j + s * b j)) : ℂ) =
      (q : ℂ) ^ 2 * (if a i = a j ∧ b i = b j then (1 : ℂ) else 0) := by
    intro i j
    have h1 : ∀ r s : ZMod q,
        (ZMod.stdAddChar ((r * a i + s * b i) - (r * a j + s * b j)) : ℂ) =
        (ZMod.stdAddChar (r * (a i - a j)) : ℂ) * (ZMod.stdAddChar (s * (b i - b j)) : ℂ) := by
      intro r s
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [h1]
    rw [← Finset.sum_mul_sum, orth, orth]
    by_cases ha : a i = a j <;> by_cases hb : b i = b j <;> simp [ha, hb, sub_eq_zero, sq]
  push_cast
  simp_rw [nsq]
  rw [sum4_swap]
  simp_rw [key, ← Finset.mul_sum]

/-- The square of the graph transform is the transform of the family of sums of pairs. -/
lemma fourth {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) :
    ‖∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 4 =
      ‖∑ x : ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (x.1 + x.2) + s * (ξ x.1 + ξ x.2)) : ℂ)‖ ^ 2 := by
  have hprod : (∑ x : ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (x.1 + x.2) + s * (ξ x.1 + ξ x.2)) : ℂ)) =
      (∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)) *
        (∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hprod, norm_mul]
  ring

/-- Squared modulus of the Fourier transform of the graph of `ξ`. -/
noncomputable def G {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) : ℝ :=
  ‖∑ h : ZMod q, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2

/-- Number of additive quadruples of the graph of `ξ`. -/
def Q {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) : ℕ :=
  ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card

lemma G_nonneg {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r s : ZMod q) : 0 ≤ G ξ r s := by
  unfold G
  positivity

/-- Second moment of the graph transform. -/
lemma sum_G {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) :
    ∑ r : ZMod q, ∑ s : ZMod q, G ξ r s = (q : ℝ) ^ 3 := by
  unfold G
  apply Complex.ofReal_injective
  rw [graph_sq (fun h : ZMod q => h) ξ]
  have hrow : ∀ i : ZMod q,
      (∑ j : ZMod q, if i = j ∧ ξ i = ξ j then (1 : ℂ) else 0) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  simp [ZMod.card]
  ring

/-- Fourth moment of the graph transform. -/
lemma sum_G_sq {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) :
    ∑ r : ZMod q, ∑ s : ZMod q, G ξ r s ^ 2 = (q : ℝ) ^ 2 * (Q ξ : ℝ) := by
  have h4 : ∀ r s : ZMod q, G ξ r s ^ 2 =
      ‖∑ x : ZMod q × ZMod q,
        (ZMod.stdAddChar (r * (x.1 + x.2) + s * (ξ x.1 + ξ x.2)) : ℂ)‖ ^ 2 := by
    intro r s
    rw [← fourth ξ r s]
    unfold G
    ring
  simp_rw [h4]
  unfold Q
  apply Complex.ofReal_injective
  rw [graph_sq (fun x : ZMod q × ZMod q => x.1 + x.2) (fun x => ξ x.1 + ξ x.2)]
  rw [Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The row `s = 0` of the graph transform. -/
lemma G_zero {q : ℕ} [Fact q.Prime] (ξ : ZMod q → ZMod q) (r : ZMod q) :
    G ξ r 0 = if r = 0 then (q : ℝ) ^ 2 else 0 := by
  unfold G
  have h : ∀ h : ZMod q, r * h + 0 * ξ h = h * r := fun h => by ring
  simp_rw [h, orth]
  split_ifs <;> simp

end OMA.S43G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R3_H4_R31.H1 := by
  intro p _ ξ
  classical
  simp_rw [OMA.S43G.phase]
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x.2 ≠ 0))
    (fun x => OMA.S43G.G ξ x.1 x.2) ⟨(0, 1), by simp⟩
  refine ⟨x₀.1, x₀.2, (Finset.mem_filter.mp hx₀).2, ?_⟩
  change ((OMA.S43G.Q ξ : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤ (p : ℝ) * OMA.S43G.G ξ x₀.1 x₀.2
  have hM0 : 0 ≤ OMA.S43G.G ξ x₀.1 x₀.2 := OMA.S43G.G_nonneg ξ x₀.1 x₀.2
  generalize OMA.S43G.G ξ x₀.1 x₀.2 = M at hmax hM0 ⊢
  have hpt : ∀ r s : ZMod p, OMA.S43G.G ξ r s ^ 2 ≤
      (if s = 0 then (if r = 0 then (p : ℝ) ^ 4 else 0) else 0) + M * OMA.S43G.G ξ r s := by
    intro r s
    have h0 := OMA.S43G.G_nonneg ξ r s
    by_cases hs : s = 0
    · subst hs
      rw [OMA.S43G.G_zero]
      by_cases hr : r = 0
      · simp only [hr, if_true]
        have : 0 ≤ M * (p : ℝ) ^ 2 := by positivity
        nlinarith
      · simp [hr]
    · have hle : OMA.S43G.G ξ r s ≤ M :=
        hmax (r, s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      simp only [hs, if_false, zero_add]
      nlinarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (ZMod p))) =>
    Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod p))) => hpt r s
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [OMA.S43G.sum_G_sq, OMA.S43G.sum_G] at hsum
  have hite : ∑ r : ZMod p, ∑ s : ZMod p,
      (if s = 0 then (if r = 0 then (p : ℝ) ^ 4 else 0) else 0) = (p : ℝ) ^ 4 := by
    simp
  rw [hite] at hsum
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hfin : (p : ℝ) ^ 2 * (((OMA.S43G.Q ξ : ℕ) : ℝ) - (p : ℝ) ^ 2) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) * M) := by
    have e1 : (p : ℝ) ^ 2 * (((OMA.S43G.Q ξ : ℕ) : ℝ) - (p : ℝ) ^ 2) =
        (p : ℝ) ^ 2 * ((OMA.S43G.Q ξ : ℕ) : ℝ) - (p : ℝ) ^ 4 := by ring
    have e2 : (p : ℝ) ^ 2 * ((p : ℝ) * M) = M * (p : ℝ) ^ 3 := by ring
    rw [e1, e2]
    linarith
  exact le_of_mul_le_mul_left hfin hp2
