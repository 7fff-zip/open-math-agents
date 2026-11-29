import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2

/-! Reduce four-family curve concentration to a finite incidence-pattern estimate
and a weighted polynomial interpolation bound. -/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/- Mark one of the four incident line parameters at each rich point. Sample s² rich
points independently. The rows of the interpolation matrix are the marked parameters
evaluated on the monomials of bidegree strictly less than (s,s). The geometric input
asks for a positive density of singular samples, with s independent of the size of U. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ s : ℕ, 0 < s ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (U Q : Finset ℝ²) (f : ℝ² → ℝ²), N ≤ U.card →
      η * (U.card : ℝ) ^ 2 ≤ Q.card →
      (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) →
      let I := Fin s × Fin s
      δ * (Q.card : ℝ) ^ (s * s) ≤
        (Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
          (Matrix.of (fun i j : I =>
            (f (t i).val 0) ^ j.1.val * (f (t i).val 1) ^ j.2.val)).det = 0)).card

/- Weighted interpolation. Sampling indexes of f allows repeated values of f.
Until their span is full, the rows already drawn are annihilated by a nonzero
polynomial of total degree at most 2s. A singular sample has a first dependent
row, so a union bound over its s² possible positions gives the factor below. -/
def H2 : Prop :=
  ∀ (s : ℕ), 0 < s → ∀ (δ : ℝ), 0 < δ →
    ∀ (Q : Finset ℝ²) (f : ℝ² → ℝ²),
      let I := Fin s × Fin s
      δ * (Q.card : ℝ) ^ (s * s) ≤
        (Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
          (Matrix.of (fun i j : I =>
            (f (t i).val 0) ^ j.1.val * (f (t i).val 1) ^ j.2.val)).det = 0)).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * s ∧
        δ / (s * s : ℕ) * Q.card ≤
          (Q.filter (fun q => MvPolynomial.eval (fun i => f q i) F = 0)).card

lemma one_mark (hgeom : H1) (hlin : H2) (η : ℝ) (hη : 0 < η) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (U Q : Finset ℝ²) (f : ℝ² → ℝ²), N ≤ U.card →
        η * (U.card : ℝ) ^ 2 ≤ Q.card →
        (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
        (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
        (∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (U.card : ℝ) ^ 2 ≤
            (Q.filter (fun q => MvPolynomial.eval (fun i => f q i) F = 0)).card := by
  obtain ⟨s, hs, δ, hδ, N, hsample⟩ := hgeom η hη
  let b : ℝ := δ / (s * s : ℕ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2 * s, b * η, mul_pos hb hη, N, ?_⟩
  intro U Q f hN hsize hcap hfour hf
  obtain ⟨F, hF, hd, hcount⟩ :=
    hlin s hs δ hδ Q f (hsample U Q f hN hsize hcap hfour hf)
  refine ⟨F, hF, hd, ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsize hb.le).trans hcount

/- Restrict the sample after fitting each mark. Density is always measured against
the original U, so each subsequent application has constants fixed in advance. -/
lemma simultaneous_marks (hgeom : H1) (hlin : H2) (k : ℕ) :
    ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ (U Q : Finset ℝ²) (fs : List (ℝ² → ℝ²)), fs.length = k → N ≤ U.card →
        η * (U.card : ℝ) ^ 2 ≤ Q.card →
        (∀ q : ℝ², (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
        (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
        (∀ f ∈ fs, ∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (U.card : ℝ) ^ 2 ≤ (Q.filter (fun q => ∀ f ∈ fs,
            MvPolynomial.eval (fun i => f q i) F = 0)).card := by
  induction k with
  | zero =>
    intro η hη
    refine ⟨0, η, hη, 0, ?_⟩
    intro U Q fs hlen _ hsize _ _ _
    have he : fs = [] := List.length_eq_zero_iff.mp hlen
    subst fs
    exact ⟨1, one_ne_zero, by simp, by simpa using hsize⟩
  | succ k ih =>
    intro η hη
    obtain ⟨d, b, hb, N, hfirst⟩ := one_mark hgeom hlin η hη
    obtain ⟨e, c, hc, M, hrest⟩ := ih b hb
    refine ⟨d + e, c, hc, max N M, ?_⟩
    intro U Q fs hlen hN hsize hcap hfour hmarks
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      obtain ⟨F, hF, hd, hT⟩ :=
        hfirst U Q f ((le_max_left _ _).trans hN) hsize hcap hfour
          (hmarks f (List.mem_cons_self ..))
      let T := Q.filter (fun q => MvPolynomial.eval (fun i => f q i) F = 0)
      have hsub : T ⊆ Q := Finset.filter_subset ..
      obtain ⟨G, hG, he, hcount⟩ :=
        hrest U T fs (by simpa using hlen) ((le_max_right _ _).trans hN) hT hcap
          (fun q hq => hfour q (hsub hq))
          (fun g hg q hq => hmarks g (List.mem_cons_of_mem _ hg) q (hsub hq))
      refine ⟨F * G, mul_ne_zero hF hG, (totalDegree_mul ..).trans (Nat.add_le_add hd he),
        hcount.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
      intro q hq
      obtain ⟨hqT, hall⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hsub hqT, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [(Finset.mem_filter.mp hqT).2]
      · simp [hall g hg]

lemma choose_mark {A Q : Finset ℝ²}
    (h : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 1) :
    ∃ f : ℝ² → ℝ², ∀ q ∈ Q,
      A.filter (fun a => q 1 = a 0 * q 0 - a 1) = {f q} := by
  choose g hg using fun q hq => Finset.card_eq_one.mp (h q hq)
  refine ⟨fun q => if hq : q ∈ Q then g q hq else 0, ?_⟩
  intro q hq
  simpa [hq] using hg q hq

lemma card_filter_union {A B : Finset ℝ²} (h : Disjoint A B) (p : ℝ² → Prop) :
    ((A ∪ B).filter p).card = (A.filter p).card + (B.filter p).card := by
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2.H1 := by
  intro hgeom hlin η hη
  obtain ⟨d, c, hc, N, hsim⟩ := simultaneous_marks hgeom hlin 4 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro A0 A1 A2 A3 Q U hN h01 h02 h03 h12 h13 h23 hcap _ _ _ _ hsize hrain _
  obtain ⟨f0, hf0⟩ := choose_mark fun q hq => (hrain q hq).1
  obtain ⟨f1, hf1⟩ := choose_mark fun q hq => (hrain q hq).2.1
  obtain ⟨f2, hf2⟩ := choose_mark fun q hq => (hrain q hq).2.2.1
  obtain ⟨f3, hf3⟩ := choose_mark fun q hq => (hrain q hq).2.2.2
  have hfour : ∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4 := by
    intro q hq
    obtain ⟨h0, h1, h2, h3⟩ := hrain q hq
    dsimp only [U]
    rw [card_filter_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩),
      card_filter_union (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), card_filter_union h01,
      h0, h1, h2, h3]
  have hmarks (q : ℝ²) (hq : q ∈ Q) :
      U.filter (fun a => q 1 = a 0 * q 0 - a 1) =
        {f0 q} ∪ {f1 q} ∪ {f2 q} ∪ {f3 q} := by
    simp only [U, Finset.filter_union, hf0 q hq, hf1 q hq, hf2 q hq, hf3 q hq]
  obtain ⟨F, hF, hdeg, hcount⟩ := hsim U Q [f0, f1, f2, f3] rfl hN hsize hcap hfour (by
    intro f hf q hq
    apply (Finset.mem_filter (p := fun a : ℝ² => q 1 = a 0 * q 0 - a 1)).mp
    rw [hmarks q hq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨F, hF, hdeg, hcount.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro q hq
  obtain ⟨hqQ, hall⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨hqQ, ?_⟩
  intro a ha hinc
  have hm : a ∈ U.filter (fun b => q 1 = b 0 * q 0 - b 1) := Finset.mem_filter.mpr ⟨ha, hinc⟩
  rw [hmarks q hqQ] at hm
  simp only [Finset.mem_union, Finset.mem_singleton] at hm
  rcases hm with ((rfl | rfl) | rfl) | rfl
  · exact hall f0 (by simp)
  · exact hall f1 (by simp)
  · exact hall f2 (by simp)
  · exact hall f3 (by simp)

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2
