import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2

/-! Three parallel cuts separate the four positions of a dense subfamily. -/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/- Choose a generic projection and divide the projected order into equally
sized consecutive blocks. Pair packing bounds the number of tuples using
a block twice by the total number of pairs inside blocks. Pigeonholing
the surviving block patterns and orienting the projection gives three cuts. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      M ≤ A.card + B.card → Disjoint A B →
      ε * ((A.card + B.card : ℕ) : ℝ)^2 ≤ Q.card →
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
          q.2.1 = (1-s) • q.1 + s • q.2.2.2 ∧
          q.2.2.1 = (1-t) • q.1 + t • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (u v w : ℝ) (R : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        R ⊆ Q ∧ δ * ((A.card + B.card : ℕ) : ℝ)^2 ≤ R.card ∧
        ∀ q ∈ R, f q.1 < u ∧ u < f q.2.1 ∧ f q.2.1 < v ∧
          v < f q.2.2.1 ∧ f q.2.2.1 < w ∧ w < f q.2.2.2

/- Count segments joining the outer slabs that meet the point set in both
middle slabs. Each such segment contributes one ordered endpoint pair. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (S : Finset ℝ²), N ≤ S.card →
    (∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
        (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (u v w : ℝ),
      (((S ×ˢ S).filter fun p => f p.1 < u ∧ w < f p.2 ∧
        ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
          (1-s) • p.1 + s • p.2 ∈ S ∧ (1-t) • p.1 + t • p.2 ∈ S ∧
          u < f ((1-s) • p.1 + s • p.2) ∧ f ((1-s) • p.1 + s • p.2) < v ∧
          v < f ((1-t) • p.1 + t • p.2) ∧ f ((1-t) • p.1 + t • p.2) < w).card : ℝ)
        < δ * (S.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R2.H2 := by
  intro extract count η hη _
  let ε := (1 / 16 : ℝ) * η
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ, hδ, M, he⟩ := extract ε hε
  obtain ⟨N, hc⟩ := count δ hδ
  refine ⟨max M N, ?_⟩
  intro A B Q hn hd hfive hq hp
  by_contra! hlarge
  obtain ⟨f, u, v, w, R, hr, hsize, hsep⟩ :=
    he A B Q ((le_max_left _ _).trans hn) hd hlarge (by
      intro q h
      obtain ⟨ha, hb, hx, hy, hab, _, s, t, hs, hst, ht, _, ex, ey⟩ := hq q h
      exact ⟨ha, hb, hx, hy, hab, s, t, hs, hst, ht, ex, ey⟩) hp
  have hab := Finset.card_union_of_disjoint hd
  have hsmall := hc (A ∪ B) (hab ▸ (le_max_right M N).trans hn) hfive f u v w
  let ends (q : ℝ² × ℝ² × ℝ² × ℝ²) := (q.1, q.2.2.2)
  rw [hab] at hsmall
  refine (not_lt_of_ge (hsize.trans ?_)) hsmall
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn ends
  · intro q h
    obtain ⟨ha, hb, hx, hy, _, _, s, t, hs, hst, ht, _, ex, ey⟩ := hq q (hr h)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hsep q h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩, ?_⟩
    dsimp [ends]
    exact ⟨h0, h5, s, t, hs, hst, ht, ex ▸ Finset.mem_union_right _ hx,
      ey ▸ Finset.mem_union_right _ hy, ex ▸ h1, ex ▸ h2, ey ▸ h3, ey ▸ h4⟩
  · intro q h r k eq
    change (q.1, q.2.2.2) = (r.1, r.2.2.2) at eq
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
    apply hp q (hr h) r (hr k)
    have sub : ({q.1, q.2.2.2} : Finset ℝ²) ⊆
        {q.1, q.2.1, q.2.2.1, q.2.2.2} ∩ {r.1, r.2.1, r.2.2.1, r.2.2.2} := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h0 | h0
      · simp [h0, e₁]
      · have hlast := Finset.mem_singleton.mp h0
        simp [hlast, e₂]
    simpa [Finset.card_pair (hq q (hr h)).2.2.2.2.1] using Finset.card_le_card sub

end OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1
