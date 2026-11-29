import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1

/-!
A four-point line disjoint from the sample survives in its complement.
For the lines meeting the sample in three points, erasing the fourth point
maps its incident lines injectively to triples in the sample. Together these
counts reduce the small-density regime to a trisecant incidence problem.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1

open scoped Classical

/-- Sample a small set in a linear four-uniform hypergraph, leaving half
the edges untouched. At each exterior vertex many incident edges have their
other three vertices in the sample. For a proof, include vertices independently
with probability one half times n to the power minus one quarter. At a fixed
vertex the triples are disjoint, so their successes are independent with mean
at least η times n to the power one quarter divided by eight. A binomial tail
bound and a union bound suffice for all vertices. Markov's inequality controls
the sample size and the number of edges touched. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (α : Type) [DecidableEq α]
    (Z : Finset α) (Q : Finset (Finset α)), N ≤ Z.card →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
    (∀ F ∈ Q, ∀ G ∈ Q, ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ∈ G → v ∈ G → F = G) →
    (∀ x ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => x ∈ F)).card) →
    ∃ S ⊆ Z, S.card ^ 4 ≤ Z.card ^ 3 ∧
      Q.card ≤ 2 * (Q.filter (fun F => Disjoint F S)).card ∧
      ∀ x ∈ Z \ S, Z.card ≤
        (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ^ 5

/-- Bound four-point lines among exterior points of a seed configuration.
Every exterior point is incident to at least the fifth root of n distinct
trisecants of the seed. Indeed, two different seed triples on the same line
through an exterior point would put five points on that line. -/
def H2 : Prop :=
  let aligned := fun (F : Finset ℂ) =>
    ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0
  ∀ ε : ℝ, 0 < ε → ε < 1 / 24 → ∃ N : ℕ, ∀ (Z S : Finset ℂ),
    N ≤ Z.card → S ⊆ Z → S.card ^ 4 ≤ Z.card ^ 3 →
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 → ¬ aligned F) →
    (∀ x ∈ Z \ S, Z.card ≤
      ((S.powersetCard 3).filter (fun T => aligned (insert x T))).card ^ 5) →
    ((((Z \ S).powersetCard 4).filter aligned).card : ℝ) < ε * (Z.card : ℝ) ^ 2

private lemma packing_range {q n : ℕ} {η : ℝ} (hn : 1 ≤ n)
    (hpack : 12 * q ≤ n * (n - 1)) (hη : 1 / 12 ≤ η) :
    (q : ℝ) < η * (n : ℝ) ^ 2 := by
  have hp : (12 : ℝ) * q ≤ (n : ℝ) * (n - 1 : ℕ) := by exact_mod_cast hpack
  rw [Nat.cast_sub hn, Nat.cast_one] at hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hη) (sq_nonneg (n : ℝ))]

private lemma count_triples {α : Type} [DecidableEq α] (Q : Finset (Finset α))
    (S : Finset α) (x : α) (P : Finset α → Prop) [DecidablePred P]
    (hQ : ∀ F ∈ Q, F.card = 4 ∧ P F) :
    (Q.filter (fun F => x ∈ F ∧ F.erase x ⊆ S)).card ≤
      ((S.powersetCard 3).filter (fun T => P (insert x T))).card := by
  apply Finset.card_le_card_of_injOn (fun F => F.erase x)
  · intro F hF
    obtain ⟨hf, hx, hs⟩ := Finset.mem_filter.mp hF
    obtain ⟨hc, hP⟩ := hQ F hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hs, by rw [Finset.card_erase_of_mem hx, hc]⟩, by rwa [Finset.insert_erase hx]⟩
  · intro F hf G hg he
    have hF := (Finset.mem_filter.mp hf).2.1
    have hG := (Finset.mem_filter.mp hg).2.1
    simpa only [Finset.insert_erase hF, Finset.insert_erase hG] using
      congrArg (fun T : Finset α => insert x T) he

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R1.H3 := by
  classical
  intro sample sparse η c hη hc
  by_cases hlarge : 1 / 12 ≤ η
  · refine ⟨1, ?_⟩
    intro Z Q W D hn _ _ _ hpack
    intros
    exact packing_range hn hpack hlarge
  obtain ⟨M, hM⟩ := sample η hη
  obtain ⟨N, hN⟩ := sparse (η / 2) (by positivity) (by linarith)
  refine ⟨max M N, ?_⟩
  intro Z Q W D hn h5 hQ hdeg
  intros
  have hlin F (hf : F ∈ Q) G (hg : G ∈ Q) u (hu : u ∈ F) v (hv : v ∈ F)
      (hne : u ≠ v) (hu' : u ∈ G) (hv' : v ∈ G) : F = G :=
    OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
      (hQ F hf).1 (hQ F hf).2.1 (hQ F hf).2.2.1
      (hQ G hg).1 (hQ G hg).2.1 (hQ G hg).2.2.1 hne hu hv hu' hv'
  obtain ⟨S, hs, hsize, hkeep, hstar⟩ :=
    hM ℂ Z Q ((le_max_left M N).trans hn)
      (fun F hf => ⟨(hQ F hf).1, (hQ F hf).2.1⟩) hlin hdeg
  let aligned := fun (F : Finset ℂ) =>
    ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0
  have hform F (hf : F ∈ Q) : F.card = 4 ∧ aligned F :=
    ⟨(hQ F hf).2.1, (hQ F hf).2.2.1⟩
  have hbound := hN Z S ((le_max_right M N).trans hn) hs hsize h5 (by
    intro x hx
    exact (hstar x hx).trans (Nat.pow_le_pow_left (count_triples Q S x aligned hform) 5))
  have hsub : (Q.filter (fun F => Disjoint F S)) ⊆
      (((Z \ S).powersetCard 4).filter aligned) := by
    intro F hf
    obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨fun x hx => Finset.mem_sdiff.mpr ⟨(hQ F hF).1 hx, Finset.disjoint_left.mp hd hx⟩,
       (hform F hF).1⟩, (hform F hF).2⟩
  have hcount := hkeep.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have hreal : (Q.card : ℝ) ≤ 2 * ((((Z \ S).powersetCard 4).filter aligned).card : ℝ) := by
    exact_mod_cast hcount
  change ((((Z \ S).powersetCard 4).filter aligned).card : ℝ) < η / 2 * (Z.card : ℝ) ^ 2 at hbound
  linarith

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1
