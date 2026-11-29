import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2

/-!
# Bipartite off-diagonal cherry identity and dual-hub common shadow extraction

We reduce the heavy-target-part rainbow curve-capture branch into three steps:
1. `H1`: Exact bipartite double counting between `W0` and `W1` over four-point rainbow
   lines `B`, decomposing the squared degree sum on `W0` into the diagonal count `B.card`
   plus the off-diagonal sum of common `W0`-shadow sizes over distinct pairs in `W1`.
2. `H2`: Averaging over `W1.offDiag` using the heavy target bound on `W0` and the sharp
   rainbow ceiling extracts two distinct hubs `p₀, q₀ ∈ W1` whose common `B`-shadow in
   `W0` has size at least one third of `η ^ 2` times `S.card`.
3. `H3`: The narrowed open core equipped with the dual-hub focal pair `p₀ ≠ q₀` in `W1`,
   mutual line separation across `B`, and linear-size common shadow in `W0`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Exact bipartite off-diagonal cherry identity between disjoint rainbow parts `W0` and `W1`. -/
def H1 : Prop :=
  ∀ (S W0 W1 : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    Disjoint W0 W1 →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0.filter (fun x => x ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1) →
    B.card + ∑ pq ∈ W1.offDiag,
        (W0.filter (fun x =>
          (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card =
      ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2

/-- Heavy-target averaging over `W1.offDiag`: extracts two distinct hubs `p₀, q₀ ∈ W1` with
common `B`-shadow in `W0` of size at least one third of `η ^ 2` times `S.card`. -/
def H2 : Prop :=
  ∀ (η : ℝ) (S W0 W1 : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    0 < η → 1 ≤ η ^ 2 * (S.card : ℝ) →
    W0 ⊆ S → W1 ⊆ S → Disjoint W0 W1 → S.card ≤ 4 * W0.card →
    16 * B.card ≤ S.card ^ 2 →
    (∀ x ∈ W0, η * (S.card : ℝ) ≤ ((B.filter (fun L => x ∈ L)).card : ℝ)) →
    B.card + ∑ pq ∈ W1.offDiag,
        (W0.filter (fun x =>
          (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card =
      ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 →
    ∃ p₀ ∈ W1, ∃ q₀ ∈ W1, p₀ ≠ q₀ ∧
      (1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ) ≤
        ((W0.filter (fun x =>
          (∃ L ∈ B, p₀ ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, q₀ ∈ L ∧ x ∈ L))).card : ℝ)

/-- Narrowed open core equipped with two distinct hubs in `W1` separated across `B` and
sharing a linear-size common `B`-shadow inside `W0`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      S.card ≤ 4 * W0.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3, η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card = (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card = (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        (∃ p₀ ∈ W1, ∃ q₀ ∈ W1, p₀ ≠ q₀ ∧ (∀ L ∈ B, ¬ (p₀ ∈ L ∧ q₀ ∈ L)) ∧
          (1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ) ≤
            ((W0.filter (fun x =>
              (∃ L ∈ B, p₀ ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, q₀ ∈ L ∧ x ∈ L))).card : ℝ)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2.H1 := by
  intro h1 h2 h3 η hη hη16
  obtain ⟨d, c, hc, N3, hN3⟩ := h3 η hη hη16
  refine ⟨d, c, hc, max N3 (Nat.ceil (1 / η ^ 2) + 1), ?_⟩
  intro S W0 W1 W2 W3 hNS s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hNC
    c0 c1 c2 c3 hheavy B hBcard hBr hdeg hsat hapex hch1 hch2
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη
  have hceil_le : (1 / η ^ 2 : ℝ) ≤ (Nat.ceil (1 / η ^ 2) : ℝ) := Nat.le_ceil _
  have hceil_S : (Nat.ceil (1 / η ^ 2) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right N3 _) hNS))
  have hinv_le : (1 / η ^ 2 : ℝ) ≤ (S.card : ℝ) := hceil_le.trans hceil_S
  have h1_le : (1 : ℝ) ≤ η ^ 2 * (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hη2_pos.le
    have hcancel : η ^ 2 * (1 / η ^ 2) = 1 := mul_one_div_cancel hη2_pos.ne'
    linarith
  have h16B : 16 * B.card ≤ S.card ^ 2 :=
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2.rainbow_bound
      S W0 W1 W2 W3 B s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hBr
  have hid := h1 S W0 W1 B d01 (fun L hL => ⟨(hBr L hL).1, (hBr L hL).2.1, (hBr L hL).2.2.1⟩)
  have hdegW0 : ∀ x ∈ W0, η * (S.card : ℝ) ≤ ((B.filter (fun L => x ∈ L)).card : ℝ) := by
    intro x hx
    exact hdeg x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq, hshadow⟩ :=
    h2 η S W0 W1 B hη h1_le s0 s1 d01 hheavy h16B hdegW0 hid
  have hno_shared : ∀ L ∈ B, ¬ (p₀ ∈ L ∧ q₀ ∈ L) := by
    intro L hL ⟨hpL, hqL⟩
    have h1card : (W1.filter (fun p => p ∈ L)).card = 1 := (hBr L hL).2.2.1
    have hpmem : p₀ ∈ W1.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hp₀, hpL⟩
    have hqmem : q₀ ∈ W1.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hq₀, hqL⟩
    exact hpq (Finset.card_le_one.mp h1card.le p₀ hpmem q₀ hqmem)
  exact hN3 S W0 W1 W2 W3 ((le_max_left N3 _).trans hNS) s0 s1 s2 s3
    d01 d02 d03 d12 d13 d23 hNC c0 c1 c2 c3 hheavy B hBcard hBr hdeg hsat hapex hch1 hch2
    ⟨p₀, hp₀, q₀, hq₀, hpq, hno_shared, hshadow⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
