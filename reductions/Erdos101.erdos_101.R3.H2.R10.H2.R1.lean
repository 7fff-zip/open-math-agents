import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10

/-! Reduce a dense core to one whose generating pairs of anchor secants form a matching. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Assign each label independently to one of its at most two users. A row survives
if its four points receive both their labels. Its eight distinct labels give it
survival probability at least 1/256, so averaging preserves this fraction of rows. -/
def H1 : Prop :=
  ∀ {P D E : Type} [DecidableEq P] [DecidableEq D] (U : Finset P) (A : Finset E) (row : E → Finset P)
    (labels : P → Finset D),
    (∀ e ∈ A, row e ⊆ U ∧ (row e).card = 4) →
    (∀ p ∈ U, (labels p).card = 2) →
    (∀ d, (U.filter (fun p => d ∈ labels p)).card ≤ 2) →
    (∀ e ∈ A, ∀ p ∈ row e, ∀ q ∈ row e, p ≠ q → Disjoint (labels p) (labels q)) →
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (labels p) (labels q)) ∧
      ∃ F ⊆ A, (∀ e ∈ F, row e ⊆ V) ∧ A.card ≤ 256 * F.card

/-- Peel vertices of degree below n/(2k), deleting their incident rows. There are
at most n deletions, so a family of density 1/k retains density at least 1/(2k). -/
def H2 : Prop :=
  ∀ {P E : Type} [DecidableEq P] (V : Finset P) (F : Finset E) (row : E → Finset P) (n k : ℕ),
    0 < k → V.card ≤ n → n ^ 2 ≤ k * F.card → (∀ e ∈ F, row e ⊆ V) →
    ∃ V' ⊆ V, ∃ F' ⊆ F, (∀ e ∈ F', row e ⊆ V') ∧ n ^ 2 ≤ 2 * k * F'.card ∧
      ∀ p ∈ V', n ≤ 2 * k * (F'.filter (fun e => p ∈ row e)).card

/-- The remaining geometric case has a matching of secant pairs. Each core point
has two incident anchor secants, and distinct points use disjoint pairs. -/
def H3 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B V : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → V ⊆ T \ B → 2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧ ∀ K ∈ W p, p ∈ K ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b]) →
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (V.filter (fun p => p ∈ L)).card = 4) →
          (∀ p ∈ V, T.card ≤ 4 * s * (F.filter (fun L => p ∈ L)).card) →
          4 * s * F.card < T.card ^ 2

lemma choose_secants {U B : Finset ℝ²}
    (hgen : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) (p : ℝ²) (hp : p ∈ U) :
    ∃ S : Finset (AffineSubspace ℝ ℝ²), S.card = 2 ∧
      ∀ K ∈ S, p ∈ K ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b] := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩ := hgen p hp
  refine ⟨{line[ℝ, a, b], line[ℝ, c, d]}, Finset.card_pair hne, ?_⟩
  intro K hK
  rcases Finset.mem_insert.mp hK with rfl | hK
  · exact ⟨h1, a, ha, b, hb, hab, rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hK
    exact ⟨h2, c, hc, d, hd, hcd, rfl⟩

lemma disjoint_on_row {U : Finset ℝ²} {W : ℝ² → Finset (AffineSubspace ℝ ℝ²)}
    (incident : ∀ p ∈ U, ∀ K ∈ W p, p ∈ K)
    (capacity : ∀ p ∈ U, ∀ K ∈ W p, (U.filter (fun q => q ∈ K)).card ≤ 2)
    {x y p q : ℝ²} (hp : p ∈ U) (hq : q ∈ U)
    (hpL : p ∈ line[ℝ, x, y]) (hqL : q ∈ line[ℝ, x, y]) (hne : p ≠ q)
    (four : (U.filter (fun z => z ∈ line[ℝ, x, y])).card = 4)
    (secant : ∀ K ∈ W p, ∃ a b : ℝ², K = line[ℝ, a, b]) : Disjoint (W p) (W q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro K hpK hqK
  obtain ⟨a, b, rfl⟩ := secant K hpK
  have eL : line[ℝ, p, q] = line[ℝ, x, y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have eK : line[ℝ, p, q] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (incident p hp _ hpK) (incident q hq _ hqK) hne
  have small := capacity p hp _ hpK
  rw [← eK, eL, four] at small
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R10.H2 := by
  classical
  intro thin peel sparse s C hs
  obtain ⟨N, bound⟩ := sparse (512 * s) C (by positivity)
  refine ⟨N, ?_⟩
  intro T B U hN hnc hBT hU hlow hhigh hcap hgen A hA _hdeg
  by_contra! hdense
  choose! W hW using choose_secants hgen
  let row (L : AffineSubspace ℝ ℝ²) := U.filter (fun p => p ∈ L)
  have capacity (K : AffineSubspace ℝ ℝ²) {p : ℝ²} (hp : p ∈ U) (hK : K ∈ W p) :
      (row K).card ≤ 2 := by
    obtain ⟨_, a, ha, b, hb, hab, rfl⟩ := (hW p hp).2 K hK
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hU)).trans (hcap a ha b hb hab)
  have fibers (K : AffineSubspace ℝ ℝ²) : (U.filter (fun p => K ∈ W p)).card ≤ 2 := by
    by_cases h : (U.filter (fun p => K ∈ W p)).Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨hpU, hpK⟩ := Finset.mem_filter.mp hp
      apply le_trans _ (capacity K hpU hpK)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqU, hqK⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqU, ((hW q hqU).2 K hqK).1⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨V, hVU, hdisj, F, hFA, hFV, hretain⟩ := thin U A row W
    (fun L hL => ⟨Finset.filter_subset _ _, (hA L hL).2⟩)
    (fun p hp => (hW p hp).1) fibers (by
      intro L hL p hp q hq hne
      obtain ⟨⟨x, _, y, _, _, rfl⟩, _⟩ := (hA L hL).1
      obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hq
      apply disjoint_on_row (W := W) (fun z hz K hK => ((hW z hz).2 K hK).1)
        (fun _ hz K hK => capacity K hz hK) hpU hqU hpL hqL hne (hA _ hL).2
      intro K hK
      obtain ⟨_, a, _, b, _, _, heq⟩ := (hW p hpU).2 K hK
      exact ⟨a, b, heq⟩)
  have hF : T.card ^ 2 ≤ (1024 * s) * F.card := calc
    T.card ^ 2 ≤ 4 * s * A.card := hdense
    _ ≤ 4 * s * (256 * F.card) := Nat.mul_le_mul_left _ hretain
    _ = _ := by ring
  have hVT : V ⊆ T := hVU.trans (hU.trans Finset.sdiff_subset)
  obtain ⟨Z, hZV, G, hGF, hrows, hsize, hmin⟩ := peel V F row T.card (1024 * s)
    (by positivity) (Finset.card_le_card hVT) hF hFV
  have hZU := hZV.trans hVU
  have hcoef : 2 * (1024 * s) = 4 * (512 * s) := by ring
  rw [hcoef] at hsize hmin
  apply (Nat.not_lt_of_ge hsize)
  apply bound T B Z hN hnc hBT (hZU.trans hU) hlow hhigh W
    (fun p hp => hW p (hZU hp)) (fun p hp q hq => hdisj p (hZV hp) q (hZV hq)) G
  · intro L hL
    have hLA : L ∈ A := hFA (hGF hL)
    have heq : Z.filter (fun p => p ∈ L) = row L := by
      apply Finset.Subset.antisymm (Finset.filter_subset_filter _ hZU)
      intro p hp
      exact Finset.mem_filter.mpr ⟨hrows L hL hp, (Finset.mem_filter.mp hp).2⟩
    rw [heq]
    exact hA L hLA
  · intro p hp
    simpa only [row, Finset.mem_filter, hZU hp, true_and] using hmin p hp

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1
