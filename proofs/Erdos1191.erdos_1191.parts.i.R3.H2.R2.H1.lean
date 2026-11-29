import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2
import Mathlib

-- Problem: Erdős Problem 1191 (i), reduction step R3.H2.R2.H1
-- Credit: @heilcheng
--
-- Proof outline. Put h = 2^(4n), W = S ∩ (2^(5n), 2^(6n)], and for r < n let m r be the
-- number of marks of W in the band [2^(5n+r), 2^(5n+r+1)) and P r the number of short
-- pairs whose lower mark is in that band.
--   * All short pairs have distinct differences below h, so the P r sum to at most h.
--   * Splitting a band into 2^(n+r) cells of length h and applying Cauchy-Schwarz gives
--     (m r)^2 ≤ 2^(n+r) * (m r + 2 * P r).
--   * Summing the lower bounds on the prefix counts at the even exponents 2l,
--     3n - n/4 ≤ l ≤ 3n, with weights 2^(-l), bounds a weighted sum of the m r from below.
--   * Cauchy-Schwarz, applied separately to the capped and the uncapped bands, turns this
--     into n * h ≤ 16 * a * M.

namespace OMA.E1191R3H2R2H1

lemma sidon_diff {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₂ : b₂ ∈ S)
    (h₁ : a₁ < b₁) (hsum : b₁ + a₂ = b₂ + a₁) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hS b₁ (Finset.mem_coe.2 hb₁) b₂ (Finset.mem_coe.2 hb₂) a₂ (Finset.mem_coe.2 ha₂)
    a₁ (Finset.mem_coe.2 ha₁) hsum with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

/-- Short pairs of a Sidon set have distinct differences. -/
lemma close_pairs_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (h : ℕ) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ p ∈ Q, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 < p.1 + h) : Q.card ≤ h := by
  have hc : Q.card ≤ (Finset.range h).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
    · intro p hp
      have := hQ p hp
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      have h1 := hQ p hp
      have h2 := hQ q hq
      simp only at hpq
      have := sidon_diff hS h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 (by omega)
      exact Prod.ext this.1 this.2
  simpa using hc

/-- Size bound for the part of a Sidon set below `X`. -/
lemma size_sq_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (X : ℕ) :
    (S.filter (· ≤ X)).card * (S.filter (· ≤ X)).card ≤
      2 * (X + 1) + 2 * (S.filter (· ≤ X)).card := by
  set F := S.filter (· ≤ X) with hF
  set Q := (F ×ˢ F).filter (fun p : ℕ × ℕ => p.1 < p.2) with hQ
  have hQle : Q.card ≤ X + 1 := by
    apply close_pairs_le hS
    intro p hp
    simp only [hQ, hF, Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨hp.1.1.1, hp.1.2.1, hp.2, ?_⟩
    omega
  have hsub : F ×ˢ F ⊆ (F.image (fun x => (x, x))) ∪ Q ∪ Q.image Prod.swap := by
    intro p hp
    simp only [Finset.mem_product] at hp
    simp only [Finset.mem_union, Finset.mem_image, hQ, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp, hlt⟩)
    · exact Or.inl (Or.inl ⟨p.1, hp.1, Prod.ext rfl heq⟩)
    · exact Or.inr ⟨(p.2, p.1), ⟨⟨hp.2, hp.1⟩, hgt⟩, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product] at hcard
  have h1 := Finset.card_union_le ((F.image (fun x => (x, x))) ∪ Q) (Q.image Prod.swap)
  have h2 := Finset.card_union_le (F.image (fun x => (x, x))) Q
  have h3 : (F.image (fun x => (x, x))).card ≤ F.card := Finset.card_image_le
  have h4 : (Q.image Prod.swap).card ≤ Q.card := Finset.card_image_le
  omega

lemma size_le_pow {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (l : ℕ) :
    (S.filter (· ≤ 2 ^ l * 2 ^ l)).card ≤ 3 * 2 ^ l := by
  have h := size_sq_le hS (2 ^ l * 2 ^ l)
  set c := (S.filter (· ≤ 2 ^ l * 2 ^ l)).card
  have hy : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [Nat.mul_le_mul_right c hcon.le, Nat.mul_le_mul_left (3 * 2 ^ l) hcon.le]

/-- Cauchy-Schwarz for collisions of a map into a finite set. -/
lemma collision {B : Finset ℕ} (f : ℕ → ℕ) (T : Finset ℕ) (hf : ∀ x ∈ B, f x ∈ T) :
    B.card ^ 2 ≤ T.card * ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card := by
  have h1 : B.card = ∑ t ∈ T, (B.filter (fun x => f x = t)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have h2 : ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card =
      ∑ t ∈ T, (B.filter (fun x => f x = t)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => f p.1) (t := T)]
    · apply Finset.sum_congr rfl
      intro t _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxt⟩
        exact ⟨⟨hx, hxt⟩, ⟨hy, by rw [← hxy]; exact hxt⟩⟩
      · rintro ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
        exact ⟨⟨⟨hx, hy⟩, by rw [hxt, hyt]⟩, hxt⟩
    · intro p hp
      have hp' := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      exact hf _ (Finset.mem_product.1 hp'.1).1
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- Collisions are the diagonal plus twice the increasing collisions. -/
lemma collision_split (B : Finset ℕ) (f : ℕ → ℕ) :
    ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card ≤
      B.card + 2 * ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2 ∧ p.1 < p.2)).card := by
  set Q := (B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2 ∧ p.1 < p.2) with hQ
  have hsub : (B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2) ⊆
      (B.image (fun x => (x, x))) ∪ Q ∪ Q.image Prod.swap := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_union, Finset.mem_image, hQ, Finset.mem_filter, Finset.mem_product]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp.1, hp.2, hlt⟩)
    · exact Or.inl (Or.inl ⟨p.1, hp.1.1, Prod.ext rfl heq⟩)
    · exact Or.inr ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm, hgt⟩, rfl⟩
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((B.image (fun x => (x, x))) ∪ Q) (Q.image Prod.swap)
  have h2 := Finset.card_union_le (B.image (fun x => (x, x))) Q
  have h3 : (B.image (fun x => (x, x))).card ≤ B.card := Finset.card_image_le
  have h4 : (Q.image Prod.swap).card ≤ Q.card := Finset.card_image_le
  omega

lemma band_unique {n r r' x : ℕ} (h1 : 2 ^ (5 * n + r) ≤ x) (h2 : x < 2 ^ (5 * n + r + 1))
    (h3 : 2 ^ (5 * n + r') ≤ x) (h4 : x < 2 ^ (5 * n + r' + 1)) : r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 5 * n + r + 1 ≤ 5 * n + r' by omega)
    omega
  · exact heq
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 5 * n + r' + 1 ≤ 5 * n + r by omega)
    omega

/-- Filters indexed by `r` that are pairwise exclusive have total size at most the whole. -/
lemma sum_card_filter_le {α : Type} (T : Finset α) (n : ℕ) (b : ℕ → α → Prop)
    [∀ r, DecidablePred (b r)] (huniq : ∀ x r r', b r x → b r' x → r = r') :
    ∑ r ∈ Finset.range n, (T.filter (b r)).card ≤ T.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ x ∈ T, ∑ r ∈ Finset.range n, (if b r x then 1 else 0)
      ≤ ∑ x ∈ T, 1 := by
        apply Finset.sum_le_sum
        intro x _
        rw [← Finset.card_filter]
        apply Finset.card_le_one.2
        intro r hr r' hr'
        simp only [Finset.mem_filter] at hr hr'
        exact huniq x r r' hr.2 hr'.2
    _ = T.card := by simp

/-- The early window. -/
def W (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter (fun a => 2 ^ (5 * n) < a ∧ a ≤ 2 ^ (6 * n))

/-- The marks of the window in band `r`. -/
def B (S : Finset ℕ) (n r : ℕ) : Finset ℕ :=
  (W S n).filter (fun x => 2 ^ (5 * n + r) ≤ x ∧ x < 2 ^ (5 * n + r + 1))

/-- The short pairs whose lower mark is in band `r`. -/
def Pr (S : Finset ℕ) (n r : ℕ) : Finset (ℕ × ℕ) :=
  (W S n ×ˢ W S n).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + 2 ^ (4 * n) ∧
    2 ^ (5 * n + r) ≤ p.1 ∧ p.1 < 2 ^ (5 * n + r + 1))

lemma sumP_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (n : ℕ) :
    ∑ r ∈ Finset.range n, (Pr S n r).card ≤ 2 ^ (4 * n) := by
  set T := (W S n ×ˢ W S n).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + 2 ^ (4 * n)) with hT
  have hrw : ∀ r, Pr S n r = T.filter (fun p : ℕ × ℕ =>
      2 ^ (5 * n + r) ≤ p.1 ∧ p.1 < 2 ^ (5 * n + r + 1)) := by
    intro r
    ext p
    simp only [Pr, hT, Finset.mem_filter]
    tauto
  simp_rw [hrw]
  refine le_trans (sum_card_filter_le T n _ ?_) (close_pairs_le hS _ T ?_)
  · intro x r r' h1 h2
    exact band_unique h1.1 h1.2 h2.1 h2.2
  · intro p hp
    simp only [hT, W, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.2.1, hp.2.2⟩

lemma sumB_le (S : Finset ℕ) (n : ℕ) :
    ∑ r ∈ Finset.range n, (B S n r).card ≤ (W S n).card := by
  refine sum_card_filter_le (W S n) n _ ?_
  intro x r r' h1 h2
  exact band_unique h1.1 h1.2 h2.1 h2.2

lemma band_energy (S : Finset ℕ) (n r : ℕ) :
    (B S n r).card ^ 2 ≤ 2 ^ (n + r) * ((B S n r).card + 2 * (Pr S n r).card) := by
  have hpos : 0 < 2 ^ (4 * n) := by positivity
  have e1 : 2 ^ (n + r) * 2 ^ (4 * n) = 2 ^ (5 * n + r) := by
    rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (n + r + 1) * 2 ^ (4 * n) = 2 ^ (5 * n + r + 1) := by
    rw [← pow_add]; congr 1; omega
  have hf : ∀ x ∈ B S n r, x / 2 ^ (4 * n) ∈ Finset.Ico (2 ^ (n + r)) (2 ^ (n + r + 1)) := by
    intro x hx
    simp only [B, Finset.mem_filter] at hx
    rw [Finset.mem_Ico]
    refine ⟨(Nat.le_div_iff_mul_le hpos).2 (by rw [e1]; exact hx.2.1),
      (Nat.div_lt_iff_lt_mul hpos).2 (by rw [e2]; exact hx.2.2)⟩
  have h1 := collision (B := B S n r) (fun x => x / 2 ^ (4 * n)) _ hf
  have hT : (Finset.Ico (2 ^ (n + r)) (2 ^ (n + r + 1))).card = 2 ^ (n + r) := by
    rw [Nat.card_Ico, pow_succ]; omega
  rw [hT] at h1
  have h2 := collision_split (B S n r) (fun x => x / 2 ^ (4 * n))
  have h3 : ((B S n r ×ˢ B S n r).filter (fun p : ℕ × ℕ =>
      p.1 / 2 ^ (4 * n) = p.2 / 2 ^ (4 * n) ∧ p.1 < p.2)).card ≤ (Pr S n r).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Pr, Finset.mem_filter, Finset.mem_product]
    obtain ⟨⟨⟨hp1, hb1⟩, ⟨hp2, _⟩⟩, heq, hlt⟩ := hp
    refine ⟨⟨hp1, hp2⟩, hlt, ?_, hb1.1, hb1.2⟩
    have d1 := Nat.div_add_mod p.1 (2 ^ (4 * n))
    have d2 := Nat.div_add_mod p.2 (2 ^ (4 * n))
    have d3 := Nat.mod_lt p.2 hpos
    rw [heq] at d1
    omega
  calc (B S n r).card ^ 2
      ≤ 2 ^ (n + r) * ((B S n r ×ˢ B S n r).filter (fun p : ℕ × ℕ =>
          p.1 / 2 ^ (4 * n) = p.2 / 2 ^ (4 * n))).card := h1
    _ ≤ 2 ^ (n + r) * ((B S n r).card + 2 * (Pr S n r).card) := by
        apply Nat.mul_le_mul_left
        omega

lemma prefix_decomp (S : Finset ℕ) (n l : ℕ) (hl : 2 * l ≤ 6 * n) :
    (S.filter (· ≤ 2 ^ (2 * l))).card ≤ (S.filter (· ≤ 2 ^ (5 * n))).card + 1 +
      ∑ r ∈ Finset.range n, (if 5 * n + r ≤ 2 * l then (B S n r).card else 0) := by
  have hsub : S.filter (· ≤ 2 ^ (2 * l)) ⊆ (S.filter (· ≤ 2 ^ (5 * n)) ∪ {2 ^ (6 * n)}) ∪
      (Finset.range n).biUnion (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅) := by
    intro x hx
    obtain ⟨hxS, hxl⟩ := Finset.mem_filter.1 hx
    by_cases h1 : x ≤ 2 ^ (5 * n)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, h1⟩))
    by_cases h2 : x = 2 ^ (6 * n)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.2 h2))
    apply Finset.mem_union_right
    have h6 : 2 ^ (2 * l) ≤ 2 ^ (6 * n) := Nat.pow_le_pow_right (by norm_num) hl
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact h1 (Nat.zero_le _)
    have hlo := Nat.pow_log_le_self 2 hx0
    have hhi : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have a1 : 5 * n < Nat.log 2 x + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_trans (not_le.1 h1) hhi)
    have a2 : Nat.log 2 x < 6 * n :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        (lt_of_le_of_lt hlo (lt_of_le_of_ne (hxl.trans h6) h2))
    have a3 : Nat.log 2 x ≤ 2 * l :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hlo.trans hxl)
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 x - 5 * n, Finset.mem_range.2 (by omega), ?_⟩
    have e : 5 * n + (Nat.log 2 x - 5 * n) = Nat.log 2 x := by omega
    rw [if_pos (by omega)]
    simp only [B, W, Finset.mem_filter]
    rw [e]
    exact ⟨⟨hxS, not_le.1 h1, hxl.trans h6⟩, hlo, hhi⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S.filter (· ≤ 2 ^ (5 * n)) ∪ {2 ^ (6 * n)})
    ((Finset.range n).biUnion (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅))
  have h3 := Finset.card_union_le (S.filter (· ≤ 2 ^ (5 * n))) {2 ^ (6 * n)}
  rw [Finset.card_singleton] at h3
  have h4 : ((Finset.range n).biUnion
      (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅)).card ≤
      ∑ r ∈ Finset.range n, (if 5 * n + r ≤ 2 * l then B S n r else ∅).card :=
    Finset.card_biUnion_le
  have h5 : ∑ r ∈ Finset.range n, (if 5 * n + r ≤ 2 * l then B S n r else ∅).card =
      ∑ r ∈ Finset.range n, (if 5 * n + r ≤ 2 * l then (B S n r).card else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  omega

lemma geo (A C E : ℕ) :
    ∑ l ∈ Finset.Icc A C, (if E ≤ l then (1 / 2 : ℝ) ^ l else 0) ≤ 2 * (1 / 2 : ℝ) ^ E := by
  rw [← Finset.sum_filter]
  calc ∑ l ∈ (Finset.Icc A C).filter (fun l => E ≤ l), (1 / 2 : ℝ) ^ l
      ≤ ∑ l ∈ Finset.Ico E (E + (C + 1)), (1 / 2 : ℝ) ^ l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_Icc] at hl
          rw [Finset.mem_Ico]
          omega
        · intro l _ _
          positivity
    _ = ∑ k ∈ Finset.range (C + 1), (1 / 2 : ℝ) ^ (E + k) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp
    _ = (1 / 2 : ℝ) ^ E * ∑ k ∈ Finset.range (C + 1), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
    _ ≤ (1 / 2 : ℝ) ^ E * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ E := mul_comm _ _

lemma half_mul_two (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

lemma cs_bound (s : Finset ℕ) (u v : ℕ → ℝ) (N : ℝ) (hcard : (s.card : ℝ) ≤ N)
    (huv : ∀ r ∈ s, u r ^ 2 ≤ v r) (hv : ∀ r ∈ s, 0 ≤ v r) :
    (∑ r ∈ s, u r) ^ 2 ≤ N * ∑ r ∈ s, v r :=
  calc (∑ r ∈ s, u r) ^ 2 ≤ s.card * ∑ r ∈ s, u r ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * ∑ r ∈ s, v r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum huv) (by positivity)
    _ ≤ N * ∑ r ∈ s, v r := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg hv)

/-- The weighted band counts are controlled by the capped pair mass. -/
lemma weighted_sq_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (n : ℕ) :
    (∑ r ∈ Finset.range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      (4 * n * (∑ r ∈ Finset.range n, ((B S n r).card : ℝ)) +
        4 * ((∑ r ∈ Finset.range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ (4 * n) := by
  have hε : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 * n) := by positivity
  have hεh := half_mul_two (4 * n)
  have hu : ∀ r, (((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
    intro r
    have hER : ((B S n r).card : ℝ) ^ 2 ≤
        2 ^ (n + r) * (((B S n r).card : ℝ) + 2 * (Pr S n r).card) := by
      exact_mod_cast band_energy S n r
    have hw : ((1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ (5 * n + r) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (1 / 2 : ℝ) ^ (5 * n + r) = (1 / 2 : ℝ) ^ (4 * n) * (1 / 2 : ℝ) ^ (n + r) := by
      rw [← pow_add]; congr 1; omega
    have hh := half_mul_two (n + r)
    calc (((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2
        = ((B S n r).card : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 := by ring
      _ ≤ ((B S n r).card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (5 * n + r) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (2 ^ (n + r) * (((B S n r).card : ℝ) + 2 * (Pr S n r).card)) *
            (1 / 2 : ℝ) ^ (5 * n + r) := mul_le_mul_of_nonneg_right hER (by positivity)
      _ = (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) *
            ((1 / 2 : ℝ) ^ (n + r) * 2 ^ (n + r)) := by rw [e]; ring
      _ = (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          rw [hh, mul_one]
  have hPsum : (∑ r ∈ Finset.range n, ((Pr S n r).card : ℝ)) ≤ 2 ^ (4 * n) := by
    exact_mod_cast sumP_le hS n
  set K := (Finset.range n).filter (fun r => 2 ^ (4 * n) < n * (Pr S n r).card) with hK
  set Kc := (Finset.range n).filter (fun r => ¬ 2 ^ (4 * n) < n * (Pr S n r).card) with hKc
  set Sm := ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg (fun r _ => by positivity)
  have hMnat : ∑ r ∈ Finset.range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) =
      K.card * 2 ^ (4 * n) + ∑ r ∈ Kc, n * (Pr S n r).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun r => 2 ^ (4 * n) < n * (Pr S n r).card)]
    congr 1
    · rw [Finset.sum_congr rfl (fun r hr => min_eq_left (le_of_lt (Finset.mem_filter.1 hr).2))]
      rw [Finset.sum_const, smul_eq_mul]
    · exact Finset.sum_congr rfl (fun r hr => min_eq_right (not_lt.1 (Finset.mem_filter.1 hr).2))
  have hM : ((∑ r ∈ Finset.range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) : ℕ) : ℝ) =
      (K.card : ℝ) * 2 ^ (4 * n) + ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card := by
    rw [hMnat]; push_cast; ring
  rw [hM]
  have hKcard : (K.card : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.range n) (fun r => 2 ^ (4 * n) < n * (Pr S n r).card)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hKccard : (Kc.card : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.range n)
      (fun r => ¬ 2 ^ (4 * n) < n * (Pr S n r).card)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hsubK : K ⊆ Finset.range n := Finset.filter_subset _ _
  have hsubKc : Kc ⊆ Finset.range n := Finset.filter_subset _ _
  have hmK : ∑ r ∈ K, ((B S n r).card : ℝ) ≤ Sm :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubK (fun r _ _ => by positivity)
  have hmKc : ∑ r ∈ Kc, ((B S n r).card : ℝ) ≤ Sm :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubKc (fun r _ _ => by positivity)
  have hPK : ∑ r ∈ K, ((Pr S n r).card : ℝ) ≤ 2 ^ (4 * n) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubK (fun r _ _ => by positivity)) hPsum
  have h1 : (∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      ((n : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
    have hcs := cs_bound K (fun r => ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2))
      (fun r => (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n))
      (K.card : ℝ) le_rfl (fun r _ => hu r) (fun r _ => by positivity)
    have hsum : ∑ r ∈ K, (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) ≤
        (Sm + 2 * 2 ^ (4 * n)) * (1 / 2 : ℝ) ^ (4 * n) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hε
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hKc0 : (0 : ℝ) ≤ K.card := by positivity
    calc _ ≤ (K.card : ℝ) * ∑ r ∈ K,
          (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := hcs
      _ ≤ (K.card : ℝ) * ((Sm + 2 * 2 ^ (4 * n)) * (1 / 2 : ℝ) ^ (4 * n)) :=
          mul_le_mul_of_nonneg_left hsum hKc0
      _ = ((K.card : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
          ring
      _ ≤ ((n : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
          apply mul_le_mul_of_nonneg_right _ hε
          have := mul_le_mul_of_nonneg_right hKcard hSm0
          linarith
  have h2 : (∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      ((n : ℝ) * Sm + 2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
    have hcs := cs_bound Kc
      (fun r => ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2))
      (fun r => (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n))
      (n : ℝ) hKccard (fun r _ => hu r) (fun r _ => by positivity)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc _ ≤ (n : ℝ) * ∑ r ∈ Kc,
          (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := hcs
      _ = ((n : ℝ) * (∑ r ∈ Kc, ((B S n r).card : ℝ)) +
            2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ ((n : ℝ) * Sm + 2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          apply mul_le_mul_of_nonneg_right _ hε
          have := mul_le_mul_of_nonneg_left hmKc hn0
          linarith
  have hsplit : ∑ r ∈ Finset.range n,
      ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) =
      ∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) +
      ∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun r => 2 ^ (4 * n) < n * (Pr S n r).card) _).symm
  rw [hsplit]
  nlinarith [sq_nonneg (∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) -
      ∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)), h1, h2]

/-- Lower bound for the weighted band counts from the prefix lower bounds. -/
lemma weighted_lower {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (a n : ℕ) (ha : 0 < a)
    (hn : 4 * a + 20 ≤ n)
    (hlow : ∀ j ∈ Finset.Icc (5 * n) (6 * n),
      512 * 2 ^ j < (2 * a) * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) :
    ((n / 4 : ℕ) + 1 : ℝ) * Real.sqrt (128 / (3 * a * n)) ≤
      8 * (1 / 2 : ℝ) ^ (n / 4) +
      2 * ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hg4 : 4 * (n / 4) ≤ n := by omega
  have hx : ∀ l ∈ Finset.Icc (3 * n - n / 4) (3 * n), Real.sqrt (128 / (3 * a * n)) ≤
      ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hj := hlow (2 * l) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hjR : (512 : ℝ) * 2 ^ (2 * l) <
        2 * a * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 * (2 * l) := by
      exact_mod_cast hj
    have hln : (l : ℝ) ≤ 3 * n := by exact_mod_cast hl.2
    have hac : (0 : ℝ) ≤ a * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 := by positivity
    have h1 : (512 : ℝ) * 2 ^ (2 * l) <
        12 * a * n * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 := by
      nlinarith
    have hpw : (2 : ℝ) ^ (2 * l) = 2 ^ l * 2 ^ l := by rw [two_mul, pow_add]
    have hw := half_mul_two l
    have hxnn : (0 : ℝ) ≤ ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
      positivity
    have hq : (128 : ℝ) / (3 * a * n) ≤
        (((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (512 : ℝ) * 2 ^ (2 * l) * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) <
          12 * a * n * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 *
            ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have e : (2 : ℝ) ^ (2 * l) * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) = 1 := by
        rw [hpw]
        calc (2 : ℝ) ^ l * 2 ^ l * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l)
            = ((1 / 2 : ℝ) ^ l * 2 ^ l) * ((1 / 2 : ℝ) ^ l * 2 ^ l) := by ring
          _ = 1 := by rw [hw]; norm_num
      rw [mul_assoc, e] at h2
      nlinarith
    calc Real.sqrt (128 / (3 * a * n))
        ≤ Real.sqrt ((((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2) :=
          Real.sqrt_le_sqrt hq
      _ = ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := Real.sqrt_sq hxnn
  have hLow : ((n / 4 : ℕ) + 1 : ℝ) * Real.sqrt (128 / (3 * a * n)) ≤
      ∑ l ∈ Finset.Icc (3 * n - n / 4) (3 * n),
        ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
    have h := Finset.card_nsmul_le_sum (Finset.Icc (3 * n - n / 4) (3 * n)) _ _ hx
    rw [Nat.card_Icc] at h
    have hc : 3 * n + 1 - (3 * n - n / 4) = n / 4 + 1 := by omega
    rw [hc, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hup : ∀ l ∈ Finset.Icc (3 * n - n / 4) (3 * n),
      ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l ≤
      (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
        (if 3 * n - n / 4 ≤ l then (1 / 2 : ℝ) ^ l else 0) +
      ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) *
        (if (5 * n + r + 1) / 2 ≤ l then (1 / 2 : ℝ) ^ l else 0) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hd := (Nat.cast_le (α := ℝ)).2 (prefix_decomp S n l (by omega))
    push_cast at hd
    rw [if_pos hl.1]
    have hwpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
    calc ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l
        ≤ (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1 +
            ∑ r ∈ Finset.range n, (if 5 * n + r ≤ 2 * l then ((B S n r).card : ℝ) else 0)) *
            (1 / 2 : ℝ) ^ l := mul_le_mul_of_nonneg_right hd hwpos
      _ = (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) * (1 / 2 : ℝ) ^ l +
            ∑ r ∈ Finset.range n,
              (if 5 * n + r ≤ 2 * l then ((B S n r).card : ℝ) else 0) * (1 / 2 : ℝ) ^ l := by
          rw [add_mul, Finset.sum_mul]
      _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          by_cases hc : 5 * n + r ≤ 2 * l
          · rw [if_pos hc, if_pos (by omega)]
          · rw [if_neg hc, if_neg (by omega)]; simp
  have hUp : ∑ l ∈ Finset.Icc (3 * n - n / 4) (3 * n),
        ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l ≤
      (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ (3 * n - n / 4)) +
      ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) *
        (2 * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) := by
    refine le_trans (Finset.sum_le_sum hup) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (geo _ _ _) (by positivity)
    · apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geo _ _ _) (by positivity)
  have hC5 : (S.filter (· ≤ 2 ^ (5 * n))).card ≤ 3 * 2 ^ (3 * n - 2 * (n / 4)) := by
    refine le_trans (Finset.card_le_card ?_) (size_le_pow hS (3 * n - 2 * (n / 4)))
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hδ : (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
      (2 * (1 / 2 : ℝ) ^ (3 * n - n / 4)) ≤ 8 * (1 / 2 : ℝ) ^ (n / 4) := by
    have hC5R : ((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) ≤ 3 * 2 ^ (3 * n - 2 * (n / 4)) := by
      exact_mod_cast hC5
    have h1 : (1 : ℝ) ≤ 2 ^ (3 * n - 2 * (n / 4)) := one_le_pow₀ (by norm_num)
    have e : (1 / 2 : ℝ) ^ (3 * n - n / 4) =
        (1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4) := by
      rw [← pow_add]; congr 1; omega
    have hw := half_mul_two (3 * n - 2 * (n / 4))
    rw [e]
    calc (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
          (2 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4)))
        ≤ (4 * 2 ^ (3 * n - 2 * (n / 4))) *
          (2 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * 2 ^ (3 * n - 2 * (n / 4))) *
            (1 / 2 : ℝ) ^ (n / 4) := by ring
      _ = 8 * (1 / 2 : ℝ) ^ (n / 4) := by rw [hw]; ring
  have hsum2 : ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) *
        (2 * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) =
      2 * ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum2] at hUp
  linarith

set_option maxHeartbeats 1000000 in
theorem core (a n : ℕ) (ha : 0 < a) (hn : 4 * a + 20 ≤ n) (S : Finset ℕ)
    (hS : IsSidon (S : Set ℕ))
    (hlow : ∀ j ∈ Finset.Icc (5 * n) (6 * n),
      512 * 2 ^ j < (2 * a) * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) :
    n * 2 ^ (4 * n) <
      (17 * a) * ∑ r ∈ Finset.range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hgn : n < 4 * (n / 4 + 1) := by omega
  have hgnR : (n : ℝ) ≤ 4 * (((n / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hgn.le
  have hga : a + 5 ≤ n / 4 := by omega
  -- powers of two
  have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
  have hG : 384 * a ≤ 2 ^ (n / 4) * 2 ^ (n / 4) := by
    have h1 : 2 ^ (a + 5) ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by norm_num) hga
    have h2 : 2 ^ (a + 5) = 2 ^ a * 32 := by rw [pow_add]; norm_num
    nlinarith
  have hN : 288 * a ≤ 2 ^ n := by
    have h1 : 2 ^ (a + 9) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (a + 9) = 2 ^ a * 512 := by rw [pow_add]; norm_num
    omega
  have hGR : (384 : ℝ) * a ≤ 2 ^ (n / 4) * 2 ^ (n / 4) := by exact_mod_cast hG
  have hNR : (288 : ℝ) * a ≤ 2 ^ n := by exact_mod_cast hN
  -- sizes
  have hWle : (W S n).card ≤ 3 * 2 ^ (3 * n) := by
    refine le_trans (Finset.card_le_card ?_) (size_le_pow hS (3 * n))
    intro x hx
    simp only [W, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨hx.1, hx.2.2.trans ?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSm : (∑ r ∈ Finset.range n, ((B S n r).card : ℝ)) ≤ 3 * 2 ^ (3 * n) := by
    exact_mod_cast (sumB_le S n).trans hWle
  have hSm0 : (0 : ℝ) ≤ ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) :=
    Finset.sum_nonneg (fun r _ => by positivity)
  have hA := weighted_lower hS a n ha hn hlow
  have hB := weighted_sq_le hS n
  set U := ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)
    with hU
  set Sm := ∑ r ∈ Finset.range n, ((B S n r).card : ℝ) with hSmdef
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∑ r ∈ Finset.range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) :=
    ⟨_, rfl⟩
  rw [← hM] at hB ⊢
  set sq := Real.sqrt (128 / (3 * a * n)) with hsq
  set wg := (1 / 2 : ℝ) ^ (n / 4) with hwg
  set ε := (1 / 2 : ℝ) ^ (4 * n) with hε
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun r _ => by positivity)
  have hwg0 : 0 ≤ wg := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsqsq : sq ^ 2 * (3 * a * n) = 128 := by
    rw [hsq, Real.sq_sqrt (by positivity)]
    field_simp
  have hwg2 : wg * 2 ^ (n / 4) = 1 := half_mul_two _
  have hεh : ε * 2 ^ (4 * n) = 1 := half_mul_two _
  have hwn : ε * 2 ^ (3 * n) = (1 / 2 : ℝ) ^ n := by
    have e : (1 / 2 : ℝ) ^ (4 * n) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (3 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hε, e, mul_assoc, half_mul_two, mul_one]
  have hwn2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := half_mul_two _
  have hwn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  -- 384 a wg^2 ≤ 1
  have k1 : 384 * (a : ℝ) * wg ^ 2 ≤ 1 := by
    have : 384 * (a : ℝ) * wg ^ 2 ≤ (2 ^ (n / 4) * 2 ^ (n / 4)) * wg ^ 2 :=
      mul_le_mul_of_nonneg_right hGR (by positivity)
    have e : ((2 : ℝ) ^ (n / 4) * 2 ^ (n / 4)) * wg ^ 2 = (wg * 2 ^ (n / 4)) ^ 2 := by ring
    rw [e, hwg2] at this
    linarith
  -- 288 a (1/2)^n ≤ 1
  have k2 : 288 * (a : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    have : 288 * (a : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 ^ n * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hNR hwn0
    rw [mul_comm ((2 : ℝ) ^ n), hwn2] at this
    exact this
  -- Sm ε ≤ 3 (1/2)^n
  have k3 : Sm * ε ≤ 3 * (1 / 2 : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_right hSm hε0
    calc Sm * ε ≤ 3 * 2 ^ (3 * n) * ε := this
      _ = 3 * (ε * 2 ^ (3 * n)) := by ring
      _ = 3 * (1 / 2 : ℝ) ^ n := by rw [hwn]
  -- square the lower bound
  have hg0 : (0 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) + 1 := by positivity
  have s1 : ((((n / 4 : ℕ) : ℝ) + 1) * sq) ^ 2 ≤ (8 * wg + 2 * U) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hg0 hsq0) hA 2
  have s2 : (8 * wg + 2 * U) ^ 2 ≤ 128 * wg ^ 2 + 8 * U ^ 2 := by
    nlinarith [sq_nonneg (8 * wg - 2 * U)]
  have s3 : (n : ℝ) ^ 2 * sq ^ 2 ≤ 16 * ((((n / 4 : ℕ) : ℝ) + 1) * sq) ^ 2 := by
    have : (n : ℝ) ^ 2 ≤ (4 * (((n / 4 : ℕ) : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgnR 2
    nlinarith [sq_nonneg sq]
  -- n^2 sq^2 * 3a = 128 n
  have s4 : (n : ℝ) ^ 2 * sq ^ 2 * (3 * a) = 128 * n := by
    have e : (n : ℝ) ^ 2 * sq ^ 2 * (3 * a) = (n : ℝ) * (sq ^ 2 * (3 * a * n)) := by ring
    rw [e, hsqsq]
    ring
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  -- combine
  have s5 : (128 : ℝ) * n ≤ 16 * (128 * wg ^ 2 + 8 * ((4 * n * Sm + 4 * (M : ℝ)) * ε)) * (3 * a) := by
    have h1 : (n : ℝ) ^ 2 * sq ^ 2 ≤ 16 * (128 * wg ^ 2 + 8 * ((4 * n * Sm + 4 * (M : ℝ)) * ε)) := by
      linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 3 * a by positivity)
    rw [s4] at this
    exact this
  have s6 : (n : ℝ) ≤ 16 * a * ((M : ℝ) * ε) := by
    have t1 : (a : ℝ) * (n * (Sm * ε)) ≤ a * (n * (3 * (1 / 2 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (by positivity)) haR.le
    have t2 : (n : ℝ) * (288 * (a : ℝ) * (1 / 2 : ℝ) ^ n) ≤ n * 1 :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    nlinarith
  have s7 : (n : ℝ) * 2 ^ (4 * n) ≤ 16 * a * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right s6 (show (0 : ℝ) ≤ 2 ^ (4 * n) by positivity)
    calc (n : ℝ) * 2 ^ (4 * n) ≤ 16 * a * ((M : ℝ) * ε) * 2 ^ (4 * n) := this
      _ = 16 * a * (M : ℝ) * (ε * 2 ^ (4 * n)) := by ring
      _ = 16 * a * (M : ℝ) := by rw [hεh, mul_one]
  have s8 : n * 2 ^ (4 * n) ≤ 16 * a * M := by exact_mod_cast s7
  have hpos : 0 < n * 2 ^ (4 * n) := by positivity
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at s8; omega
    · exact h0
  nlinarith

end OMA.E1191R3H2R2H1

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2.H1 := by
  intro a ha
  refine ⟨17 * a, 4 * a + 20, by omega, by omega, ?_⟩
  intro n hn S hS hlow
  exact OMA.E1191R3H2R2H1.core a n ha hn S hS hlow
