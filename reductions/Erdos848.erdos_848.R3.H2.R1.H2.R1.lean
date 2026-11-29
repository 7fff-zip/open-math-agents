import OMAReductions.R_Erdos848_erdos_848_R3_H2_R1
import Mathlib
/-! Erdos #848 on [1792580, 6156319]: the combinatorial skeleton of Section 10.6 (minimal witnesses),
adapted from MacchaCat/erdos848 (commit 99b8d9bf40fdd090a2a117328c5707ca21ec748e, Apache-2.0,
files Erdos848/Skeleton.lean and Erdos848/Skeleton2.lean, theorem statement_of_bounds2).

For an admissible A in [1, N] split A into A7 (residue 7 mod 25), A18 (residue 18 mod 25) and
the star part (every other residue). Taking least elements of suitable parts as witnesses, every
part is bounded by an explicit count of integers in [1, N]; the case analysis is proved here, and
the four hypotheses are the counting inequalities of the cases (the fields of CountBounds2):

* H1: case I.b (A star-free, both A7 and A18 nonempty) and case II (an even star element);
* H2: case III.1 (odd star elements in both classes 1 and 3 mod 4);
* H3: case III.2 beta (all star elements in one class r mod 4, one sieving part empty);
* H4: case III.2 alpha (as beta, but with two further witnesses c in A7 and c' in A18).

Each is a finite statement about integers up to 6156319; MacchaCat certifies all of them on
[986747, 1.6e8] by interval certificates (Section 10, countBounds2_of_iv). -/
namespace OMA.R_Erdos848_erdos_848_R3_H2_R1_H2_R1

open Finset

/-- Cases I.b and II. -/
def H1 : Prop := ∀ N : ℕ, 1792580 ≤ N → N ≤ 6156319 →
  (∀ b b' : ℕ, 1 ≤ b → b ≤ N → ¬ Squarefree (b * b + 1) → b % 25 = 7 →
    1 ≤ b' → b' ≤ N → ¬ Squarefree (b' * b' + 1) → b' % 25 = 18 →
    ((Icc 1 N).filter (fun a => (a % 25 = 18 ∧ b' ≤ a) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∧ b ≤ a) ∧ ¬ Squarefree (a * b' + 1))).card
      ≤ (N + 18) / 25) ∧
  (∀ b : ℕ, 1 ≤ b → b ≤ N → ¬ Squarefree (b * b + 1) → (b % 25 ≠ 7 ∧ b % 25 ≠ 18) → b % 2 = 0 →
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun x => (x % 2 = 1 ∨ b ≤ x) ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
      ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card ≤ (N + 18) / 25)

/-- Case III.1. -/
def H2 : Prop := ∀ N : ℕ, 1792580 ≤ N → N ≤ 6156319 →
  ∀ b₁ b₃ : ℕ, 1 ≤ b₁ → b₁ ≤ N → ¬ Squarefree (b₁ * b₁ + 1) → (b₁ % 25 ≠ 7 ∧ b₁ % 25 ≠ 18) →
    b₁ % 4 = 1 →
    1 ≤ b₃ → b₃ ≤ N → ¬ Squarefree (b₃ * b₃ + 1) → (b₃ % 25 ≠ 7 ∧ b₃ % 25 ≠ 18) → b₃ % 4 = 3 →
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧
      ¬ Squarefree (a * b₁ + 1))).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧
      ¬ Squarefree (a * b₃ + 1))).card +
    ((Icc 1 N).filter (fun x => b₁ ≤ x ∧ x % 4 = 1 ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
      ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b₁ + 1))).card +
    ((Icc 1 N).filter (fun x => b₃ ≤ x ∧ x % 4 = 3 ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
      ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b₃ + 1))).card ≤ (N + 18) / 25

/-- Case III.2 beta. -/
def H3 : Prop := ∀ N : ℕ, 1792580 ≤ N → N ≤ 6156319 →
  ∀ b r s s' : ℕ, 1 ≤ b → b ≤ N → ¬ Squarefree (b * b + 1) → (b % 25 ≠ 7 ∧ b % 25 ≠ 18) →
    b % 4 = r → (r = 1 ∨ r = 3) → ((s = 7 ∧ s' = 18) ∨ (s = 18 ∧ s' = 7)) →
    ((Icc 1 N).filter (fun a => a % 25 = s ∧ a % 4 = 4 - r)).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = s ∧ ¬ a % 4 = 4 - r) ∨ (a % 25 = s' ∧ a % 4 = r)) ∧
      ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = r ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
      ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card ≤ (N + 18) / 25

/-- Case III.2 alpha: three witnesses, or two witnesses and one whole class. -/
def H4 : Prop := ∀ N : ℕ, 1792580 ≤ N → N ≤ 6156319 →
  ∀ b r c c' : ℕ, 1 ≤ b → b ≤ N → ¬ Squarefree (b * b + 1) → (b % 25 ≠ 7 ∧ b % 25 ≠ 18) →
    b % 4 = r → (r = 1 ∨ r = 3) →
    1 ≤ c → c ≤ N → ¬ Squarefree (c * c + 1) → c % 25 = 7 → ¬ c % 4 = r →
    1 ≤ c' → c' ≤ N → ¬ Squarefree (c' * c' + 1) → c' % 25 = 18 → ¬ c' % 4 = r →
    (((Icc 1 N).filter (fun a => (((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∨
        (a % 25 = 7 ∧ a % 2 = 0 ∧ c ≤ a) ∨ (a % 25 = 18 ∧ a % 2 = 0 ∧ c' ≤ a)) ∧
        ¬ Squarefree (a * b + 1))).card +
      ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∧ a % 4 = 4 - r) ∧ c ≤ a) ∧
        ¬ Squarefree (a * c' + 1))).card +
      ((Icc 1 N).filter (fun a => ((a % 25 = 18 ∧ a % 4 = 4 - r) ∧ c' ≤ a) ∧
        ¬ Squarefree (a * c + 1))).card +
      ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = r ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
        ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card ≤ (N + 18) / 25) ∨
    (((Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)).card +
      ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ (a % 25 = 7 ∧ a % 4 = 4 - r) ∧
        ¬ (a % 25 = 18 ∧ a % 4 = 4 - r)) ∧ ¬ Squarefree (a * b + 1))).card +
      ((Icc 1 N).filter (fun a => (a % 25 = 18 ∧ a % 4 = 4 - r) ∧
        ¬ Squarefree (a * c + 1))).card +
      ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = r ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
        ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card ≤ (N + 18) / 25)

/- ### Counting tools -/

lemma card_le_two {A : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ A, P a ∨ Q a) : A.card ≤ (A.filter P).card + (A.filter Q).card := by
  calc A.card ≤ (A.filter P ∪ A.filter Q).card := by
        apply card_le_card; intro a ha
        rcases h a ha with hp | hq
        · exact mem_union_left _ (mem_filter.mpr ⟨ha, hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ha, hq⟩)
    _ ≤ _ := card_union_le _ _

lemma card_le_three (B : Finset ℕ) (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ a ∈ B, P a ∨ Q a ∨ R a) :
    B.card ≤ (B.filter P).card + (B.filter Q).card + (B.filter R).card := by
  have h1 := card_le_two (A := B) P (fun a => Q a ∨ R a) h
  have h2 := card_le_two (A := B.filter (fun a => Q a ∨ R a)) Q R
    (fun a ha => (mem_filter.mp ha).2)
  rw [filter_filter, filter_filter] at h2
  have s1 : (B.filter (fun a => (Q a ∨ R a) ∧ Q a)).card ≤ (B.filter Q).card :=
    card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
  have s2 : (B.filter (fun a => (Q a ∨ R a) ∧ R a)).card ≤ (B.filter R).card :=
    card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
  omega

variable {N : ℕ} {A : Finset ℕ}

lemma filter_le_bad (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) (hsub : A ⊆ Icc 1 N)
    {b : ℕ} (hb : b ∈ A) (P : ℕ → Prop) [DecidablePred P] :
    (A.filter P).card ≤ ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1))).card := by
  apply card_le_card; intro a ha
  rw [mem_filter] at ha
  exact mem_filter.mpr ⟨hsub ha.1, ha.2, hA a ha.1 b hb⟩

lemma filter_le_class (hsub : A ⊆ Icc 1 N) (P : ℕ → Prop) [DecidablePred P] :
    (A.filter P).card ≤ ((Icc 1 N).filter P).card := by
  apply card_le_card; intro a ha
  rw [mem_filter] at ha
  exact mem_filter.mpr ⟨hsub ha.1, ha.2⟩

lemma filter_le_bad_ge (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) (hsub : A ⊆ Icc 1 N)
    {b w : ℕ} (hw : w ∈ A) (P : ℕ → Prop) [DecidablePred P] (hge : ∀ a ∈ A, P a → b ≤ a) :
    (A.filter P).card ≤
      ((Icc 1 N).filter (fun a => (P a ∧ b ≤ a) ∧ ¬ Squarefree (a * w + 1))).card := by
  apply card_le_card; intro a ha
  rw [mem_filter] at ha
  exact mem_filter.mpr ⟨hsub ha.1, ⟨ha.2, hge a ha.1 ha.2⟩, hA a ha.1 w hw⟩

lemma filter_le_star (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) (hsub : A ⊆ Icc 1 N)
    {b : ℕ} (hb : b ∈ A) (e : ℕ)
    (hmin : ∀ x ∈ A, (x % 25 ≠ 7 ∧ x % 25 ≠ 18) → x % 4 = e → b ≤ x) :
    (A.filter (fun x => (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = e)).card ≤
      ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = e ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
        ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card := by
  apply card_le_card; intro x hx
  rw [mem_filter] at hx
  exact mem_filter.mpr ⟨hsub hx.1, hmin x hx.1 hx.2.1 hx.2.2, hx.2.2, hx.2.1,
    hA x hx.1 x hx.1, hA x hx.1 b hb⟩

lemma exists_min_filter (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∃ a ∈ A, P a) :
    ∃ m ∈ A, P m ∧ ∀ a ∈ A, P a → m ≤ a := by
  have hne : (A.filter P).Nonempty := by
    obtain ⟨a, ha, hp⟩ := h; exact ⟨a, mem_filter.mpr ⟨ha, hp⟩⟩
  refine ⟨(A.filter P).min' hne, (mem_filter.mp (min'_mem _ hne)).1,
    (mem_filter.mp (min'_mem _ hne)).2, fun a ha hp => min'_le _ _ (mem_filter.mpr ⟨ha, hp⟩)⟩

lemma witness_of_mem (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) (hsub : A ⊆ Icc 1 N)
    {b : ℕ} (hb : b ∈ A) : 1 ≤ b ∧ b ≤ N ∧ ¬ Squarefree (b * b + 1) := by
  have := mem_Icc.mp (hsub hb)
  exact ⟨this.1, this.2, hA b hb b hb⟩

lemma class7_card (M : ℕ) : ((Icc 1 M).filter (fun n => n % 25 = 7)).card = (M + 18) / 25 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma class18_le (M : ℕ) : ((Icc 1 M).filter (fun a => a % 25 = 18)).card ≤ (M + 18) / 25 := by
  rw [← class7_card]
  apply card_le_card_of_injOn (fun a => a - 11)
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a ha a' ha' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ha'
    simp only at h
    omega

/- ### The case analysis of Section 10.6 -/

lemma alpha3_cover {A : Finset ℕ} {r c c' : ℕ} (hr13 : r = 1 ∨ r = 3)
    (hcmin : ∀ a ∈ A, a % 25 = 7 ∧ ¬ a % 4 = r → c ≤ a)
    (hcmin' : ∀ a ∈ A, a % 25 = 18 ∧ ¬ a % 4 = r → c' ≤ a) :
    ∀ a ∈ A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18),
      (((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∨
        (a % 25 = 7 ∧ a % 2 = 0 ∧ c ≤ a) ∨ (a % 25 = 18 ∧ a % 2 = 0 ∧ c' ≤ a)) ∨
      (a % 25 = 7 ∧ a % 4 = 4 - r) ∨ (a % 25 = 18 ∧ a % 4 = 4 - r) := by
  intro a ha
  obtain ⟨haA, h78⟩ := mem_filter.mp ha
  by_cases har : a % 4 = r
  · exact Or.inl (Or.inl ⟨h78, har⟩)
  · rcases h78 with h7 | h18
    · by_cases he : a % 2 = 0
      · exact Or.inl (Or.inr (Or.inl ⟨h7, he, hcmin a haA ⟨h7, har⟩⟩))
      · refine Or.inr (Or.inl ⟨h7, ?_⟩)
        rcases hr13 with rfl | rfl <;> omega
    · by_cases he : a % 2 = 0
      · exact Or.inl (Or.inr (Or.inr ⟨h18, he, hcmin' a haA ⟨h18, har⟩⟩))
      · refine Or.inr (Or.inr ⟨h18, ?_⟩)
        rcases hr13 with rfl | rfl <;> omega

lemma caseIII2_bound (h3 : H3) (h4 : H4) (hN1 : 1792580 ≤ N) (hN2 : N ≤ 6156319)
    (hsub : A ⊆ Icc 1 N) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1))
    {b r : ℕ} (hb : b ∈ A) (hbs : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbr : b % 4 = r)
    (hr13 : r = 1 ∨ r = 3)
    (hS : (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card ≤
      ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = r ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
        ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card) :
    (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card +
      (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card ≤ (N + 18) / 25 := by
  have hsubF : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q], (∀ a, P a → Q a) →
      (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter P ⊆ A.filter Q := by
    intro P Q _ _ hPQ a ha
    simp only [mem_filter] at ha ⊢; exact ⟨ha.1.1, hPQ a ha.2⟩
  obtain ⟨hb1, hb2, hb3⟩ := witness_of_mem hA hsub hb
  by_cases hF18 : ∃ c' ∈ A, c' % 25 = 18 ∧ ¬ c' % 4 = r
  · by_cases hF7 : ∃ c ∈ A, c % 25 = 7 ∧ ¬ c % 4 = r
    · -- alpha
      obtain ⟨c, hc, ⟨hc7, hcr⟩, hcmin⟩ :=
        exists_min_filter A (fun a => a % 25 = 7 ∧ ¬ a % 4 = r) hF7
      obtain ⟨c', hc', ⟨hc18, hcr'⟩, hcmin'⟩ :=
        exists_min_filter A (fun a => a % 25 = 18 ∧ ¬ a % 4 = r) hF18
      obtain ⟨hc1, hc2, hc3⟩ := witness_of_mem hA hsub hc
      obtain ⟨hc1', hc2', hc3'⟩ := witness_of_mem hA hsub hc'
      rcases h4 N hN1 hN2 b r c c' hb1 hb2 hb3 hbs hbr hr13 hc1 hc2 hc3 hc7 hcr
          hc1' hc2' hc3' hc18 hcr' with k3 | k2
      · have c3 := card_le_three (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
          (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∨
            (a % 25 = 7 ∧ a % 2 = 0 ∧ c ≤ a) ∨ (a % 25 = 18 ∧ a % 2 = 0 ∧ c' ≤ a))
          (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
          (alpha3_cover hr13 hcmin hcmin')
        have e1 := (card_le_card (hsubF _ _ (fun _ h => h))).trans (filter_le_bad hA hsub hb
          (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∨
            (a % 25 = 7 ∧ a % 2 = 0 ∧ c ≤ a) ∨ (a % 25 = 18 ∧ a % 2 = 0 ∧ c' ≤ a)))
        have e2 := (card_le_card (hsubF (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
          (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
          (filter_le_bad_ge hA hsub hc' (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
            (fun a ha hu => hcmin a ha ⟨hu.1, by rcases hr13 with rfl | rfl <;> omega⟩))
        have e3 := (card_le_card (hsubF (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
          (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
          (filter_le_bad_ge hA hsub hc (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
            (fun a ha hu => hcmin' a ha ⟨hu.1, by rcases hr13 with rfl | rfl <;> omega⟩))
        omega
      · have c3 := card_le_three (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
          (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
          (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ (a % 25 = 7 ∧ a % 4 = 4 - r) ∧
            ¬ (a % 25 = 18 ∧ a % 4 = 4 - r))
          (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) (fun a ha => by
            have h78 := (mem_filter.mp ha).2
            by_cases h7 : a % 25 = 7 ∧ a % 4 = 4 - r
            · exact Or.inl h7
            · by_cases h18 : a % 25 = 18 ∧ a % 4 = 4 - r
              · exact Or.inr (Or.inr h18)
              · exact Or.inr (Or.inl ⟨h78, h7, h18⟩))
        have e1 := (card_le_card (hsubF (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
          (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
          (filter_le_class hsub (fun a => a % 25 = 7 ∧ a % 4 = 4 - r))
        have e2 := (card_le_card (hsubF _ _ (fun _ h => h))).trans (filter_le_bad hA hsub hb
          (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ (a % 25 = 7 ∧ a % 4 = 4 - r) ∧
            ¬ (a % 25 = 18 ∧ a % 4 = 4 - r)))
        have e3 := (card_le_card (hsubF (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
          (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
          (filter_le_bad hA hsub hc (fun a => a % 25 = 18 ∧ a % 4 = 4 - r))
        omega
    · -- beta with F7 empty
      have hF7 : ∀ a ∈ A, a % 25 = 7 → a % 4 = r := fun a ha h7 => by
        by_contra hne; exact hF7 ⟨a, ha, h7, hne⟩
      have c2 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
        (fun a => (a % 25 = 18 ∧ ¬ a % 4 = 4 - r) ∨ (a % 25 = 7 ∧ a % 4 = r))
        (fun a ha => by
          obtain ⟨haA, h78⟩ := mem_filter.mp ha
          rcases h78 with h7 | h18
          · exact Or.inr (Or.inr ⟨h7, hF7 a haA h7⟩)
          · by_cases hu : a % 4 = 4 - r
            · exact Or.inl ⟨h18, hu⟩
            · exact Or.inr (Or.inl ⟨h18, hu⟩))
      have e1 := (card_le_card (hsubF (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
        (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
        (filter_le_class hsub (fun a => a % 25 = 18 ∧ a % 4 = 4 - r))
      have e2 := (card_le_card (hsubF _ _ (fun _ h => h))).trans (filter_le_bad hA hsub hb
        (fun a => (a % 25 = 18 ∧ ¬ a % 4 = 4 - r) ∨ (a % 25 = 7 ∧ a % 4 = r)))
      have := h3 N hN1 hN2 b r 18 7 hb1 hb2 hb3 hbs hbr hr13 (Or.inr ⟨rfl, rfl⟩)
      omega
  · -- beta with F18 empty
    have hF18 : ∀ a ∈ A, a % 25 = 18 → a % 4 = r := fun a ha h18 => by
      by_contra hne; exact hF18 ⟨a, ha, h18, hne⟩
    have c2 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
      (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
      (fun a => (a % 25 = 7 ∧ ¬ a % 4 = 4 - r) ∨ (a % 25 = 18 ∧ a % 4 = r))
      (fun a ha => by
        obtain ⟨haA, h78⟩ := mem_filter.mp ha
        rcases h78 with h7 | h18
        · by_cases hu : a % 4 = 4 - r
          · exact Or.inl ⟨h7, hu⟩
          · exact Or.inr (Or.inl ⟨h7, hu⟩)
        · exact Or.inr (Or.inr ⟨h18, hF18 a haA h18⟩))
    have e1 := (card_le_card (hsubF (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
      (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) (fun _ h => h))).trans
      (filter_le_class hsub (fun a => a % 25 = 7 ∧ a % 4 = 4 - r))
    have e2 := (card_le_card (hsubF _ _ (fun _ h => h))).trans (filter_le_bad hA hsub hb
      (fun a => (a % 25 = 7 ∧ ¬ a % 4 = 4 - r) ∨ (a % 25 = 18 ∧ a % 4 = r)))
    have := h3 N hN1 hN2 b r 7 18 hb1 hb2 hb3 hbs hbr hr13 (Or.inl ⟨rfl, rfl⟩)
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos848_erdos_848_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 N hN1 hN2 A hsub hA
  obtain ⟨hIb, hII'⟩ := h1 N hN1 hN2
  have hsplit : A.card ≤ (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card +
      (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card :=
    card_le_two _ _ (fun a _ => by omega)
  have hsubF : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q], (∀ a, P a → Q a) →
      (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter P ⊆ A.filter Q := by
    intro P Q _ _ hPQ a ha
    simp only [mem_filter] at ha ⊢; exact ⟨ha.1.1, hPQ a ha.2⟩
  by_cases hII : ∃ b ∈ A, (b % 25 ≠ 7 ∧ b % 25 ≠ 18) ∧ b % 2 = 0
  · -- Case II: b the least even star element
    obtain ⟨b, hb, ⟨hbs, hbe⟩, hbmin⟩ :=
      exists_min_filter A (fun x => (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 0) hII
    have e1 := filter_le_bad hA hsub hb (fun a => a % 25 = 7 ∨ a % 25 = 18)
    have e2 : (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card ≤
        ((Icc 1 N).filter (fun x => (x % 2 = 1 ∨ b ≤ x) ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
          ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card := by
      apply card_le_card; intro x hx
      rw [mem_filter] at hx
      refine mem_filter.mpr ⟨hsub hx.1, ?_, hx.2, hA x hx.1 x hx.1, hA x hx.1 b hb⟩
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · exact Or.inr (hbmin x hx.1 ⟨hx.2, he⟩)
      · exact Or.inl ho
    obtain ⟨hb1, hb2, hb3⟩ := witness_of_mem hA hsub hb
    have := hII' b hb1 hb2 hb3 hbs hbe
    omega
  have hII : ∀ x ∈ A, (x % 25 ≠ 7 ∧ x % 25 ≠ 18) → x % 2 ≠ 0 :=
    fun x hx hs he => hII ⟨x, hx, hs, he⟩
  have hodd : ∀ x ∈ A, (x % 25 ≠ 7 ∧ x % 25 ≠ 18) → x % 2 = 1 := fun x hx hs => by
    have := hII x hx hs; omega
  by_cases hIII1 : (∃ b ∈ A, (b % 25 ≠ 7 ∧ b % 25 ≠ 18) ∧ b % 4 = 1) ∧
      (∃ b ∈ A, (b % 25 ≠ 7 ∧ b % 25 ≠ 18) ∧ b % 4 = 3)
  · -- Case III.1
    obtain ⟨b₁, hb₁, ⟨hs₁, hr₁⟩, hmin₁⟩ :=
      exists_min_filter A (fun x => (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = 1) hIII1.1
    obtain ⟨b₃, hb₃, ⟨hs₃, hr₃⟩, hmin₃⟩ :=
      exists_min_filter A (fun x => (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = 3) hIII1.2
    have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧
          ¬ Squarefree (a * b₁ + 1))).card +
        ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧
          ¬ Squarefree (a * b₃ + 1))).card := by
      have := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 4 = 1 ∨ a % 2 = 0) (fun a => a % 4 = 3) (fun a _ => by omega)
      rw [filter_filter, filter_filter] at this
      have e1 := filter_le_bad hA hsub hb₁
        (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0))
      have e2 := filter_le_bad hA hsub hb₃ (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3)
      omega
    have hS : (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card ≤
        ((Icc 1 N).filter (fun x => b₁ ≤ x ∧ x % 4 = 1 ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
          ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b₁ + 1))).card +
        ((Icc 1 N).filter (fun x => b₃ ≤ x ∧ x % 4 = 3 ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
          ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b₃ + 1))).card := by
      have c := card_le_two (A := A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18))
        (fun x => x % 4 = 1) (fun x => x % 4 = 3)
        (fun x hx => by have := hodd x (mem_filter.mp hx).1 (mem_filter.mp hx).2; omega)
      rw [filter_filter, filter_filter] at c
      have e1 := filter_le_star hA hsub hb₁ 1 (fun x hx hs he => hmin₁ x hx ⟨hs, he⟩)
      have e3 := filter_le_star hA hsub hb₃ 3 (fun x hx hs he => hmin₃ x hx ⟨hs, he⟩)
      omega
    obtain ⟨w1, w2, w3⟩ := witness_of_mem hA hsub hb₁
    obtain ⟨v1, v2, v3⟩ := witness_of_mem hA hsub hb₃
    have := h2 N hN1 hN2 b₁ b₃ w1 w2 w3 hs₁ hr₁ v1 v2 v3 hs₃ hr₃
    omega
  by_cases hStar : ∃ b ∈ A, (b % 25 ≠ 7 ∧ b % 25 ≠ 18)
  · -- Case III.2: all star elements lie in one class r mod 4; b the least star element
    obtain ⟨b, hb, hbs, hbmin⟩ := exists_min_filter A (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18) hStar
    obtain ⟨r, hbr⟩ : ∃ r, b % 4 = r := ⟨_, rfl⟩
    have hr13 : r = 1 ∨ r = 3 := by have := hodd b hb hbs; omega
    have hAllr : ∀ x ∈ A, (x % 25 ≠ 7 ∧ x % 25 ≠ 18) → x % 4 = r := by
      intro x hx hxs
      have hxo := hodd x hx hxs
      by_contra hne
      apply hIII1
      rcases hr13 with h1 | h3
      · exact ⟨⟨b, hb, hbs, by omega⟩, ⟨x, hx, hxs, by omega⟩⟩
      · exact ⟨⟨x, hx, hxs, by omega⟩, ⟨b, hb, hbs, by omega⟩⟩
    have hS : (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card ≤
        ((Icc 1 N).filter (fun x => b ≤ x ∧ x % 4 = r ∧ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧
          ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card := by
      have : A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18) =
          A.filter (fun x => (x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) := by
        apply filter_congr; intro x hx
        exact ⟨fun hs => ⟨hs, hAllr x hx hs⟩, fun h => h.1⟩
      rw [this]
      exact filter_le_star hA hsub hb r (fun x hx hs _ => hbmin x hx hs)
    have := caseIII2_bound h3 h4 hN1 hN2 hsub hA hb hbs hbr hr13 hS
    omega
  · -- Case I: no star elements
    have hStar : ∀ x ∈ A, ¬ (x % 25 ≠ 7 ∧ x % 25 ≠ 18) := fun x hx hs => hStar ⟨x, hx, hs⟩
    have hS0 : (A.filter (fun x => x % 25 ≠ 7 ∧ x % 25 ≠ 18)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => hStar x hx
    have h78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        (A.filter (fun a => a % 25 = 7)).card + (A.filter (fun a => a % 25 = 18)).card := by
      have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 25 = 7) (fun a => a % 25 = 18) (fun a ha => (mem_filter.mp ha).2)
      have s1 := card_le_card
        (hsubF (fun a => a % 25 = 7) (fun a => a % 25 = 7) (fun _ h => h))
      have s2 := card_le_card
        (hsubF (fun a => a % 25 = 18) (fun a => a % 25 = 18) (fun _ h => h))
      omega
    by_cases h7 : ∃ b ∈ A, b % 25 = 7
    · by_cases h18 : ∃ b' ∈ A, b' % 25 = 18
      · -- I.b with minimal witnesses
        obtain ⟨b, hb, hb7, hbmin⟩ := exists_min_filter A (fun a => a % 25 = 7) h7
        obtain ⟨b', hb', hb18, hbmin'⟩ := exists_min_filter A (fun a => a % 25 = 18) h18
        have e1 := filter_le_bad_ge hA hsub hb (fun a => a % 25 = 18) hbmin'
        have e2 := filter_le_bad_ge hA hsub hb' (fun a => a % 25 = 7) hbmin
        obtain ⟨w1, w2, w3⟩ := witness_of_mem hA hsub hb
        obtain ⟨v1, v2, v3⟩ := witness_of_mem hA hsub hb'
        have := hIb b b' w1 w2 w3 hb7 v1 v2 v3 hb18
        omega
      · have h18 : ∀ x ∈ A, ¬ x % 25 = 18 := fun x hx h => h18 ⟨x, hx, h⟩
        have h0 : (A.filter (fun a => a % 25 = 18)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h18 x hx
        have e := filter_le_class hsub (fun a => a % 25 = 7)
        rw [class7_card] at e
        omega
    · have h7 : ∀ x ∈ A, ¬ x % 25 = 7 := fun x hx h => h7 ⟨x, hx, h⟩
      have h0 : (A.filter (fun a => a % 25 = 7)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h7 x hx
      have e := filter_le_class hsub (fun a => a % 25 = 18)
      have := class18_le N
      omega

end OMA.R_Erdos848_erdos_848_R3_H2_R1_H2_R1
