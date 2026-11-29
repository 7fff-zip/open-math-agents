import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3

/-! Localizing marked columns and counting exterior triple directions for Erdős 101. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2

open scoped Classical

/-- Localize dense marked columns in the order on the real axis. Partitioning
the occupied abscissas into consecutive blocks of equal size gives such an
interval by averaging. The fiber cap controls the mass of each block. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ M : ℕ,
    ∀ (S : Finset (ℝ × ℝ)) (C : Finset ℝ), M ≤ S.card →
      C ⊆ S.image Prod.fst →
      (∀ x : ℝ, (S.filter (fun p => p.1 = x)).card ≤ 3) →
      δ * S.card < C.card →
      ∃ a b : ℝ, a ≤ b ∧
        ((S.filter (fun p => p.1 ∈ Set.Icc a b)).card : ℝ) ≤ δ * S.card / 2 ∧
        ρ * S.card < ((C.filter (fun x => x ∈ Set.Icc a b)).card : ℝ)

/-- From a positive density of complete triple columns inside a strip,
some viewpoint has few slopes attained three times by exterior points.
The directions are radial projections of B alone. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (A B : Finset (ℝ × ℝ)) (a b : ℝ), a ≤ b →
      (A ∪ B).card ≤ n →
      (∀ q ∈ A, q.1 ∈ Set.Icc a b) → (∀ p ∈ B, p.1 ∉ Set.Icc a b) →
      (∀ x ∈ A.image Prod.fst, (A.filter (fun q => q.1 = x)).card = 3) →
      (∀ x : ℝ, ((A ∪ B).filter (fun q => q.1 = x)).card ≤ 3) →
      (∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2 = m * p.1 + t)).card ≤ 4) →
      ε * n < ((A.image Prod.fst).card : ℝ) →
      ∃ q ∈ A,
        let slope := fun p : ℝ × ℝ => (p.2 - q.2) / (p.1 - q.1)
        (((B.image slope).filter (fun m =>
          3 ≤ (B.filter (fun p => slope p = m)).card)).card : ℝ) ≤ ε * n

/-- A line lost upon restricting the other three points to the exterior can
be charged to a distinct interior point. Every surviving line contributes a
different triple direction in the exterior radial projection. -/
lemma count_directions (S L : Finset (ℝ × ℝ)) (a b : ℝ)
    (q : ℝ × ℝ) (hq : q ∈ S)
    (four : ∀ l ∈ L, (S.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :
    let inside := S.filter (fun p => p.1 ∈ Set.Icc a b)
    let B := S.filter (fun p => p.1 ∉ Set.Icc a b)
    let slope := fun p : ℝ × ℝ => (p.2 - q.2) / (p.1 - q.1)
    (L.filter (fun l => q.2 = l.1 * q.1 + l.2)).card ≤ inside.card +
      ((B.image slope).filter (fun m => 3 ≤ (B.filter (fun p => slope p = m)).card)).card := by
  classical
  intro inside B slope
  let onLine := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let pencil := L.filter (fun l => onLine l q)
  let collision := fun l => ∃ p ∈ inside, p ≠ q ∧ onLine l p
  have slope_eq {l p : ℝ × ℝ} (h : onLine l q) (hp : onLine l p) (hne : p ≠ q) :
      slope p = l.1 := by
    dsimp [onLine] at h hp
    have hdiff : p.1 ≠ q.1 := by
      intro e
      apply hne
      exact Prod.ext e (by rw [hp, e, ← h])
    apply (div_eq_iff (sub_ne_zero.mpr hdiff)).mpr
    rw [hp, h]
    ring
  have disjoint_charge : (pencil.filter collision).card ≤ inside.card := by
    let pick (l : ℝ × ℝ) := if h : collision l then Classical.choose h else q
    have spec {l} (hl : l ∈ pencil.filter collision) :
        pick l ∈ inside ∧ pick l ≠ q ∧ onLine l (pick l) := by
      have h := (Finset.mem_filter.mp hl).2
      simpa [pick, h] using Classical.choose_spec h
    refine Finset.card_le_card_of_injOn pick (fun l hl => (spec hl).1) ?_
    intro l hl k hk eq
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    obtain ⟨_, hn, hp⟩ := spec hl
    obtain ⟨_, hn', hp'⟩ := spec hk
    have he : l.1 = k.1 :=
      (slope_eq h hp hn).symm.trans ((congrArg slope eq).trans (slope_eq h' hp' hn'))
    apply Prod.ext he
    dsimp [onLine] at h h'
    rw [he] at h
    linarith
  have good_count : (pencil.filter (fun l => ¬ collision l)).card ≤
      ((B.image slope).filter (fun m => 3 ≤ (B.filter (fun p => slope p = m)).card)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro l hl
      obtain ⟨hmem, clean⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlL, hlq⟩ := Finset.mem_filter.mp hmem
      let T := (S.filter (onLine l)).erase q
      have hqT : q ∈ S.filter (onLine l) := Finset.mem_filter.mpr ⟨hq, hlq⟩
      have hT : T.card = 3 := by
        have ht := Finset.card_erase_add_one hqT
        change T.card + 1 = _ at ht
        have hfour : (S.filter (onLine l)).card = 4 := four l hlL
        omega
      have sub : T ⊆ B.filter (fun p => slope p = l.1) := by
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpS, hline⟩ := Finset.mem_filter.mp hmem
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, ?_⟩, slope_eq hlq hline hne⟩
        exact fun hin => clean ⟨p, Finset.mem_filter.mpr ⟨hpS, hin⟩, hne, hline⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨hpB, hs⟩ := Finset.mem_filter.mp (sub hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpB, hs⟩,
        hT ▸ Finset.card_le_card sub⟩
    · intro l hl k hk eq
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      apply Prod.ext eq
      dsimp [onLine] at h h'
      rw [eq] at h
      linarith
  have split := Finset.card_filter_add_card_filter_not (s := pencil) collision
  change pencil.card ≤ _
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3.H2 := by
  intro localize project δ hδ
  obtain ⟨ρ, hρ, M, block⟩ := localize δ hδ
  let ε := min ρ (δ / 2)
  obtain ⟨N, few⟩ := project ε (lt_min hρ (half_pos hδ))
  refine ⟨max M N, ?_⟩
  intro S L C cap triples graphs four rich
  classical
  by_contra! hmany
  have mark : C ⊆ S.image Prod.fst := by
    intro x hx
    have hn := triples x hx
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => p.1 = x)).card)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mp hp⟩
  have hsize : C.card ≤ S.card := (Finset.card_le_card mark).trans Finset.card_image_le
  have hK : (max M N : ℕ) ≤ S.card := by
    have hz : 0 ≤ δ * S.card := by positivity
    exact_mod_cast (show ((max M N : ℕ) : ℝ) ≤ (S.card : ℝ) by
      linarith [(Nat.cast_le (α := ℝ)).mpr hsize])
  have hk0 : (0 : ℝ) ≤ (max M N : ℕ) := by positivity
  obtain ⟨a, b, hab, small, dense⟩ := block S C ((le_max_left _ _).trans hK)
    mark cap (by linarith)
  let D := C.filter (fun x => x ∈ Set.Icc a b)
  let A := S.filter (fun q => q.1 ∈ D)
  let B := S.filter (fun p => p.1 ∉ Set.Icc a b)
  have coords : A.image Prod.fst = D := by
    ext x
    constructor
    · rintro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (mark (Finset.mem_filter.mp hx).1)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩, rfl⟩
  have cover : A ∪ B ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨q, hq, sparse⟩ := few S.card ((le_max_right _ _).trans hK) A B a b hab
    (Finset.card_le_card cover)
    (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2)
    (fun p hp => (Finset.mem_filter.mp hp).2) (by
      rw [coords]
      intro x hx
      have eq : A.filter (fun q => q.1 = x) = S.filter (fun q => q.1 = x) := by
        ext p
        by_cases h : p.1 = x <;> simp [A, h, hx]
      rw [eq]
      exact triples x (Finset.mem_filter.mp hx).1)
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ cover)).trans (cap x))
    (fun m t => (Finset.card_le_card (Finset.filter_subset_filter _ cover)).trans (graphs m t))
    (by rw [coords]; exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans_lt dense)
  obtain ⟨hqS, hqD⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqC, _⟩ := Finset.mem_filter.mp hqD
  have lower := rich q hqS hqC
  have upper := count_directions S L a b q hqS four
  dsimp only at upper sparse
  have comparison := (Nat.cast_le (α := ℝ)).mpr upper
  rw [Nat.cast_add] at comparison
  have scale := mul_le_mul_of_nonneg_right (show ε ≤ δ / 2 from min_le_right _ _)
    (Nat.cast_nonneg (α := ℝ) S.card)
  have impossible : δ * S.card + (max M N : ℕ) < δ * S.card / 2 + δ / 2 * S.card := by
    apply (lower.trans_le comparison).trans_le
    exact add_le_add small (sparse.trans scale)
  linarith only [impossible, hk0]

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2
