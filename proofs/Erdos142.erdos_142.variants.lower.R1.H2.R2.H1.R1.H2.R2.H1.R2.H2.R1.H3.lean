import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
# A set with few three-term progressions is a union of few progression-free sets

Step H3 of reduction R1.H2.R2.H1.R1.H2.R2.H1.R2.H2.R1 of Erdős 142 (reduction by @LordMike): if a finite
set S of naturals contains at most k^3 (k + 1) / 2 three-term progressions, then S is the union
of 2k subsets with no three-term progression.

Proof.
* `OMAColour.colour`: averaging over all colourings with k colours (colourings of {0, ..., M}
  for a bound M on S), some colouring makes at most a 1/k^2 fraction of the progressions
  monochromatic. For a fixed progression, recolouring its last two points freely is an
  injection from (monochromatic colourings) × (k^2 pairs of colours) into all colourings
  (`upd_inj`).
* So at most k (k + 1) / 2 progressions are monochromatic. Remove the first point of each;
  the k colour classes of what is left are progression-free.
* `OMAPart.partition`: at most m (m + 1) / 2 points split into m progression-free sets.
  Going through a set in increasing order and keeping a point unless it completes a
  progression with two kept points gives a progression-free subset G that, together with
  the points 2b - a for a < b in G, covers the set, so the set has at most |G| (|G| + 1) / 2
  points (`greedy`); induct on m.
* The removed points are covered by k such sets, giving 2k sets in total (`cover3`).

The lemma apFree_iff is copied from reduction R3 of Erdős 142 (credit @mucoucah).
-/

namespace OMAPart

/-- No three-term progression of positive step. -/
def Free (G : Finset ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ a ∈ G ∧ a + d ∈ G ∧ a + 2 * d ∈ G

theorem pairs_le (G : Finset ℕ) :
    2 * ((G ×ˢ G).filter (fun p => p.1 < p.2)).card ≤ G.card * G.card - G.card := by
  have hsw : ((G ×ˢ G).filter (fun p => p.1 < p.2)).card
      ≤ ((G ×ˢ G).filter (fun p => p.2 < p.1)).card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hm := Finset.mem_product.mp hp'.1
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, hp'.2⟩)
    · intro p _ p' _ h
      exact Prod.swap_injective h
  have hun : ((G ×ˢ G).filter (fun p => p.1 < p.2)).card
      + ((G ×ˢ G).filter (fun p => p.2 < p.1)).card ≤ G.offDiag.card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_offDiag]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm := Finset.mem_product.mp h1
        exact ⟨hm.1, hm.2, by omega⟩
      · have hm := Finset.mem_product.mp h1
        exact ⟨hm.1, hm.2, by omega⟩
    · rw [Finset.disjoint_left]
      intro p h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      omega
  rw [Finset.offDiag_card] at hun
  omega

/-- Greedy in increasing order: a progression-free subset G with |R| ≤ |G| (|G| + 1) / 2. -/
theorem greedy (R : Finset ℕ) :
    ∃ G : Finset ℕ, G ⊆ R ∧ Free G ∧ 2 * R.card ≤ G.card * (G.card + 1) := by
  have key : ∃ G : Finset ℕ, G ⊆ R ∧ Free G ∧
      R ⊆ G ∪ ((G ×ˢ G).filter (fun p => p.1 < p.2)).image (fun p => 2 * p.2 - p.1) := by
    induction R using Finset.induction_on_max with
    | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, Finset.empty_subset _⟩
      rintro ⟨a, d, _, h, _⟩
      exact absurd h (Finset.notMem_empty _)
    | insert x s hx ih =>
      obtain ⟨G, hGs, hfree, hcov⟩ := ih
      have hlt : ∀ y ∈ G, y < x := fun y hy => hx y (hGs hy)
      by_cases hk : x ∈ ((G ×ˢ G).filter (fun p => p.1 < p.2)).image (fun p => 2 * p.2 - p.1)
      · refine ⟨G, hGs.trans (Finset.subset_insert _ _), hfree, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with e | hy'
        · rw [e]
          exact Finset.mem_union_right _ hk
        · exact hcov hy'
      · refine ⟨insert x G, Finset.insert_subset_insert _ hGs, ?_, ?_⟩
        · rintro ⟨a, d, hd, h1, h2, h3⟩
          rcases Finset.mem_insert.mp h3 with e3 | g3
          · have g1 : a ∈ G := by
              rcases Finset.mem_insert.mp h1 with e | g
              · omega
              · exact g
            have g2 : a + d ∈ G := by
              rcases Finset.mem_insert.mp h2 with e | g
              · omega
              · exact g
            apply hk
            rw [Finset.mem_image]
            exact ⟨(a, a + d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨g1, g2⟩,
              show a < a + d by omega⟩, show 2 * (a + d) - a = x by omega⟩
          · have l3 := hlt _ g3
            have g1 : a ∈ G := by
              rcases Finset.mem_insert.mp h1 with e | g
              · omega
              · exact g
            have g2 : a + d ∈ G := by
              rcases Finset.mem_insert.mp h2 with e | g
              · omega
              · exact g
            exact hfree ⟨a, d, hd, g1, g2, g3⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with e | hy'
          · rw [e]
            exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.mp (hcov hy') with h | h
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
            · apply Finset.mem_union_right
              rw [Finset.mem_image] at h ⊢
              obtain ⟨p, hp, e⟩ := h
              have hp' := Finset.mem_filter.mp hp
              have hm := Finset.mem_product.mp hp'.1
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_insert_of_mem hm.1, Finset.mem_insert_of_mem hm.2⟩, hp'.2⟩, e⟩
  obtain ⟨G, hG, hfree, hcov⟩ := key
  refine ⟨G, hG, hfree, ?_⟩
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le G
    (((G ×ˢ G).filter (fun p => p.1 < p.2)).image (fun p => 2 * p.2 - p.1))
  have h3 := Finset.card_image_le (s := (G ×ˢ G).filter (fun p => p.1 < p.2))
    (f := fun p => 2 * p.2 - p.1)
  have h4 := pairs_le G
  have h5 : G.card ≤ G.card * G.card := Nat.le_mul_self _
  have e : G.card * (G.card + 1) = G.card * G.card + G.card := by ring
  rw [e]
  omega

/-- At most m (m + 1) / 2 points split into m progression-free sets. -/
theorem partition : ∀ m : ℕ, ∀ R : Finset ℕ, 2 * R.card ≤ m * (m + 1) →
    ∃ B : Fin m → Finset ℕ, R ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ R ∧ Free (B i) := by
  intro m
  induction m with
  | zero =>
    intro R hR
    have h : R = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0, by rw [h]; exact Finset.empty_subset _, fun i => i.elim0⟩
  | succ m ih =>
    intro R hR
    obtain ⟨G, hG, hfree, hcard⟩ := greedy R
    have hsd : (R \ G).card + G.card = R.card := Finset.card_sdiff_add_card_eq_card hG
    have hrest : 2 * (R \ G).card ≤ m * (m + 1) := by
      rcases Nat.lt_or_ge G.card (m + 1) with h | h
      · have h' : G.card * (G.card + 1) ≤ m * (m + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [e] at hR
        omega
    obtain ⟨B, hcov, hB⟩ := ih (R \ G) hrest
    refine ⟨(Fin.cons G B : Fin (m + 1) → Finset ℕ), ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_biUnion]
      by_cases hxG : x ∈ G
      · exact ⟨0, Finset.mem_univ _, by rw [Fin.cons_zero]; exact hxG⟩
      · have h := hcov (Finset.mem_sdiff.mpr ⟨hx, hxG⟩)
        rw [Finset.mem_biUnion] at h
        obtain ⟨i, _, hi⟩ := h
        exact ⟨i.succ, Finset.mem_univ _, by rw [Fin.cons_succ]; exact hi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        exact ⟨hG, hfree⟩
      · rw [Fin.cons_succ]
        exact ⟨(hB j).1.trans Finset.sdiff_subset, (hB j).2⟩

end OMAPart

namespace OMAColour

theorem upd_inj {n k : ℕ} (ia ib ie : Fin n) (hab : ia ≠ ib) (hae : ia ≠ ie) (hbe : ib ≠ ie)
    (g g' : Fin n → Fin k) (i j i' j' : Fin k)
    (hg : g ia = g ib ∧ g ib = g ie) (hg' : g' ia = g' ib ∧ g' ib = g' ie)
    (h : Function.update (Function.update g ib i) ie j
      = Function.update (Function.update g' ib i') ie j') :
    g = g' ∧ i = i' ∧ j = j' := by
  have hx : ∀ x, Function.update (Function.update g ib i) ie j x
      = Function.update (Function.update g' ib i') ie j' x := fun x => congrFun h x
  have hj := hx ie
  rw [Function.update_self, Function.update_self] at hj
  have hi := hx ib
  rw [Function.update_of_ne hbe, Function.update_of_ne hbe, Function.update_self,
    Function.update_self] at hi
  have ha := hx ia
  rw [Function.update_of_ne hae, Function.update_of_ne hae, Function.update_of_ne hab,
    Function.update_of_ne hab] at ha
  refine ⟨?_, hi, hj⟩
  funext x
  by_cases h1 : x = ie
  · rw [h1, ← hg.2, ← hg'.2, ← hg.1, ← hg'.1]
    exact ha
  · by_cases h2 : x = ib
    · rw [h2, ← hg.1, ← hg'.1]
      exact ha
    · have h3 := hx x
      rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h2] at h3
      exact h3

/-- Averaging over all colourings: some colouring with k colours makes at most a 1/k^2
fraction of the three-term progressions of S monochromatic. Progressions are indexed by their
first two terms. -/
theorem colour (S : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ c : ℕ → Fin k,
      k * k * (((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ S)).filter
        (fun p => c p.1 = c p.2 ∧ c p.2 = c (2 * p.2 - p.1))).card
      ≤ ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ S)).card := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ S, x ≤ M :=
    ⟨S.sup id, fun x hx => Finset.le_sup (f := id) hx⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ S) := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨ix, hix⟩ : ∃ ix : ℕ → Fin (M + 1),
      ix = fun x => ⟨x % (M + 1), Nat.mod_lt x (Nat.succ_pos M)⟩ := ⟨_, rfl⟩
  have ixinj : ∀ x y : ℕ, x ≤ M → y ≤ M → ix x = ix y → x = y := by
    intro x y hx hy h
    rw [hix] at h
    have h' : x % (M + 1) = y % (M + 1) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact h'
  by_contra hno
  push Not at hno
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hper : ∀ p ∈ P, ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
      (fun g => g (ix p.1) = g (ix p.2) ∧ g (ix p.2) = g (ix (2 * p.2 - p.1)))).card * (k * k)
      ≤ Fintype.card (Fin (M + 1) → Fin k) := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hlt, he⟩ := hp
    have la := hM _ ha
    have lb := hM _ hb
    have le := hM _ he
    have hab : ix p.1 ≠ ix p.2 := fun h => by
      have := ixinj _ _ la lb h
      omega
    have hae : ix p.1 ≠ ix (2 * p.2 - p.1) := fun h => by
      have := ixinj _ _ la le h
      omega
    have hbe : ix p.2 ≠ ix (2 * p.2 - p.1) := fun h => by
      have := ixinj _ _ lb le h
      omega
    have hle : (((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
        (fun g => g (ix p.1) = g (ix p.2) ∧ g (ix p.2) = g (ix (2 * p.2 - p.1))))
        ×ˢ (Finset.univ : Finset (Fin k × Fin k))).card
        ≤ (Finset.univ : Finset (Fin (M + 1) → Fin k)).card := by
      apply Finset.card_le_card_of_injOn (fun z =>
        Function.update (Function.update z.1 (ix p.2) z.2.1) (ix (2 * p.2 - p.1)) z.2.2)
      · intro z _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro z hz z' hz' heq
        have m1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hz)).1).2
        have m2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hz')).1).2
        have key := upd_inj (ix p.1) (ix p.2) (ix (2 * p.2 - p.1)) hab hae hbe
          z.1 z'.1 z.2.1 z.2.2 z'.2.1 z'.2.2 m1 m2 heq
        exact Prod.ext key.1 (Prod.ext key.2.1 key.2.2)
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle
    exact hle
  have hswap : ∑ g : Fin (M + 1) → Fin k, (P.filter
      (fun p => g (ix p.1) = g (ix p.2) ∧ g (ix p.2) = g (ix (2 * p.2 - p.1)))).card
      = ∑ p ∈ P, ((Finset.univ : Finset (Fin (M + 1) → Fin k)).filter
        (fun g => g (ix p.1) = g (ix p.2) ∧ g (ix p.2) = g (ix (2 * p.2 - p.1)))).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlt : ∑ _g : Fin (M + 1) → Fin k, P.card
      < ∑ g : Fin (M + 1) → Fin k, k * k * (P.filter
        (fun p => g (ix p.1) = g (ix p.2) ∧ g (ix p.2) = g (ix (2 * p.2 - p.1)))).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hno (fun x => g (ix x)))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hswap] at hlt
  have hle := Finset.sum_le_sum hper
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at hle
  have hfin : Fintype.card (Fin (M + 1) → Fin k) * P.card
      < P.card * Fintype.card (Fin (M + 1) → Fin k) :=
    lt_of_lt_of_le (lt_of_lt_of_eq hlt (Nat.mul_comm _ _)) hle
  rw [Nat.mul_comm] at hfin
  exact lt_irrefl _ hfin

end OMAColour

namespace OMACover3

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem to_ap {G : Finset ℕ} (h : OMAPart.Free G) :
    (G : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
  rw [apFree_iff (by norm_num)]
  rintro ⟨a, d, hd, hterms⟩
  have h0 := hterms 0 (by norm_num)
  have h1 := hterms 1 (by norm_num)
  have h2 := hterms 2 (by norm_num)
  rw [Nat.zero_mul, Nat.add_zero] at h0
  rw [Nat.one_mul] at h1
  exact h ⟨a, d, hd, Finset.mem_coe.mp h0, Finset.mem_coe.mp h1, Finset.mem_coe.mp h2⟩

open scoped Classical in
/-- A set with at most k^3 (k + 1) / 2 three-term progressions is a union of 2k
progression-free subsets: k colour classes of a good colouring with one point of each
monochromatic progression removed, and k sets covering the removed points. -/
theorem cover3 (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hT : 2 * ((S.powersetCard 3).filter
      (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1)) :
    ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
  obtain ⟨T3, hT3⟩ : ∃ T3 : Finset (Finset ℕ), T3 = (S.powersetCard 3).filter
      (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d}) := ⟨_, rfl⟩
  rw [← hT3] at hT
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ S) := ⟨_, rfl⟩
  have memP : ∀ p, p ∈ P ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧ (p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ S) := by
    intro p
    rw [hP, Finset.mem_filter, Finset.mem_product]
  have hPT : P.card ≤ T3.card := by
    apply Finset.card_le_card_of_injOn (fun p => ({p.1, p.2, 2 * p.2 - p.1} : Finset ℕ))
    · intro p hp
      obtain ⟨⟨ha, hb⟩, hlt, he⟩ := (memP p).mp (Finset.mem_coe.mp hp)
      apply Finset.mem_coe.mpr
      rw [hT3, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, p.1, p.2 - p.1, by omega, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]
          exact ha
        · rw [h]
          exact hb
        · rw [h]
          exact he
      · exact Finset.card_eq_three.mpr
          ⟨p.1, p.2, 2 * p.2 - p.1, by omega, by omega, by omega, rfl⟩
      · rw [show p.1 + (p.2 - p.1) = p.2 by omega,
          show p.1 + 2 * (p.2 - p.1) = 2 * p.2 - p.1 by omega]
    · intro p hp q hq heq
      obtain ⟨_, hlt, _⟩ := (memP p).mp (Finset.mem_coe.mp hp)
      obtain ⟨_, hlt', _⟩ := (memP q).mp (Finset.mem_coe.mp hq)
      have heq' : ({p.1, p.2, 2 * p.2 - p.1} : Finset ℕ) = {q.1, q.2, 2 * q.2 - q.1} := heq
      have m1 : p.1 ∈ ({q.1, q.2, 2 * q.2 - q.1} : Finset ℕ) := by
        rw [← heq']
        simp
      have m2 : q.1 ∈ ({p.1, p.2, 2 * p.2 - p.1} : Finset ℕ) := by
        rw [heq']
        simp
      have m3 : 2 * p.2 - p.1 ∈ ({q.1, q.2, 2 * q.2 - q.1} : Finset ℕ) := by
        rw [← heq']
        simp
      have m4 : 2 * q.2 - q.1 ∈ ({p.1, p.2, 2 * p.2 - p.1} : Finset ℕ) := by
        rw [heq']
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3 m4
      exact Prod.ext (by omega) (by omega)
  obtain ⟨c, hc⟩ := OMAColour.colour S k hk
  rw [← hP] at hc
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Finset (ℕ × ℕ),
      Mn = P.filter (fun p => c p.1 = c p.2 ∧ c p.2 = c (2 * p.2 - p.1)) := ⟨_, rfl⟩
  rw [← hMn] at hc
  have hM2 : 2 * Mn.card ≤ k * (k + 1) := by
    have h1 : k * k * (2 * Mn.card) ≤ k * k * (k * (k + 1)) := by
      calc k * k * (2 * Mn.card) = 2 * (k * k * Mn.card) := by ring
        _ ≤ 2 * P.card := Nat.mul_le_mul_left 2 hc
        _ ≤ 2 * T3.card := Nat.mul_le_mul_left 2 hPT
        _ ≤ k ^ 3 * (k + 1) := hT
        _ = k * k * (k * (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hk hk)
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = Mn.image Prod.fst := ⟨_, rfl⟩
  have hR2 : 2 * R.card ≤ k * (k + 1) := by
    have h := Finset.card_image_le (s := Mn) (f := Prod.fst)
    rw [← hR] at h
    omega
  have hRS : R ⊆ S := by
    intro x hx
    rw [hR, Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [hMn, Finset.mem_filter] at hp
    exact ((memP p).mp hp.1).1.1
  obtain ⟨B', hcov', hB'⟩ := OMAPart.partition k R hR2
  obtain ⟨B0, hB0⟩ : ∃ B0 : Fin k → Finset ℕ,
      B0 = fun i => (S \ R).filter (fun x => c x = i) := ⟨_, rfl⟩
  have memB0 : ∀ i x, x ∈ B0 i ↔ (x ∈ S ∧ x ∉ R) ∧ c x = i := by
    intro i x
    rw [hB0]
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hB0free : ∀ i, OMAPart.Free (B0 i) := by
    intro i
    rintro ⟨a, d, hd, h1, h2, h3⟩
    obtain ⟨⟨s1, n1⟩, c1⟩ := (memB0 i a).mp h1
    obtain ⟨⟨s2, _⟩, c2⟩ := (memB0 i _).mp h2
    obtain ⟨⟨s3, _⟩, c3⟩ := (memB0 i _).mp h3
    apply n1
    rw [hR, Finset.mem_image]
    refine ⟨(a, a + d), ?_, rfl⟩
    rw [hMn, Finset.mem_filter, memP]
    have e : 2 * (a + d) - a = a + 2 * d := by omega
    refine ⟨⟨⟨s1, s2⟩, show a < a + d by omega, ?_⟩, ?_, ?_⟩
    · show 2 * (a + d) - a ∈ S
      rw [e]
      exact s3
    · show c a = c (a + d)
      rw [c1, c2]
    · show c (a + d) = c (2 * (a + d) - a)
      rw [e, c2, c3]
  refine ⟨Fin.append B0 B', ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_biUnion]
    by_cases hxR : x ∈ R
    · have h := hcov' hxR
      rw [Finset.mem_biUnion] at h
      obtain ⟨i, _, hi⟩ := h
      exact ⟨Fin.natAdd k i, Finset.mem_univ _, by rw [Fin.append_right]; exact hi⟩
    · exact ⟨Fin.castAdd k (c x), Finset.mem_univ _,
        by rw [Fin.append_left]; exact (memB0 _ _).mpr ⟨⟨hx, hxR⟩, rfl⟩⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact ⟨fun x hx => ((memB0 j x).mp hx).1.1, to_ap (hB0free j)⟩
    · rw [Fin.append_right]
      exact ⟨(hB' j).1.trans hRS, to_ap (hB' j).2⟩

end OMACover3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H1_R2_H2_R1.H3 :=
  fun S k hk hT => OMACover3.cover3 S k hk hT
