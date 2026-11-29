import OMAStatements.S_oeis_a297557
import Mathlib

namespace OMA.A297557Proof

open OMA.S_oeis_a297557

/-!
### Proof of A297557: `∀ n ≥ 12, a n = a (n - 3)`

We prove by strong induction that for every `n ≥ 9`:
* `α(T_n) = expectedAlpha n`, where
  `expectedAlpha (3k) = (3k^2 + 3k + 2)/2`,
  `expectedAlpha (3k+1) = (3k^2 + 5k + 2)/2`,
  `expectedAlpha (3k+2) = (3k^2 + 7k + 4)/2`.
* The maximum independent sets of `T_n` are:
  - `{C0 n}` (size 1) when `n % 3 = 0`,
  - `Sol1 n` (size 27 = 3 rotations × 9 corner variants) when `n % 3 = 1`,
  - `Sol2 n` (size 27 = 3 rotations × 9 corner variants) when `n % 3 = 2`.
Hence `a n = if n % 3 = 0 then 1 else 27` for all `n ≥ 9`, giving `a n = a (n - 3)` for all `n ≥ 12`.
-/

/-! ### Section 1: Basic Graph Infrastructure -/

def IsIndep (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ V n ∧ ∀ p ∈ S, ∀ q ∈ S, ¬ Adj p q

lemma mem_V_iff {n : ℕ} {p : ℕ × ℕ} : p ∈ V n ↔ p.1 + p.2 ≤ n := by
  simp only [V, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma mem_indepSets_iff {n : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ indepSets n ↔ IsIndep n S := by
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset, IsIndep]

lemma Adj_symm {p q : ℕ × ℕ} (h : Adj p q) : Adj q p := by
  unfold Adj at h ⊢; omega

lemma Adj_irrefl (p : ℕ × ℕ) : ¬ Adj p p := by
  unfold Adj; omega

/-- 120° counterclockwise rotation of `V n`: `(i, j) ↦ (j, n - i - j)`. -/
def rot (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, n - p.1 - p.2)

lemma rot_mem_V {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) : rot n p ∈ V n := by
  rw [mem_V_iff] at hp ⊢; simp only [rot]; omega

lemma rot_rot_rot {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ V n) :
    rot n (rot n (rot n p)) = p := by
  rw [mem_V_iff] at hp
  rcases p with ⟨i, j⟩
  simp only [rot, Prod.mk.injEq] at hp ⊢
  omega

lemma rot_injOn (n : ℕ) : Set.InjOn (rot n) (V n : Set (ℕ × ℕ)) := by
  intro p hp q hq h
  have hp' := rot_rot_rot (Finset.mem_coe.1 hp)
  have hq' := rot_rot_rot (Finset.mem_coe.1 hq)
  rw [← hp', ← hq', h]

lemma rot_adj {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ V n) (hq : q ∈ V n) (h : Adj p q) :
    Adj (rot n p) (rot n q) := by
  rw [mem_V_iff] at hp hq
  unfold Adj at h ⊢
  unfold rot
  omega

def rotSet (n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (rot n)

lemma rotSet_card {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    (rotSet n S).card = S.card :=
  Finset.card_image_of_injOn (fun _p hp _q hq h => rot_injOn n (hS hp) (hS hq) h)

lemma rotSet_rotSet_rotSet {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) :
    rotSet n (rotSet n (rotSet n S)) = S := by
  ext p
  simp only [rotSet, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨r, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    rwa [rot_rot_rot (hS hs)]
  · intro hp
    exact ⟨rot n (rot n p), ⟨rot n p, ⟨p, hp, rfl⟩, rfl⟩, rot_rot_rot (hS hp)⟩

lemma rotSet_isIndep {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    IsIndep n (rotSet n S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    exact rot_mem_V (hS.1 hq)
  · intro p hp q hq hadj
    rcases Finset.mem_image.1 hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.1 hq with ⟨q', hq', rfl⟩
    have h1 := rot_adj (rot_mem_V (hS.1 hp')) (rot_mem_V (hS.1 hq')) hadj
    have h2 := rot_adj (rot_mem_V (rot_mem_V (hS.1 hp'))) (rot_mem_V (rot_mem_V (hS.1 hq'))) h1
    rw [rot_rot_rot (hS.1 hp'), rot_rot_rot (hS.1 hq')] at h2
    exact hS.2 p' hp' q' hq' h2

lemma mem_rotSet_iff {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ V n) {p : ℕ × ℕ} (hp : p ∈ V n) :
    p ∈ rotSet n S ↔ rot n (rot n p) ∈ S := by
  simp only [rotSet, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [rot_rot_rot (hS hq)]
  · intro h
    exact ⟨rot n (rot n p), h, rot_rot_rot hp⟩

/-- Shift `T_{n-2}` down by 2 rows into `{p ∈ V n | 2 ≤ p.1}`. -/
def shiftDown (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun p => (p.1 + 2, p.2))

def unshiftDown (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.filter (fun p => 2 ≤ p.1)).image (fun p => (p.1 - 2, p.2))

lemma unshiftDown_card (S : Finset (ℕ × ℕ)) :
    (unshiftDown S).card = (S.filter (fun p => 2 ≤ p.1)).card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  rcases p with ⟨i1, j1⟩; rcases q with ⟨i2, j2⟩
  simp only [Prod.mk.injEq] at h ⊢
  omega

lemma unshiftDown_isIndep {n : ℕ} (hn : 2 ≤ n) {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    IsIndep (n - 2) (unshiftDown S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.1 hq with ⟨hqS, hq2⟩
    have hqV := mem_V_iff.1 (hS.1 hqS)
    rw [mem_V_iff]; dsimp; omega
  · intro p hp q hq hadj
    rcases Finset.mem_image.1 hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.1 hq with ⟨q', hq', rfl⟩
    rcases Finset.mem_filter.1 hp' with ⟨hp'S, hp'2⟩
    rcases Finset.mem_filter.1 hq' with ⟨hq'S, hq'2⟩
    apply hS.2 p' hp'S q' hq'S
    unfold Adj at hadj ⊢; dsimp at hadj; omega

lemma shiftDown_isIndep {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    IsIndep (n + 2) (shiftDown S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    have hqV := mem_V_iff.1 (hS.1 hq)
    rw [mem_V_iff]; dsimp; omega
  · intro p hp q hq hadj
    rcases Finset.mem_image.1 hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.1 hq with ⟨q', hq', rfl⟩
    apply hS.2 p' hp' q' hq'
    unfold Adj at hadj ⊢; dsimp at hadj; omega

lemma unshiftDown_shiftDown (S : Finset (ℕ × ℕ)) : unshiftDown (shiftDown S) = S := by
  ext ⟨i, j⟩
  simp only [unshiftDown, shiftDown, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨⟨c, d⟩, hcd, h1⟩, _⟩, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    have hci : c = i := by omega
    have hdj : d = j := by omega
    subst hci; subst hdj; exact hcd
  · intro h
    exact ⟨(i + 2, j), ⟨⟨(i, j), h, rfl⟩, by omega⟩, by simp⟩

lemma shiftDown_unshiftDown {S : Finset (ℕ × ℕ)} :
    shiftDown (unshiftDown S) = S.filter (fun p => 2 ≤ p.1) := by
  ext ⟨i, j⟩
  simp only [shiftDown, unshiftDown, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨c, d⟩, ⟨hcd, hc⟩, h1⟩, h2⟩
    simp only [Prod.mk.injEq] at h1 h2 hc
    have hci : c = i := by omega
    have hdj : d = j := by omega
    subst hci; subst hdj; exact ⟨hcd, by omega⟩
  · rintro ⟨hS, hi⟩
    exact ⟨(i - 2, j), ⟨(i, j), ⟨hS, hi⟩, rfl⟩, by simp [Nat.sub_add_cancel hi]⟩

/-- Unshift central `T_{n-6}` from `{p ∈ V n | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 ≤ n - 2}`. -/
def unshiftCenter (n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 ≤ n - 2)).image (fun p => (p.1 - 2, p.2 - 2))

lemma unshiftCenter_card (n : ℕ) (S : Finset (ℕ × ℕ)) :
    (unshiftCenter n S).card =
      (S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 ≤ n - 2)).card := by
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  rcases p with ⟨i1, j1⟩; rcases q with ⟨i2, j2⟩
  simp only [Prod.mk.injEq] at h ⊢; omega

lemma unshiftCenter_isIndep {n : ℕ} (hn : 6 ≤ n) {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    IsIndep (n - 6) (unshiftCenter n S) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.1 hq with ⟨_, h1, h2, h3⟩
    rw [mem_V_iff]; dsimp; omega
  · intro p hp q hq hadj
    rcases Finset.mem_image.1 hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.1 hq with ⟨q', hq', rfl⟩
    rcases Finset.mem_filter.1 hp' with ⟨hp'S, h1, h2, _⟩
    rcases Finset.mem_filter.1 hq' with ⟨hq'S, h3, h4, _⟩
    apply hS.2 p' hp'S q' hq'S
    unfold Adj at hadj ⊢; dsimp at hadj; omega

/-- Generic clique cover bound: if `C` is a list of cliques covering `A`, then `(S ∩ A).card ≤ C.length`. -/
def IsClique (K : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Adj p q

lemma card_inter_clique_le_one {n : ℕ} {S K : Finset (ℕ × ℕ)}
    (hS : IsIndep n S) (hK : IsClique K) : (S ∩ K).card ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  by_contra hne
  exact hS.2 p (Finset.mem_inter.1 hp).1 q (Finset.mem_inter.1 hq).1
    (hK p (Finset.mem_inter.1 hp).2 q (Finset.mem_inter.1 hq).2 hne)

lemma card_le_clique_cover {n : ℕ} {S A : Finset (ℕ × ℕ)} (hS : IsIndep n S)
    (C : List (Finset (ℕ × ℕ)))
    (hC : ∀ K ∈ C, IsClique K)
    (hcov : ∀ v ∈ A, ∃ K ∈ C, v ∈ K) :
    (S ∩ A).card ≤ C.length := by
  induction C generalizing A with
  | nil =>
    have hA : S ∩ A = ∅ := by
      ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro _ hv; obtain ⟨K, hK, _⟩ := hcov v hv; simp at hK
    rw [hA]; simp
  | cons K Cs ih =>
    have hsplit : (S ∩ A).card ≤ (S ∩ K).card + (S ∩ (A \ K)).card := by
      have hsub : S ∩ A ⊆ (S ∩ K) ∪ (S ∩ (A \ K)) := by
        intro v hv
        rcases Finset.mem_inter.1 hv with ⟨hvS, hvA⟩
        by_cases hvK : v ∈ K
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hvS, hvK⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hvS, Finset.mem_sdiff.2 ⟨hvA, hvK⟩⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 : (S ∩ K).card ≤ 1 := card_inter_clique_le_one hS (hC K (List.mem_cons_self ..))
    have h2 : (S ∩ (A \ K)).card ≤ Cs.length := by
      refine ih (fun K' hK' => hC K' (List.mem_cons_of_mem K hK')) ?_
      intro v hv
      rcases Finset.mem_sdiff.1 hv with ⟨hvA, hvK⟩
      obtain ⟨K', hK', hvK'⟩ := hcov v hvA
      rcases List.mem_cons.1 hK' with rfl | hK's
      · contradiction
      · exact ⟨K', hK's, hvK'⟩
    simp only [List.length_cons]
    omega

/-- Equality in a disjoint clique cover forces every clique to intersect `S` in size 1. -/
lemma eq_clique_cover_inter_one {n : ℕ} {S A : Finset (ℕ × ℕ)} (hS : IsIndep n S)
    {ι : Type*} (I : Finset ι) (K : ι → Finset (ℕ × ℕ))
    (hK : ∀ i ∈ I, IsClique (K i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hcov : ∀ v ∈ A, ∃ i ∈ I, v ∈ K i)
    (hsub : ∀ i ∈ I, K i ⊆ A)
    (heq : (S ∩ A).card = I.card) :
    ∀ i ∈ I, (S ∩ K i).card = 1 := by
  have hpart : S ∩ A = I.biUnion (fun i => S ∩ K i) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hvS, hvA⟩
      obtain ⟨i, hi, hvK⟩ := hcov v hvA
      exact ⟨i, hi, hvS, hvK⟩
    · rintro ⟨i, hi, hvS, hvK⟩
      exact ⟨hvS, hsub i hi hvK⟩
  have hcard : (S ∩ A).card = ∑ i ∈ I, (S ∩ K i).card := by
    rw [hpart, Finset.card_biUnion]
    intro i hi j hj hij
    exact (hdisj i hi j hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hle : ∀ i ∈ I, (S ∩ K i).card ≤ 1 := fun i hi => card_inter_clique_le_one hS (hK i hi)
  intro i hi
  by_contra hne
  have hlt : (S ∩ K i).card < 1 := lt_of_le_of_ne (hle i hi) hne
  have hsum_lt : ∑ j ∈ I, (S ∩ K j).card < ∑ _j ∈ I, 1 :=
    Finset.sum_lt_sum hle ⟨i, hi, hlt⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_lt
  omega

/-! ### Section 2: Zig-Zag Strip Lemmas -/

def zz (t : ℕ) : ℕ × ℕ := (t % 2, t / 2)

lemma zz_inj : Function.Injective zz := by
  intro t₁ t₂ h
  simp only [zz, Prod.mk.injEq] at h; omega

lemma zz_adj {t₁ t₂ : ℕ} (h1 : t₁ < t₂) (h2 : t₂ ≤ t₁ + 2) : Adj (zz t₁) (zz t₂) := by
  unfold Adj zz; omega

lemma zz_mem_V {n t : ℕ} (ht : t < 2 * n + 1) : zz t ∈ V n := by
  rw [mem_V_iff]; unfold zz; omega

def Strip2 (n : ℕ) : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1)

lemma Strip2_eq_image_zz (n : ℕ) :
    Strip2 n = (Finset.range (2 * n + 1)).image zz := by
  ext ⟨i, j⟩
  simp only [Strip2, Finset.mem_filter, mem_V_iff, Finset.mem_image, Finset.mem_range, zz,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hij, hi⟩
    exact ⟨2 * j + i, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    omega

/-- A subset of `Finset.range L` with pairwise gap at least 3. -/
def Gap3 (L : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.range L ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → x + 3 ≤ y

lemma gap3_of_indep_zz {n L : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    Gap3 L ((Finset.range L).filter (fun t => zz t ∈ S)) := by
  refine ⟨Finset.filter_subset _ _, fun x hx y hy hxy => ?_⟩
  rcases Finset.mem_filter.1 hx with ⟨_, hxS⟩
  rcases Finset.mem_filter.1 hy with ⟨_, hyS⟩
  by_contra hlt
  exact hS.2 (zz x) hxS (zz y) hyS (zz_adj hxy (by omega))

lemma card_inter_zz_eq {L : ℕ} (S : Finset (ℕ × ℕ)) :
    (S ∩ (Finset.range L).image zz).card = ((Finset.range L).filter (fun t => zz t ∈ S)).card := by
  have h : S ∩ (Finset.range L).image zz = ((Finset.range L).filter (fun t => zz t ∈ S)).image zz := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hpS, t, ht, rfl⟩; exact ⟨t, ⟨ht, hpS⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htS⟩, rfl⟩; exact ⟨htS, t, ht, rfl⟩
  rw [h, Finset.card_image_of_injective _ zz_inj]

lemma gap3_card_le : ∀ (L : ℕ) (A : Finset ℕ), Gap3 L A → A.card ≤ (L + 2) / 3 := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro A hA
    by_cases hL : L ≤ 3
    · have hle1 : A.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
        have hxL := Finset.mem_range.1 (hA.1 hx)
        have hyL := Finset.mem_range.1 (hA.1 hy)
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hA.2 x hx y hy h; omega
        · have := hA.2 y hy x hx h; omega
      rcases L with _ | L
      · have h0 : A = ∅ := Finset.subset_empty.1 (by simpa using hA.1)
        rw [h0]; simp
      · omega
    · let A_lo := A.filter (fun x => x < 3)
      let A_hi := (A.filter (fun x => 3 ≤ x)).image (fun x => x - 3)
      have hlo : A_lo.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
        rcases Finset.mem_filter.1 hx with ⟨hxA, hx3⟩
        rcases Finset.mem_filter.1 hy with ⟨hyA, hy3⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hA.2 x hxA y hyA h; omega
        · have := hA.2 y hyA x hxA h; omega
      have hhi_gap : Gap3 (L - 3) A_hi := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
          rcases Finset.mem_filter.1 hy with ⟨hyA, hy3⟩
          have hyL := Finset.mem_range.1 (hA.1 hyA)
          exact Finset.mem_range.2 (by omega)
        · intro x hx y hy hxy
          rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
          rcases Finset.mem_filter.1 hx' with ⟨hx'A, hx'3⟩
          rcases Finset.mem_filter.1 hy' with ⟨hy'A, hy'3⟩
          have := hA.2 x' hx'A y' hy'A (by omega); omega
      have hhi_card : A_hi.card = (A.filter (fun x => 3 ≤ x)).card := by
        refine Finset.card_image_of_injOn fun x hx y hy h => ?_
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; omega
      have hhi_le := ih (L - 3) (by omega) A_hi hhi_gap
      have hsplit : A.card = A_lo.card + (A.filter (fun x => 3 ≤ x)).card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x < 3)
        simp only [not_lt] at h1
        exact h1.symm
      omega

/-- On `range (3*m + 1)`, the unique `Gap3` set of size `m + 1` is `{0, 3, 6, ..., 3*m}`. -/
lemma gap3_unique_mod1 (m : ℕ) (A : Finset ℕ) (hA : Gap3 (3 * m + 1) A) (hcard : A.card = m + 1) :
    A = (Finset.range (m + 1)).image (fun r => 3 * r) := by
  induction m generalizing A with
  | zero =>
    have hsub : A ⊆ {0} := by simpa using hA.1
    have h1 : A.card = 1 := hcard
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp [h1])
    simpa using heq
  | succ m ih =>
    have h0 : 0 ∈ A := by
      by_contra h0
      have hsub : A.image (fun x => x - 1) ⊆ Finset.range (3 * m + 3) := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        have hxL := Finset.mem_range.1 (hA.1 hx)
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        exact Finset.mem_range.2 (by omega)
      have hgap' : Gap3 (3 * m + 3) (A.image (fun x => x - 1)) := by
        refine ⟨hsub, fun x hx y hy hxy => ?_⟩
        rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
        have hx0 : x' ≠ 0 := fun h => h0 (h ▸ hx')
        have hy0 : y' ≠ 0 := fun h => h0 (h ▸ hy')
        have := hA.2 x' hx' y' hy' (by omega); omega
      have hcard' : (A.image (fun x => x - 1)).card = A.card := by
        refine Finset.card_image_of_injOn fun x hx y hy h => ?_
        have hx0 : x ≠ 0 := fun h' => h0 (h' ▸ hx)
        have hy0 : y ≠ 0 := fun h' => h0 (h' ▸ hy)
        omega
      have hle := gap3_card_le (3 * m + 3) _ hgap'
      omega
    have h12 : ∀ x ∈ A, x ≠ 0 → 3 ≤ x := fun x hx hne => by
      have := hA.2 0 h0 x hx (by omega); omega
    let A' := (A.erase 0).image (fun x => x - 3)
    have hA'_gap : Gap3 (3 * m + 1) A' := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_erase.1 hx with ⟨hne, hxA⟩
        have hxL := Finset.mem_range.1 (hA.1 hxA)
        have := h12 x hxA hne
        exact Finset.mem_range.2 (by omega)
      · intro x hx y hy hxy
        rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
        rcases Finset.mem_erase.1 hx' with ⟨hxne, hxA⟩
        rcases Finset.mem_erase.1 hy' with ⟨hyne, hyA⟩
        have := h12 x' hxA hxne; have := h12 y' hyA hyne
        have := hA.2 x' hxA y' hyA (by omega); omega
    have hA'_card : A'.card = m + 1 := by
      have hinj : (A.erase 0).card = A'.card := by
        symm; refine Finset.card_image_of_injOn fun x hx y hy h => ?_
        have hx1 := h12 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
        have hy1 := h12 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
        omega
      rw [← hinj, Finset.card_erase_of_mem h0, hcard]; omega
    have hrec := ih A' hA'_gap hA'_card
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact ⟨0, by omega, by omega⟩
      · have hx3 := h12 x hx hx0
        have hmem : x - 3 ∈ A' := Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hx0, hx⟩, rfl⟩
        rw [hrec] at hmem
        rcases Finset.mem_image.1 hmem with ⟨r, hr, hrEq⟩
        exact ⟨r + 1, by have := Finset.mem_range.1 hr; omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      rcases r with _ | r
      · simpa using h0
      · have hmem : 3 * r ∈ A' := by
          rw [hrec]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), rfl⟩
        rcases Finset.mem_image.1 hmem with ⟨y, hy, hyEq⟩
        rcases Finset.mem_erase.1 hy with ⟨hyne, hyA⟩
        have hy3 := h12 y hyA hyne
        have : y = 3 * (r + 1) := by omega
        rwa [← this]

/-- On `range (3*m)`, any `Gap3` set `A` of size `m` picks `3*r + δ r` for a monotone `δ : ℕ → ℕ` with `δ r ≤ 2`. -/
lemma gap3_mod0_exists_delta (m : ℕ) (A : Finset ℕ) (hA : Gap3 (3 * m) A) (hcard : A.card = m) :
    ∃ δ : ℕ → ℕ, (∀ r < m, δ r ≤ 2) ∧ (∀ r, r + 1 < m → δ r ≤ δ (r + 1)) ∧
      A = (Finset.range m).image (fun r => 3 * r + δ r) := by
  induction m generalizing A with
  | zero =>
    have h0 : A = ∅ := Finset.card_eq_zero.1 hcard
    exact ⟨fun _ => 0, fun _ h => by omega, fun _ h => by omega, by simp [h0]⟩
  | succ m ih =>
    -- Split A into A ∩ {0,1,2} (size 1) and rest shifted by 3 (size m)
    let A_lo := A.filter (fun x => x < 3)
    let A_hi := (A.filter (fun x => 3 ≤ x)).image (fun x => x - 3)
    have hlo_le : A_lo.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
      rcases Finset.mem_filter.1 hx with ⟨hxA, hx3⟩
      rcases Finset.mem_filter.1 hy with ⟨hyA, hy3⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hA.2 x hxA y hyA h; omega
      · have := hA.2 y hyA x hxA h; omega
    have hhi_gap : Gap3 (3 * m) A_hi := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.1 hx with ⟨hxA, hx3⟩
        have hxL := Finset.mem_range.1 (hA.1 hxA)
        exact Finset.mem_range.2 (by omega)
      · intro x hx y hy hxy
        rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
        rcases Finset.mem_filter.1 hx' with ⟨hx'A, _⟩
        rcases Finset.mem_filter.1 hy' with ⟨hy'A, _⟩
        have := hA.2 x' hx'A y' hy'A (by omega); omega
    have hhi_card_eq : A_hi.card = (A.filter (fun x => 3 ≤ x)).card := by
      refine Finset.card_image_of_injOn fun x hx y hy h => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; omega
    have hhi_le : A_hi.card ≤ m := by
      have := gap3_card_le (3 * m) A_hi hhi_gap; omega
    have hsplit : A.card = A_lo.card + (A.filter (fun x => 3 ≤ x)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => x < 3)
      simp only [not_lt] at h1; exact h1.symm
    have hlo_eq : A_lo.card = 1 := by omega
    have hhi_eq : A_hi.card = m := by omega
    obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.1 hlo_eq
    have hd₀_mem : d₀ ∈ A_lo := by rw [hd₀]; simp
    rcases Finset.mem_filter.1 hd₀_mem with ⟨hd₀A, hd₀3⟩
    obtain ⟨δ', hδ'le, hδ'mono, hA'eq⟩ := ih A_hi hhi_gap hhi_eq
    let δ : ℕ → ℕ := fun r => if r = 0 then d₀ else δ' (r - 1)
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro r hr
      rcases r with _ | r
      · simp only [δ, ↓reduceIte]; omega
      · simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact hδ'le r (by omega)
    · intro r hr
      rcases r with _ | r
      · simp only [δ, ↓reduceIte, zero_add, one_ne_zero, Nat.sub_self]
        have hmem' : 3 * 0 + δ' 0 ∈ A_hi := by
          rw [hA'eq]; exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
        rcases Finset.mem_image.1 hmem' with ⟨y, hy, hyEq⟩
        rcases Finset.mem_filter.1 hy with ⟨hyA, hy3⟩
        have hgap := hA.2 d₀ hd₀A y hyA (by omega)
        omega
      · simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact hδ'mono r (by omega)
    · ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        by_cases hx3 : x < 3
        · have hxlo : x ∈ A_lo := Finset.mem_filter.2 ⟨hx, hx3⟩
          rw [hd₀, Finset.mem_singleton] at hxlo
          exact ⟨0, by omega, by simp [δ, hxlo]⟩
        · have hmem : x - 3 ∈ A_hi := Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, by omega⟩, rfl⟩
          rw [hA'eq] at hmem
          rcases Finset.mem_image.1 hmem with ⟨r, hr, hrEq⟩
          exact ⟨r + 1, by have := Finset.mem_range.1 hr; omega, by
            simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; omega⟩
      · rintro ⟨r, hr, rfl⟩
        rcases r with _ | r
        · simp only [δ, ↓reduceIte, mul_zero, zero_add]; exact hd₀A
        · simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          have hmem : 3 * r + δ' r ∈ A_hi := by
            rw [hA'eq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), rfl⟩
          rcases Finset.mem_image.1 hmem with ⟨y, hy, hyEq⟩
          rcases Finset.mem_filter.1 hy with ⟨hyA, hy3⟩
          have : y = 3 * (r + 1) + δ' r := by omega
          rwa [← this]

/-- On `range (3*m + 2)`, any `Gap3` set `A` of size `m + 1` has `A = {3*r + (if p ≤ r then 1 else 0) | r ≤ m}` for some `p ≤ m + 1`. -/
lemma gap3_mod2_exists_jump (m : ℕ) (A : Finset ℕ) (hA : Gap3 (3 * m + 2) A) (hcard : A.card = m + 1) :
    ∃ p ≤ m + 1, A = (Finset.range (m + 1)).image (fun r => 3 * r + if p ≤ r then 1 else 0) := by
  have hA' : Gap3 (3 * (m + 1)) A :=
    ⟨hA.1.trans (Finset.range_mono (by omega)), hA.2⟩
  obtain ⟨δ, hδle, hδmono, hAeq⟩ := gap3_mod0_exists_delta (m + 1) A hA' hcard
  have hmono_all : ∀ a b, a ≤ b → b < m + 1 → δ a ≤ δ b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (ih (by omega)) (hδmono (a + d) (by omega))
  have hδ1 : ∀ r < m + 1, δ r ≤ 1 := by
    intro r hr
    have hmem : 3 * m + δ m ∈ A := by
      rw [hAeq]; exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), rfl⟩
    have hmL := Finset.mem_range.1 (hA.1 hmem)
    have := hmono_all r m (by omega) (by omega)
    omega
  -- Find least p ≤ m + 1 where δ p = 1 (or p = m + 1 if all 0)
  let S1 := (Finset.range (m + 1)).filter (fun r => δ r = 1)
  by_cases hS1 : S1.Nonempty
  · let p := S1.min' hS1
    have hp_mem : p ∈ S1 := Finset.min'_mem S1 hS1
    rcases Finset.mem_filter.1 hp_mem with ⟨hp_rng, hδp⟩
    have hp_lt : p < m + 1 := Finset.mem_range.1 hp_rng
    refine ⟨p, by omega, ?_⟩
    rw [hAeq]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    refine exists_congr fun r => and_congr_right fun hr_lt => ?_
    by_cases hpr : p ≤ r
    · rw [if_pos hpr]
      have h1 := hmono_all p r hpr hr_lt
      have h2 := hδ1 r hr_lt
      have : δ r = 1 := by omega
      rw [this]
    · rw [if_neg hpr]
      have hne1 : δ r ≠ 1 := fun h => by
        have hmem : r ∈ S1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hr_lt, h⟩
        have := Finset.min'_le S1 r hmem
        omega
      have h2 := hδ1 r hr_lt
      have : δ r = 0 := by omega
      rw [this]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS1
    refine ⟨m + 1, le_rfl, ?_⟩
    rw [hAeq]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    refine exists_congr fun r => and_congr_right fun hr_lt => ?_
    rw [if_neg (by omega)]
    have hne1 : δ r ≠ 1 := fun h => by
      have : r ∈ S1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hr_lt, h⟩
      rw [hS1] at this; exact Finset.notMem_empty r this
    have h2 := hδ1 r hr_lt
    have : δ r = 0 := by omega
    rw [this]

/-! ### Section 3: Explicit Target Families `C0`, `Sol1`, `Sol2` -/

def expectedAlpha (n : ℕ) : ℕ :=
  if n % 3 = 0 then (n * n + 3 * n + 6) / 6 else (n + 1) * (n + 2) / 6

def colorClass (n c : ℕ) : Finset (ℕ × ℕ) :=
  (V n).filter (fun p => (p.1 + 2 * p.2) % 3 = c)

def C0 (n : ℕ) : Finset (ℕ × ℕ) := colorClass n 0
def C2 (n : ℕ) : Finset (ℕ × ℕ) := colorClass n 2

lemma colorClass_isIndep (n c : ℕ) : IsIndep n (colorClass n c) := by
  refine ⟨Finset.filter_subset _ _, fun p hp q hq hadj => ?_⟩
  have h1 := (Finset.mem_filter.1 hp).2
  have h2 := (Finset.mem_filter.1 hq).2
  unfold Adj at hadj
  omega

/-- Cardinality of `colorClass n c` computed cleanly by row sums. -/
lemma colorClass_card (n c : ℕ) (hc : c < 3) :
    (colorClass n c).card =
      if n % 3 = 0 then (if c = 0 then (n * n + 3 * n + 6) / 6 else (n * n + 3 * n) / 6)
      else (n + 1) * (n + 2) / 6 := by
  induction n with
  | zero =>
    rcases c with _ | _ | _ | c
    · decide
    · decide
    · decide
    · omega
  | succ n ih =>
    -- Split colorClass (n+1) c into colorClass n c and anti-diagonal i + j = n + 1
    have hsplit : colorClass (n + 1) c = colorClass n c ∪
        ((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = c)).image
          (fun i => (i, n + 1 - i)) := by
      ext ⟨i, j⟩
      simp only [colorClass, Finset.mem_union, Finset.mem_filter, mem_V_iff, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hij, hcol⟩
        by_cases hle : i + j ≤ n
        · exact Or.inl ⟨hle, hcol⟩
        · have hj : j = n + 1 - i := by omega
          exact Or.inr ⟨i, ⟨by omega, by rwa [← hj]⟩, rfl, hj.symm⟩
      · rintro (⟨hij, hcol⟩ | ⟨a, ⟨ha, hcol⟩, rfl, rfl⟩)
        · exact ⟨by omega, hcol⟩
        · exact ⟨by omega, hcol⟩
    have hdisj : Disjoint (colorClass n c)
        (((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = c)).image
          (fun i => (i, n + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := mem_V_iff.1 (Finset.mem_filter.1 hp1).1
      rcases Finset.mem_image.1 hp2 with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      dsimp at h1; omega
    have hinj : (((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = c)).image
        (fun i => (i, n + 1 - i))).card =
        ((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = c)).card := by
      refine Finset.card_image_of_injOn fun a _ b _ h => ?_
      simp only [Prod.mk.injEq] at h; exact h.1
    -- Count elements of range (m) with i % 3 = r
    have hdiag : ∀ (m r : ℕ), r < 3 →
        ((Finset.range m).filter (fun i => i % 3 = r)).card =
          m / 3 + if r < m % 3 then 1 else 0 := by
      intro m r hr
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.range_add_one, Finset.filter_insert]
        have hdm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
        by_cases h1 : m % 3 = r
        · rw [if_pos h1, Finset.card_insert_of_notMem (by simp), ihm]
          split_ifs <;> omega
        · rw [if_neg h1, ihm]
          split_ifs <;> omega
    have hmod_eq : ∀ i ∈ Finset.range (n + 2),
        ((i + 2 * (n + 1 - i)) % 3 = c) ↔ (i % 3 = (2 * (n + 1) + 2 * c) % 3) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      omega
    have hdiag_card : ((Finset.range (n + 2)).filter (fun i => (i + 2 * (n + 1 - i)) % 3 = c)).card =
        (n + 2) / 3 + if (2 * (n + 1) + 2 * c) % 3 < (n + 2) % 3 then 1 else 0 := by
      rw [Finset.filter_congr hmod_eq]
      exact hdiag (n + 2) ((2 * (n + 1) + 2 * c) % 3) (Nat.mod_lt _ (by omega))
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hinj, ih, hdiag_card]
    clear hsplit hdisj hinj ih hdiag hmod_eq hdiag_card
    set q := n / 3
    have hnr : n = 3 * q + n % 3 := (Nat.div_add_mod n 3).symm
    rcases Nat.even_mul_succ_self q with ⟨s, hs⟩
    have hq2 : q * (q + 1) = 2 * s := by omega
    have h1 : (3 * q * (3 * q) + 3 * (3 * q) + 6) / 6 = 3 * s + 1 := by
      have : 3 * q * (3 * q) + 3 * (3 * q) + 6 = 6 * (3 * s + 1) := by
        calc 3 * q * (3 * q) + 3 * (3 * q) + 6 = 9 * (q * (q + 1)) + 6 := by ring
          _ = 9 * (2 * s) + 6 := by rw [hq2]
          _ = 6 * (3 * s + 1) := by ring
      omega
    have h2 : (3 * q * (3 * q) + 3 * (3 * q)) / 6 = 3 * s := by
      have : 3 * q * (3 * q) + 3 * (3 * q) = 6 * (3 * s) := by
        calc 3 * q * (3 * q) + 3 * (3 * q) = 9 * (q * (q + 1)) := by ring
          _ = 9 * (2 * s) := by rw [hq2]
          _ = 6 * (3 * s) := by ring
      omega
    have h3 : (3 * q + 1 + 1) * (3 * q + 1 + 2) / 6 = 3 * s + q + 1 := by
      have : (3 * q + 1 + 1) * (3 * q + 1 + 2) = 6 * (3 * s + q + 1) := by
        calc (3 * q + 1 + 1) * (3 * q + 1 + 2) = 9 * (q * (q + 1)) + 6 * q + 6 := by ring
          _ = 9 * (2 * s) + 6 * q + 6 := by rw [hq2]
          _ = 6 * (3 * s + q + 1) := by ring
      omega
    have h4 : (3 * q + 2 + 1) * (3 * q + 2 + 2) / 6 = 3 * s + 2 * q + 2 := by
      have : (3 * q + 2 + 1) * (3 * q + 2 + 2) = 6 * (3 * s + 2 * q + 2) := by
        calc (3 * q + 2 + 1) * (3 * q + 2 + 2) = 9 * (q * (q + 1)) + 12 * q + 12 := by ring
          _ = 9 * (2 * s) + 12 * q + 12 := by rw [hq2]
          _ = 6 * (3 * s + 2 * q + 2) := by ring
      omega
    have h4' : (3 * q + 1 + 1 + 1) * (3 * q + 1 + 1 + 2) / 6 = 3 * s + 2 * q + 2 := h4
    have h5 : ((3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1) + 6) / 6 = 3 * s + 3 * q + 4 := by
      have : (3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1) + 6 = 6 * (3 * s + 3 * q + 4) := by
        calc (3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1) + 6
            = 9 * (q * (q + 1)) + 18 * q + 24 := by ring
          _ = 9 * (2 * s) + 18 * q + 24 := by rw [hq2]
          _ = 6 * (3 * s + 3 * q + 4) := by ring
      omega
    have h6 : ((3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1)) / 6 = 3 * s + 3 * q + 3 := by
      have : (3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1) = 6 * (3 * s + 3 * q + 3) := by
        calc (3 * q + 2 + 1) * (3 * q + 2 + 1) + 3 * (3 * q + 2 + 1)
            = 9 * (q * (q + 1)) + 18 * q + 18 := by ring
          _ = 9 * (2 * s) + 18 * q + 18 := by rw [hq2]
          _ = 6 * (3 * s + 3 * q + 3) := by ring
      omega
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    · rw [hnr, hr]
      try simp only [add_zero]
      split_ifs at * <;> omega

/-- 9 explicit variants around `C0 n` for `n = 3k + 1` (`k ≥ 3`):
`cR ∈ Fin 3` modifies top-right corner `(0, n)`; `cB ∈ Fin 3` modifies bottom corner `(n, 0)`. -/
def var1R (n : ℕ) : Fin 3 → Finset (ℕ × ℕ) → Finset (ℕ × ℕ)
  | 0, S => S
  | 1, S => insert (0, n) (S.erase (0, n - 1))
  | 2, S => insert (0, n) (insert (0, n - 2) ((S.erase (0, n - 1)).erase (1, n - 3)))

def var1B (n : ℕ) : Fin 3 → Finset (ℕ × ℕ) → Finset (ℕ × ℕ)
  | 0, S => S
  | 1, S => insert (n, 0) (S.erase (n - 1, 0))
  | 2, S => insert (n, 0) (insert (n - 2, 0) ((S.erase (n - 1, 0)).erase (n - 3, 1)))

def var1 (n : ℕ) (cR cB : Fin 3) : Finset (ℕ × ℕ) :=
  var1B n cB (var1R n cR (C0 n))

def Fam1 (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p => var1 n p.1 p.2)

def Sol1 (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  Fam1 n ∪ (Fam1 n).image (rotSet n) ∪ (Fam1 n).image (fun S => rotSet n (rotSet n S))

/-- 9 explicit variants around `C2 n` for `n = 3k + 2` (`k ≥ 2`):
`cL ∈ Fin 3` modifies top-left corner `(0, 0)`; `cR ∈ Fin 3` modifies top-right corner `(0, n)`. -/
def var2L (S : Finset (ℕ × ℕ)) : Fin 3 → Finset (ℕ × ℕ)
  | 0 => S
  | 1 => insert (0, 0) (S.erase (0, 1))
  | 2 => insert (0, 0) (insert (0, 2) ((S.erase (0, 1)).erase (1, 2)))

def var2R (n : ℕ) (S : Finset (ℕ × ℕ)) : Fin 3 → Finset (ℕ × ℕ)
  | 0 => S
  | 1 => insert (0, n) (S.erase (0, n - 1))
  | 2 => insert (0, n) (insert (0, n - 2) ((S.erase (0, n - 1)).erase (1, n - 3)))

def var2 (n : ℕ) (cL cR : Fin 3) : Finset (ℕ × ℕ) :=
  var2R n (var2L (C2 n) cL) cR

def Fam2 (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p => var2 n p.1 p.2)

def Sol2 (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  Fam2 n ∪ (Fam2 n).image (rotSet n) ∪ (Fam2 n).image (fun S => rotSet n (rotSet n S))

lemma var1R_props {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 1) (cR : Fin 3) :
    IsIndep n (var1R n cR (C0 n)) ∧ (var1R n cR (C0 n)).card = (C0 n).card ∧
      ∀ p : ℕ × ℕ, p.2 ≤ n - 4 → (p ∈ var1R n cR (C0 n) ↔ p ∈ C0 n) := by
  have hmem_C0 : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hge4 : 4 ≤ (C0 n).card := by
    have hC0 : (C0 n).card = (n + 1) * (n + 2) / 6 := by
      unfold C0; rw [colorClass_card n 0 (by omega), if_neg (by omega)]
    have : 56 ≤ (n + 1) * (n + 2) := by nlinarith
    omega
  fin_cases cR
  · refine ⟨colorClass_isIndep n 0, rfl, fun _ _ => Iff.rfl⟩
  · simp only [var1R]
    have hmem1 : (0, n - 1) ∈ C0 n := (hmem_C0 0 (n - 1)).2 ⟨by omega, by omega⟩
    have hnot1 : (0, n) ∉ (C0 n).erase (0, n - 1) := by
      simp only [Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq] at hp
      rw [mem_V_iff]; rcases hp with ⟨rfl, rfl⟩ | ⟨_, h1, _⟩ <;> dsimp <;> omega
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq, not_and_or] at hp hq
      unfold Adj at hadj; dsimp at hadj
      rcases hp with ⟨rfl, rfl⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem hmem1]; omega
    · intro ⟨i, j⟩ hj
      have h1 : (i, j) ≠ (0, n) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h2 : (i, j) ≠ (0, n - 1) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, false_or, true_and, ne_eq, not_false_eq_true]
  · simp only [var1R]
    have hmem1 : (0, n - 1) ∈ C0 n := (hmem_C0 0 (n - 1)).2 ⟨by omega, by omega⟩
    have hmem2 : (1, n - 3) ∈ (C0 n).erase (0, n - 1) := by
      simp only [Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq]; omega
    have hnot2 : (0, n - 2) ∉ ((C0 n).erase (0, n - 1)).erase (1, n - 3) := by
      simp only [Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq]; omega
    have hnot1 : (0, n) ∉ insert (0, n - 2) (((C0 n).erase (0, n - 1)).erase (1, n - 3)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq] at hp
      rw [mem_V_iff]; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, h1, _⟩ <;> dsimp <;> omega
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq, not_and_or] at hp hq
      unfold Adj at hadj; dsimp at hadj
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1a, h1b, h1c, h1d⟩ <;>
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2a, h2b, h2c, h2d⟩ <;> omega
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]; omega
    · intro ⟨i, j⟩ hj
      have h1 : (i, j) ≠ (0, n) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h2 : (i, j) ≠ (0, n - 2) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h3 : (i, j) ≠ (1, n - 3) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h4 : (i, j) ≠ (0, n - 1) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, h3, h4, false_or, true_and, ne_eq, not_false_eq_true]

lemma var1B_props {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 1) (cB : Fin 3)
    {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) (hcard : 4 ≤ S.card)
    (hagree : ∀ p : ℕ × ℕ, p.2 ≤ n - 4 → (p ∈ S ↔ p ∈ C0 n)) :
    IsIndep n (var1B n cB S) ∧ (var1B n cB S).card = S.card := by
  have hmem_C0 : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hS_C0 : ∀ i j, j ≤ n - 4 → ((i, j) ∈ S ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0) := fun i j hj => by
    rw [hagree (i, j) hj, hmem_C0]
  fin_cases cB
  · exact ⟨hS, rfl⟩
  · simp only [var1B]
    have hmem1 : (n - 1, 0) ∈ S := (hS_C0 (n - 1) 0 (by omega)).2 ⟨by omega, by omega⟩
    have hnot1 : (n, 0) ∉ S.erase (n - 1, 0) := by
      simp only [Finset.mem_erase, hS_C0 n 0 (by omega), ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · rw [mem_V_iff]; dsimp; omega
      · exact hS.1 (Finset.erase_subset _ _ hp')
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
      · rw [h1, h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1.symm
        rcases Finset.mem_erase.1 h2 with ⟨hne, hqS⟩
        have hle : j2 ≤ n - 4 := by unfold Adj at hadj; dsimp at hadj; omega
        have hqC := (hS_C0 i2 j2 hle).1 hqS
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
        unfold Adj at hadj; dsimp at hadj; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2.symm
        rcases Finset.mem_erase.1 h1 with ⟨hne, hpS⟩
        have hle : j1 ≤ n - 4 := by unfold Adj at hadj; dsimp at hadj; omega
        have hpC := (hS_C0 i1 j1 hle).1 hpS
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
        unfold Adj at hadj; dsimp at hadj; omega
      · exact hS.2 _ (Finset.erase_subset _ _ h1) _ (Finset.erase_subset _ _ h2) hadj
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem hmem1]; omega
  · simp only [var1B]
    have hmem1 : (n - 1, 0) ∈ S := (hS_C0 (n - 1) 0 (by omega)).2 ⟨by omega, by omega⟩
    have hmem2 : (n - 3, 1) ∈ S.erase (n - 1, 0) := by
      simp only [Finset.mem_erase, hS_C0 (n - 3) 1 (by omega), ne_eq, Prod.mk.injEq]; omega
    have hnot2 : (n - 2, 0) ∉ (S.erase (n - 1, 0)).erase (n - 3, 1) := by
      simp only [Finset.mem_erase, hS_C0 (n - 2) 0 (by omega), ne_eq, Prod.mk.injEq]; omega
    have hnot1 : (n, 0) ∉ insert (n - 2, 0) ((S.erase (n - 1, 0)).erase (n - 3, 1)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hS_C0 n 0 (by omega), ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · rw [mem_V_iff]; dsimp; omega
      · rcases Finset.mem_insert.1 hp' with rfl | hp''
        · rw [mem_V_iff]; dsimp; omega
        · exact hS.1 (Finset.erase_subset _ _ (Finset.erase_subset _ _ hp''))
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      have hbad : ∀ a b, (a, b) ∈ (S.erase (n - 1, 0)).erase (n - 3, 1) →
          ¬Adj (n, 0) (a, b) ∧ ¬Adj (n - 2, 0) (a, b) := by
        intro a b hab
        rcases Finset.mem_erase.1 hab with ⟨hne2, hab'⟩
        rcases Finset.mem_erase.1 hab' with ⟨hne1, habS⟩
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne1 hne2
        constructor <;> intro h <;>
        · have hle : b ≤ n - 4 := by unfold Adj at h; dsimp at h; omega
          have hC := (hS_C0 a b hle).1 habS
          unfold Adj at h; dsimp at h; omega
      rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
      · rw [h1, h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
      · rcases Finset.mem_insert.1 h2 with h2' | h2'
        · rw [h1, h2'] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h1] at hadj; exact (hbad i2 j2 h2').1 hadj
      · rcases Finset.mem_insert.1 h1 with h1' | h1'
        · rw [h1', h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h2] at hadj; exact (hbad i1 j1 h1').1 (Adj_symm hadj)
      · rcases Finset.mem_insert.1 h1 with h1' | h1' <;> rcases Finset.mem_insert.1 h2 with h2' | h2'
        · rw [h1', h2'] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h1'] at hadj; exact (hbad i2 j2 h2').2 hadj
        · rw [h2'] at hadj; exact (hbad i1 j1 h1').2 (Adj_symm hadj)
        · exact hS.2 _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ h1')) _
            (Finset.erase_subset _ _ (Finset.erase_subset _ _ h2')) hadj
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]; omega

lemma var1_isIndep_and_card {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 1) (cR cB : Fin 3) :
    IsIndep n (var1 n cR cB) ∧ (var1 n cR cB).card = expectedAlpha n := by
  have hC0_card : (C0 n).card = expectedAlpha n := by
    unfold C0 expectedAlpha
    rw [colorClass_card n 0 (by omega), if_neg (by omega), if_neg (by omega)]
  have hge4 : 4 ≤ (C0 n).card := by
    rw [hC0_card]; unfold expectedAlpha; rw [if_neg (by omega)]
    have : 56 ≤ (n + 1) * (n + 2) := by nlinarith
    omega
  obtain ⟨hR_ind, hR_card, hR_ag⟩ := var1R_props hn hmod cR
  obtain ⟨hB_ind, hB_card⟩ := var1B_props hn hmod cB hR_ind (by omega) hR_ag
  exact ⟨hB_ind, by rw [var1, hB_card, hR_card, hC0_card]⟩

lemma var2L_props {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) (cL : Fin 3) :
    IsIndep n (var2L (C2 n) cL) ∧ (var2L (C2 n) cL).card = (C2 n).card ∧
      ∀ p : ℕ × ℕ, 4 ≤ p.2 → (p ∈ var2L (C2 n) cL ↔ p ∈ C2 n) := by
  have hmem_C2 : ∀ i j, (i, j) ∈ C2 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hge4 : 4 ≤ (C2 n).card := by
    have hC2 : (C2 n).card = (n + 1) * (n + 2) / 6 := by
      unfold C2; rw [colorClass_card n 2 (by omega), if_neg (by omega)]
    have : 90 ≤ (n + 1) * (n + 2) := by nlinarith
    omega
  fin_cases cL
  · refine ⟨colorClass_isIndep n 2, rfl, fun _ _ => Iff.rfl⟩
  · simp only [var2L]
    have hmem1 : (0, 1) ∈ C2 n := (hmem_C2 0 1).2 ⟨by omega, by omega⟩
    have hnot1 : (0, 0) ∉ (C2 n).erase (0, 1) := by
      simp only [Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq] at hp
      rw [mem_V_iff]; rcases hp with ⟨rfl, rfl⟩ | ⟨_, h1, _⟩ <;> dsimp <;> omega
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq, not_and_or] at hp hq
      unfold Adj at hadj; dsimp at hadj
      rcases hp with ⟨rfl, rfl⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem hmem1]; omega
    · intro ⟨i, j⟩ hj
      have h1 : (i, j) ≠ (0, 0) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h2 : (i, j) ≠ (0, 1) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, false_or, true_and, ne_eq, not_false_eq_true]
  · simp only [var2L]
    have hmem1 : (0, 1) ∈ C2 n := (hmem_C2 0 1).2 ⟨by omega, by omega⟩
    have hmem2 : (1, 2) ∈ (C2 n).erase (0, 1) := by
      rw [Finset.mem_erase, hmem_C2]; exact ⟨by decide, by omega, by omega⟩
    have hnot2 : (0, 2) ∉ ((C2 n).erase (0, 1)).erase (1, 2) := by
      intro h; simp only [Finset.mem_erase, hmem_C2] at h; omega
    have hnot1 : (0, 0) ∉ insert (0, 2) (((C2 n).erase (0, 1)).erase (1, 2)) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_erase, hmem_C2, Prod.mk.injEq] at h; omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq] at hp
      rw [mem_V_iff]; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, h1, _⟩ <;> dsimp <;> omega
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      simp only [Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq, not_and_or] at hp hq
      unfold Adj at hadj; dsimp at hadj
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1a, h1b, h1c, h1d⟩ <;>
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2a, h2b, h2c, h2d⟩ <;> omega
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]; omega
    · intro ⟨i, j⟩ hj
      have h1 : (i, j) ≠ (0, 0) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h2 : (i, j) ≠ (0, 2) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h3 : (i, j) ≠ (1, 2) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      have h4 : (i, j) ≠ (0, 1) := by intro h; rw [Prod.mk.injEq] at h; dsimp at hj; omega
      simp only [Finset.mem_insert, Finset.mem_erase, h1, h2, h3, h4, false_or, true_and, ne_eq, not_false_eq_true]

lemma var2R_props {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) (cR : Fin 3)
    {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) (hcard : 4 ≤ S.card)
    (hagree : ∀ p : ℕ × ℕ, 4 ≤ p.2 → (p ∈ S ↔ p ∈ C2 n)) :
    IsIndep n (var2R n S cR) ∧ (var2R n S cR).card = S.card := by
  have hmem_C2 : ∀ i j, (i, j) ∈ C2 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hS_C2 : ∀ i j, 4 ≤ j → ((i, j) ∈ S ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2) := fun i j hj => by
    rw [hagree (i, j) hj, hmem_C2]
  fin_cases cR
  · exact ⟨hS, rfl⟩
  · simp only [var2R]
    have hmem1 : (0, n - 1) ∈ S := (hS_C2 0 (n - 1) (by omega)).2 ⟨by omega, by omega⟩
    have hnot1 : (0, n) ∉ S.erase (0, n - 1) := by
      simp only [Finset.mem_erase, hS_C2 0 n (by omega), ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · rw [mem_V_iff]; dsimp; omega
      · exact hS.1 (Finset.erase_subset _ _ hp')
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
      · rw [h1, h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1.symm
        rcases Finset.mem_erase.1 h2 with ⟨hne, hqS⟩
        have hge : 4 ≤ j2 := by unfold Adj at hadj; dsimp at hadj; omega
        have hqC := (hS_C2 i2 j2 hge).1 hqS
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
        unfold Adj at hadj; dsimp at hadj; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2.symm
        rcases Finset.mem_erase.1 h1 with ⟨hne, hpS⟩
        have hge : 4 ≤ j1 := by unfold Adj at hadj; dsimp at hadj; omega
        have hpC := (hS_C2 i1 j1 hge).1 hpS
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
        unfold Adj at hadj; dsimp at hadj; omega
      · exact hS.2 _ (Finset.erase_subset _ _ h1) _ (Finset.erase_subset _ _ h2) hadj
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem hmem1]; omega
  · simp only [var2R]
    have hmem1 : (0, n - 1) ∈ S := (hS_C2 0 (n - 1) (by omega)).2 ⟨by omega, by omega⟩
    have hmem2 : (1, n - 3) ∈ S.erase (0, n - 1) := by
      simp only [Finset.mem_erase, hS_C2 1 (n - 3) (by omega), ne_eq, Prod.mk.injEq]; omega
    have hnot2 : (0, n - 2) ∉ (S.erase (0, n - 1)).erase (1, n - 3) := by
      simp only [Finset.mem_erase, hS_C2 0 (n - 2) (by omega), ne_eq, Prod.mk.injEq]; omega
    have hnot1 : (0, n) ∉ insert (0, n - 2) ((S.erase (0, n - 1)).erase (1, n - 3)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, hS_C2 0 n (by omega), ne_eq, Prod.mk.injEq]; omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · rw [mem_V_iff]; dsimp; omega
      · rcases Finset.mem_insert.1 hp' with rfl | hp''
        · rw [mem_V_iff]; dsimp; omega
        · exact hS.1 (Finset.erase_subset _ _ (Finset.erase_subset _ _ hp''))
    · intro ⟨i1, j1⟩ hp ⟨i2, j2⟩ hq hadj
      have hbad : ∀ a b, (a, b) ∈ (S.erase (0, n - 1)).erase (1, n - 3) →
          ¬Adj (0, n) (a, b) ∧ ¬Adj (0, n - 2) (a, b) := by
        intro a b hab
        rcases Finset.mem_erase.1 hab with ⟨hne2, hab'⟩
        rcases Finset.mem_erase.1 hab' with ⟨hne1, habS⟩
        simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne1 hne2
        constructor <;> intro h <;>
        · have hge : 4 ≤ b := by unfold Adj at h; dsimp at h; omega
          have hC := (hS_C2 a b hge).1 habS
          unfold Adj at h; dsimp at h; omega
      rcases Finset.mem_insert.1 hp with h1 | h1 <;> rcases Finset.mem_insert.1 hq with h2 | h2
      · rw [h1, h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
      · rcases Finset.mem_insert.1 h2 with h2' | h2'
        · rw [h1, h2'] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h1] at hadj; exact (hbad i2 j2 h2').1 hadj
      · rcases Finset.mem_insert.1 h1 with h1' | h1'
        · rw [h1', h2] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h2] at hadj; exact (hbad i1 j1 h1').1 (Adj_symm hadj)
      · rcases Finset.mem_insert.1 h1 with h1' | h1' <;> rcases Finset.mem_insert.1 h2 with h2' | h2'
        · rw [h1', h2'] at hadj; unfold Adj at hadj; dsimp at hadj; omega
        · rw [h1'] at hadj; exact (hbad i2 j2 h2').2 hadj
        · rw [h2'] at hadj; exact (hbad i1 j1 h1').2 (Adj_symm hadj)
        · exact hS.2 _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ h1')) _
            (Finset.erase_subset _ _ (Finset.erase_subset _ _ h2')) hadj
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1]; omega

lemma var2_isIndep_and_card {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) (cL cR : Fin 3) :
    IsIndep n (var2 n cL cR) ∧ (var2 n cL cR).card = expectedAlpha n := by
  have hC2_card : (C2 n).card = expectedAlpha n := by
    unfold C2 expectedAlpha
    rw [colorClass_card n 2 (by omega), if_neg (by omega), if_neg (by omega)]
  have hge4 : 4 ≤ (C2 n).card := by
    rw [hC2_card]; unfold expectedAlpha; rw [if_neg (by omega)]
    have : 90 ≤ (n + 1) * (n + 2) := by nlinarith
    omega
  obtain ⟨hL_ind, hL_card, hL_ag⟩ := var2L_props hn hmod cL
  obtain ⟨hR_ind, hR_card⟩ := var2R_props hn hmod cR hL_ind (by omega) hL_ag
  exact ⟨hR_ind, by rw [var2, hR_card, hL_card, hC2_card]⟩

lemma Sol1_card {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 1) : (Sol1 n).card = 27 := by
  have hmem_C0 : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hvar1_inj : Function.Injective (fun p : Fin 3 × Fin 3 => var1 n p.1 p.2) := by
    have htest1 : ∀ r b : Fin 3, ((0, n) ∈ var1 n r b ↔ r ≠ 0) ∧ ((0, n - 2) ∈ var1 n r b ↔ r = 2) ∧
        ((n, 0) ∈ var1 n r b ↔ b ≠ 0) ∧ ((n - 2, 0) ∈ var1 n r b ↔ b = 2) := by
      intro r b; fin_cases r <;> fin_cases b <;>
      · simp only [var1, var1R, var1B, Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq,
          Prod.mk.injEq, not_and_or, Fin.ext_iff, Fin.val_zero, Fin.val_two]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (constructor <;> intro h <;> (try simp at h ⊢) <;> try omega)
    rintro ⟨r1, b1⟩ ⟨r2, b2⟩ heq
    dsimp only at heq
    have ⟨a1, a2, a3, a4⟩ := htest1 r1 b1
    have ⟨c1, c2, c3, c4⟩ := htest1 r2 b2
    rw [heq] at a1 a2 a3 a4
    have hr : r1 = r2 := by
      fin_cases r1 <;> fin_cases r2 <;> simp_all
    have hb : b1 = b2 := by
      fin_cases b1 <;> fin_cases b2 <;> simp_all
    exact Prod.ext hr hb
  have hFam1_card : (Fam1 n).card = 9 := by
    unfold Fam1; rw [Finset.card_image_of_injective _ hvar1_inj]; decide
  have hFam1_sub : ∀ S ∈ Fam1 n, S ⊆ V n := fun S hS => by
    rcases Finset.mem_image.1 hS with ⟨⟨r, b⟩, _, rfl⟩
    exact (var1_isIndep_and_card hn hmod r b).1.1
  have hrot_inj : Set.InjOn (rotSet n) (Fam1 n : Set (Finset (ℕ × ℕ))) := by
    intro S1 hS1 S2 hS2 heq
    have h1 := rotSet_rotSet_rotSet (hFam1_sub S1 hS1)
    have h2 := rotSet_rotSet_rotSet (hFam1_sub S2 hS2)
    rw [← h1, ← h2, heq]
  have hrot2_inj : Set.InjOn (fun S => rotSet n (rotSet n S)) (Fam1 n : Set (Finset (ℕ × ℕ))) := by
    intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    have h1 := rotSet_rotSet_rotSet (hFam1_sub S1 hS1)
    have h2 := rotSet_rotSet_rotSet (hFam1_sub S2 hS2)
    rw [← h1, ← h2, heq]
  have hmem_int : ∀ S ∈ Fam1 n, ∀ p : ℕ × ℕ, 2 ≤ p.1 → 2 ≤ p.2 → p.1 + p.2 ≤ n - 2 →
      (p ∈ S ↔ (p.1 + 2 * p.2) % 3 = 0) := by
    intro S hS ⟨i, j⟩ h1 h2 h3
    rcases Finset.mem_image.1 hS with ⟨⟨r, b⟩, _, rfl⟩
    fin_cases r <;> fin_cases b <;>
    · simp only [var1, var1R, var1B, Finset.mem_insert, Finset.mem_erase, hmem_C0, ne_eq, Prod.mk.injEq, not_and_or]
      dsimp at h1 h2 h3 ⊢; constructor <;> intro h <;> omega
  have hpt : (2, 2) ∈ V n := by simp [mem_V_iff]; omega
  have hdisj01 : Disjoint (Fam1 n) ((Fam1 n).image (rotSet n)) := by
    rw [Finset.disjoint_left]; intro S hS0 hS1
    rcases Finset.mem_image.1 hS1 with ⟨T, hT, rfl⟩
    have hA : (2, 2) ∈ rotSet n T := (hmem_int _ hS0 (2, 2) (by omega) (by omega) (by omega)).2 (by omega)
    rw [mem_rotSet_iff (hFam1_sub T hT) hpt] at hA
    have hB := (hmem_int T hT (rot n (rot n (2, 2))) (by simp [rot]; try omega) (by simp [rot]; try omega)
      (by simp [rot]; try omega)).1 hA
    simp only [rot] at hB; omega
  have hdisj02 : Disjoint (Fam1 n) ((Fam1 n).image (fun S => rotSet n (rotSet n S))) := by
    rw [Finset.disjoint_left]; intro S hS0 hS2
    rcases Finset.mem_image.1 hS2 with ⟨T, hT, rfl⟩
    have hA : (2, 2) ∈ rotSet n (rotSet n T) := (hmem_int _ hS0 (2, 2) (by omega) (by omega) (by omega)).2 (by omega)
    have hTsub : rotSet n T ⊆ V n := fun p hp => by
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩; exact rot_mem_V (hFam1_sub T hT hq)
    rw [mem_rotSet_iff hTsub hpt, mem_rotSet_iff (hFam1_sub T hT) (rot_mem_V (rot_mem_V hpt)),
      rot_rot_rot hpt] at hA
    have hB := (hmem_int T hT (rot n (2, 2)) (by simp [rot]; try omega) (by simp [rot]; try omega)
      (by simp [rot]; try omega)).1 hA
    simp only [rot] at hB; omega
  have hdisj12 : Disjoint ((Fam1 n).image (rotSet n)) ((Fam1 n).image (fun S => rotSet n (rotSet n S))) := by
    rw [Finset.disjoint_left]; intro S hS1 hS2
    rcases Finset.mem_image.1 hS1 with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.1 hS2 with ⟨T2, hT2, heq⟩
    have h1 := congr_arg (fun X => rotSet n (rotSet n X)) heq
    rw [rotSet_rotSet_rotSet (hFam1_sub T1 hT1)] at h1
    have hT2sub : rotSet n T2 ⊆ V n := fun p hp => by
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩; exact rot_mem_V (hFam1_sub T2 hT2 hq)
    rw [rotSet_rotSet_rotSet hT2sub] at h1
    exact Finset.disjoint_left.1 hdisj01 hT1 (h1 ▸ Finset.mem_image.2 ⟨T2, hT2, rfl⟩)
  unfold Sol1
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩),
    Finset.card_union_of_disjoint hdisj01,
    Finset.card_image_of_injOn hrot_inj, Finset.card_image_of_injOn hrot2_inj, hFam1_card]

lemma Sol2_card {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) : (Sol2 n).card = 27 := by
  have hmem_C2 : ∀ i j, (i, j) ∈ C2 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hvar2_inj : Function.Injective (fun p : Fin 3 × Fin 3 => var2 n p.1 p.2) := by
    have htest2 : ∀ l r : Fin 3, ((0, 0) ∈ var2 n l r ↔ l ≠ 0) ∧ ((0, 2) ∈ var2 n l r ↔ l = 2) ∧
        ((0, n) ∈ var2 n l r ↔ r ≠ 0) ∧ ((0, n - 2) ∈ var2 n l r ↔ r = 2) := by
      intro l r; fin_cases l <;> fin_cases r <;>
      · simp only [var2, var2L, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq,
          Prod.mk.injEq, not_and_or, Fin.ext_iff, Fin.val_zero, Fin.val_two]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (constructor <;> intro h <;> (try simp at h ⊢) <;> try omega)
    rintro ⟨l1, r1⟩ ⟨l2, r2⟩ heq
    dsimp only at heq
    have ⟨a1, a2, a3, a4⟩ := htest2 l1 r1
    have ⟨c1, c2, c3, c4⟩ := htest2 l2 r2
    rw [heq] at a1 a2 a3 a4
    have hl : l1 = l2 := by
      fin_cases l1 <;> fin_cases l2 <;> simp_all
    have hr : r1 = r2 := by
      fin_cases r1 <;> fin_cases r2 <;> simp_all
    exact Prod.ext hl hr
  have hFam2_card : (Fam2 n).card = 9 := by
    unfold Fam2; rw [Finset.card_image_of_injective _ hvar2_inj]; decide
  have hFam2_sub : ∀ S ∈ Fam2 n, S ⊆ V n := fun S hS => by
    rcases Finset.mem_image.1 hS with ⟨⟨l, r⟩, _, rfl⟩
    exact (var2_isIndep_and_card hn hmod l r).1.1
  have hrot_inj : Set.InjOn (rotSet n) (Fam2 n : Set (Finset (ℕ × ℕ))) := by
    intro S1 hS1 S2 hS2 heq
    have h1 := rotSet_rotSet_rotSet (hFam2_sub S1 hS1)
    have h2 := rotSet_rotSet_rotSet (hFam2_sub S2 hS2)
    rw [← h1, ← h2, heq]
  have hrot2_inj : Set.InjOn (fun S => rotSet n (rotSet n S)) (Fam2 n : Set (Finset (ℕ × ℕ))) := by
    intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    have h1 := rotSet_rotSet_rotSet (hFam2_sub S1 hS1)
    have h2 := rotSet_rotSet_rotSet (hFam2_sub S2 hS2)
    rw [← h1, ← h2, heq]
  have hmem_int : ∀ S ∈ Fam2 n, ∀ p : ℕ × ℕ, 2 ≤ p.1 → 2 ≤ p.2 → p.1 + p.2 ≤ n - 2 →
      (p ∈ S ↔ (p.1 + 2 * p.2) % 3 = 2) := by
    intro S hS ⟨i, j⟩ h1 h2 h3
    rcases Finset.mem_image.1 hS with ⟨⟨l, r⟩, _, rfl⟩
    fin_cases l <;> fin_cases r <;>
    · simp only [var2, var2L, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2, ne_eq, Prod.mk.injEq, not_and_or]
      dsimp at h1 h2 h3 ⊢; constructor <;> intro h <;> omega
  have hpt : (2, 3) ∈ V n := by simp [mem_V_iff]; omega
  have hdisj01 : Disjoint (Fam2 n) ((Fam2 n).image (rotSet n)) := by
    rw [Finset.disjoint_left]; intro S hS0 hS1
    rcases Finset.mem_image.1 hS1 with ⟨T, hT, rfl⟩
    have hA : (2, 3) ∈ rotSet n T := (hmem_int _ hS0 (2, 3) (by omega) (by omega) (by omega)).2 (by omega)
    rw [mem_rotSet_iff (hFam2_sub T hT) hpt] at hA
    have hB := (hmem_int T hT (rot n (rot n (2, 3))) (by simp [rot]; try omega) (by simp [rot]; try omega)
      (by simp [rot]; try omega)).1 hA
    simp only [rot] at hB; omega
  have hdisj02 : Disjoint (Fam2 n) ((Fam2 n).image (fun S => rotSet n (rotSet n S))) := by
    rw [Finset.disjoint_left]; intro S hS0 hS2
    rcases Finset.mem_image.1 hS2 with ⟨T, hT, rfl⟩
    have hA : (2, 3) ∈ rotSet n (rotSet n T) := (hmem_int _ hS0 (2, 3) (by omega) (by omega) (by omega)).2 (by omega)
    have hTsub : rotSet n T ⊆ V n := fun p hp => by
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩; exact rot_mem_V (hFam2_sub T hT hq)
    rw [mem_rotSet_iff hTsub hpt, mem_rotSet_iff (hFam2_sub T hT) (rot_mem_V (rot_mem_V hpt)),
      rot_rot_rot hpt] at hA
    have hB := (hmem_int T hT (rot n (2, 3)) (by simp [rot]; try omega) (by simp [rot]; try omega)
      (by simp [rot]; try omega)).1 hA
    simp only [rot] at hB; omega
  have hdisj12 : Disjoint ((Fam2 n).image (rotSet n)) ((Fam2 n).image (fun S => rotSet n (rotSet n S))) := by
    rw [Finset.disjoint_left]; intro S hS1 hS2
    rcases Finset.mem_image.1 hS1 with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.1 hS2 with ⟨T2, hT2, heq⟩
    have h1 := congr_arg (fun X => rotSet n (rotSet n X)) heq
    rw [rotSet_rotSet_rotSet (hFam2_sub T1 hT1)] at h1
    have hT2sub : rotSet n T2 ⊆ V n := fun p hp => by
      rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩; exact rot_mem_V (hFam2_sub T2 hT2 hq)
    rw [rotSet_rotSet_rotSet hT2sub] at h1
    exact Finset.disjoint_left.1 hdisj01 hT1 (h1 ▸ Finset.mem_image.2 ⟨T2, hT2, rfl⟩)
  unfold Sol2
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩),
    Finset.card_union_of_disjoint hdisj01,
    Finset.card_image_of_injOn hrot_inj, Finset.card_image_of_injOn hrot2_inj, hFam2_card]

/-! ### Section 4: Small Base Cases (`T_3`, `T_5 \ U00`, `T_6`, `T_8`, `T_8 \ U00`) -/

instance instDecidableAdj (p q : ℕ × ℕ) : Decidable (Adj p q) := by
  unfold Adj; infer_instance

instance instDecidableIsClique (K : Finset (ℕ × ℕ)) : Decidable (IsClique K) := by
  unfold IsClique; infer_instance

instance instDecidableIsIndep (n : ℕ) (S : Finset (ℕ × ℕ)) : Decidable (IsIndep n S) := by
  unfold IsIndep; infer_instance

/-- Corner triangle `U00 = {(0,0),(0,1),(1,0)}`. -/
def U00 : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 0)}

/-- Base case `T_3`: `α(T_3) = 4`, uniquely attained by `C0 3`. -/
lemma T3_bound_and_unique {S : Finset (ℕ × ℕ)} (hS : IsIndep 3 S) :
    S.card ≤ 4 ∧ (S.card = 4 → S = C0 3) := by
  let L3 : List (Finset (ℕ × ℕ)) :=
    [{(0, 0), (0, 1), (1, 0)}, {(0, 2), (0, 3), (1, 2)}, {(2, 0), (3, 0), (2, 1)}, {(1, 1)}]
  have hclq : ∀ K ∈ L3, IsClique K := by decide
  have hcov : ∀ v ∈ V 3, ∃ K ∈ L3, v ∈ K := by decide
  have hle : S.card ≤ 4 := by
    have h1 := card_le_clique_cover hS L3 hclq hcov
    rw [Finset.inter_eq_left.2 hS.1] at h1
    exact h1
  refine ⟨hle, fun hcard => ?_⟩
  -- If (1, 1) ∉ S then S is covered by the first 3 cliques, giving S.card ≤ 3.
  have h11 : (1, 1) ∈ S := by
    by_contra hnot
    let L3' : List (Finset (ℕ × ℕ)) :=
      [{(0, 0), (0, 1), (1, 0)}, {(0, 2), (0, 3), (1, 2)}, {(2, 0), (3, 0), (2, 1)}]
    have hclq' : ∀ K ∈ L3', IsClique K := by decide
    have hcov' : ∀ v ∈ (V 3).erase (1, 1), ∃ K ∈ L3', v ∈ K := by decide
    have hsub : S ⊆ (V 3).erase (1, 1) := fun v hv =>
      Finset.mem_erase.2 ⟨fun h => hnot (h ▸ hv), hS.1 hv⟩
    have h1 := card_le_clique_cover hS L3' hclq' hcov'
    rw [Finset.inter_eq_left.2 hsub] at h1
    simp only [L3', List.length_cons, List.length_nil] at h1
    omega
  have hsubC0 : S ⊆ C0 3 := by
    intro v hv
    have hvV : v ∈ V 3 := hS.1 hv
    have hna : ¬Adj (1, 1) v := fun hadj => hS.2 (1, 1) h11 v hv hadj
    have hcheck : ∀ p ∈ V 3, ¬Adj (1, 1) p → p ∈ C0 3 := by decide
    exact hcheck v hvV hna
  have hC0card : (C0 3).card = 4 := by decide
  exact Finset.eq_of_subset_of_card_le hsubC0 (by omega)

/-- Base case `T_5 \ U00`: `α(T_5 \ U00) ≤ 6`. -/
lemma T5_minus_U00_bound {S : Finset (ℕ × ℕ)} (hS : IsIndep 5 S) (hdisj : Disjoint S U00) :
    S.card ≤ 6 := by
  by_cases h11 : (1, 1) ∈ S
  · let L5a : List (Finset (ℕ × ℕ)) :=
      [{(0, 3), (0, 4), (1, 3)}, {(0, 5), (1, 4)}, {(2, 2), (2, 3), (3, 2)},
       {(3, 0), (3, 1), (4, 0)}, {(4, 1), (5, 0)}]
    let A5a : Finset (ℕ × ℕ) :=
      ((V 5) \ U00).filter (fun p => p ≠ (1, 1) ∧ ¬Adj (1, 1) p)
    have hclq : ∀ K ∈ L5a, IsClique K := by decide
    have hcov : ∀ v ∈ A5a, ∃ K ∈ L5a, v ∈ K := by decide
    have hsub : S.erase (1, 1) ⊆ A5a := by
      intro v hv
      rcases Finset.mem_erase.1 hv with ⟨hne, hvS⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hS.1 hvS, Finset.disjoint_left.1 hdisj hvS⟩,
        hne, fun hadj => hS.2 (1, 1) h11 v hvS hadj⟩
    have hS' : IsIndep 5 (S.erase (1, 1)) :=
      ⟨(Finset.erase_subset _ _).trans hS.1, fun p hp q hq =>
        hS.2 p (Finset.erase_subset _ _ hp) q (Finset.erase_subset _ _ hq)⟩
    have h1 := card_le_clique_cover hS' L5a hclq hcov
    rw [Finset.inter_eq_left.2 hsub] at h1
    have h2 : (S.erase (1, 1)).card = S.card - 1 := Finset.card_erase_of_mem h11
    have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨(1, 1), h11⟩
    simp only [L5a, List.length_cons, List.length_nil] at h1
    omega
  · let L5b : List (Finset (ℕ × ℕ)) :=
      [{(0, 2), (0, 3), (1, 2)}, {(0, 4), (0, 5), (1, 4)}, {(1, 3), (2, 2), (2, 3)},
       {(2, 0), (2, 1), (3, 0)}, {(3, 1), (3, 2), (4, 1)}, {(4, 0), (5, 0)}]
    let A5b : Finset (ℕ × ℕ) := ((V 5) \ U00).erase (1, 1)
    have hclq : ∀ K ∈ L5b, IsClique K := by decide
    have hcov : ∀ v ∈ A5b, ∃ K ∈ L5b, v ∈ K := by decide
    have hsub : S ⊆ A5b := by
      intro v hv
      exact Finset.mem_erase.2 ⟨fun h => h11 (h ▸ hv),
        Finset.mem_sdiff.2 ⟨hS.1 hv, Finset.disjoint_left.1 hdisj hv⟩⟩
    have h1 := card_le_clique_cover hS L5b hclq hcov
    rw [Finset.inter_eq_left.2 hsub] at h1
    exact h1

/-- The second maximum independent set of `T_6` (even-even grid points, size 10). -/
def E6 : Finset (ℕ × ℕ) := (V 6).filter (fun p => p.1 % 2 = 0 ∧ p.2 % 2 = 0)

private def T6_T0 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}
private def T6_T1 : Finset (ℕ × ℕ) := {(1, 1), (0, 2), (1, 2)}
private def T6_T2 : Finset (ℕ × ℕ) := {(0, 3), (1, 3), (0, 4)}
private def T6_S1 : Finset (ℕ × ℕ) := T6_T0 ∪ T6_T1 ∪ T6_T2
private def T6_K : Fin 10 → Finset (ℕ × ℕ) := ![
  T6_T0, T6_T1, T6_T2,
  rotSet 6 T6_T0, rotSet 6 T6_T1, rotSet 6 T6_T2,
  rotSet 6 (rotSet 6 T6_T0), rotSet 6 (rotSet 6 T6_T1), rotSet 6 (rotSet 6 T6_T2),
  {(2, 2)}
]
private def T6_A0 : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (0, 3)}
private def T6_A1 : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (0, 4)}
private def T6_A2 : Finset (ℕ × ℕ) := {(0, 0), (0, 2), (0, 4)}
private def T6_A3 : Finset (ℕ × ℕ) := {(1, 0), (0, 2), (0, 4)}
private def T6_ValidSide : Finset (Finset (ℕ × ℕ)) := {T6_A0, T6_A1, T6_A2, T6_A3}

private lemma T6_K_clq : ∀ i ∈ (Finset.univ : Finset (Fin 10)), IsClique (T6_K i) := by decide
private lemma T6_K_disj : ∀ i ∈ (Finset.univ : Finset (Fin 10)), ∀ j ∈ (Finset.univ : Finset (Fin 10)),
    i ≠ j → Disjoint (T6_K i) (T6_K j) := by decide
private lemma T6_K_cov : ∀ v ∈ V 6, ∃ i ∈ (Finset.univ : Finset (Fin 10)), v ∈ T6_K i := by decide
private lemma T6_K_sub : ∀ i ∈ (Finset.univ : Finset (Fin 10)), T6_K i ⊆ V 6 := by decide
private lemma T6_V6_decomp : ∀ p ∈ V 6, p = (2, 2) ∨ p ∈ T6_S1 ∨ rot 6 p ∈ T6_S1 ∨ rot 6 (rot 6 p) ∈ T6_S1 := by decide
private lemma T6_E6_eq : insert (2, 2) (T6_A2 ∪ rotSet 6 (rotSet 6 T6_A2) ∪ rotSet 6 T6_A2) = E6 := by decide
private lemma T6_C0_eq : insert (2, 2) (T6_A0 ∪ rotSet 6 (rotSet 6 T6_A0) ∪ rotSet 6 T6_A0) = C0 6 := by decide
private lemma T6_side_valid : ∀ q0 ∈ T6_T0, ∀ q1 ∈ T6_T1, ∀ q2 ∈ T6_T2,
    (¬Adj q0 q1 ∧ ¬Adj q0 q2 ∧ ¬Adj q1 q2 ∧ ¬Adj q0 (2, 2) ∧ ¬Adj q1 (2, 2) ∧ ¬Adj q2 (2, 2)) →
    ({q0, q1, q2} : Finset (ℕ × ℕ)) ∈ T6_ValidSide := by decide

/-- Base case `T_6`: `α(T_6) = 10`, attained exclusively by `C0 6` and `E6`. -/
lemma T6_bound_and_char {S : Finset (ℕ × ℕ)} (hS : IsIndep 6 S) :
    S.card ≤ 10 ∧ (S.card = 10 → S = C0 6 ∨ S = E6) := by
  let L6 : List (Finset (ℕ × ℕ)) := (List.finRange 10).map T6_K
  have hclqL : ∀ K ∈ L6, IsClique K := fun K hK => by
    rcases List.mem_map.1 hK with ⟨i, _, rfl⟩; exact T6_K_clq i (Finset.mem_univ i)
  have hcovL : ∀ v ∈ V 6, ∃ K ∈ L6, v ∈ K := fun v hv => by
    obtain ⟨i, _, hi⟩ := T6_K_cov v hv
    exact ⟨T6_K i, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩
  have hle : S.card ≤ 10 := by
    have h1 := card_le_clique_cover hS L6 hclqL hcovL
    rw [Finset.inter_eq_left.2 hS.1] at h1
    simpa [L6] using h1
  refine ⟨hle, fun hcard => ?_⟩
  have hside : ∀ T : Finset (ℕ × ℕ), IsIndep 6 T → T.card = 10 →
      (2, 2) ∈ T ∧ T ∩ T6_S1 ∈ T6_ValidSide := by
    intro T hT hTcard
    have h1 := eq_clique_cover_inter_one hT Finset.univ T6_K T6_K_clq T6_K_disj T6_K_cov T6_K_sub
      (by rw [Finset.inter_eq_left.2 hT.1, hTcard]; rfl)
    have h22 : (2, 2) ∈ T := by
      have hc := h1 9 (Finset.mem_univ 9)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hc
      have hmem : p ∈ T ∩ T6_K 9 := by rw [hp]; simp
      rcases Finset.mem_inter.1 hmem with ⟨hpT, hp9⟩
      have : p = (2, 2) := by simpa [T6_K] using hp9
      exact this ▸ hpT
    refine ⟨h22, ?_⟩
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1 (h1 0 (Finset.mem_univ 0))
    obtain ⟨p1, hp1⟩ := Finset.card_eq_one.1 (h1 1 (Finset.mem_univ 1))
    obtain ⟨p2, hp2⟩ := Finset.card_eq_one.1 (h1 2 (Finset.mem_univ 2))
    have hp0' : T ∩ T6_T0 = {p0} := hp0
    have hp1' : T ∩ T6_T1 = {p1} := hp1
    have hp2' : T ∩ T6_T2 = {p2} := hp2
    have hp0m : p0 ∈ T ∧ p0 ∈ T6_T0 := Finset.mem_inter.1 (by rw [hp0']; simp)
    have hp1m : p1 ∈ T ∧ p1 ∈ T6_T1 := Finset.mem_inter.1 (by rw [hp1']; simp)
    have hp2m : p2 ∈ T ∧ p2 ∈ T6_T2 := Finset.mem_inter.1 (by rw [hp2']; simp)
    have hTS1 : T ∩ T6_S1 = {p0, p1, p2} := by
      ext v
      have h1' : v ∈ T ∩ T6_T0 ↔ v = p0 := by rw [hp0', Finset.mem_singleton]
      have h2' : v ∈ T ∩ T6_T1 ↔ v = p1 := by rw [hp1', Finset.mem_singleton]
      have h3' : v ∈ T ∩ T6_T2 ↔ v = p2 := by rw [hp2', Finset.mem_singleton]
      simp only [T6_S1, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1' h2' h3' ⊢
      tauto
    rw [hTS1]
    exact T6_side_valid p0 hp0m.2 p1 hp1m.2 p2 hp2m.2
      ⟨hT.2 p0 hp0m.1 p1 hp1m.1, hT.2 p0 hp0m.1 p2 hp2m.1, hT.2 p1 hp1m.1 p2 hp2m.1,
       hT.2 p0 hp0m.1 (2, 2) h22, hT.2 p1 hp1m.1 (2, 2) h22, hT.2 p2 hp2m.1 (2, 2) h22⟩
  have ⟨h22, hX0⟩ := hside S hS hcard
  have hS1 : IsIndep 6 (rotSet 6 S) := rotSet_isIndep hS
  have hS2 : IsIndep 6 (rotSet 6 (rotSet 6 S)) := rotSet_isIndep hS1
  have hX1 : rotSet 6 S ∩ T6_S1 ∈ T6_ValidSide :=
    (hside (rotSet 6 S) hS1 (by rw [rotSet_card hS.1, hcard])).2
  have hX2 : rotSet 6 (rotSet 6 S) ∩ T6_S1 ∈ T6_ValidSide :=
    (hside (rotSet 6 (rotSet 6 S)) hS2 (by rw [rotSet_card hS1.1, rotSet_card hS.1, hcard])).2
  have hrecon : S = insert (2, 2)
      ((S ∩ T6_S1) ∪ rotSet 6 (rotSet 6 (rotSet 6 S ∩ T6_S1)) ∪
       rotSet 6 (rotSet 6 (rotSet 6 S) ∩ T6_S1)) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp
      have hpV := hS.1 hp
      rcases T6_V6_decomp p hpV with rfl | h1 | h2 | h3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨hp, h1⟩))
      · refine Or.inr (Or.inl (Or.inr ?_))
        refine Finset.mem_image.2 ⟨rot 6 (rot 6 p), Finset.mem_image.2 ⟨rot 6 p,
          Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, h2⟩, rfl⟩, rot_rot_rot hpV⟩
      · refine Or.inr (Or.inr ?_)
        refine Finset.mem_image.2 ⟨rot 6 (rot 6 p), Finset.mem_inter.2 ⟨Finset.mem_image.2
          ⟨rot 6 p, Finset.mem_image.2 ⟨p, hp, rfl⟩, rfl⟩, h3⟩, rot_rot_rot hpV⟩
    · rintro (rfl | ((⟨hp, _⟩ | h1) | h2))
      · exact h22
      · exact hp
      · rcases Finset.mem_image.1 h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.1 ha with ⟨b, hb, rfl⟩
        rcases Finset.mem_inter.1 hb with ⟨hb1, _⟩
        rcases Finset.mem_image.1 hb1 with ⟨q, hq, rfl⟩
        rwa [rot_rot_rot (hS.1 hq)]
      · rcases Finset.mem_image.1 h2 with ⟨a, ha, rfl⟩
        rcases Finset.mem_inter.1 ha with ⟨ha1, _⟩
        rcases Finset.mem_image.1 ha1 with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.1 hb with ⟨q, hq, rfl⟩
        rwa [rot_rot_rot (hS.1 hq)]
  have hcheck_side : ∀ X ∈ T6_ValidSide, X = T6_A0 ∨ (0, 4) ∈ X := by decide
  have hcheck_no10_11 : ∀ X ∈ T6_ValidSide, (1, 0) ∉ X → (1, 1) ∉ X → X = T6_A2 := by decide
  have hprop : ∀ T : Finset (ℕ × ℕ), IsIndep 6 T → T.card = 10 →
      (0, 4) ∈ T → (rotSet 6 (rotSet 6 T)) ∩ T6_S1 = T6_A2 := by
    intro T hT hTcard h04
    have hT1 := rotSet_isIndep hT
    have hT2 := rotSet_isIndep hT1
    have hmemV : (rotSet 6 (rotSet 6 T)) ∩ T6_S1 ∈ T6_ValidSide :=
      (hside _ hT2 (by rw [rotSet_card hT1.1, rotSet_card hT.1, hTcard])).2
    apply hcheck_no10_11 _ hmemV
    · intro h10
      have h10T : (1, 0) ∈ rotSet 6 (rotSet 6 T) := (Finset.mem_inter.1 h10).1
      have h05 : (0, 5) ∈ T := by
        have h1 : rot 6 (1, 0) ∈ rotSet 6 (rotSet 6 (rotSet 6 T)) :=
          Finset.mem_image.2 ⟨(1, 0), h10T, rfl⟩
        rw [rotSet_rotSet_rotSet hT.1] at h1
        simpa [rot] using h1
      exact hT.2 (0, 4) h04 (0, 5) h05 (by decide)
    · intro h11
      have h11T : (1, 1) ∈ rotSet 6 (rotSet 6 T) := (Finset.mem_inter.1 h11).1
      have h14 : (1, 4) ∈ T := by
        have h1 : rot 6 (1, 1) ∈ rotSet 6 (rotSet 6 (rotSet 6 T)) :=
          Finset.mem_image.2 ⟨(1, 1), h11T, rfl⟩
        rw [rotSet_rotSet_rotSet hT.1] at h1
        simpa [rot] using h1
      exact hT.2 (0, 4) h04 (1, 4) h14 (by decide)
  have h04A2 : (0, 4) ∈ T6_A2 := by decide
  have hrot1_card : (rotSet 6 S).card = 10 := by rw [rotSet_card hS.1, hcard]
  have hrot2_card : (rotSet 6 (rotSet 6 S)).card = 10 := by rw [rotSet_card hS1.1, hrot1_card]
  have hS3 : rotSet 6 (rotSet 6 (rotSet 6 S)) = S := rotSet_rotSet_rotSet hS.1
  have hS4 : rotSet 6 (rotSet 6 (rotSet 6 (rotSet 6 S))) = rotSet 6 S := rotSet_rotSet_rotSet hS1.1
  rcases hcheck_side _ hX0 with h0A0 | h0_04
  · rcases hcheck_side _ hX1 with h1A0 | h1_04
    · rcases hcheck_side _ hX2 with h2A0 | h2_04
      · left; rw [hrecon, h0A0, h1A0, h2A0, T6_C0_eq]
      · right
        have h1A2 : rotSet 6 S ∩ T6_S1 = T6_A2 := by
          have := hprop _ hS2 hrot2_card (Finset.mem_inter.1 h2_04).1
          rwa [hS4] at this
        have h0A2 : S ∩ T6_S1 = T6_A2 := by
          have := hprop _ hS1 hrot1_card (by rw [← h1A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
          rwa [hS3] at this
        have h2A2 : rotSet 6 (rotSet 6 S) ∩ T6_S1 = T6_A2 :=
          hprop _ hS hcard (by rw [← h0A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
        rw [hrecon, h0A2, h1A2, h2A2, T6_E6_eq]
    · right
      have h0A2 : S ∩ T6_S1 = T6_A2 := by
        have := hprop _ hS1 hrot1_card (Finset.mem_inter.1 h1_04).1
        rwa [hS3] at this
      have h2A2 : rotSet 6 (rotSet 6 S) ∩ T6_S1 = T6_A2 :=
        hprop _ hS hcard (by rw [← h0A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
      have h1A2 : rotSet 6 S ∩ T6_S1 = T6_A2 := by
        have := hprop _ hS2 hrot2_card (by rw [← h2A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
        rwa [hS4] at this
      rw [hrecon, h0A2, h1A2, h2A2, T6_E6_eq]
  · right
    have h2A2 : rotSet 6 (rotSet 6 S) ∩ T6_S1 = T6_A2 := hprop _ hS hcard (Finset.mem_inter.1 h0_04).1
    have h1A2 : rotSet 6 S ∩ T6_S1 = T6_A2 := by
      have := hprop _ hS2 hrot2_card (by rw [← h2A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
      rwa [hS4] at this
    have h0A2 : S ∩ T6_S1 = T6_A2 := by
      have := hprop _ hS1 hrot1_card (by rw [← h1A2] at h04A2; exact (Finset.mem_inter.1 h04A2).1)
      rwa [hS3] at this
    rw [hrecon, h0A2, h1A2, h2A2, T6_E6_eq]

/-- Base cases `T_8` and `T_8 \ U00`: explicit 15-triangle tiling whose first triangle is `U00`. -/
lemma T8_and_minus_U00_bound {S : Finset (ℕ × ℕ)} (hS : IsIndep 8 S) :
    S.card ≤ 15 ∧ (Disjoint S U00 → S.card ≤ 14) := by
  let L8tail : List (Finset (ℕ × ℕ)) :=
    [{(0, 7), (1, 7), (0, 8)}, {(7, 0), (8, 0), (7, 1)}, {(1, 1), (0, 2), (1, 2)},
     {(0, 3), (1, 3), (0, 4)}, {(2, 0), (3, 0), (2, 1)}, {(0, 5), (1, 5), (0, 6)},
     {(2, 3), (1, 4), (2, 4)}, {(2, 5), (1, 6), (2, 6)}, {(3, 1), (2, 2), (3, 2)},
     {(3, 4), (4, 4), (3, 5)}, {(4, 2), (3, 3), (4, 3)}, {(4, 0), (5, 0), (4, 1)},
     {(5, 2), (6, 2), (5, 3)}, {(6, 0), (5, 1), (6, 1)}]
  let L8 : List (Finset (ℕ × ℕ)) := U00 :: L8tail
  have hclq8 : ∀ K ∈ L8, IsClique K := by decide
  have hcov8 : ∀ v ∈ V 8, ∃ K ∈ L8, v ∈ K := by decide
  have hclq14 : ∀ K ∈ L8tail, IsClique K := by decide
  have hcov14 : ∀ v ∈ (V 8) \ U00, ∃ K ∈ L8tail, v ∈ K := by decide
  constructor
  · have h1 := card_le_clique_cover hS L8 hclq8 hcov8
    rw [Finset.inter_eq_left.2 hS.1] at h1
    exact h1
  · intro hdisj
    have hsub : S ⊆ (V 8) \ U00 := fun v hv =>
      Finset.mem_sdiff.2 ⟨hS.1 hv, Finset.disjoint_left.1 hdisj hv⟩
    have h1 := card_le_clique_cover hS L8tail hclq14 hcov14
    rw [Finset.inter_eq_left.2 hsub] at h1
    exact h1

/-! ### Section 5: Shell Decomposition (`T_9`, `T_{12}`) & General Induction Steps -/

/-- One side of the concentric 2-layer shell of `T_{3k}` (`k ≥ 2`), consisting of `6k - 3` zig-zag vertices. -/
def Shell1 (k : ℕ) : Finset (ℕ × ℕ) := (Finset.range (6 * k - 3)).image zz

lemma mem_Shell1_iff {k : ℕ} (hk : 2 ≤ k) (p : ℕ × ℕ) :
    p ∈ Shell1 k ↔ p.1 ≤ 1 ∧ p.1 + p.2 ≤ 3 * k - 2 := by
  rcases p with ⟨i, j⟩
  simp only [Shell1, Finset.mem_image, Finset.mem_range, zz, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩; omega
  · rintro ⟨hi, hij⟩; exact ⟨2 * j + i, by omega, by omega, by omega⟩

lemma shell1_card_le {k : ℕ} (hk : 2 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k) S) :
    (S ∩ Shell1 k).card ≤ 2 * k - 1 := by
  unfold Shell1
  rw [card_inter_zz_eq]
  have h := gap3_card_le (6 * k - 3) _ (gap3_of_indep_zz hS)
  omega

/-- Exact 4-part partition of `S ⊆ V (3*k)` into 3 rotated `Shell1 k` strips plus center `T_{3k-6}`. -/
lemma shell_partition_card {k : ℕ} (hk : 2 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k) S) :
    S.card = (S ∩ Shell1 k).card + (rotSet (3 * k) S ∩ Shell1 k).card +
      (rotSet (3 * k) (rotSet (3 * k) S) ∩ Shell1 k).card + (unshiftCenter (3 * k) S).card := by
  set n := 3 * k
  let P0 := S.filter (fun p => p.1 ≤ 1 ∧ p.1 + p.2 ≤ n - 2)
  let P1 := S.filter (fun p => 2 ≤ p.1 ∧ p.2 ≤ 1)
  let P2 := S.filter (fun p => 2 ≤ p.2 ∧ n - 1 ≤ p.1 + p.2)
  let PC := S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 ≤ n - 2)
  have hP0 : P0 = S ∩ Shell1 k := by
    ext p; simp only [P0, Finset.mem_filter, Finset.mem_inter, mem_Shell1_iff hk, n]
  have hP1 : (rotSet n S ∩ Shell1 k).card = P1.card := by
    have heq : rotSet n S ∩ Shell1 k = P1.image (rot n) := by
      ext q; simp only [Finset.mem_inter, mem_Shell1_iff hk, rotSet, P1, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨p, hpS, rfl⟩, h1, h2⟩
        have hpV := mem_V_iff.1 (hS.1 hpS)
        simp only [rot] at h1 h2
        exact ⟨p, ⟨hpS, by omega, by omega⟩, rfl⟩
      · rintro ⟨p, ⟨hpS, h1, h2⟩, rfl⟩
        have hpV := mem_V_iff.1 (hS.1 hpS)
        simp only [rot]
        exact ⟨⟨p, hpS, rfl⟩, by omega, by omega⟩
    rw [heq]; refine Finset.card_image_of_injOn fun p hp q hq h => ?_
    have hpV := hS.1 (Finset.mem_filter.1 hp).1
    have hqV := hS.1 (Finset.mem_filter.1 hq).1
    have := congr_arg (fun x => rot n (rot n x)) h
    rwa [rot_rot_rot hpV, rot_rot_rot hqV] at this
  have hP2 : (rotSet n (rotSet n S) ∩ Shell1 k).card = P2.card := by
    have heq : rotSet n (rotSet n S) ∩ Shell1 k = P2.image (fun p => rot n (rot n p)) := by
      ext q; simp only [Finset.mem_inter, mem_Shell1_iff hk, rotSet, P2, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ⟨p, hpS, rfl⟩, rfl⟩, h1, h2⟩
        have hpV := mem_V_iff.1 (hS.1 hpS)
        simp only [rot] at h1 h2
        exact ⟨p, ⟨hpS, by omega, by omega⟩, rfl⟩
      · rintro ⟨p, ⟨hpS, h1, h2⟩, rfl⟩
        have hpV := mem_V_iff.1 (hS.1 hpS)
        simp only [rot]
        exact ⟨⟨rot n p, ⟨p, hpS, rfl⟩, rfl⟩, by omega, by omega⟩
    rw [heq]; refine Finset.card_image_of_injOn fun p hp q hq h => ?_
    have hpV := hS.1 (Finset.mem_filter.1 hp).1
    have hqV := hS.1 (Finset.mem_filter.1 hq).1
    have := congr_arg (rot n) h
    rwa [rot_rot_rot hpV, rot_rot_rot hqV] at this
  have hPC : (unshiftCenter n S).card = PC.card := unshiftCenter_card n S
  have hunion : S = P0 ∪ P1 ∪ P2 ∪ PC := by
    ext p; simp only [P0, P1, P2, PC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpS
      have hpV := mem_V_iff.1 (hS.1 hpS)
      by_cases h1 : p.1 ≤ 1
      · by_cases h2 : p.1 + p.2 ≤ n - 2
        · exact Or.inl (Or.inl (Or.inl ⟨hpS, h1, h2⟩))
        · exact Or.inl (Or.inr ⟨hpS, by omega, by omega⟩)
      · by_cases h2 : p.2 ≤ 1
        · exact Or.inl (Or.inl (Or.inr ⟨hpS, by omega, h2⟩))
        · by_cases h3 : p.1 + p.2 ≤ n - 2
          · exact Or.inr ⟨hpS, by omega, by omega, h3⟩
          · exact Or.inl (Or.inr ⟨hpS, by omega, by omega⟩)
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd01 : Disjoint P0 P1 := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P0, P1, Finset.mem_filter] at h1 h2; omega
  have hd02 : Disjoint P0 P2 := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P0, P2, Finset.mem_filter] at h1 h2; omega
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hd0C : Disjoint P0 PC := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P0, PC, Finset.mem_filter] at h1 h2; omega
  have hd1C : Disjoint P1 PC := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P1, PC, Finset.mem_filter] at h1 h2; omega
  have hd2C : Disjoint P2 PC := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [P2, PC, Finset.mem_filter] at h1 h2; omega
  rw [← hP0, hP1, hP2, hPC]
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hd0C, hd1C⟩, hd2C⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01]

/-- Helper: reconstruct `S = C0 (3*k)` from knowing `unshiftCenter (3*k) S = C0 (3*k - 6)` and
all 3 rotations satisfy `S_rot ∩ Shell1 k = C0 (3*k) ∩ Shell1 k`. -/
lemma eq_C0_of_shell_and_center {k : ℕ} (hk : 2 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k) S)
    (hC : unshiftCenter (3 * k) S = C0 (3 * k - 6))
    (h0 : S ∩ Shell1 k = C0 (3 * k) ∩ Shell1 k)
    (h1 : rotSet (3 * k) S ∩ Shell1 k = C0 (3 * k) ∩ Shell1 k)
    (h2 : rotSet (3 * k) (rotSet (3 * k) S) ∩ Shell1 k = C0 (3 * k) ∩ Shell1 k) :
    S = C0 (3 * k) := by
  set n := 3 * k
  have hC0_rot : ∀ p ∈ V n, (rot n p ∈ C0 n ↔ p ∈ C0 n) := by
    intro ⟨i, j⟩ hpV
    have hij := mem_V_iff.1 hpV
    simp only [C0, colorClass, rot, Finset.mem_filter, mem_V_iff]; omega
  ext p
  constructor
  · intro hpS
    have hpV := hS.1 hpS
    have hij := mem_V_iff.1 hpV
    by_cases hA : p.1 ≤ 1 ∧ p.1 + p.2 ≤ n - 2
    · have : p ∈ S ∩ Shell1 k := Finset.mem_inter.2 ⟨hpS, (mem_Shell1_iff hk p).2 hA⟩
      rw [h0] at this; exact (Finset.mem_inter.1 this).1
    · by_cases hB : 2 ≤ p.1 ∧ p.2 ≤ 1
      · have hrot : rot n p ∈ rotSet n S ∩ Shell1 k := Finset.mem_inter.2
          ⟨Finset.mem_image.2 ⟨p, hpS, rfl⟩, (mem_Shell1_iff hk (rot n p)).2 (by simp [rot]; omega)⟩
        rw [h1] at hrot
        exact (hC0_rot p hpV).1 (Finset.mem_inter.1 hrot).1
      · by_cases hC' : 2 ≤ p.2 ∧ n - 1 ≤ p.1 + p.2
        · have hrot : rot n (rot n p) ∈ rotSet n (rotSet n S) ∩ Shell1 k := Finset.mem_inter.2
            ⟨Finset.mem_image.2 ⟨rot n p, Finset.mem_image.2 ⟨p, hpS, rfl⟩, rfl⟩,
              (mem_Shell1_iff hk _).2 (by simp [rot]; omega)⟩
          rw [h2] at hrot
          exact (hC0_rot p hpV).1 ((hC0_rot (rot n p) (rot_mem_V hpV)).1 (Finset.mem_inter.1 hrot).1)
        · have hcent : (p.1 - 2, p.2 - 2) ∈ unshiftCenter n S :=
            Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpS, by omega, by omega, by omega⟩, rfl⟩
          rw [hC] at hcent
          simp only [C0, colorClass, Finset.mem_filter, mem_V_iff] at hcent ⊢
          omega
  · intro hpC0
    have hpV := (Finset.mem_filter.1 hpC0).1
    have hij := mem_V_iff.1 hpV
    by_cases hA : p.1 ≤ 1 ∧ p.1 + p.2 ≤ n - 2
    · have : p ∈ C0 n ∩ Shell1 k := Finset.mem_inter.2 ⟨hpC0, (mem_Shell1_iff hk p).2 hA⟩
      rw [← h0] at this; exact (Finset.mem_inter.1 this).1
    · by_cases hB : 2 ≤ p.1 ∧ p.2 ≤ 1
      · have hrot : rot n p ∈ C0 n ∩ Shell1 k := Finset.mem_inter.2
          ⟨(hC0_rot p hpV).2 hpC0, (mem_Shell1_iff hk (rot n p)).2 (by simp [rot]; omega)⟩
        rw [← h1] at hrot
        rcases Finset.mem_image.1 (Finset.mem_inter.1 hrot).1 with ⟨q, hqS, hqe⟩
        have := congr_arg (fun x => rot n (rot n x)) hqe
        rw [rot_rot_rot (hS.1 hqS), rot_rot_rot hpV] at this
        exact this ▸ hqS
      · by_cases hC' : 2 ≤ p.2 ∧ n - 1 ≤ p.1 + p.2
        · have hrot : rot n (rot n p) ∈ C0 n ∩ Shell1 k := Finset.mem_inter.2
            ⟨(hC0_rot (rot n p) (rot_mem_V hpV)).2 ((hC0_rot p hpV).2 hpC0),
              (mem_Shell1_iff hk _).2 (by simp [rot]; omega)⟩
          rw [← h2] at hrot
          rcases Finset.mem_image.1 (Finset.mem_inter.1 hrot).1 with ⟨a, ha, hae⟩
          rcases Finset.mem_image.1 ha with ⟨q, hqS, rfl⟩
          have := congr_arg (rot n) hae
          rw [rot_rot_rot (hS.1 hqS), rot_rot_rot hpV] at this
          exact this ▸ hqS
        · have hcent : (p.1 - 2, p.2 - 2) ∈ C0 (n - 6) := by
            simp only [C0, colorClass, Finset.mem_filter, mem_V_iff] at hpC0 ⊢; omega
          rw [← hC] at hcent
          rcases Finset.mem_image.1 hcent with ⟨q, hq, hqe⟩
          rcases Finset.mem_filter.1 hq with ⟨hqS, hq1, hq2, hq3⟩
          rcases p with ⟨i, j⟩; rcases q with ⟨a, b⟩
          simp only [Prod.mk.injEq] at hqe
          have : (a, b) = (i, j) := by ext <;> dsimp at hq1 hq2 hq3 hij ⊢ <;> omega
          exact this ▸ hqS

/-- Base case `T_9`: `α(T_9) = 19`, uniquely attained by `C0 9`. -/
lemma base_9 {S : Finset (ℕ × ℕ)} (hS : IsIndep 9 S) :
    S.card ≤ expectedAlpha 9 ∧ (S.card = expectedAlpha 9 → S = C0 9) := by
  have hpart : S.card = (S ∩ Shell1 3).card + (rotSet 9 S ∩ Shell1 3).card +
      (rotSet 9 (rotSet 9 S) ∩ Shell1 3).card + (unshiftCenter 9 S).card :=
    shell_partition_card (k := 3) (by omega) hS
  have hS1 := rotSet_isIndep hS
  have hS2 := rotSet_isIndep hS1
  have hb0 := shell1_card_le (k := 3) (by omega) hS
  have hb1 := shell1_card_le (k := 3) (by omega) hS1
  have hb2 := shell1_card_le (k := 3) (by omega) hS2
  have hcent := T3_bound_and_unique (unshiftCenter_isIndep (n := 9) (by omega) hS)
  have hexp : expectedAlpha 9 = 19 := by decide
  refine ⟨by omega, fun hcard => ?_⟩
  have heq0 : (S ∩ Shell1 3).card = 5 := by omega
  have heq1 : (rotSet 9 S ∩ Shell1 3).card = 5 := by omega
  have heq2 : (rotSet 9 (rotSet 9 S) ∩ Shell1 3).card = 5 := by omega
  have heqC : (unshiftCenter 9 S).card = 4 := by omega
  have hC : unshiftCenter 9 S = C0 3 := hcent.2 heqC
  -- Any rotation T of S has (2,2), (2,5) ∈ T and |T ∩ Shell1 3| = 5 → (1,1) ∈ T
  have hstep : ∀ T : Finset (ℕ × ℕ), IsIndep 9 T → (T ∩ Shell1 3).card = 5 →
      (2, 2) ∈ T → (2, 5) ∈ T →
      (1, 1) ∈ T ∧ ((1, 7) ∈ T → T ∩ Shell1 3 = C0 9 ∩ Shell1 3) := by
    intro T hT hT5 h22 h25
    let A := (Finset.range 15).filter (fun t => zz t ∈ T)
    have hAcard : A.card = 5 := by
      have := card_inter_zz_eq (L := 15) T
      simpa [Shell1, A] using this.symm.trans hT5
    obtain ⟨δ, hδle, hδmono, hAeq⟩ := gap3_mod0_exists_delta 5 A (gap3_of_indep_zz hT) hAcard
    have hmem : ∀ r < 5, zz (3 * r + δ r) ∈ T := fun r hr => by
      have : 3 * r + δ r ∈ A := by rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
      exact (Finset.mem_filter.1 this).2
    have hd1 : δ 1 ≤ 1 := by
      have h1 := hδle 1 (by omega)
      by_contra h; have : δ 1 = 2 := by omega
      have hm := hmem 1 (by omega); rw [this] at hm
      exact hT.2 (2, 2) h22 (zz 5) hm (by decide)
    have hd2 : δ 2 ≠ 1 := fun h => by
      have hm := hmem 2 (by omega); rw [h] at hm
      exact hT.2 (2, 2) h22 (zz 7) hm (by decide)
    have hd3 : δ 3 ≤ 1 := by
      have h1 := hδle 3 (by omega)
      by_contra h; have : δ 3 = 2 := by omega
      have hm := hmem 3 (by omega); rw [this] at hm
      exact hT.2 (2, 5) h25 (zz 11) hm (by decide)
    have hd4 : δ 4 ≠ 1 := fun h => by
      have hm := hmem 4 (by omega); rw [h] at hm
      exact hT.2 (2, 5) h25 (zz 13) hm (by decide)
    have hm01 : δ 0 ≤ δ 1 := hδmono 0 (by omega)
    have hm12 : δ 1 ≤ δ 2 := hδmono 1 (by omega)
    have hm23 : δ 2 ≤ δ 3 := hδmono 2 (by omega)
    have hm34 : δ 3 ≤ δ 4 := hδmono 3 (by omega)
    have h11 : (1, 1) ∈ T := by
      have : δ 1 = 0 := by omega
      have hm := hmem 1 (by omega); rw [this] at hm; simpa [zz] using hm
    refine ⟨h11, fun h17 => ?_⟩
    have hd4' : δ 4 ≠ 2 := fun h => by
      have hm := hmem 4 (by omega); rw [h] at hm
      exact hT.2 (1, 7) h17 (zz 14) hm (by decide)
    have hall0 : ∀ r < 5, δ r = 0 := fun r hr => by
      have := hδle 4 (by omega); interval_cases r <;> omega
    have hA0 : A = (Finset.range 5).image (fun r => 3 * r) := by
      rw [hAeq]; ext x; simp only [Finset.mem_image, Finset.mem_range]
      refine exists_congr fun r => and_congr_right fun hr => ?_; rw [hall0 r hr]; omega
    have hTS : T ∩ Shell1 3 = A.image zz := by
      ext q; simp only [Shell1, A, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hqT, t, ht, rfl⟩; exact ⟨t, ⟨ht, hqT⟩, rfl⟩
      · rintro ⟨t, ⟨ht, htT⟩, rfl⟩; exact ⟨htT, t, ht, rfl⟩
    rw [hTS, hA0]
    have hC0S : ((Finset.range 5).image (fun r => 3 * r)).image zz = C0 9 ∩ Shell1 3 := by decide
    rw [hC0S]
  have hmemC03 : ∀ p ∈ C0 3, (p.1 + 2, p.2 + 2) ∈ S := by
    intro p hp
    rw [← hC] at hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, hqe⟩
    rcases Finset.mem_filter.1 hq with ⟨hqS, hq1, hq2, _⟩
    rcases p with ⟨a, b⟩; rcases q with ⟨i, j⟩
    simp only [Prod.mk.injEq] at hqe
    have : (i, j) = (a + 2, b + 2) := by ext <;> dsimp at hq1 hq2 ⊢ <;> omega
    exact this ▸ hqS
  have h22_0 : (2, 2) ∈ S := hmemC03 (0, 0) (by decide)
  have h25_0 : (2, 5) ∈ S := hmemC03 (0, 3) (by decide)
  have h52_0 : (5, 2) ∈ S := hmemC03 (3, 0) (by decide)
  have hr22_1 : (2, 2) ∈ rotSet 9 S := Finset.mem_image.2 ⟨(5, 2), h52_0, by decide⟩
  have hr25_1 : (2, 5) ∈ rotSet 9 S := Finset.mem_image.2 ⟨(2, 2), h22_0, by decide⟩
  have hr52_1 : (5, 2) ∈ rotSet 9 S := Finset.mem_image.2 ⟨(2, 5), h25_0, by decide⟩
  have hr22_2 : (2, 2) ∈ rotSet 9 (rotSet 9 S) := Finset.mem_image.2 ⟨(5, 2), hr52_1, by decide⟩
  have hr25_2 : (2, 5) ∈ rotSet 9 (rotSet 9 S) := Finset.mem_image.2 ⟨(2, 2), hr22_1, by decide⟩
  have ⟨h11_0, hcl_0⟩ := hstep S hS heq0 h22_0 h25_0
  have ⟨h11_1, hcl_1⟩ := hstep (rotSet 9 S) hS1 heq1 hr22_1 hr25_1
  have ⟨h11_2, hcl_2⟩ := hstep (rotSet 9 (rotSet 9 S)) hS2 heq2 hr22_2 hr25_2
  have h17_0 : (1, 7) ∈ S := by
    have : rot 9 (1, 1) ∈ rotSet 9 (rotSet 9 (rotSet 9 S)) := Finset.mem_image.2 ⟨(1, 1), h11_2, rfl⟩
    rw [rotSet_rotSet_rotSet hS.1] at this; exact this
  have h17_1 : (1, 7) ∈ rotSet 9 S := Finset.mem_image.2 ⟨(1, 1), h11_0, by decide⟩
  have h17_2 : (1, 7) ∈ rotSet 9 (rotSet 9 S) := Finset.mem_image.2 ⟨(1, 1), h11_1, by decide⟩
  exact eq_C0_of_shell_and_center (k := 3) (by omega) hS hC (hcl_0 h17_0) (hcl_1 h17_1) (hcl_2 h17_2)

/-- Base case `T_{12}`: `α(T_{12}) = 31`, uniquely attained by `C0 12`. -/
lemma base_12 {S : Finset (ℕ × ℕ)} (hS : IsIndep 12 S) :
    S.card ≤ expectedAlpha 12 ∧ (S.card = expectedAlpha 12 → S = C0 12) := by
  have hpart : S.card = (S ∩ Shell1 4).card + (rotSet 12 S ∩ Shell1 4).card +
      (rotSet 12 (rotSet 12 S) ∩ Shell1 4).card + (unshiftCenter 12 S).card :=
    shell_partition_card (k := 4) (by omega) hS
  have hS1 := rotSet_isIndep hS
  have hS2 := rotSet_isIndep hS1
  have hb0 := shell1_card_le (k := 4) (by omega) hS
  have hb1 := shell1_card_le (k := 4) (by omega) hS1
  have hb2 := shell1_card_le (k := 4) (by omega) hS2
  have hcent := T6_bound_and_char (unshiftCenter_isIndep (n := 12) (by omega) hS)
  have hexp : expectedAlpha 12 = 31 := by decide
  refine ⟨by omega, fun hcard => ?_⟩
  have heq0 : (S ∩ Shell1 4).card = 7 := by omega
  have heq1 : (rotSet 12 S ∩ Shell1 4).card = 7 := by omega
  have heq2 : (rotSet 12 (rotSet 12 S) ∩ Shell1 4).card = 7 := by omega
  have heqC : (unshiftCenter 12 S).card = 10 := by omega
  have hmemCent : ∀ p ∈ unshiftCenter 12 S, (p.1 + 2, p.2 + 2) ∈ S := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, hq, hqe⟩
    rcases Finset.mem_filter.1 hq with ⟨hqS, hq1, hq2, _⟩
    rcases p with ⟨a, b⟩; rcases q with ⟨i, j⟩
    simp only [Prod.mk.injEq] at hqe
    have : (i, j) = (a + 2, b + 2) := by ext <;> dsimp at hq1 hq2 ⊢ <;> omega
    exact this ▸ hqS
  -- First eliminate E6
  have hC : unshiftCenter 12 S = C0 6 := by
    rcases hcent.2 heqC with hC0 | hE6
    · exact hC0
    · exfalso
      have h24 : (2, 4) ∈ S := hmemCent (0, 2) (by rw [hE6]; decide)
      have h26 : (2, 6) ∈ S := hmemCent (0, 4) (by rw [hE6]; decide)
      have h28 : (2, 8) ∈ S := hmemCent (0, 6) (by rw [hE6]; decide)
      let A := (Finset.range 21).filter (fun t => zz t ∈ S)
      have hAcard : A.card = 7 := by
        have := card_inter_zz_eq (L := 21) S
        simpa [Shell1, A] using this.symm.trans heq0
      obtain ⟨δ, hδle, hδmono, hAeq⟩ := gap3_mod0_exists_delta 7 A (gap3_of_indep_zz hS) hAcard
      have hmem : ∀ r < 7, zz (3 * r + δ r) ∈ S := fun r hr => by
        have : 3 * r + δ r ∈ A := by rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
        exact (Finset.mem_filter.1 this).2
      have hd3 : δ 3 ≠ 0 := fun h => by
        have hm := hmem 3 (by omega); rw [h] at hm; exact hS.2 (2, 4) h24 (zz 9) hm (by decide)
      have hd4 : δ 4 ≠ 1 := fun h => by
        have hm := hmem 4 (by omega); rw [h] at hm; exact hS.2 (2, 6) h26 (zz 13) hm (by decide)
      have hd5a : δ 5 ≠ 0 := fun h => by
        have hm := hmem 5 (by omega); rw [h] at hm; exact hS.2 (2, 6) h26 (zz 15) hm (by decide)
      have hd5b : δ 5 ≠ 2 := fun h => by
        have hm := hmem 5 (by omega); rw [h] at hm; exact hS.2 (2, 8) h28 (zz 17) hm (by decide)
      have hm34 : δ 3 ≤ δ 4 := hδmono 3 (by omega)
      have hm45 : δ 4 ≤ δ 5 := hδmono 4 (by omega)
      have hle5 := hδle 5 (by omega)
      omega
  -- Now unshiftCenter 12 S = C0 6: exact same argument as base_9
  have hstep : ∀ T : Finset (ℕ × ℕ), IsIndep 12 T → (T ∩ Shell1 4).card = 7 →
      (2, 2) ∈ T → (2, 5) ∈ T → (2, 8) ∈ T →
      (1, 1) ∈ T ∧ ((1, 10) ∈ T → T ∩ Shell1 4 = C0 12 ∩ Shell1 4) := by
    intro T hT hT7 h22 h25 h28
    let A := (Finset.range 21).filter (fun t => zz t ∈ T)
    have hAcard : A.card = 7 := by
      have := card_inter_zz_eq (L := 21) T
      simpa [Shell1, A] using this.symm.trans hT7
    obtain ⟨δ, hδle, hδmono, hAeq⟩ := gap3_mod0_exists_delta 7 A (gap3_of_indep_zz hT) hAcard
    have hmem : ∀ r < 7, zz (3 * r + δ r) ∈ T := fun r hr => by
      have : 3 * r + δ r ∈ A := by rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
      exact (Finset.mem_filter.1 this).2
    have hd4 : δ 4 ≠ 1 := fun h => by
      have hm := hmem 4 (by omega); rw [h] at hm; exact hT.2 (2, 5) h25 (zz 13) hm (by decide)
    have hd5 : δ 5 ≤ 1 := by
      have h1 := hδle 5 (by omega)
      by_contra h; have : δ 5 = 2 := by omega
      have hm := hmem 5 (by omega); rw [this] at hm; exact hT.2 (2, 8) h28 (zz 17) hm (by decide)
    have hd6 : δ 6 ≠ 1 := fun h => by
      have hm := hmem 6 (by omega); rw [h] at hm; exact hT.2 (2, 8) h28 (zz 19) hm (by decide)
    have hm01 : δ 0 ≤ δ 1 := hδmono 0 (by omega)
    have hm12 : δ 1 ≤ δ 2 := hδmono 1 (by omega)
    have hm23 : δ 2 ≤ δ 3 := hδmono 2 (by omega)
    have hm34 : δ 3 ≤ δ 4 := hδmono 3 (by omega)
    have hm45 : δ 4 ≤ δ 5 := hδmono 4 (by omega)
    have hm56 : δ 5 ≤ δ 6 := hδmono 5 (by omega)
    have h11 : (1, 1) ∈ T := by
      have : δ 1 = 0 := by omega
      have hm := hmem 1 (by omega); rw [this] at hm; simpa [zz] using hm
    refine ⟨h11, fun h110 => ?_⟩
    have hd6' : δ 6 ≠ 2 := fun h => by
      have hm := hmem 6 (by omega); rw [h] at hm; exact hT.2 (1, 10) h110 (zz 20) hm (by decide)
    have hall0 : ∀ r < 7, δ r = 0 := fun r hr => by
      have := hδle 6 (by omega); interval_cases r <;> omega
    have hA0 : A = (Finset.range 7).image (fun r => 3 * r) := by
      rw [hAeq]; ext x; simp only [Finset.mem_image, Finset.mem_range]
      refine exists_congr fun r => and_congr_right fun hr => ?_; rw [hall0 r hr]; omega
    have hTS : T ∩ Shell1 4 = A.image zz := by
      ext q; simp only [Shell1, A, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hqT, t, ht, rfl⟩; exact ⟨t, ⟨ht, hqT⟩, rfl⟩
      · rintro ⟨t, ⟨ht, htT⟩, rfl⟩; exact ⟨htT, t, ht, rfl⟩
    rw [hTS, hA0]
    have hC0S : ((Finset.range 7).image (fun r => 3 * r)).image zz = C0 12 ∩ Shell1 4 := by decide
    rw [hC0S]
  have hmemC06 : ∀ p ∈ C0 6, (p.1 + 2, p.2 + 2) ∈ S := fun p hp => hmemCent p (by rw [hC]; exact hp)
  have h22_0 : (2, 2) ∈ S := hmemC06 (0, 0) (by decide)
  have h25_0 : (2, 5) ∈ S := hmemC06 (0, 3) (by decide)
  have h28_0 : (2, 8) ∈ S := hmemC06 (0, 6) (by decide)
  have h52_0 : (5, 2) ∈ S := hmemC06 (3, 0) (by decide)
  have h55_0 : (5, 5) ∈ S := hmemC06 (3, 3) (by decide)
  have h82_0 : (8, 2) ∈ S := hmemC06 (6, 0) (by decide)
  have hr22_1 : (2, 2) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(8, 2), h82_0, by decide⟩
  have hr25_1 : (2, 5) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(5, 2), h52_0, by decide⟩
  have hr28_1 : (2, 8) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(2, 2), h22_0, by decide⟩
  have hr52_1 : (5, 2) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(5, 5), h55_0, by decide⟩
  have hr82_1 : (8, 2) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(2, 8), h28_0, by decide⟩
  have hr22_2 : (2, 2) ∈ rotSet 12 (rotSet 12 S) := Finset.mem_image.2 ⟨(8, 2), hr82_1, by decide⟩
  have hr25_2 : (2, 5) ∈ rotSet 12 (rotSet 12 S) := Finset.mem_image.2 ⟨(5, 2), hr52_1, by decide⟩
  have hr28_2 : (2, 8) ∈ rotSet 12 (rotSet 12 S) := Finset.mem_image.2 ⟨(2, 2), hr22_1, by decide⟩
  have ⟨h11_0, hcl_0⟩ := hstep S hS heq0 h22_0 h25_0 h28_0
  have ⟨h11_1, hcl_1⟩ := hstep (rotSet 12 S) hS1 heq1 hr22_1 hr25_1 hr28_1
  have ⟨h11_2, hcl_2⟩ := hstep (rotSet 12 (rotSet 12 S)) hS2 heq2 hr22_2 hr25_2 hr28_2
  have h110_0 : (1, 10) ∈ S := by
    have : rot 12 (1, 1) ∈ rotSet 12 (rotSet 12 (rotSet 12 S)) := Finset.mem_image.2 ⟨(1, 1), h11_2, rfl⟩
    rw [rotSet_rotSet_rotSet hS.1] at this; exact this
  have h110_1 : (1, 10) ∈ rotSet 12 S := Finset.mem_image.2 ⟨(1, 1), h11_0, by decide⟩
  have h110_2 : (1, 10) ∈ rotSet 12 (rotSet 12 S) := Finset.mem_image.2 ⟨(1, 1), h11_1, by decide⟩
  exact eq_C0_of_shell_and_center (k := 4) (by omega) hS hC (hcl_0 h110_0) (hcl_1 h110_1) (hcl_2 h110_2)

/-- Split `S ⊆ V n` into top 2-row strip `Strip2 n` (`i ≤ 1`) and `unshiftDown S` (`i ≥ 2`). -/
lemma card_eq_strip2_add_unshiftDown {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    S.card = (S ∩ Strip2 n).card + (unshiftDown S).card := by
  have h1 : S ∩ Strip2 n = S.filter (fun p => p.1 ≤ 1) := by
    ext p; simp only [Strip2, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hpS, _, h1⟩; exact ⟨hpS, h1⟩
    · rintro ⟨hpS, h1⟩; exact ⟨hpS, hS.1 hpS, h1⟩
  have h2 : (unshiftDown S).card = (S.filter (fun p => ¬(p.1 ≤ 1))).card := by
    rw [unshiftDown_card]
    congr 1; ext p; simp only [Finset.mem_filter, not_le]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
  rw [h1, h2]
  exact (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1 ≤ 1)).symm

lemma strip2_card_le {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    (S ∩ Strip2 n).card ≤ (2 * n + 3) / 3 := by
  rw [Strip2_eq_image_zz, card_inter_zz_eq]
  have h := gap3_card_le (2 * n + 1) _ (gap3_of_indep_zz hS)
  omega

/-- Arithmetic identities for `expectedAlpha`. -/
lemma expectedAlpha_mod0_split {k : ℕ} (hk : 1 ≤ k) :
    expectedAlpha (3 * k) = (2 * k + 1) + expectedAlpha (3 * k - 2) := by
  unfold expectedAlpha
  rw [if_pos (by omega), if_neg (by omega)]
  rcases Nat.even_mul_succ_self k with ⟨s, hs⟩
  have hk2 : k * (k + 1) = 2 * s := by omega
  have h1 : (3 * k * (3 * k) + 3 * (3 * k) + 6) = 6 * (3 * s + 1) := by
    calc 3 * k * (3 * k) + 3 * (3 * k) + 6 = 9 * (k * (k + 1)) + 6 := by ring
      _ = 9 * (2 * s) + 6 := by rw [hk2]
      _ = 6 * (3 * s + 1) := by ring
  have h2 : (3 * k - 2 + 1) * (3 * k - 2 + 2) = 6 * (3 * s - 2 * k) := by
    have hk_eq : 3 * k - 2 + 1 = 3 * k - 1 := by omega
    have hk_eq2 : 3 * k - 2 + 2 = 3 * k := by omega
    rw [hk_eq, hk_eq2]
    zify [show 1 ≤ 3 * k by omega, show 2 * k ≤ 3 * s by nlinarith]
    have hkz : (k : ℤ) * ((k : ℤ) + 1) = 2 * (s : ℤ) := by exact_mod_cast hk2
    nlinarith
  have h2k : 2 * k ≤ 3 * s := by nlinarith
  omega

lemma expectedAlpha_mod1_split {k : ℕ} (hk : 1 ≤ k) :
    expectedAlpha (3 * k + 1) = (2 * k + 1) + expectedAlpha (3 * k - 1) := by
  unfold expectedAlpha
  rw [if_neg (by omega), if_neg (by omega)]
  rcases Nat.even_mul_succ_self k with ⟨s, hs⟩
  have hk2 : k * (k + 1) = 2 * s := by omega
  have h1 : (3 * k + 1 + 1) * (3 * k + 1 + 2) = 6 * (3 * s + k + 1) := by
    calc (3 * k + 1 + 1) * (3 * k + 1 + 2) = 9 * (k * (k + 1)) + 6 * k + 6 := by ring
      _ = 9 * (2 * s) + 6 * k + 6 := by rw [hk2]
      _ = 6 * (3 * s + k + 1) := by ring
  have h2 : (3 * k - 1 + 1) * (3 * k - 1 + 2) = 6 * (3 * s - k) := by
    have hk_eq : 3 * k - 1 + 1 = 3 * k := by omega
    have hk_eq2 : 3 * k - 1 + 2 = 3 * k + 1 := by omega
    rw [hk_eq, hk_eq2]
    zify [show k ≤ 3 * s by nlinarith]
    have hkz : (k : ℤ) * ((k : ℤ) + 1) = 2 * (s : ℤ) := by exact_mod_cast hk2
    nlinarith
  have hk_le : k ≤ 3 * s := by nlinarith
  omega

lemma expectedAlpha_mod2_split {k : ℕ} :
    expectedAlpha (3 * k + 2) = (2 * k + 1) + expectedAlpha (3 * k) := by
  unfold expectedAlpha
  rw [if_neg (by omega), if_pos (by omega)]
  rcases Nat.even_mul_succ_self k with ⟨s, hs⟩
  have hk2 : k * (k + 1) = 2 * s := by omega
  have h1 : (3 * k + 2 + 1) * (3 * k + 2 + 2) = 6 * (3 * s + 2 * k + 2) := by
    calc (3 * k + 2 + 1) * (3 * k + 2 + 2) = 9 * (k * (k + 1)) + 12 * k + 12 := by ring
      _ = 9 * (2 * s) + 12 * k + 12 := by rw [hk2]
      _ = 6 * (3 * s + 2 * k + 2) := by ring
  have h2 : (3 * k * (3 * k) + 3 * (3 * k) + 6) = 6 * (3 * s + 1) := by
    calc 3 * k * (3 * k) + 3 * (3 * k) + 6 = 9 * (k * (k + 1)) + 6 := by ring
      _ = 9 * (2 * s) + 6 := by rw [hk2]
      _ = 6 * (3 * s + 1) := by ring
  omega

/-- Step 1 (`n = 3*k ≥ 12`): from `IH (3*k - 2)` deduce `α(T_{3k}) = expectedAlpha (3k)` and unique `C0 (3k)`. -/
lemma step1_mod0 {k : ℕ} (hk : 4 ≤ k)
    (ih : ∀ T : Finset (ℕ × ℕ), IsIndep (3 * k - 2) T →
      T.card ≤ expectedAlpha (3 * k - 2) ∧ (T.card = expectedAlpha (3 * k - 2) → T ∈ Sol1 (3 * k - 2)))
    {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k) S) :
    S.card ≤ expectedAlpha (3 * k) ∧ (S.card = expectedAlpha (3 * k) → S = C0 (3 * k)) := by
  set n := 3 * k with hn_def
  set m' := 3 * k - 2 with hm'_def
  have hsplit := card_eq_strip2_add_unshiftDown hS
  have hst := strip2_card_le hS
  have hT_ind : IsIndep m' (unshiftDown S) := unshiftDown_isIndep (by omega) hS
  have hT := ih (unshiftDown S) hT_ind
  have hexp : expectedAlpha n = (2 * k + 1) + expectedAlpha m' :=
    expectedAlpha_mod0_split (k := k) (by omega)
  have hst' : (S ∩ Strip2 n).card ≤ 2 * k + 1 := by omega
  refine ⟨by omega, fun hcard => ?_⟩
  have hst_eq : (S ∩ Strip2 n).card = 2 * k + 1 := by omega
  have hT_eq : (unshiftDown S).card = expectedAlpha m' := by omega
  have hT_sol : unshiftDown S ∈ Sol1 m' := hT.2 hT_eq
  -- Unique strip2 pattern on range (6k + 1)
  let A := (Finset.range (2 * n + 1)).filter (fun t => zz t ∈ S)
  have hAcard : A.card = 2 * k + 1 := by
    have := card_inter_zz_eq (L := 2 * n + 1) S
    rw [← Strip2_eq_image_zz] at this
    simpa [A] using this.symm.trans hst_eq
  have hAeq : A = (Finset.range (2 * k + 1)).image (fun r => 3 * r) := by
    have hL : 2 * n + 1 = 3 * (2 * k) + 1 := by omega
    have hgap : Gap3 (3 * (2 * k) + 1) A := hL ▸ gap3_of_indep_zz hS
    exact gap3_unique_mod1 (2 * k) A hgap hAcard
  have hS_strip : ∀ i j, i ≤ 1 → i + j ≤ n → ((i, j) ∈ S ↔ (i + 2 * j) % 3 = 0) := by
    intro i j hi hij
    have hzz : zz (2 * j + i) = (i, j) := by unfold zz; ext <;> dsimp <;> omega
    have hmemA : 2 * j + i ∈ A ↔ (i, j) ∈ S := by
      simp only [A, Finset.mem_filter, Finset.mem_range, hzz]
      exact and_iff_right (by omega)
    rw [← hmemA, hAeq]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, heq⟩; omega
    · intro hmod; refine ⟨(2 * j + i) / 3, by omega, by omega⟩
  -- For every m < k, (1, 3m + 1) ∈ S forbids (0, 3m) and (0, 3m + 1) in unshiftDown S
  have hforb : ∀ j ≤ m', j % 3 = 0 ∨ j % 3 = 1 → (0, j) ∉ unshiftDown S := by
    intro j hj hmod hmem
    have h2j : (2, j) ∈ S := by
      rcases Finset.mem_image.1 hmem with ⟨q, hq, hqe⟩
      rcases Finset.mem_filter.1 hq with ⟨hqS, hq1⟩
      rcases q with ⟨a, b⟩; simp only [Prod.mk.injEq] at hqe
      have : (a, b) = (2, j) := by ext <;> dsimp at hq1 ⊢ <;> omega
      exact this ▸ hqS
    rcases hmod with h0 | h1
    · have h1j : (1, j + 1) ∈ S := (hS_strip 1 (j + 1) (by omega) (by omega)).2 (by omega)
      exact hS.2 (2, j) h2j (1, j + 1) h1j (by unfold Adj; omega)
    · have h1j : (1, j) ∈ S := (hS_strip 1 j (by omega) (by omega)).2 (by omega)
      exact hS.2 (2, j) h2j (1, j) h1j (by unfold Adj; omega)
  have hmem_C0m : ∀ i j, (i, j) ∈ C0 m' ↔ i + j ≤ m' ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hFam1_sub : ∀ U ∈ Fam1 m', U ⊆ V m' := fun U hU => by
    rcases Finset.mem_image.1 hU with ⟨⟨r, b⟩, _, rfl⟩
    exact (var1_isIndep_and_card (n := m') (by omega) (by omega) r b).1.1
  -- Clean membership helpers for var1 m' r b (no fin_cases blowup!)
  have hvar1_safe : ∀ r b : Fin 3, ∀ i j, i ≤ m' - 4 → j ≤ m' - 4 →
      ((i, j) ∈ var1 m' r b ↔ (i, j) ∈ C0 m') := by
    intro r b i j hi hj
    have hR := (var1R_props (n := m') (by omega) (by omega) r).2.2 (i, j) hj
    unfold var1
    fin_cases b
    · simpa [var1B] using hR
    · simp only [var1B, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = m' ∧ j = 0) := by omega
      have h2 : ¬(i = m' - 1 ∧ j = 0) := by omega
      simp only [h1, h2, false_or, not_false_eq_true, true_and]; exact hR
    · simp only [var1B, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = m' ∧ j = 0) := by omega
      have h2 : ¬(i = m' - 2 ∧ j = 0) := by omega
      have h3 : ¬(i = m' - 3 ∧ j = 1) := by omega
      have h4 : ¬(i = m' - 1 ∧ j = 0) := by omega
      simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]; exact hR
  -- Analyze the 3 orbits of Sol1 m'
  unfold Sol1 at hT_sol
  rcases Finset.mem_union.1 hT_sol with h01 | h2
  · rcases Finset.mem_union.1 h01 with h0 | h1
    · -- Orbit 0: unshiftDown S ∈ Fam1 m' → (0, 0) ∈ unshiftDown S, contradiction!
      exfalso; apply hforb 0 (by omega) (Or.inl rfl)
      rcases Finset.mem_image.1 h0 with ⟨⟨r, b⟩, _, heq⟩
      rw [← heq, hvar1_safe r b 0 0 (by omega) (by omega), hmem_C0m]; omega
    · -- Orbit 1: unshiftDown S = rotSet m' U, U ∈ Fam1 m' → (0, 4) ∈ unshiftDown S, contradiction!
      exfalso; apply hforb 4 (by omega) (Or.inr rfl)
      rcases Finset.mem_image.1 h1 with ⟨U, hU, heq⟩
      rw [← heq, mem_rotSet_iff (hFam1_sub U hU) (by rw [mem_V_iff]; dsimp; omega)]
      have hrr : rot m' (rot m' (0, 4)) = (m' - 4, 0) := by simp [rot]
      rw [hrr]
      rcases Finset.mem_image.1 hU with ⟨⟨r, b⟩, _, rfl⟩
      rw [hvar1_safe r b (m' - 4) 0 (by omega) (by omega), hmem_C0m]; omega
  · -- Orbit 2: unshiftDown S = rotSet m' (rotSet m' U), U ∈ Fam1 m'
    rcases Finset.mem_image.1 h2 with ⟨U, hU, heq⟩
    rcases Finset.mem_image.1 hU with ⟨⟨r, b⟩, _, rfl⟩
    have hUsub : var1 m' r b ⊆ V m' := (var1_isIndep_and_card (n := m') (by omega) (by omega) r b).1.1
    have hmem_T : ∀ p ∈ V m', p ∈ unshiftDown S ↔ rot m' p ∈ var1 m' r b := by
      intro p hpV
      rw [← heq]
      have hsub1 : rotSet m' (var1 m' r b) ⊆ V m' := fun q hq => by
        rcases Finset.mem_image.1 hq with ⟨x, hx, rfl⟩; exact rot_mem_V (hUsub hx)
      rw [mem_rotSet_iff hsub1 hpV, mem_rotSet_iff hUsub (rot_mem_V (rot_mem_V hpV)), rot_rot_rot hpV]
    -- (0, 0) ∉ unshiftDown S → (0, m') ∉ var1 m' r b → r = 0
    have hr0 : r = 0 := by
      have h00 : (0, m') ∉ var1 m' r b := by
        intro hmem
        apply hforb 0 (by omega) (Or.inl rfl)
        exact (hmem_T (0, 0) (by rw [mem_V_iff]; dsimp; omega)).2 (by simpa [rot] using hmem)
      have hRmem : r ≠ 0 → (0, m') ∈ var1R m' r (C0 m') := by
        intro hr; fin_cases r
        · exact absurd rfl hr
        · simp [var1R]
        · simp [var1R]
      have hBkeep : (0, m') ∈ var1R m' r (C0 m') → (0, m') ∈ var1 m' r b := by
        intro hm; unfold var1; fin_cases b
        · exact hm
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega, hm⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega,
              Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega, hm⟩⟩))
      by_contra hr; exact h00 (hBkeep (hRmem hr))
    -- (0, m') ∉ unshiftDown S → (m', 0) ∉ var1 m' 0 b → b = 0
    have hb0 : b = 0 := by
      subst hr0
      have hm0 : (m', 0) ∉ var1 m' 0 b := by
        intro hmem
        apply hforb m' (by omega) (Or.inr (by omega))
        exact (hmem_T (0, m') (by rw [mem_V_iff]; dsimp; omega)).2 (by simpa [rot] using hmem)
      fin_cases b
      · rfl
      · exact absurd (by simp [var1, var1R, var1B]) hm0
      · exact absurd (by simp [var1, var1R, var1B]) hm0
    subst hr0; subst hb0
    -- Now unshiftDown S = rotSet m' (rotSet m' (C0 m')), hence S = C0 n!
    ext ⟨i, j⟩
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
    by_cases hi : i ≤ 1
    · constructor
      · intro h; have hv := mem_V_iff.1 (hS.1 h); exact ⟨hv, (hS_strip i j hi hv).1 h⟩
      · rintro ⟨hv, hmod⟩; exact (hS_strip i j hi hv).2 hmod
    · constructor
      · intro h
        have hv := mem_V_iff.1 (hS.1 h)
        have hTmem : (i - 2, j) ∈ unshiftDown S :=
          Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, by omega⟩, rfl⟩
        have hrot := (hmem_T (i - 2, j) (by rw [mem_V_iff]; dsimp; omega)).1 hTmem
        simp only [var1, var1R, var1B, rot, hmem_C0m] at hrot
        exact ⟨hv, by omega⟩
      · rintro ⟨hv, hmod⟩
        have hrot : rot m' (i - 2, j) ∈ var1 m' 0 0 := by
          simp only [var1, var1R, var1B, rot, hmem_C0m]; omega
        have hTmem := (hmem_T (i - 2, j) (by rw [mem_V_iff]; dsimp; omega)).2 hrot
        rcases Finset.mem_image.1 hTmem with ⟨⟨a, b⟩, hab, hab_eq⟩
        rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
        simp only [Prod.mk.injEq] at hab_eq
        have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
        exact this ▸ habS

/-- Tiny corner-invariance helpers for `var1R` and `var1B`. -/
lemma mem_var1B_of_safe {n : ℕ} {S : Finset (ℕ × ℕ)} (cB : Fin 3) {i j : ℕ}
    (h : i + 3 < n ∨ (j = 0 ∧ i + 2 < n) ∨ 2 ≤ j ∨ (j = 1 ∧ i ≠ n - 3)) : (i, j) ∈ var1B n cB S ↔ (i, j) ∈ S := by
  fin_cases cB
  · rfl
  · simp only [var1B, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = n ∧ j = 0) := by omega
    have h2 : ¬(i = n - 1 ∧ j = 0) := by omega
    simp only [h1, h2, false_or, not_false_eq_true, true_and]
  · simp only [var1B, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = n ∧ j = 0) := by omega
    have h2 : ¬(i = n - 2 ∧ j = 0) := by omega
    have h3 : ¬(i = n - 3 ∧ j = 1) := by omega
    have h4 : ¬(i = n - 1 ∧ j = 0) := by omega
    simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]

lemma mem_var1R_of_safe {n : ℕ} {S : Finset (ℕ × ℕ)} (cR : Fin 3) {i j : ℕ}
    (h : j + 3 < n ∨ (i = 0 ∧ j + 2 < n) ∨ 2 ≤ i ∨ (i = 1 ∧ j ≠ n - 3)) : (i, j) ∈ var1R n cR S ↔ (i, j) ∈ S := by
  fin_cases cR
  · rfl
  · simp only [var1R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = n) := by omega
    have h2 : ¬(i = 0 ∧ j = n - 1) := by omega
    simp only [h1, h2, false_or, not_false_eq_true, true_and]
  · simp only [var1R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = n) := by omega
    have h2 : ¬(i = 0 ∧ j = n - 2) := by omega
    have h3 : ¬(i = 1 ∧ j = n - 3) := by omega
    have h4 : ¬(i = 0 ∧ j = n - 1) := by omega
    simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]

/-- Shared helper for `ext_from_Sol2`: extract monotone `δ` on `Strip2 (3*k + 1)` and shift/forbid helpers. -/
private lemma strip2_mod1_delta {k : ℕ} {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S)
    (hst : (S ∩ Strip2 (3 * k + 1)).card = 2 * k + 1) :
    ∃ δ : ℕ → ℕ,
      (∀ r < 2 * k + 1, δ r ≤ 2) ∧
      (∀ a b, a ≤ b → b < 2 * k + 1 → δ a ≤ δ b) ∧
      (∀ r < 2 * k + 1, zz (3 * r + δ r) ∈ S) ∧
      (∀ i j, i ≤ 1 → i + j ≤ 3 * k + 1 →
        ((i, j) ∈ S ↔ δ ((2 * j + i) / 3) = (2 * j + i) % 3)) := by
  set n := 3 * k + 1
  let A := (Finset.range (2 * n + 1)).filter (fun t => zz t ∈ S)
  have hAcard : A.card = 2 * k + 1 := by
    have := card_inter_zz_eq (L := 2 * n + 1) S
    rw [← Strip2_eq_image_zz] at this
    simpa [A] using this.symm.trans hst
  have hL : 2 * n + 1 = 3 * (2 * k + 1) := by omega
  obtain ⟨δ, hδle, hδmono, hAeq⟩ :=
    gap3_mod0_exists_delta (2 * k + 1) A (hL ▸ gap3_of_indep_zz hS) hAcard
  refine ⟨δ, hδle, ?_, ?_, ?_⟩
  · intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih => exact le_trans (ih (by omega)) (hδmono (a + d) (by omega))
  · intro r hr
    have : 3 * r + δ r ∈ A := by rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
    exact (Finset.mem_filter.1 this).2
  · intro i j hi hij
    have hzz : zz (2 * j + i) = (i, j) := by unfold zz; ext <;> dsimp <;> omega
    have hmemA : 2 * j + i ∈ A ↔ (i, j) ∈ S := by
      simp only [A, Finset.mem_filter, Finset.mem_range, hzz]
      exact and_iff_right (by omega)
    rw [← hmemA, hAeq]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, heq⟩
      have := hδle r hr
      have hr_eq : r = (2 * j + i) / 3 := by omega
      rw [← hr_eq]; omega
    · intro hd
      refine ⟨(2 * j + i) / 3, by omega, by omega⟩

private lemma mem_var2_mid {m' : ℕ} (hm' : 8 ≤ m') (l r : Fin 3) {i j : ℕ}
    (hsafe : 2 ≤ i ∨ (i = 0 ∧ 3 ≤ j ∧ j ≤ m' - 3) ∨ (3 ≤ j ∧ j + 3 < m')) :
    (i, j) ∈ var2 m' l r ↔ (i, j) ∈ C2 m' := by
  unfold var2
  have hR : (i, j) ∈ var2R m' (var2L (C2 m') l) r ↔ (i, j) ∈ var2L (C2 m') l := by
    fin_cases r
    · rfl
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = 0 ∧ j = m') := by omega
      have h2 : ¬(i = 0 ∧ j = m' - 1) := by omega
      simp only [h1, h2, false_or, not_false_eq_true, true_and]
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = 0 ∧ j = m') := by omega
      have h2 : ¬(i = 0 ∧ j = m' - 2) := by omega
      have h3 : ¬(i = 1 ∧ j = m' - 3) := by omega
      have h4 : ¬(i = 0 ∧ j = m' - 1) := by omega
      simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]
  rw [hR]
  fin_cases l
  · rfl
  · simp only [var2L, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = 0) := by omega
    have h2 : ¬(i = 0 ∧ j = 1) := by omega
    simp only [h1, h2, false_or, not_false_eq_true, true_and]
  · simp only [var2L, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = 0) := by omega
    have h2 : ¬(i = 0 ∧ j = 2) := by omega
    have h3 : ¬(i = 1 ∧ j = 2) := by omega
    have h4 : ¬(i = 0 ∧ j = 1) := by omega
    simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]

/-- Orbit 0 of `ext_from_Sol2`: `unshiftDown S = var2 (3*k - 1) l r → S ∈ Sol1 (3*k + 1)`. -/
private lemma ext_from_Sol2_orbit0 {k : ℕ} (hk : 3 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S)
    (hst : (S ∩ Strip2 (3 * k + 1)).card = 2 * k + 1) (l r : Fin 3)
    (heqT : unshiftDown S = var2 (3 * k - 1) l r) :
    S ∈ Sol1 (3 * k + 1) := by
  set n := 3 * k + 1
  set m' := 3 * k - 1
  obtain ⟨δ, hδle, hmono, hzz_mem, hstrip_iff⟩ := strip2_mod1_delta hS hst
  have hshift_mem : ∀ i j, 2 ≤ i → i + j ≤ n → ((i, j) ∈ S ↔ (i - 2, j) ∈ unshiftDown S) := by
    intro i j hi hij
    constructor
    · intro h; exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, hi⟩, rfl⟩
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
      rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
      simp only [Prod.mk.injEq] at heq
      have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
      exact this ▸ habS
  have hforb_row2 : ∀ j ≤ m', (0, j) ∈ unshiftDown S →
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 1) ∧
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 3) := by
    intro j hj h0j
    have h2j : (2, j) ∈ S := (hshift_mem 2 j (by omega) (by omega)).2 h0j
    constructor <;> intro s hs heq <;>
    · have hm := hzz_mem s hs; rw [heq] at hm
      exact hS.2 (2, j) h2j _ hm (by unfold Adj zz; omega)
  have hmem_C2m : ∀ i j, (i, j) ∈ C2 m' ↔ i + j ≤ m' ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hmem_C0n : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hd_mid : ∀ m, 1 ≤ m → m ≤ k - 2 → δ (2 * m + 1) = 1 := by
    intro m hm1 hm2
    have hm_in : (0, 3 * m + 1) ∈ unshiftDown S := by
      rw [heqT, mem_var2_mid (by omega) l r (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)), hmem_C2m]; omega
    have ⟨hf1, hf2⟩ := hforb_row2 (3 * m + 1) (by omega) hm_in
    have ha := hf1 (2 * m + 1) (by omega); have hb := hf2 (2 * m + 1) (by omega)
    have hle := hδle (2 * m + 1) (by omega); omega
  have hd3 : δ 3 = 1 := hd_mid 1 (by omega) (by omega)
  have hd2k3 : δ (2 * k - 3) = 1 := by
    have := hd_mid (k - 2) (by omega) (by omega)
    have heq_idx : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
    rwa [heq_idx] at this
  have hd_all_mid : ∀ s, 3 ≤ s → s ≤ 2 * k - 3 → δ s = 1 := fun s hs1 hs2 => by
    have h1 := hmono 3 s hs1 (by omega); have h2 := hmono s (2 * k - 3) hs2 (by omega); omega
  have hvar2_L : ∀ i j, j ≤ 2 → ((i, j) ∈ var2 m' l r ↔ (i, j) ∈ var2L (C2 m') l) := by
    intro i j hj; unfold var2; fin_cases r
    · rfl
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = 0 ∧ j = m') := by omega
      have h2 : ¬(i = 0 ∧ j = m' - 1) := by omega
      simp only [h1, h2, false_or, not_false_eq_true, true_and]
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      have h1 : ¬(i = 0 ∧ j = m') := by omega
      have h2 : ¬(i = 0 ∧ j = m' - 2) := by omega
      have h3 : ¬(i = 1 ∧ j = m' - 3) := by omega
      have h4 : ¬(i = 0 ∧ j = m' - 1) := by omega
      simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]
  have hvar2_R : ∀ i j, 4 ≤ j → ((i, j) ∈ var2 m' l r ↔ (i, j) ∈ var2R m' (C2 m') r) := by
    intro i j hj
    have hL := (var2L_props (n := m') (by omega) (by omega) l).2.2
    unfold var2; fin_cases r
    · simpa [var2R] using hL (i, j) hj
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, hL (i, j) hj]
    · simp only [var2R, Finset.mem_insert, Finset.mem_erase, hL (i, j) hj]
  have hl_ne2 : l ≠ 2 := by
    intro hl2; subst hl2
    have h00 : (0, 0) ∈ unshiftDown S := by rw [heqT, hvar2_L 0 0 (by omega)]; simp [var2L]
    have h02 : (0, 2) ∈ unshiftDown S := by rw [heqT, hvar2_L 0 2 (by omega)]; simp [var2L]
    have h1 := (hforb_row2 0 (by omega) h00).2 1 (by omega)
    have h2 := (hforb_row2 2 (by omega) h02).2 2 (by omega)
    have hm12 := hmono 1 2 (by omega) (by omega); have hm23 := hmono 2 3 (by omega) (by omega); omega
  have hr_ne2 : r ≠ 2 := by
    intro hr2; subst hr2
    have hm0 : (0, m') ∈ unshiftDown S := by rw [heqT, hvar2_R 0 m' (by omega)]; simp [var2R]
    have hm2 : (0, m' - 2) ∈ unshiftDown S := by rw [heqT, hvar2_R 0 (m' - 2) (by omega)]; simp [var2R]
    have h1 := (hforb_row2 m' (by omega) hm0).1 (2 * k - 1) (by omega)
    have h2 := (hforb_row2 (m' - 2) (by omega) hm2).1 (2 * k - 2) (by omega)
    have hle := hδle (2 * k - 1) (by omega)
    have hm1 := hmono (2 * k - 3) (2 * k - 2) (by omega) (by omega)
    have hm2' := hmono (2 * k - 2) (2 * k - 1) (by omega) (by omega); omega
  have hleft : δ 1 = 1 ∧ δ 2 = 1 ∧ δ 0 ≤ 1 ∧ (l = 1 → δ 0 = 0) := by
    fin_cases l
    · have h01 : (0, 1) ∈ unshiftDown S := by rw [heqT, hvar2_L 0 1 (by omega)]; simp [var2L, hmem_C2m]; omega
      have ⟨ha, hb⟩ := hforb_row2 1 (by omega) h01
      have h1a := ha 1 (by omega); have h1b := hb 1 (by omega); have hle1 := hδle 1 (by omega)
      have hm01 := hmono 0 1 (by omega) (by omega); have hm12 := hmono 1 2 (by omega) (by omega)
      have hm23 := hmono 2 3 (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, fun h => absurd h (by decide)⟩
    · have h00 : (0, 0) ∈ unshiftDown S := by rw [heqT, hvar2_L 0 0 (by omega)]; simp [var2L]
      have ⟨ha, hb⟩ := hforb_row2 0 (by omega) h00
      have h0a := ha 0 (by omega); have h1b := hb 1 (by omega)
      have hm01 := hmono 0 1 (by omega) (by omega); have hm12 := hmono 1 2 (by omega) (by omega)
      have hm23 := hmono 2 3 (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, fun _ => by omega⟩
    · exact absurd rfl hl_ne2
  have hright : δ (2 * k - 2) = 1 ∧ δ (2 * k - 1) = 1 ∧ 1 ≤ δ (2 * k) ∧ (r = 1 → δ (2 * k) = 2) := by
    fin_cases r
    · have hm1 : (0, m' - 1) ∈ unshiftDown S := by rw [heqT, hvar2_R 0 (m' - 1) (by omega)]; simp [var2R, hmem_C2m]; omega
      have ⟨ha, hb⟩ := hforb_row2 (m' - 1) (by omega) hm1
      have h1a := ha (2 * k - 1) (by omega); have h1b := hb (2 * k - 1) (by omega)
      have hle1 := hδle (2 * k - 1) (by omega)
      have hm1 := hmono (2 * k - 3) (2 * k - 2) (by omega) (by omega)
      have hm2 := hmono (2 * k - 2) (2 * k - 1) (by omega) (by omega)
      have hm3 := hmono (2 * k - 1) (2 * k) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, fun h => absurd h (by decide)⟩
    · have hm0 : (0, m') ∈ unshiftDown S := by rw [heqT, hvar2_R 0 m' (by omega)]; simp [var2R]
      have ⟨ha, hb⟩ := hforb_row2 m' (by omega) hm0
      have h1a := ha (2 * k - 1) (by omega); have h2b := hb (2 * k) (by omega)
      have hle1 := hδle (2 * k - 1) (by omega); have hle2 := hδle (2 * k) (by omega)
      have hm1 := hmono (2 * k - 3) (2 * k - 2) (by omega) (by omega)
      have hm2 := hmono (2 * k - 2) (2 * k - 1) (by omega) (by omega)
      have hm3 := hmono (2 * k - 1) (2 * k) (by omega) (by omega)
      exact ⟨by omega, by omega, by omega, fun _ => by omega⟩
    · exact absurd rfl hr_ne2
  have hl01 : l = 0 ∨ l = 1 := by fin_cases l <;> simp at hl_ne2 ⊢
  have hr01 : r = 0 ∨ r = 1 := by fin_cases r <;> simp at hr_ne2 ⊢
  let cR' : Fin 3 := if l = 1 then 2 else if δ 0 = 0 then 1 else 0
  let cB' : Fin 3 := if r = 1 then 2 else if δ (2 * k) = 2 then 1 else 0
  have hSeq : S = rotSet n (rotSet n (var1 n cR' cB')) := by
    have hVsub := (var1_isIndep_and_card (n := n) (by omega) (by omega) cR' cB').1.1
    have hsub1 : rotSet n (var1 n cR' cB') ⊆ V n := fun q hq => by
      rcases Finset.mem_image.1 hq with ⟨x, hx, rfl⟩; exact rot_mem_V (hVsub hx)
    ext ⟨i, j⟩
    by_cases hij : i + j ≤ n
    · have hpV : (i, j) ∈ V n := mem_V_iff.2 hij
      rw [mem_rotSet_iff hsub1 hpV, mem_rotSet_iff hVsub (rot_mem_V (rot_mem_V hpV)), rot_rot_rot hpV]
      have hrot_eq : rot n (i, j) = (j, n - i - j) := rfl
      rw [hrot_eq]
      by_cases hi : i ≤ 1
      · rw [hstrip_iff i j hi hij]
        have hle2k := hδle (2 * k) (by omega)
        have hidx_mid : ∀ s, 1 ≤ s → s ≤ 2 * k - 1 → δ s = 1 := fun s hs1 hs2 => by
          by_cases h1 : s = 1; · rw [h1]; exact hleft.1
          · by_cases h2 : s = 2; · rw [h2]; exact hleft.2.1
            · by_cases h3 : s = 2 * k - 2; · rw [h3]; exact hright.1
              · by_cases h4 : s = 2 * k - 1; · rw [h4]; exact hright.2.1
                · exact hd_all_mid s (by omega) (by omega)
        have hcases : (2 * j + i) / 3 = 0 ∨ (2 * j + i) / 3 = 2 * k ∨
            (1 ≤ (2 * j + i) / 3 ∧ (2 * j + i) / 3 ≤ 2 * k - 1) := by omega
        rcases hcases with h0' | hk' | hm'
        · rw [h0', var1, mem_var1B_of_safe cB' (Or.inl (by omega))]
          dsimp only [cR']
          rcases hl01 with hl0 | hl1
          · rw [hl0]; simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
            by_cases hd0 : δ 0 = 0
            · simp only [hd0, ↓reduceIte, var1R, Finset.mem_insert, Finset.mem_erase, hmem_C0n,
                ne_eq, Prod.mk.injEq, not_and_or]; constructor <;> intro h <;> omega
            · simp only [hd0, ↓reduceIte, var1R, hmem_C0n]; constructor <;> intro h <;> omega
          · have hd0 : δ 0 = 0 := hleft.2.2.2 hl1
            rw [hl1]; simp only [↓reduceIte, hd0, var1R, Finset.mem_insert, Finset.mem_erase,
              hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]; constructor <;> intro h <;> omega
        · rw [hk', var1]
          have hR_noop : (j, n - i - j) ∈ var1R n cR' (C0 n) ↔ (j, n - i - j) ∈ C0 n :=
            mem_var1R_of_safe cR' (Or.inl (by omega))
          dsimp only [cB']
          rcases hr01 with hr0 | hr1
          · rw [hr0]; simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
            by_cases hd2k : δ (2 * k) = 2
            · simp only [hd2k, ↓reduceIte, var1B, Finset.mem_insert, Finset.mem_erase,
                hR_noop, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              constructor <;> intro h <;> omega
            · simp only [hd2k, ↓reduceIte, var1B, hR_noop, hmem_C0n]
              constructor <;> intro h <;> omega
          · have hd2k : δ (2 * k) = 2 := hright.2.2.2 hr1
            rw [hr1]; simp only [↓reduceIte, hd2k, var1B, Finset.mem_insert, Finset.mem_erase,
              hR_noop, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
            constructor <;> intro h <;> omega
        · rw [hidx_mid _ hm'.1 hm'.2, var1,
            mem_var1B_of_safe cB' (by by_cases h2 : 2 ≤ n - i - j; exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))),
            mem_var1R_of_safe cR' (by by_cases h2 : 2 ≤ j; exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))),
            hmem_C0n]
          constructor <;> intro h <;> omega
      · rw [hshift_mem i j (by omega) hij, heqT]
        by_cases hjL : j ≤ 2
        · rw [hvar2_L (i - 2) j hjL, var1, mem_var1B_of_safe cB' (Or.inl (by omega))]
          dsimp only [cR']
          rcases hl01 with hl0 | hl1
          · rw [hl0]; simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
            by_cases hd0 : δ 0 = 0
            · simp only [hd0, ↓reduceIte, var2L, var1R, Finset.mem_insert, Finset.mem_erase,
                hmem_C2m, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              constructor <;> intro h <;> omega
            · simp only [hd0, ↓reduceIte, var2L, var1R, hmem_C2m, hmem_C0n]
              constructor <;> intro h <;> omega
          · rw [hl1]; simp only [↓reduceIte, var2L, var1R, Finset.mem_insert, Finset.mem_erase,
              hmem_C2m, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
            constructor <;> intro h <;> omega
        · by_cases hjR : 4 ≤ j
          · rw [hvar2_R (i - 2) j hjR, var1]
            have hR_noop : (j, n - i - j) ∈ var1R n cR' (C0 n) ↔ (j, n - i - j) ∈ C0 n :=
              mem_var1R_of_safe cR' (Or.inr (Or.inr (Or.inl (by omega))))
            dsimp only [cB']
            rcases hr01 with hr0 | hr1
            · rw [hr0]; simp only [show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte]
              by_cases hd2k : δ (2 * k) = 2
              · simp only [hd2k, ↓reduceIte, var2R, var1B, Finset.mem_insert, Finset.mem_erase,
                  hR_noop, hmem_C2m, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
                constructor <;> intro h <;> omega
              · simp only [hd2k, ↓reduceIte, var2R, var1B, hR_noop, hmem_C2m, hmem_C0n]
                constructor <;> intro h <;> omega
            · rw [hr1]; simp only [↓reduceIte, var2R, var1B, Finset.mem_insert, Finset.mem_erase,
                hR_noop, hmem_C2m, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              constructor <;> intro h <;> omega
          · rw [mem_var2_mid (by omega) l r (by by_cases hi4 : 4 ≤ i; exact Or.inl (by omega); exact Or.inr (Or.inr ⟨by omega, by omega⟩)),
              hmem_C2m, var1, mem_var1B_of_safe cB' (Or.inl (by omega)),
              mem_var1R_of_safe cR' (Or.inr (Or.inr (Or.inl (by omega)))), hmem_C0n]
            constructor <;> intro h <;> omega
    · constructor
      · intro h; exact absurd (mem_V_iff.1 (hS.1 h)) hij
      · intro h
        rcases Finset.mem_image.1 h with ⟨a, ha, hae⟩
        have hv := mem_V_iff.1 (rot_mem_V (hsub1 ha))
        rw [hae] at hv; exact absurd hv hij
  rw [hSeq]
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨var1 n cR' cB',
    Finset.mem_image.2 ⟨(cR', cB'), Finset.mem_univ _, rfl⟩, rfl⟩)

/-- Orbit 1 of `ext_from_Sol2`: `unshiftDown S = rotSet (3*k - 1) (var2 (3*k - 1) l r) → S ∈ Sol1 (3*k + 1)`. -/
private lemma ext_from_Sol2_orbit1 {k : ℕ} (hk : 3 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S)
    (hst : (S ∩ Strip2 (3 * k + 1)).card = 2 * k + 1) (l r : Fin 3)
    (heqT : unshiftDown S = rotSet (3 * k - 1) (var2 (3 * k - 1) l r)) :
    S ∈ Sol1 (3 * k + 1) := by
  set n := 3 * k + 1
  set m' := 3 * k - 1
  obtain ⟨δ, hδle, hmono, hzz_mem, hstrip_iff⟩ := strip2_mod1_delta hS hst
  have hshift_mem : ∀ i j, 2 ≤ i → i + j ≤ n → ((i, j) ∈ S ↔ (i - 2, j) ∈ unshiftDown S) := by
    intro i j hi hij
    constructor
    · intro h; exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, hi⟩, rfl⟩
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
      rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
      simp only [Prod.mk.injEq] at heq
      have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
      exact this ▸ habS
  have hforb_row2 : ∀ j ≤ m', (0, j) ∈ unshiftDown S →
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 1) ∧
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 3) := by
    intro j hj h0j
    have h2j : (2, j) ∈ S := (hshift_mem 2 j (by omega) (by omega)).2 h0j
    constructor <;> intro s hs heq <;>
    · have hm := hzz_mem s hs; rw [heq] at hm
      exact hS.2 (2, j) h2j _ hm (by unfold Adj zz; omega)
  have hmem_C2m : ∀ i j, (i, j) ∈ C2 m' ↔ i + j ≤ m' ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hmem_C0n : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hUsub := (var2_isIndep_and_card (n := m') (by omega) (by omega) l r).1.1
  have hmem_T : ∀ p ∈ V m', p ∈ unshiftDown S ↔ rot m' (rot m' p) ∈ var2 m' l r := by
    intro p hpV; rw [heqT, mem_rotSet_iff hUsub hpV]
  have h00 : (0, 0) ∈ unshiftDown S := by
    rw [hmem_T (0, 0) (by rw [mem_V_iff]; dsimp; omega)]
    have : rot m' (rot m' (0, 0)) = (m', 0) := by simp [rot]
    rw [this, mem_var2_mid (by omega) l r (Or.inl (by omega)), hmem_C2m]; omega
  have h03 : (0, 3) ∈ unshiftDown S := by
    rw [hmem_T (0, 3) (by rw [mem_V_iff]; dsimp; omega)]
    have : rot m' (rot m' (0, 3)) = (m' - 3, 0) := by simp [rot]
    rw [this, mem_var2_mid (by omega) l r (Or.inl (by omega)), hmem_C2m]; omega
  have ⟨hf0a, hf0b⟩ := hforb_row2 0 (by omega) h00
  have ⟨hf3a, _⟩ := hforb_row2 3 (by omega) h03
  have hd0_ne1 : δ 0 ≠ 1 := fun h => hf0a 0 (by omega) (by omega)
  have hd1_ne0 : δ 1 ≠ 0 := fun h => hf0b 1 (by omega) (by omega)
  have hd2_ne1 : δ 2 ≠ 1 := fun h => hf3a 2 (by omega) (by omega)
  have hm12 := hmono 1 2 (by omega) (by omega); have hle2 := hδle 2 (by omega)
  have hd2_eq2 : δ 2 = 2 := by omega
  have hd_ge2 : ∀ s, 2 ≤ s → s < 2 * k + 1 → δ s = 2 := fun s hs1 hs2 => by
    have := hmono 2 s hs1 hs2; have := hδle s hs2; omega
  have hl0 : l = 0 := by
    have h1m : (1, m') ∈ S := by
      have := hzz_mem (2 * k - 1) (by omega)
      rw [hd_ge2 (2 * k - 1) (by omega) (by omega)] at this
      have hzz : zz (3 * (2 * k - 1) + 2) = (1, m') := by unfold zz; ext <;> dsimp <;> omega
      rwa [hzz] at this
    have h0m_not : (0, m') ∉ unshiftDown S := fun hm => by
      have h2m : (2, m') ∈ S := (hshift_mem 2 m' (by omega) (by omega)).2 hm
      exact hS.2 (1, m') h1m (2, m') h2m (by unfold Adj; omega)
    have h00_not : (0, 0) ∉ var2 m' l r := fun hm =>
      h0m_not ((hmem_T (0, m') (by rw [mem_V_iff]; dsimp; omega)).2 (by simpa [rot] using hm))
    have hRkeep : (0, 0) ∈ var2L (C2 m') l → (0, 0) ∈ var2 m' l r := by
      intro hm; unfold var2; fin_cases r
      · exact hm
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega, hm⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega,
            Finset.mem_erase.2 ⟨by intro h; rw [Prod.mk.injEq] at h; omega, hm⟩⟩))
    fin_cases l
    · rfl
    · exact absurd (hRkeep (by simp [var2L])) h00_not
    · exact absurd (hRkeep (by simp [var2L])) h00_not
  subst hl0
  let cB' : Fin 3 := if δ 0 = 2 then 0 else if δ 1 = 2 then 1 else 2
  have hSeq : S = rotSet n (var1 n r cB') := by
    have hVsub := (var1_isIndep_and_card (n := n) (by omega) (by omega) r cB').1.1
    ext ⟨i, j⟩
    by_cases hij : i + j ≤ n
    · have hpV : (i, j) ∈ V n := mem_V_iff.2 hij
      rw [mem_rotSet_iff hVsub hpV]
      have hrr : rot n (rot n (i, j)) = (n - i - j, i) := by simp [rot]; omega
      rw [hrr]
      by_cases hi : i ≤ 1
      · rw [hstrip_iff i j hi hij]
        have hR_noop : (n - i - j, i) ∈ var1R n r (C0 n) ↔ (n - i - j, i) ∈ C0 n :=
          mem_var1R_of_safe r (Or.inl (by omega))
        have hle0 := hδle 0 (by omega); have hle1 := hδle 1 (by omega)
        have hm01 := hmono 0 1 (by omega) (by omega)
        by_cases h2j : 2 * j + i < 6
        · unfold var1; dsimp only [cB']
          by_cases hd0 : δ 0 = 2
          · have hd1 : δ 1 = 2 := by omega
            have hidx : δ ((2 * j + i) / 3) = 2 := by
              rcases (by omega : (2 * j + i) / 3 = 0 ∨ (2 * j + i) / 3 = 1) with h | h <;> rw [h] <;> omega
            simp only [hd0, ↓reduceIte, var1B, hR_noop, hmem_C0n, hidx]
            constructor <;> intro h <;> omega
          · have hd0' : δ 0 = 0 := by omega
            by_cases hd1 : δ 1 = 2
            · simp only [hd0, hd1, ↓reduceIte, var1B, Finset.mem_insert, Finset.mem_erase,
                hR_noop, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              rcases (by omega : (2 * j + i) / 3 = 0 ∨ (2 * j + i) / 3 = 1) with h | h <;>
              · rw [h]; constructor <;> intro h' <;> omega
            · have hd1' : δ 1 = 1 := by omega
              simp only [hd0, hd1, ↓reduceIte, var1B, Finset.mem_insert, Finset.mem_erase,
                hR_noop, hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              rcases (by omega : (2 * j + i) / 3 = 0 ∨ (2 * j + i) / 3 = 1) with h | h <;>
              · rw [h]; constructor <;> intro h' <;> omega
        · rw [hd_ge2 ((2 * j + i) / 3) (by omega) (by omega), var1,
            mem_var1B_of_safe cB' (by by_cases hi0 : i = 0; exact Or.inr (Or.inl ⟨hi0, by omega⟩); exact Or.inl (by omega)),
            hR_noop, hmem_C0n]
          constructor <;> intro h <;> omega
      · rw [hshift_mem i j (by omega) hij, hmem_T (i - 2, j) (by rw [mem_V_iff]; dsimp; omega)]
        have hrr' : rot m' (rot m' (i - 2, j)) = (n - i - j, i - 2) := by simp [rot]; omega
        rw [hrr', var1, mem_var1B_of_safe cB' (Or.inr (Or.inr (Or.inl (by omega))))]
        unfold var2; simp only [var2L]
        fin_cases r
        · simp only [var2R, var1R, hmem_C2m, hmem_C0n]; constructor <;> intro h <;> omega
        · simp only [var2R, var1R, Finset.mem_insert, Finset.mem_erase, hmem_C2m, hmem_C0n,
            ne_eq, Prod.mk.injEq, not_and_or]
          constructor <;> intro h <;> omega
        · simp only [var2R, var1R, Finset.mem_insert, Finset.mem_erase, hmem_C2m, hmem_C0n,
            ne_eq, Prod.mk.injEq, not_and_or]
          constructor <;> intro h <;> omega
    · constructor
      · intro h; exact absurd (mem_V_iff.1 (hS.1 h)) hij
      · intro h
        rcases Finset.mem_image.1 h with ⟨a, ha, hae⟩
        have hv := mem_V_iff.1 (rot_mem_V (hVsub ha))
        rw [hae] at hv; exact absurd hv hij
  rw [hSeq]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨var1 n r cB',
    Finset.mem_image.2 ⟨(r, cB'), Finset.mem_univ _, rfl⟩, rfl⟩))

/-- Orbit 2 of `ext_from_Sol2`: `unshiftDown S = rotSet^2 (var2 (3*k - 1) l r) → S ∈ Sol1 (3*k + 1)`. -/
private lemma ext_from_Sol2_orbit2 {k : ℕ} (hk : 3 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S)
    (hst : (S ∩ Strip2 (3 * k + 1)).card = 2 * k + 1) (l r : Fin 3)
    (heqT : unshiftDown S = rotSet (3 * k - 1) (rotSet (3 * k - 1) (var2 (3 * k - 1) l r))) :
    S ∈ Sol1 (3 * k + 1) := by
  set n := 3 * k + 1
  set m' := 3 * k - 1
  obtain ⟨δ, hδle, hmono, hzz_mem, hstrip_iff⟩ := strip2_mod1_delta hS hst
  have hshift_mem : ∀ i j, 2 ≤ i → i + j ≤ n → ((i, j) ∈ S ↔ (i - 2, j) ∈ unshiftDown S) := by
    intro i j hi hij
    constructor
    · intro h; exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, hi⟩, rfl⟩
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
      rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
      simp only [Prod.mk.injEq] at heq
      have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
      exact this ▸ habS
  have hforb_row2 : ∀ j ≤ m', (0, j) ∈ unshiftDown S →
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 1) ∧
      (∀ s < 2 * k + 1, 3 * s + δ s ≠ 2 * j + 3) := by
    intro j hj h0j
    have h2j : (2, j) ∈ S := (hshift_mem 2 j (by omega) (by omega)).2 h0j
    constructor <;> intro s hs heq <;>
    · have hm := hzz_mem s hs; rw [heq] at hm
      exact hS.2 (2, j) h2j _ hm (by unfold Adj zz; omega)
  have hmem_C2m : ∀ i j, (i, j) ∈ C2 m' ↔ i + j ≤ m' ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hmem_C0n : ∀ i j, (i, j) ∈ C0 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hUsub := (var2_isIndep_and_card (n := m') (by omega) (by omega) l r).1.1
  have hmem_T : ∀ p ∈ V m', p ∈ unshiftDown S ↔ rot m' p ∈ var2 m' l r := by
    intro p hpV; rw [heqT]
    have hsub1 : rotSet m' (var2 m' l r) ⊆ V m' := fun q hq => by
      rcases Finset.mem_image.1 hq with ⟨x, hx, rfl⟩; exact rot_mem_V (hUsub hx)
    rw [mem_rotSet_iff hsub1 hpV, mem_rotSet_iff hUsub (rot_mem_V (rot_mem_V hpV)), rot_rot_rot hpV]
  have h0m : (0, m') ∈ unshiftDown S := by
    rw [hmem_T (0, m') (by rw [mem_V_iff]; dsimp; omega)]
    have : rot m' (0, m') = (m', 0) := by simp [rot]
    rw [this, mem_var2_mid (by omega) l r (Or.inl (by omega)), hmem_C2m]; omega
  have h0m3 : (0, m' - 3) ∈ unshiftDown S := by
    rw [hmem_T (0, m' - 3) (by rw [mem_V_iff]; dsimp; omega)]
    have : rot m' (0, m' - 3) = (m' - 3, 3) := by simp [rot]; omega
    rw [this, mem_var2_mid (by omega) l r (Or.inl (by omega)), hmem_C2m]; omega
  have ⟨hf1a, hf1b⟩ := hforb_row2 m' (by omega) h0m
  have ⟨_, hf2b⟩ := hforb_row2 (m' - 3) (by omega) h0m3
  have hd_m1_ne2 : δ (2 * k - 1) ≠ 2 := fun h => hf1a (2 * k - 1) (by omega) (by omega)
  have hd_2k_ne1 : δ (2 * k) ≠ 1 := fun h => hf1b (2 * k) (by omega) (by omega)
  have hd_m2_ne1 : δ (2 * k - 2) ≠ 1 := fun h => hf2b (2 * k - 2) (by omega) (by omega)
  have hle_m1 := hδle (2 * k - 1) (by omega)
  have hm_m21 := hmono (2 * k - 2) (2 * k - 1) (by omega) (by omega)
  have hd_m2_eq0 : δ (2 * k - 2) = 0 := by omega
  have hd_le_m2 : ∀ s ≤ 2 * k - 2, δ s = 0 := fun s hs => by
    have := hmono s (2 * k - 2) hs (by omega); omega
  have hr0 : r = 0 := by
    have h11 : (1, 1) ∈ S := by
      have := hzz_mem 1 (by omega)
      rw [hd_le_m2 1 (by omega)] at this
      simpa [zz] using this
    have h00_not : (0, 0) ∉ unshiftDown S := fun hm => by
      have h20 : (2, 0) ∈ S := (hshift_mem 2 0 (by omega) (by omega)).2 hm
      exact hS.2 (1, 1) h11 (2, 0) h20 (by unfold Adj; omega)
    have h0m_not : (0, m') ∉ var2 m' l r := fun hm =>
      h00_not ((hmem_T (0, 0) (by rw [mem_V_iff]; dsimp; omega)).2 (by simpa [rot] using hm))
    fin_cases r
    · rfl
    · exact absurd (by simp [var2, var2R]) h0m_not
    · exact absurd (by simp [var2, var2R]) h0m_not
  subst hr0
  let cR' : Fin 3 := if δ (2 * k) = 0 then 0 else if δ (2 * k - 1) = 0 then 1 else 2
  have hSeq : S = var1 n cR' l := by
    have hVsub := (var1_isIndep_and_card (n := n) (by omega) (by omega) cR' l).1.1
    ext ⟨i, j⟩
    by_cases hij : i + j ≤ n
    · by_cases hi : i ≤ 1
      · rw [hstrip_iff i j hi hij, var1, mem_var1B_of_safe l (Or.inl (by omega))]
        have hle2k := hδle (2 * k) (by omega)
        have hm12 := hmono (2 * k - 1) (2 * k) (by omega) (by omega)
        by_cases hhi : (2 * j + i) / 3 ≤ 2 * k - 2
        · rw [hd_le_m2 _ hhi,
            mem_var1R_of_safe cR' (by by_cases hi0 : i = 0; exact Or.inr (Or.inl ⟨hi0, by omega⟩); exact Or.inl (by omega)),
            hmem_C0n]
          constructor <;> intro h <;> omega
        · dsimp only [cR']
          by_cases hd2k : δ (2 * k) = 0
          · have hdm1 : δ (2 * k - 1) = 0 := by omega
            have hidx : δ ((2 * j + i) / 3) = 0 := by
              rcases (by omega : (2 * j + i) / 3 = 2 * k - 1 ∨ (2 * j + i) / 3 = 2 * k) with h | h <;> rw [h] <;> omega
            simp only [hd2k, ↓reduceIte, var1R, hmem_C0n, hidx]
            constructor <;> intro h <;> omega
          · have hd2k' : δ (2 * k) = 2 := by omega
            by_cases hdm1 : δ (2 * k - 1) = 0
            · simp only [hd2k, hdm1, ↓reduceIte, var1R, Finset.mem_insert, Finset.mem_erase,
                hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              rcases (by omega : (2 * j + i) / 3 = 2 * k - 1 ∨ (2 * j + i) / 3 = 2 * k) with h | h <;>
              · rw [h]; constructor <;> intro h' <;> omega
            · have hdm1' : δ (2 * k - 1) = 1 := by omega
              simp only [hd2k, hdm1, ↓reduceIte, var1R, Finset.mem_insert, Finset.mem_erase,
                hmem_C0n, ne_eq, Prod.mk.injEq, not_and_or]
              rcases (by omega : (2 * j + i) / 3 = 2 * k - 1 ∨ (2 * j + i) / 3 = 2 * k) with h | h <;>
              · rw [h]; constructor <;> intro h' <;> omega
      · rw [hshift_mem i j (by omega) hij, hmem_T (i - 2, j) (by rw [mem_V_iff]; dsimp; omega)]
        have hrot' : rot m' (i - 2, j) = (j, n - i - j) := by simp [rot]; omega
        rw [hrot']
        have hR_noop : (i, j) ∈ var1R n cR' (C0 n) ↔ (i, j) ∈ C0 n :=
          mem_var1R_of_safe cR' (Or.inr (Or.inr (Or.inl (by omega))))
        unfold var2 var1; simp only [var2R]
        fin_cases l
        · simp only [var2L, var1B, hR_noop, hmem_C2m, hmem_C0n]; constructor <;> intro h <;> omega
        · simp only [var2L, var1B, Finset.mem_insert, Finset.mem_erase, hR_noop, hmem_C2m, hmem_C0n,
            ne_eq, Prod.mk.injEq, not_and_or]
          constructor <;> intro h <;> omega
        · simp only [var2L, var1B, Finset.mem_insert, Finset.mem_erase, hR_noop, hmem_C2m, hmem_C0n,
            ne_eq, Prod.mk.injEq, not_and_or]
          constructor <;> intro h <;> omega
    · constructor
      · intro h; exact absurd (mem_V_iff.1 (hS.1 h)) hij
      · intro h; exact absurd (mem_V_iff.1 (hVsub h)) hij
  rw [hSeq]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2
    ⟨(cR', l), Finset.mem_univ _, rfl⟩))

/-- Reusable extension lemma for `n = 3*k + 1` (`k ≥ 3`):
if `S` is independent of size `expectedAlpha (3*k + 1)` and `unshiftDown S ∈ Sol2 (3*k - 1)`,
then `S ∈ Sol1 (3*k + 1)`. Works for both `base_10` (`k = 3`) and `step2_mod1` (`k ≥ 4`). -/
lemma ext_from_Sol2 {k : ℕ} (hk : 3 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S)
    (hcard : S.card = expectedAlpha (3 * k + 1))
    (hT_sol : unshiftDown S ∈ Sol2 (3 * k - 1)) :
    S ∈ Sol1 (3 * k + 1) := by
  set n := 3 * k + 1
  set m' := 3 * k - 1
  have hT_card : (unshiftDown S).card = expectedAlpha m' := by
    have hFam2_card : ∀ U ∈ Fam2 m', U.card = expectedAlpha m' ∧ U ⊆ V m' := by
      intro U hU
      rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
      have h := var2_isIndep_and_card (n := m') (by omega) (by omega) l r
      exact ⟨h.2, h.1.1⟩
    unfold Sol2 at hT_sol
    rcases Finset.mem_union.1 hT_sol with h01 | h2
    · rcases Finset.mem_union.1 h01 with h0 | h1
      · exact (hFam2_card _ h0).1
      · rcases Finset.mem_image.1 h1 with ⟨U, hU, hUeq⟩
        rw [← hUeq, rotSet_card (hFam2_card U hU).2, (hFam2_card U hU).1]
    · rcases Finset.mem_image.1 h2 with ⟨U, hU, hUeq⟩
      have hUsub := (hFam2_card U hU).2
      have hsub1 : rotSet m' U ⊆ V m' := fun p hp => by
        rcases Finset.mem_image.1 hp with ⟨q, hq, rfl⟩; exact rot_mem_V (hUsub hq)
      rw [← hUeq, rotSet_card hsub1, rotSet_card hUsub, (hFam2_card U hU).1]
  have hsplit := card_eq_strip2_add_unshiftDown hS
  have hexp : expectedAlpha n = (2 * k + 1) + expectedAlpha m' :=
    expectedAlpha_mod1_split (k := k) (by omega)
  have hst : (S ∩ Strip2 n).card = 2 * k + 1 := by omega
  unfold Sol2 at hT_sol
  rcases Finset.mem_union.1 hT_sol with h01 | h2
  · rcases Finset.mem_union.1 h01 with h0 | h1
    · rcases Finset.mem_image.1 h0 with ⟨⟨l, r⟩, _, heqT⟩
      exact ext_from_Sol2_orbit0 hk hS hst l r heqT.symm
    · rcases Finset.mem_image.1 h1 with ⟨U, hU, heqT⟩
      rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
      exact ext_from_Sol2_orbit1 hk hS hst l r heqT.symm
  · rcases Finset.mem_image.1 h2 with ⟨U, hU, heqT⟩
    rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
    exact ext_from_Sol2_orbit2 hk hS hst l r heqT.symm

/-- Step 2 (`n = 3*k + 1 ≥ 13`): from `IH (3*k - 1)` deduce `α(T_{3k+1}) = expectedAlpha (3k+1)` and `Sol1`. -/
lemma step2_mod1 {k : ℕ} (hk : 4 ≤ k)
    (ih : ∀ T : Finset (ℕ × ℕ), IsIndep (3 * k - 1) T →
      T.card ≤ expectedAlpha (3 * k - 1) ∧ (T.card = expectedAlpha (3 * k - 1) → T ∈ Sol2 (3 * k - 1)))
    {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 1) S) :
    S.card ≤ expectedAlpha (3 * k + 1) ∧ (S.card = expectedAlpha (3 * k + 1) → S ∈ Sol1 (3 * k + 1)) := by
  have hsplit := card_eq_strip2_add_unshiftDown hS
  have hst := strip2_card_le hS
  have hT_ind : IsIndep (3 * k - 1) (unshiftDown S) := by
    have h1 := unshiftDown_isIndep (n := 3 * k + 1) (by omega) hS
    have h2 : 3 * k + 1 - 2 = 3 * k - 1 := by omega
    rwa [h2] at h1
  have hT := ih (unshiftDown S) hT_ind
  have hexp := expectedAlpha_mod1_split (k := k) (by omega)
  have hst' : (S ∩ Strip2 (3 * k + 1)).card ≤ 2 * k + 1 := by omega
  refine ⟨by omega, fun hcard => ?_⟩
  have hT_eq : (unshiftDown S).card = expectedAlpha (3 * k - 1) := by omega
  exact ext_from_Sol2 (k := k) (by omega) hS hcard (hT.2 hT_eq)

lemma mem_var2R_of_lt {n : ℕ} {S : Finset (ℕ × ℕ)} (cR : Fin 3) {i j : ℕ}
    (h : j + 3 < n) : (i, j) ∈ var2R n S cR ↔ (i, j) ∈ S := by
  fin_cases cR
  · rfl
  · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = n) := by omega
    have h2 : ¬(i = 0 ∧ j = n - 1) := by omega
    simp only [h1, h2, false_or, not_false_eq_true, true_and]
  · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have h1 : ¬(i = 0 ∧ j = n) := by omega
    have h2 : ¬(i = 0 ∧ j = n - 2) := by omega
    have h3 : ¬(i = 1 ∧ j = n - 3) := by omega
    have h4 : ¬(i = 0 ∧ j = n - 1) := by omega
    simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]

lemma mem_var2R_of_ge4 {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) (cL cR : Fin 3) {i j : ℕ}
    (hj : 4 ≤ j) : (i, j) ∈ var2 n cL cR ↔ (i, j) ∈ var2R n (C2 n) cR := by
  have hL := (var2L_props hn hmod cL).2.2 (i, j) hj
  unfold var2; fin_cases cR
  · simpa [var2R] using hL
  · simp only [var2R, Finset.mem_insert, Finset.mem_erase, hL]
  · simp only [var2R, Finset.mem_insert, Finset.mem_erase, hL]

/-- Reusable extension lemma for `n = 3*k + 2` (`k ≥ 2`):
if `S` is independent in `T_{3k+2}` and `unshiftDown S = C0 (3*k)`, then
`(S ∩ Strip2 (3*k+2)).card ≤ 2*k + 1` and on equality `S ∈ Fam2 (3*k + 2)`. -/
lemma ext_from_C0_mod2 {k : ℕ} (hk : 2 ≤ k) {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 2) S)
    (hT : unshiftDown S = C0 (3 * k)) :
    (S ∩ Strip2 (3 * k + 2)).card ≤ 2 * k + 1 ∧
      ((S ∩ Strip2 (3 * k + 2)).card = 2 * k + 1 → S ∈ Fam2 (3 * k + 2)) := by
  set n := 3 * k + 2
  have hshift_mem : ∀ i j, 2 ≤ i → i + j ≤ n → ((i, j) ∈ S ↔ (i - 2, j) ∈ unshiftDown S) := by
    intro i j hi hij
    constructor
    · intro h; exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, hi⟩, rfl⟩
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
      rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
      simp only [Prod.mk.injEq] at heq
      have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
      exact this ▸ habS
  have hmem_C0 : ∀ i j, (i, j) ∈ C0 (3 * k) ↔ i + j ≤ 3 * k ∧ (i + 2 * j) % 3 = 0 := fun i j => by
    simp only [C0, colorClass, Finset.mem_filter, mem_V_iff]
  have hrow2 : ∀ m ≤ k, (2, 3 * m) ∈ S := fun m hm =>
    (hshift_mem 2 (3 * m) (by omega) (by omega)).2 (by rw [hT, hmem_C0]; omega)
  -- Allowed subset of Strip2 n: row 0 or (row 1 with j % 3 = 2)
  let A_allow : Finset (ℕ × ℕ) := (Strip2 n).filter (fun p => p.1 = 0 ∨ p.2 % 3 = 2)
  have hS_allow : S ∩ Strip2 n ⊆ A_allow := by
    intro ⟨i, j⟩ hp
    rcases Finset.mem_inter.1 hp with ⟨hpS, hpSt⟩
    rcases Finset.mem_filter.1 hpSt with ⟨hpV, hi1⟩
    have hij := mem_V_iff.1 hpV
    refine Finset.mem_filter.2 ⟨hpSt, ?_⟩
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      have hi_eq : i = 1 := by omega
      subst hi_eq
      by_contra hmod
      rcases (by omega : j % 3 = 0 ∨ j % 3 = 1) with h0 | h1
      · have h2 : (2, 3 * (j / 3)) ∈ S := hrow2 (j / 3) (by omega)
        exact hS.2 (1, j) hpS (2, 3 * (j / 3)) h2 (by unfold Adj; omega)
      · have h2 : (2, 3 * (j / 3)) ∈ S := hrow2 (j / 3) (by omega)
        exact hS.2 (1, j) hpS (2, 3 * (j / 3)) h2 (by unfold Adj; omega)
  -- Partition A_allow into 2*k + 1 disjoint cliques
  let K : Fin (2 * k + 1) → Finset (ℕ × ℕ) := fun idx =>
    if idx.val = 0 then {(0, 0), (0, 1)}
    else if idx.val = 2 * k then {(0, 3 * k + 1), (0, 3 * k + 2)}
    else if idx.val % 2 = 1 then {(0, 3 * (idx.val / 2) + 2), (1, 3 * (idx.val / 2) + 2), (0, 3 * (idx.val / 2) + 3)}
    else {(0, 3 * (idx.val / 2) + 1)}
  have hKclq : ∀ idx ∈ (Finset.univ : Finset (Fin (2 * k + 1))), IsClique (K idx) := by
    intro idx _
    dsimp only [K]
    split_ifs <;>
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hne
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      simp only [ne_eq, Prod.mk.injEq] at hne
      unfold Adj; omega
  have hKsub : ∀ idx ∈ (Finset.univ : Finset (Fin (2 * k + 1))), K idx ⊆ A_allow := by
    intro idx _ ⟨a, b⟩ h
    have hidx := idx.isLt
    dsimp only [K] at h
    split_ifs at h <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      simp only [A_allow, Strip2, Finset.mem_filter, mem_V_iff]; omega
  have hKcov : ∀ p ∈ A_allow, ∃ idx ∈ (Finset.univ : Finset (Fin (2 * k + 1))), p ∈ K idx := by
    intro ⟨i, j⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpSt, hok⟩
    rcases Finset.mem_filter.1 hpSt with ⟨hpV, hi1⟩
    have hij := mem_V_iff.1 hpV
    by_cases hj1 : j ≤ 1
    · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [K]; rw [if_pos rfl]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · by_cases hjhi : 3 * k + 1 ≤ j
      · refine ⟨⟨2 * k, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [K]; rw [if_neg (by omega), if_pos rfl]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
      · by_cases hmod1 : j % 3 = 1
        · refine ⟨⟨2 * (j / 3), by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [K]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
        · refine ⟨⟨2 * ((j - 2) / 3) + 1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [K]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have hKdisj : ∀ a ∈ (Finset.univ : Finset (Fin (2 * k + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin (2 * k + 1))), a ≠ b → Disjoint (K a) (K b) := by
    intro a _ b _ hab
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha := a.isLt; have hb := b.isLt
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    dsimp only [K] at h1 h2
    split_ifs at h1 h2 <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2; omega
  have hle : (S ∩ Strip2 n).card ≤ 2 * k + 1 := by
    have hsub_inter : S ∩ Strip2 n = S ∩ A_allow := by
      ext p; simp only [Finset.mem_inter]
      constructor
      · intro h; exact ⟨h.1, hS_allow (Finset.mem_inter.2 h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (Finset.mem_filter.1 h2).1⟩
    rw [hsub_inter]
    let L := (List.finRange (2 * k + 1)).map K
    have h1 := card_le_clique_cover hS L
      (fun C hC => by rcases List.mem_map.1 hC with ⟨idx, _, rfl⟩; exact hKclq idx (Finset.mem_univ _))
      (fun v hv => by obtain ⟨idx, _, hi⟩ := hKcov v hv; exact ⟨K idx, List.mem_map.2 ⟨idx, List.mem_finRange _, rfl⟩, hi⟩)
    simpa [L] using h1
  refine ⟨hle, fun hst_eq => ?_⟩
  have hSA_eq : (S ∩ A_allow).card = (Finset.univ : Finset (Fin (2 * k + 1))).card := by
    have hsub_inter : S ∩ Strip2 n = S ∩ A_allow := by
      ext p; simp only [Finset.mem_inter]
      constructor
      · intro h; exact ⟨h.1, hS_allow (Finset.mem_inter.2 h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (Finset.mem_filter.1 h2).1⟩
    rw [← hsub_inter, hst_eq, Finset.card_univ, Fintype.card_fin]
  have hK1 := eq_clique_cover_inter_one hS Finset.univ K hKclq hKdisj hKcov hKsub hSA_eq
  -- Every singleton clique K (2*r) (1 ≤ r ≤ k - 1) puts (0, 3*r + 1) ∈ S
  have hsing : ∀ r, 1 ≤ r → r ≤ k - 1 → (0, 3 * r + 1) ∈ S := by
    intro r hr1 hr2
    have h1 := hK1 ⟨2 * r, by omega⟩ (Finset.mem_univ _)
    have hKeq : K ⟨2 * r, by omega⟩ = {(0, 3 * r + 1)} := by
      dsimp only [K]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have : 2 * r / 2 = r := by omega
      rw [this]
    rw [hKeq] at h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hm : p ∈ S ∩ {(0, 3 * r + 1)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hp1⟩
    rw [Finset.mem_singleton] at hp1; exact hp1 ▸ hpS
  -- Every middle triangle K (2*r + 1) (1 ≤ r ≤ k - 2) puts (1, 3*r + 2) ∈ S and forbids (0, 3*r + 2), (0, 3*r + 3)
  have htri_mid : ∀ r, 1 ≤ r → r ≤ k - 2 →
      (1, 3 * r + 2) ∈ S ∧ (0, 3 * r + 2) ∉ S ∧ (0, 3 * r + 3) ∉ S := by
    intro r hr1 hr2
    have ha : (0, 3 * r + 1) ∈ S := hsing r hr1 (by omega)
    have hb : (0, 3 * (r + 1) + 1) ∈ S := hsing (r + 1) (by omega) (by omega)
    have hno1 : (0, 3 * r + 2) ∉ S := fun hm => hS.2 _ ha _ hm (by unfold Adj; omega)
    have hno2 : (0, 3 * r + 3) ∉ S := fun hm => hS.2 _ hb _ hm (by unfold Adj; omega)
    have h1 := hK1 ⟨2 * r + 1, by omega⟩ (Finset.mem_univ _)
    have hKeq : K ⟨2 * r + 1, by omega⟩ = {(0, 3 * r + 2), (1, 3 * r + 2), (0, 3 * r + 3)} := by
      dsimp only [K]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have : (2 * r + 1) / 2 = r := by omega
      rw [this]
    rw [hKeq] at h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hm : p ∈ S ∩ {(0, 3 * r + 2), (1, 3 * r + 2), (0, 3 * r + 3)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hpK⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpK
    rcases hpK with rfl | rfl | rfl
    · exact absurd hpS hno1
    · exact ⟨hpS, hno1, hno2⟩
    · exact absurd hpS hno2
  -- Left end (K 0 and K 1)
  have h04 : (0, 4) ∈ S := hsing 1 (by omega) (by omega)
  have h03_not : (0, 3) ∉ S := fun hm => hS.2 (0, 4) h04 (0, 3) hm (by unfold Adj; omega)
  have hK0 : (S ∩ {(0, 0), (0, 1)}).card = 1 := by
    have := hK1 ⟨0, by omega⟩ (Finset.mem_univ _); simpa [K] using this
  have hK1_left : (S ∩ {(0, 2), (1, 2), (0, 3)}).card = 1 := by
    have := hK1 ⟨1, by omega⟩ (Finset.mem_univ _)
    have hKeq : K ⟨1, by omega⟩ = {(0, 2), (1, 2), (0, 3)} := by
      dsimp only [K]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rwa [hKeq] at this
  have hleft_or : ((0, 0) ∈ S ∨ (0, 1) ∈ S) ∧ ¬((0, 0) ∈ S ∧ (0, 1) ∈ S) := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hK0
    have hm : p ∈ S ∩ {(0, 0), (0, 1)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hpK⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpK
    refine ⟨?_, fun ⟨h1, h2⟩ => hS.2 _ h1 _ h2 (by decide)⟩
    rcases hpK with rfl | rfl; exact Or.inl hpS; exact Or.inr hpS
  have hleft2_or : ((0, 2) ∈ S ∨ (1, 2) ∈ S) ∧ ¬((0, 2) ∈ S ∧ (1, 2) ∈ S) := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hK1_left
    have hm : p ∈ S ∩ {(0, 2), (1, 2), (0, 3)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hpK⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpK
    refine ⟨?_, fun ⟨h1, h2⟩ => hS.2 _ h1 _ h2 (by decide)⟩
    rcases hpK with rfl | rfl | rfl
    · exact Or.inl hpS
    · exact Or.inr hpS
    · exact absurd hpS h03_not
  -- Right end (K (2k - 1) and K (2k))
  have h3km2 : (0, 3 * k - 2) ∈ S := by
    have h1 := hsing (k - 1) (by omega) (by omega)
    have h2 : 3 * (k - 1) + 1 = 3 * k - 2 := by omega
    rwa [h2] at h1
  have h3km1_not : (0, 3 * k - 1) ∉ S := fun hm => hS.2 (0, 3 * k - 2) h3km2 (0, 3 * k - 1) hm (by unfold Adj; omega)
  have hK2k : (S ∩ {(0, 3 * k + 1), (0, 3 * k + 2)}).card = 1 := by
    have := hK1 ⟨2 * k, by omega⟩ (Finset.mem_univ _)
    have hKeq : K ⟨2 * k, by omega⟩ = {(0, 3 * k + 1), (0, 3 * k + 2)} := by
      dsimp only [K]; rw [if_neg (by omega), if_pos rfl]
    rwa [hKeq] at this
  have hK2km1 : (S ∩ {(0, 3 * k - 1), (1, 3 * k - 1), (0, 3 * k)}).card = 1 := by
    have := hK1 ⟨2 * k - 1, by omega⟩ (Finset.mem_univ _)
    have hKeq : K ⟨2 * k - 1, by omega⟩ = {(0, 3 * k - 1), (1, 3 * k - 1), (0, 3 * k)} := by
      dsimp only [K]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have h1 : 3 * ((2 * k - 1) / 2) + 2 = 3 * k - 1 := by omega
      have h2 : 3 * ((2 * k - 1) / 2) + 3 = 3 * k := by omega
      rw [h1, h2]
    rwa [hKeq] at this
  have hright_or : ((0, n - 1) ∈ S ∨ (0, n) ∈ S) ∧ ¬((0, n - 1) ∈ S ∧ (0, n) ∈ S) := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hK2k
    have hm : p ∈ S ∩ {(0, 3 * k + 1), (0, 3 * k + 2)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hpK⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpK
    refine ⟨?_, fun ⟨h1, h2⟩ => hS.2 _ h1 _ h2 (by unfold Adj; omega)⟩
    rcases hpK with rfl | rfl
    · exact Or.inl (by convert hpS using 2; omega)
    · exact Or.inr hpS
  have hright2_or : ((1, n - 3) ∈ S ∨ (0, n - 2) ∈ S) ∧ ¬((1, n - 3) ∈ S ∧ (0, n - 2) ∈ S) := by
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hK2km1
    have hm : p ∈ S ∩ {(0, 3 * k - 1), (1, 3 * k - 1), (0, 3 * k)} := by rw [hp]; simp
    rcases Finset.mem_inter.1 hm with ⟨hpS, hpK⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpK
    refine ⟨?_, fun ⟨h1, h2⟩ => hS.2 _ h1 _ h2 (by unfold Adj; omega)⟩
    rcases hpK with rfl | rfl | rfl
    · exact absurd hpS h3km1_not
    · exact Or.inl (by convert hpS using 2; omega)
    · exact Or.inr (by convert hpS using 2; omega)
  -- Check adjacency constraints: (0, 1) ∈ S → (0, 2) ∉ S; (0, n - 1) ∈ S → (0, n - 2) ∉ S
  have h01_no02 : (0, 1) ∈ S → (0, 2) ∉ S := fun h1 h2 => hS.2 _ h1 _ h2 (by decide)
  have hnm1_nonm2 : (0, n - 1) ∈ S → (0, n - 2) ∉ S := fun h1 h2 => hS.2 _ h1 _ h2 (by unfold Adj; omega)
  let cL : Fin 3 := if (0, 1) ∈ S then 0 else if (1, 2) ∈ S then 1 else 2
  let cR : Fin 3 := if (0, n - 1) ∈ S then 0 else if (1, n - 3) ∈ S then 1 else 2
  have hmem_C2n : ∀ i j, (i, j) ∈ C2 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hSeq : S = var2 n cL cR := by
    have hVsub := (var2_isIndep_and_card (n := n) (by omega) (by omega) cL cR).1.1
    ext ⟨i, j⟩
    by_cases hij : i + j ≤ n
    · by_cases hi2 : 2 ≤ i
      · rw [hshift_mem i j hi2 hij, hT, hmem_C0, mem_var2_mid (by omega) cL cR (Or.inl hi2), hmem_C2n]
        constructor <;> intro h <;> omega
      · -- i ≤ 1
        by_cases hjL : j ≤ 3
        · rw [var2, mem_var2R_of_lt cR (by omega)]
          have hno10 : (1, 0) ∉ S := fun hm => hS.2 (2, 0) (hrow2 0 (by omega)) (1, 0) hm (by decide)
          have hno11 : (1, 1) ∉ S := fun hm => hS.2 (2, 0) (hrow2 0 (by omega)) (1, 1) hm (by decide)
          have hno13 : (1, 3) ∉ S := fun hm => hS.2 (2, 3) (hrow2 1 (by omega)) (1, 3) hm (by decide)
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl <;> interval_cases j
          · -- (0, 0)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]
              exact ⟨fun h => absurd ⟨h, h01⟩ hleft_or.2, fun h => by omega⟩
            · have h00 : (0, 0) ∈ S := hleft_or.1.resolve_right h01
              by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, true_or, iff_true]; exact h00
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, true_or, iff_true]; exact h00
          · -- (0, 1)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n, true_iff]; exact ⟨by omega, by decide⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L]
                exact ⟨False.elim, fun h => by simp at h⟩
              · simp only [h01, h12, ↓reduceIte, var2L]
                exact ⟨False.elim, fun h => by simp at h⟩
          · -- (0, 2)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]
              exact ⟨fun h => absurd h (h01_no02 h01), fun h => by omega⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd ⟨h, h12⟩ hleft2_or.2, fun h => by omega⟩
              · have h02 : (0, 2) ∈ S := hleft2_or.1.resolve_right h12
                simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, true_or, or_true, iff_true]; exact h02
          · -- (0, 3)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]; exact ⟨fun h => absurd h h03_not, fun h => by omega⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h h03_not, fun h => by omega⟩
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h h03_not, fun h => by omega⟩
          · -- (1, 0)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]; exact ⟨fun h => absurd h hno10, fun h => by omega⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno10, fun h => by omega⟩
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno10, fun h => by omega⟩
          · -- (1, 1)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]; exact ⟨fun h => absurd h hno11, fun h => by omega⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno11, fun h => by omega⟩
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno11, fun h => by omega⟩
          · -- (1, 2)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · have h12 : (1, 2) ∈ S := hleft2_or.1.resolve_left (h01_no02 h01)
              simp only [h01, ↓reduceIte, var2L, hmem_C2n, h12, true_iff]; exact ⟨by omega, by decide⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq, not_and_or, true_iff]
                right; exact ⟨by decide, by omega, by decide⟩
              · simp only [h01, h12, ↓reduceIte, var2L]
                exact ⟨False.elim, fun h => by simp at h⟩
          · -- (1, 3)
            dsimp only [cL]; by_cases h01 : (0, 1) ∈ S
            · simp only [h01, ↓reduceIte, var2L, hmem_C2n]; exact ⟨fun h => absurd h hno13, fun h => by omega⟩
            · by_cases h12 : (1, 2) ∈ S
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno13, fun h => by omega⟩
              · simp only [h01, h12, ↓reduceIte, var2L, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                exact ⟨fun h => absurd h hno13, fun h => by omega⟩
        · by_cases hjR : n - 3 ≤ j
          · rw [mem_var2R_of_ge4 (by omega) (by omega) cL cR (by omega)]
            have hno1n2 : (1, n - 2) ∉ S := fun hm => hS.2 (2, 3 * k) (hrow2 k (by omega)) (1, n - 2) hm (by unfold Adj; omega)
            have hno1n1 : (1, n - 1) ∉ S := fun hm => hS.2 (2, 3 * k) (hrow2 k (by omega)) (1, n - 1) hm (by unfold Adj; omega)
            have hcases : (i = 0 ∧ j = n - 3) ∨ (i = 0 ∧ j = n - 2) ∨ (i = 0 ∧ j = n - 1) ∨ (i = 0 ∧ j = n) ∨
                (i = 1 ∧ j = n - 3) ∨ (i = 1 ∧ j = n - 2) ∨ (i = 1 ∧ j = n - 1) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · -- (0, n - 3) = (0, 3k - 1) ∉ S
              have hnot : (0, n - 3) ∉ S := by rw [show n - 3 = 3 * k - 1 by omega]; exact h3km1_not
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n]; exact ⟨fun h => absurd h hnot, fun h => by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hnot, fun h => by omega⟩
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hnot, fun h => by omega⟩
            · -- (0, n - 2)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n]; exact ⟨fun h => absurd h (hnm1_nonm2 h1), fun h => by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd ⟨h2, h⟩ hright2_or.2, fun h => by omega⟩
                · have hnm2 : (0, n - 2) ∈ S := hright2_or.1.resolve_left h2
                  simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, true_or, or_true, iff_true]; exact hnm2
            · -- (0, n - 1)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n, true_iff]; exact ⟨by omega, by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R]
                  exact ⟨False.elim, fun h => by simp at h; omega⟩
                · simp only [h1, h2, ↓reduceIte, var2R]
                  exact ⟨False.elim, fun h => by simp at h; omega⟩
            · -- (0, n)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n]; exact ⟨fun h => absurd ⟨h1, h⟩ hright_or.2, fun h => by omega⟩
              · have h0n : (0, n) ∈ S := hright_or.1.resolve_left h1
                by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, true_or, iff_true]; exact h0n
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, true_or, iff_true]; exact h0n
            · -- (1, n - 3)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · have h2 : (1, n - 3) ∈ S := hright2_or.1.resolve_right (hnm1_nonm2 h1)
                simp only [h1, ↓reduceIte, var2R, hmem_C2n, h2, true_iff]; exact ⟨by omega, by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq, not_and_or, true_iff]
                  right; exact ⟨by omega, by omega, by omega⟩
                · simp only [h1, h2, ↓reduceIte, var2R]
                  exact ⟨False.elim, fun h => by simp at h⟩
            · -- (1, n - 2)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n]; exact ⟨fun h => absurd h hno1n2, fun h => by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hno1n2, fun h => by omega⟩
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hno1n2, fun h => by omega⟩
            · -- (1, n - 1)
              dsimp only [cR]; by_cases h1 : (0, n - 1) ∈ S
              · simp only [h1, ↓reduceIte, var2R, hmem_C2n]; exact ⟨fun h => absurd h hno1n1, fun h => by omega⟩
              · by_cases h2 : (1, n - 3) ∈ S
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hno1n1, fun h => by omega⟩
                · simp only [h1, h2, ↓reduceIte, var2R, Finset.mem_insert, Finset.mem_erase, hmem_C2n, ne_eq, Prod.mk.injEq]
                  exact ⟨fun h => absurd h hno1n1, fun h => by omega⟩
          · -- Middle of strip: 4 ≤ j ∧ j < n - 3
            rw [mem_var2_mid (by omega) cL cR (Or.inr (Or.inr ⟨by omega, by omega⟩)), hmem_C2n]
            have hi01 : i = 0 ∨ i = 1 := by omega
            rcases hi01 with rfl | rfl
            · rcases (by omega : j % 3 = 1 ∨ j % 3 = 2 ∨ j % 3 = 0) with hm1 | hm2 | hm0
              · have hmem : (0, j) ∈ S := by
                  have := hsing (j / 3) (by omega) (by omega)
                  have he : 3 * (j / 3) + 1 = j := by omega
                  rwa [he] at this
                simp only [hmem, true_iff]; omega
              · have hnot : (0, j) ∉ S := by
                  have := (htri_mid (j / 3) (by omega) (by omega)).2.1
                  have he : 3 * (j / 3) + 2 = j := by omega
                  rwa [he] at this
                simp only [hnot, false_iff]; omega
              · have hnot : (0, j) ∉ S := by
                  have := (htri_mid (j / 3 - 1) (by omega) (by omega)).2.2
                  have he : 3 * (j / 3 - 1) + 3 = j := by omega
                  rwa [he] at this
                simp only [hnot, false_iff]; omega
            · rcases (by omega : j % 3 = 2 ∨ j % 3 = 0 ∨ j % 3 = 1) with hm2 | hm0 | hm1
              · have hmem : (1, j) ∈ S := by
                  have := (htri_mid (j / 3) (by omega) (by omega)).1
                  have he : 3 * (j / 3) + 2 = j := by omega
                  rwa [he] at this
                simp only [hmem, true_iff]; omega
              · have hnot : (1, j) ∉ S := fun hm => by
                  have h2 := hrow2 (j / 3) (by omega)
                  exact hS.2 (1, j) hm (2, 3 * (j / 3)) h2 (by unfold Adj; omega)
                simp only [hnot, false_iff]; omega
              · have hnot : (1, j) ∉ S := fun hm => by
                  have h2 := hrow2 (j / 3) (by omega)
                  exact hS.2 (1, j) hm (2, 3 * (j / 3)) h2 (by unfold Adj; omega)
                simp only [hnot, false_iff]; omega
    · constructor
      · intro h; exact absurd (mem_V_iff.1 (hS.1 h)) hij
      · intro h; exact absurd (mem_V_iff.1 (hVsub h)) hij
  rw [hSeq]
  exact Finset.mem_image.2 ⟨(cL, cR), Finset.mem_univ _, rfl⟩

/-- Every set in `Sol2 n` (`n ≥ 8`, `n % 3 = 2`) intersects the corner triangle `U00`. -/
lemma Sol2_hits_U00 {n : ℕ} (hn : 8 ≤ n) (hmod : n % 3 = 2) {S : Finset (ℕ × ℕ)} (hS : S ∈ Sol2 n) :
    ¬Disjoint S U00 := by
  intro hdisj
  have hmem_C2 : ∀ i j, (i, j) ∈ C2 n ↔ i + j ≤ n ∧ (i + 2 * j) % 3 = 2 := fun i j => by
    simp only [C2, colorClass, Finset.mem_filter, mem_V_iff]
  have hno00 : (0, 0) ∉ S := fun h => Finset.disjoint_left.1 hdisj h (by decide)
  have hno01 : (0, 1) ∉ S := fun h => Finset.disjoint_left.1 hdisj h (by decide)
  have hno10 : (1, 0) ∉ S := fun h => Finset.disjoint_left.1 hdisj h (by decide)
  unfold Sol2 at hS
  rcases Finset.mem_union.1 hS with h01 | h2
  · rcases Finset.mem_union.1 h01 with h0 | h1
    · rcases Finset.mem_image.1 h0 with ⟨⟨l, r⟩, _, rfl⟩
      have hRkeep : ∀ p : ℕ × ℕ, p.2 ≤ 1 → (p ∈ var2 n l r ↔ p ∈ var2L (C2 n) l) := by
        intro ⟨i, j⟩ hj; unfold var2; fin_cases r
        · rfl
        · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
          have h1 : ¬(i = 0 ∧ j = n) := by omega
          have h2 : ¬(i = 0 ∧ j = n - 1) := by omega
          simp only [h1, h2, false_or, not_false_eq_true, true_and]
        · simp only [var2R, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
          have h1 : ¬(i = 0 ∧ j = n) := by omega
          have h2 : ¬(i = 0 ∧ j = n - 2) := by omega
          have h3 : ¬(i = 1 ∧ j = n - 3) := by omega
          have h4 : ¬(i = 0 ∧ j = n - 1) := by omega
          simp only [h1, h2, h3, h4, false_or, not_false_eq_true, true_and]
      fin_cases l
      · exact hno01 ((hRkeep (0, 1) (by omega)).2 (by simp [var2L, hmem_C2]; omega))
      · exact hno00 ((hRkeep (0, 0) (by omega)).2 (by simp [var2L]))
      · exact hno00 ((hRkeep (0, 0) (by omega)).2 (by simp [var2L]))
    · rcases Finset.mem_image.1 h1 with ⟨U, hU, rfl⟩
      rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
      have hUsub := (var2_isIndep_and_card hn hmod l r).1.1
      apply hno00
      rw [mem_rotSet_iff hUsub (by rw [mem_V_iff]; dsimp; omega)]
      have hrr : rot n (rot n (0, 0)) = (n, 0) := by simp [rot]
      rw [hrr, mem_var2_mid hn l r (Or.inl (by omega)), hmem_C2]; omega
  · rcases Finset.mem_image.1 h2 with ⟨U, hU, rfl⟩
    rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
    have hUsub := (var2_isIndep_and_card hn hmod l r).1.1
    have hsub1 : rotSet n (var2 n l r) ⊆ V n := fun q hq => by
      rcases Finset.mem_image.1 hq with ⟨x, hx, rfl⟩; exact rot_mem_V (hUsub hx)
    have hLnoop : ∀ j, 4 ≤ j → ((0, j) ∈ var2L (C2 n) l ↔ (0, j) ∈ C2 n) :=
      fun j hj => (var2L_props hn hmod l).2.2 (0, j) hj
    have h10V : (1, 0) ∈ V n := by rw [mem_V_iff]; dsimp; omega
    have h00V : (0, 0) ∈ V n := by rw [mem_V_iff]; dsimp; omega
    fin_cases r
    · apply hno10
      rw [mem_rotSet_iff hsub1 h10V, mem_rotSet_iff hUsub (rot_mem_V (rot_mem_V h10V)), rot_rot_rot h10V]
      have : rot n (1, 0) = (0, n - 1) := by simp [rot]
      rw [this]; simp only [var2, var2R, hLnoop (n - 1) (by omega), hmem_C2]; omega
    · apply hno00
      rw [mem_rotSet_iff hsub1 h00V, mem_rotSet_iff hUsub (rot_mem_V (rot_mem_V h00V)), rot_rot_rot h00V]
      have : rot n (0, 0) = (0, n) := by simp [rot]
      rw [this]; simp [var2, var2R]
    · apply hno00
      rw [mem_rotSet_iff hsub1 h00V, mem_rotSet_iff hUsub (rot_mem_V (rot_mem_V h00V)), rot_rot_rot h00V]
      have : rot n (0, 0) = (0, n) := by simp [rot]
      rw [this]; simp [var2, var2R]

/-- Helper for `step3_mod2`: inclusion-exclusion of 3 rotated `Strip2 n` + `unshiftCenter n`. -/
private lemma strip2_three_sides_card {n : ℕ} (hn : 8 ≤ n) {S : Finset (ℕ × ℕ)} (hS : IsIndep n S) :
    let O0 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ p.2 ≤ 1)
    let O1 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
    let O2 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.2 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
    S.card + (S ∩ O0).card + (S ∩ O1).card + (S ∩ O2).card =
      (S ∩ Strip2 n).card + (rotSet n S ∩ Strip2 n).card +
      (rotSet n (rotSet n S) ∩ Strip2 n).card + (unshiftCenter n S).card := by
  dsimp only
  let O0 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ p.2 ≤ 1)
  let O1 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
  let O2 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.2 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
  let A0 := S.filter (fun p => p.1 ≤ 1)
  let A1 := S.filter (fun p => p.2 ≤ 1)
  let A2 := S.filter (fun p => n - 1 ≤ p.1 + p.2)
  let C := S.filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 ≤ n - 2)
  have hA0 : A0 = S ∩ Strip2 n := by
    ext p; simp only [A0, Strip2, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hS.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  have hA1 : (rotSet n S ∩ Strip2 n).card = A1.card := by
    have heq : rotSet n S ∩ Strip2 n = A1.image (rot n) := by
      ext q; simp only [Finset.mem_inter, Strip2, rotSet, A1, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨p, hpS, rfl⟩, _, h1⟩; simp only [rot] at h1; exact ⟨p, ⟨hpS, h1⟩, rfl⟩
      · rintro ⟨p, ⟨hpS, h1⟩, rfl⟩; exact ⟨⟨p, hpS, rfl⟩, rot_mem_V (hS.1 hpS), by simpa [rot] using h1⟩
    rw [heq]; refine Finset.card_image_of_injOn fun p hp q hq h => ?_
    have := congr_arg (fun x => rot n (rot n x)) h
    rwa [rot_rot_rot (hS.1 (Finset.mem_filter.1 hp).1), rot_rot_rot (hS.1 (Finset.mem_filter.1 hq).1)] at this
  have hA2 : (rotSet n (rotSet n S) ∩ Strip2 n).card = A2.card := by
    have heq : rotSet n (rotSet n S) ∩ Strip2 n = A2.image (fun p => rot n (rot n p)) := by
      ext q; simp only [Finset.mem_inter, Strip2, rotSet, A2, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ⟨p, hpS, rfl⟩, rfl⟩, _, h1⟩
        have hpV := mem_V_iff.1 (hS.1 hpS); simp only [rot] at h1
        exact ⟨p, ⟨hpS, by omega⟩, rfl⟩
      · rintro ⟨p, ⟨hpS, h1⟩, rfl⟩
        have hpV := mem_V_iff.1 (hS.1 hpS)
        exact ⟨⟨rot n p, ⟨p, hpS, rfl⟩, rfl⟩, rot_mem_V (rot_mem_V (hS.1 hpS)), by simp [rot]; omega⟩
    rw [heq]; refine Finset.card_image_of_injOn fun p hp q hq h => ?_
    have := congr_arg (rot n) h
    rwa [rot_rot_rot (hS.1 (Finset.mem_filter.1 hp).1), rot_rot_rot (hS.1 (Finset.mem_filter.1 hq).1)] at this
  have hO0 : A0 ∩ A1 = S ∩ O0 := by
    ext p; simp only [A0, A1, O0, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, h1⟩, ⟨_, h2⟩⟩; exact ⟨hpS, hS.1 hpS, h1, h2⟩
    · rintro ⟨hpS, _, h1, h2⟩; exact ⟨⟨hpS, h1⟩, ⟨hpS, h2⟩⟩
  have hO1 : A0 ∩ A2 = S ∩ O1 := by
    ext p; simp only [A0, A2, O1, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, h1⟩, ⟨_, h2⟩⟩; exact ⟨hpS, hS.1 hpS, h1, h2⟩
    · rintro ⟨hpS, _, h1, h2⟩; exact ⟨⟨hpS, h1⟩, ⟨hpS, h2⟩⟩
  have hO2 : A1 ∩ A2 = S ∩ O2 := by
    ext p; simp only [A1, A2, O2, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, h1⟩, ⟨_, h2⟩⟩; exact ⟨hpS, hS.1 hpS, h1, h2⟩
    · rintro ⟨hpS, _, h1, h2⟩; exact ⟨⟨hpS, h1⟩, ⟨hpS, h2⟩⟩
  have h012 : (A0 ∪ A1) ∩ A2 = (A0 ∩ A2) ∪ (A1 ∩ A2) := Finset.union_inter_distrib_right A0 A1 A2
  have hd_inter : Disjoint (A0 ∩ A2) (A1 ∩ A2) := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [A0, A1, A2, Finset.mem_inter, Finset.mem_filter] at h1 h2; omega
  have hS_split : S = (A0 ∪ A1 ∪ A2) ∪ C := by
    ext p; simp only [A0, A1, A2, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpS
      by_cases h1 : p.1 ≤ 1; · exact Or.inl (Or.inl (Or.inl ⟨hpS, h1⟩))
      · by_cases h2 : p.2 ≤ 1; · exact Or.inl (Or.inl (Or.inr ⟨hpS, h2⟩))
        · by_cases h3 : n - 1 ≤ p.1 + p.2; · exact Or.inl (Or.inr ⟨hpS, h3⟩)
          · exact Or.inr ⟨hpS, by omega, by omega, by omega⟩
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdC : Disjoint (A0 ∪ A1 ∪ A2) C := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [A0, A1, A2, C, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hc1 := Finset.card_union_add_card_inter A0 A1
  have hc2 := Finset.card_union_add_card_inter (A0 ∪ A1) A2
  have hc3 : ((A0 ∪ A1) ∩ A2).card = (A0 ∩ A2).card + (A1 ∩ A2).card := by
    rw [h012, Finset.card_union_of_disjoint hd_inter]
  have hcS : S.card = (A0 ∪ A1 ∪ A2).card + C.card := by
    conv_lhs => rw [hS_split]
    exact Finset.card_union_of_disjoint hdC
  have hC_eq : (unshiftCenter n S).card = C.card := unshiftCenter_card n S
  rw [← hA0, hA1, hA2, hC_eq, ← hO0, ← hO1, ← hO2]
  omega

/-- Step 3 (`n = 3*k + 2 ≥ 11`): from `IH (3*k)` + center bounds at `3*k - 4`, deduce `IH (3*k + 2)`. -/
lemma step3_mod2 {k : ℕ} (hk : 3 ≤ k)
    (ih_C0 : ∀ T : Finset (ℕ × ℕ), IsIndep (3 * k) T →
      T.card ≤ expectedAlpha (3 * k) ∧ (T.card = expectedAlpha (3 * k) → T = C0 (3 * k)))
    (ih_cent : ∀ T : Finset (ℕ × ℕ), IsIndep (3 * k - 4) T → T.card ≤ expectedAlpha (3 * k - 4))
    (ih_U00 : ∀ T : Finset (ℕ × ℕ), IsIndep (3 * k - 4) T → Disjoint T U00 →
      T.card ≤ expectedAlpha (3 * k - 4) - 1)
    {S : Finset (ℕ × ℕ)} (hS : IsIndep (3 * k + 2) S) :
    S.card ≤ expectedAlpha (3 * k + 2) ∧ (S.card = expectedAlpha (3 * k + 2) → S ∈ Sol2 (3 * k + 2)) := by
  set n := 3 * k + 2
  have hS1 := rotSet_isIndep hS
  have hS2 := rotSet_isIndep hS1
  have hst0 := strip2_card_le hS
  have hst1 := strip2_card_le hS1
  have hst2 := strip2_card_le hS2
  have hexp : expectedAlpha n = (2 * k + 1) + expectedAlpha (3 * k) := expectedAlpha_mod2_split (k := k)
  -- Helper: if ANY rotation T has (T ∩ Strip2 n).card ≤ 2*k + 1, we get T.card ≤ expectedAlpha n and on eq T ∈ Fam2 n
  have hcaseA : ∀ T : Finset (ℕ × ℕ), IsIndep n T → (T ∩ Strip2 n).card ≤ 2 * k + 1 →
      T.card ≤ expectedAlpha n ∧ (T.card = expectedAlpha n → T ∈ Fam2 n) := by
    intro T hT hTst
    have hsp := card_eq_strip2_add_unshiftDown hT
    have hU_ind : IsIndep (3 * k) (unshiftDown T) := by
      have h1 := unshiftDown_isIndep (n := n) (by omega) hT
      have h2 : n - 2 = 3 * k := by omega
      rwa [h2] at h1
    have hU := ih_C0 (unshiftDown T) hU_ind
    refine ⟨by omega, fun hTcard => ?_⟩
    have hUeq : (unshiftDown T).card = expectedAlpha (3 * k) := by omega
    have hst_eq : (T ∩ Strip2 n).card = 2 * k + 1 := by omega
    exact (ext_from_C0_mod2 (k := k) (by omega) hT (hU.2 hUeq)).2 hst_eq
  by_cases h0 : (S ∩ Strip2 n).card ≤ 2 * k + 1
  · obtain ⟨hle, hch⟩ := hcaseA S hS h0
    exact ⟨hle, fun hc => Finset.mem_union_left _ (Finset.mem_union_left _ (hch hc))⟩
  · by_cases h1 : (rotSet n S ∩ Strip2 n).card ≤ 2 * k + 1
    · obtain ⟨hle, hch⟩ := hcaseA (rotSet n S) hS1 h1
      have hrc : (rotSet n S).card = S.card := rotSet_card hS.1
      refine ⟨by omega, fun hc => ?_⟩
      have hF : rotSet n S ∈ Fam2 n := hch (by omega)
      have hSeq : S = rotSet n (rotSet n (rotSet n S)) := (rotSet_rotSet_rotSet hS.1).symm
      rw [hSeq]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨rotSet n S, hF, rfl⟩)
    · by_cases h2 : (rotSet n (rotSet n S) ∩ Strip2 n).card ≤ 2 * k + 1
      · obtain ⟨hle, hch⟩ := hcaseA (rotSet n (rotSet n S)) hS2 h2
        have hrc : (rotSet n (rotSet n S)).card = S.card := by rw [rotSet_card hS1.1, rotSet_card hS.1]
        refine ⟨by omega, fun hc => ?_⟩
        have hF : rotSet n (rotSet n S) ∈ Fam2 n := hch (by omega)
        have hSeq : S = rotSet n (rotSet n (rotSet n S)) := (rotSet_rotSet_rotSet hS.1).symm
        rw [hSeq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨rotSet n (rotSet n S), hF, rfl⟩))
      · -- Case B: all 3 strips have size 2*k + 2 → S.card ≤ expectedAlpha n - 1!
        have hs0 : (S ∩ Strip2 n).card = 2 * k + 2 := by omega
        have hs1 : (rotSet n S ∩ Strip2 n).card = 2 * k + 2 := by omega
        have hs2 : (rotSet n (rotSet n S) ∩ Strip2 n).card = 2 * k + 2 := by omega
        let O0 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ p.2 ≤ 1)
        let O1 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.1 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
        let O2 : Finset (ℕ × ℕ) := (V n).filter (fun p => p.2 ≤ 1 ∧ n - 1 ≤ p.1 + p.2)
        -- Analyze any T with (T ∩ Strip2 n).card = 2*k + 2
        have hside_info : ∀ T : Finset (ℕ × ℕ), IsIndep n T → (T ∩ Strip2 n).card = 2 * k + 2 →
            (T ∩ O0).card ≤ 2 ∧ (T ∩ O1).card ≤ 2 ∧ 3 ≤ (T ∩ O0).card + (T ∩ O1).card ∧
            ((T ∩ O0).card = 1 → (1, 3) ∈ T) ∧ ((T ∩ O1).card = 1 → (1, 3 * k - 2) ∈ T) := by
          intro T hT hTst
          let A := (Finset.range (2 * n + 1)).filter (fun t => zz t ∈ T)
          have hAcard : A.card = (2 * k + 1) + 1 := by
            have := card_inter_zz_eq (L := 2 * n + 1) T
            rw [← Strip2_eq_image_zz] at this
            simpa [A] using this.symm.trans hTst
          have hL : 2 * n + 1 = 3 * (2 * k + 1) + 2 := by omega
          obtain ⟨p, hp_le, hAeq⟩ := gap3_mod2_exists_jump (2 * k + 1) A (hL ▸ gap3_of_indep_zz hT) hAcard
          have hTzz : ∀ r < 2 * k + 2, zz (3 * r + if p ≤ r then 1 else 0) ∈ T := fun r hr => by
            have : 3 * r + (if p ≤ r then 1 else 0) ∈ A := by
              rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
            exact (Finset.mem_filter.1 this).2
          have hO0_eq : (T ∩ O0).card = (A.filter (fun t => t < 4)).card := by
            have h1 : T ∩ O0 = (A.filter (fun t => t < 4)).image zz := by
              ext ⟨i, j⟩
              simp only [O0, A, Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_V_iff]
              constructor
              · rintro ⟨hT', _, hi, hj⟩
                refine ⟨2 * j + i, ⟨⟨by omega, ?_⟩, by omega⟩, ?_⟩
                · convert hT' using 1; unfold zz; ext <;> dsimp <;> omega
                · unfold zz; ext <;> dsimp <;> omega
              · rintro ⟨t, ⟨⟨ht, htT⟩, ht4⟩, ht_eq⟩
                unfold zz at htT ht_eq
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht_eq
                exact ⟨htT, by omega, by omega, by omega⟩
            rw [h1, Finset.card_image_of_injective _ zz_inj]
          have hO1_eq : (T ∩ O1).card = (A.filter (fun t => 6 * k + 1 ≤ t)).card := by
            have h1 : T ∩ O1 = (A.filter (fun t => 6 * k + 1 ≤ t)).image zz := by
              ext ⟨i, j⟩
              simp only [O1, A, Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_V_iff]
              constructor
              · rintro ⟨hT', hij, hi, hhi⟩
                refine ⟨2 * j + i, ⟨⟨by omega, ?_⟩, by omega⟩, ?_⟩
                · convert hT' using 1; unfold zz; ext <;> dsimp <;> omega
                · unfold zz; ext <;> dsimp <;> omega
              · rintro ⟨t, ⟨⟨ht, htT⟩, hlo⟩, ht_eq⟩
                unfold zz at htT ht_eq
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht_eq
                exact ⟨htT, by omega, by omega, by omega⟩
            rw [h1, Finset.card_image_of_injective _ zz_inj]
          have hO0_val : (T ∩ O0).card = if p ≤ 1 then 1 else 2 := by
            rw [hO0_eq, hAeq]
            by_cases hp1 : p ≤ 1
            · rw [if_pos hp1]
              have : ((Finset.range (2 * k + 2)).image (fun r => 3 * r + if p ≤ r then 1 else 0)).filter (fun t => t < 4) =
                  {if p = 0 then 1 else 0} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨r, hr, rfl⟩, hx4⟩; split_ifs at hx4 ⊢ <;> omega
                · rintro rfl; refine ⟨⟨0, by omega, ?_⟩, ?_⟩ <;> split_ifs <;> omega
              rw [this]; simp
            · rw [if_neg hp1]
              have : ((Finset.range (2 * k + 2)).image (fun r => 3 * r + if p ≤ r then 1 else 0)).filter (fun t => t < 4) = {0, 3} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨r, hr, rfl⟩, hx4⟩
                  have hr01 : r = 0 ∨ r = 1 := by split_ifs at hx4 <;> omega
                  rcases hr01 with rfl | rfl <;> (rw [if_neg (by omega)]; omega)
                · rintro (rfl | rfl)
                  · exact ⟨⟨0, by omega, by rw [if_neg (by omega)]⟩, by omega⟩
                  · exact ⟨⟨1, by omega, by rw [if_neg (by omega)]⟩, by omega⟩
              rw [this]; decide
          have hO1_val : (T ∩ O1).card = if p ≤ 2 * k then 2 else 1 := by
            rw [hO1_eq, hAeq]
            by_cases hp2k : p ≤ 2 * k
            · rw [if_pos hp2k]
              have : ((Finset.range (2 * k + 2)).image (fun r => 3 * r + if p ≤ r then 1 else 0)).filter (fun t => 6 * k + 1 ≤ t) =
                  {6 * k + 1, 6 * k + 4} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨r, hr, rfl⟩, hx⟩
                  have hrhi : r = 2 * k ∨ r = 2 * k + 1 := by split_ifs at hx <;> omega
                  rcases hrhi with rfl | rfl <;> (rw [if_pos (by omega)]; omega)
                · rintro (rfl | rfl)
                  · exact ⟨⟨2 * k, by omega, by rw [if_pos (by omega)]; omega⟩, by omega⟩
                  · exact ⟨⟨2 * k + 1, by omega, by rw [if_pos (by omega)]; omega⟩, by omega⟩
              rw [this, Finset.card_pair (by omega)]
            · rw [if_neg hp2k]
              have : ((Finset.range (2 * k + 2)).image (fun r => 3 * r + if p ≤ r then 1 else 0)).filter (fun t => 6 * k + 1 ≤ t) =
                  {if p = 2 * k + 1 then 6 * k + 4 else 6 * k + 3} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
                constructor
                · rintro ⟨⟨r, hr, rfl⟩, hx⟩; split_ifs at hx ⊢ <;> omega
                · rintro rfl; refine ⟨⟨2 * k + 1, by omega, ?_⟩, ?_⟩ <;> split_ifs <;> omega
              rw [this]; simp
          refine ⟨by rw [hO0_val]; split_ifs <;> omega, by rw [hO1_val]; split_ifs <;> omega,
            by rw [hO0_val, hO1_val]; split_ifs <;> omega, ?_, ?_⟩
          · intro hO0_1
            have hp1 : p ≤ 1 := by rw [hO0_val] at hO0_1; split_ifs at hO0_1 <;> omega
            have hm := hTzz 2 (by omega)
            rw [if_pos (by omega)] at hm
            simpa [zz] using hm
          · intro hO1_1
            have hp2k : 2 * k + 1 ≤ p := by rw [hO1_val] at hO1_1; split_ifs at hO1_1 <;> omega
            have hm := hTzz (2 * k - 1) (by omega)
            rw [if_neg (by omega)] at hm
            have hzz : zz (3 * (2 * k - 1) + 0) = (1, 3 * k - 2) := by unfold zz; ext <;> dsimp <;> omega
            rwa [hzz] at hm
        -- Relate corner intersections under rotation
        have hrot_O : ∀ T : Finset (ℕ × ℕ), IsIndep n T →
            (rotSet n T ∩ O0).card = (T ∩ O2).card ∧ (rotSet n T ∩ O1).card = (T ∩ O0).card ∧
            (rotSet n T ∩ O2).card = (T ∩ O1).card := by
          intro T hT
          have hbij : ∀ (P Q : Finset (ℕ × ℕ)),
              (∀ p ∈ V n, p ∈ P ↔ rot n p ∈ Q) → (rotSet n T ∩ Q).card = (T ∩ P).card := by
            intro P Q hPQ
            have heq : rotSet n T ∩ Q = (T ∩ P).image (rot n) := by
              ext q; simp only [Finset.mem_inter, rotSet, Finset.mem_image]
              constructor
              · rintro ⟨⟨p, hpT, rfl⟩, hqQ⟩; exact ⟨p, ⟨hpT, (hPQ p (hT.1 hpT)).2 hqQ⟩, rfl⟩
              · rintro ⟨p, ⟨hpT, hpP⟩, rfl⟩; exact ⟨⟨p, hpT, rfl⟩, (hPQ p (hT.1 hpT)).1 hpP⟩
            rw [heq]; refine Finset.card_image_of_injOn fun p hp q hq h => ?_
            have := congr_arg (fun x => rot n (rot n x)) h
            rwa [rot_rot_rot (hT.1 (Finset.mem_inter.1 hp).1), rot_rot_rot (hT.1 (Finset.mem_inter.1 hq).1)] at this
          refine ⟨hbij O2 O0 fun ⟨i, j⟩ hv => ?_, hbij O0 O1 fun ⟨i, j⟩ hv => ?_, hbij O1 O2 fun ⟨i, j⟩ hv => ?_⟩
          · have := mem_V_iff.1 hv; simp only [O0, O2, rot, Finset.mem_filter, mem_V_iff]; omega
          · have := mem_V_iff.1 hv; simp only [O0, O1, rot, Finset.mem_filter, mem_V_iff]; omega
          · have := mem_V_iff.1 hv; simp only [O1, O2, rot, Finset.mem_filter, mem_V_iff]; omega
        have hi0 := hside_info S hS hs0
        have hi1 := hside_info (rotSet n S) hS1 hs1
        have hi2 := hside_info (rotSet n (rotSet n S)) hS2 hs2
        have hr1 := hrot_O S hS
        have hr2 := hrot_O (rotSet n S) hS1
        have hsum_ge5 : 5 ≤ (S ∩ O0).card + (S ∩ O1).card + (S ∩ O2).card := by omega
        -- Arithmetic: expectedAlpha (3*k + 2) = 6*k + 1 + expectedAlpha (3*k - 4)
        have hcent_arith : expectedAlpha n = 6 * k + 1 + expectedAlpha (3 * k - 4) := by
          have h1 : expectedAlpha (3 * k + 2) = (2 * k + 1) + expectedAlpha (3 * k) := expectedAlpha_mod2_split
          have h2 : expectedAlpha (3 * k) = (2 * k + 1) + expectedAlpha (3 * k - 2) := expectedAlpha_mod0_split (by omega)
          have h3 : expectedAlpha (3 * k - 2) = (2 * (k - 1) + 1) + expectedAlpha (3 * (k - 1) - 1) := by
            have := expectedAlpha_mod1_split (k := k - 1) (by omega)
            have ha : 3 * (k - 1) + 1 = 3 * k - 2 := by omega
            rwa [ha] at this
          have hb : 3 * (k - 1) - 1 = 3 * k - 4 := by omega
          rw [hb] at h3; omega
        have hstrict : S.card ≤ expectedAlpha n - 1 := by
          by_cases hsum6 : 6 ≤ (S ∩ O0).card + (S ∩ O1).card + (S ∩ O2).card
          · have hie : S.card + (S ∩ O0).card + (S ∩ O1).card + (S ∩ O2).card =
                (S ∩ Strip2 n).card + (rotSet n S ∩ Strip2 n).card +
                (rotSet n (rotSet n S) ∩ Strip2 n).card + (unshiftCenter n S).card :=
              strip2_three_sides_card (n := n) (by omega) hS
            have hC_ind : IsIndep (3 * k - 4) (unshiftCenter n S) := by
              have h1 := unshiftCenter_isIndep (n := n) (by omega) hS
              have h2 : n - 6 = 3 * k - 4 := by omega
              rwa [h2] at h1
            have hCb := ih_cent (unshiftCenter n S) hC_ind
            omega
          · -- Sum = 5: some rotation T has (T ∩ O0).card = 1
            have hkill_o0_1 : ∀ T : Finset (ℕ × ℕ), IsIndep n T →
                (T ∩ Strip2 n).card = 2 * k + 2 → (rotSet n T ∩ Strip2 n).card = 2 * k + 2 →
                (rotSet n (rotSet n T) ∩ Strip2 n).card = 2 * k + 2 →
                (T ∩ O0).card = 1 → (T ∩ O1).card = 2 → (T ∩ O2).card = 2 →
                T.card ≤ expectedAlpha n - 1 := by
              intro T hT hT0 hT1 hT2 ho0 ho1 ho2
              have hT1_ind := rotSet_isIndep hT
              have h13 : (1, 3) ∈ T := (hside_info T hT hT0).2.2.2.1 ho0
              have hrot_o1 : (rotSet n T ∩ O1).card = 1 := by rw [(hrot_O T hT).2.1, ho0]
              have h1m : (1, 3 * k - 2) ∈ rotSet n T := (hside_info (rotSet n T) hT1_ind hT1).2.2.2.2 hrot_o1
              have h31 : (3, 1) ∈ T := by
                rw [mem_rotSet_iff hT.1 (by rw [mem_V_iff]; dsimp; omega)] at h1m
                have : rot n (rot n (1, 3 * k - 2)) = (3, 1) := by simp [rot]; omega
                rwa [this] at h1m
              have hdisjU : Disjoint (unshiftCenter n T) U00 := by
                rw [Finset.disjoint_left]; intro p hp hpU
                rcases Finset.mem_image.1 hp with ⟨⟨a, b⟩, hab, heq⟩
                rcases Finset.mem_filter.1 hab with ⟨habT, h1, h2, _⟩
                simp only [U00, Finset.mem_insert, Finset.mem_singleton] at hpU
                rcases hpU with rfl | rfl | rfl
                · simp only [Prod.mk.injEq] at heq
                  have : (a, b) = (2, 2) := by ext <;> dsimp at h1 h2 ⊢ <;> omega
                  exact hT.2 (1, 3) h13 (2, 2) (this ▸ habT) (by decide)
                · simp only [Prod.mk.injEq] at heq
                  have : (a, b) = (2, 3) := by ext <;> dsimp at h1 h2 ⊢ <;> omega
                  exact hT.2 (1, 3) h13 (2, 3) (this ▸ habT) (by decide)
                · simp only [Prod.mk.injEq] at heq
                  have : (a, b) = (3, 2) := by ext <;> dsimp at h1 h2 ⊢ <;> omega
                  exact hT.2 (3, 1) h31 (3, 2) (this ▸ habT) (by decide)
              have hC_ind : IsIndep (3 * k - 4) (unshiftCenter n T) := by
                have h1 := unshiftCenter_isIndep (n := n) (by omega) hT
                have h2 : n - 6 = 3 * k - 4 := by omega
                rwa [h2] at h1
              have hCb := ih_U00 (unshiftCenter n T) hC_ind hdisjU
              have hge1 : 1 ≤ expectedAlpha (3 * k - 4) := by
                unfold expectedAlpha; rw [if_neg (by omega)]
                exact Nat.div_pos (le_trans (by decide : 6 ≤ 6 * 7)
                  (Nat.mul_le_mul (by omega) (by omega))) (by omega)
              have hie : T.card + (T ∩ O0).card + (T ∩ O1).card + (T ∩ O2).card =
                  (T ∩ Strip2 n).card + (rotSet n T ∩ Strip2 n).card +
                  (rotSet n (rotSet n T) ∩ Strip2 n).card + (unshiftCenter n T).card :=
                strip2_three_sides_card (n := n) (by omega) hT
              omega
            by_cases ho0 : (S ∩ O0).card = 1
            · exact hkill_o0_1 S hS hs0 hs1 hs2 ho0 (by omega) (by omega)
            · by_cases ho2 : (S ∩ O2).card = 1
              · have h := hkill_o0_1 (rotSet n S) hS1 hs1 hs2 (by rw [rotSet_rotSet_rotSet hS.1]; exact hs0)
                  (by rw [hr1.1, ho2]) (by rw [hr1.2.1]; omega) (by rw [hr1.2.2]; omega)
                rwa [rotSet_card hS.1] at h
              · have ho1 : (S ∩ O1).card = 1 := by omega
                have h := hkill_o0_1 (rotSet n (rotSet n S)) hS2 hs2
                  (by rw [rotSet_rotSet_rotSet hS.1]; exact hs0)
                  (by rw [rotSet_rotSet_rotSet hS1.1]; exact hs1)
                  (by rw [hr2.1, hr1.2.2, ho1]) (by rw [hr2.2.1, hr1.1]; omega) (by rw [hr2.2.2, hr1.2.1]; omega)
                rw [rotSet_card hS1.1, rotSet_card hS.1] at h; exact h
        exact ⟨by omega, fun hc => by omega⟩

/-- Base case `T_{10}`: `α(T_{10}) = 22` and `maxIndepSets 10 = Sol1 10`. -/
lemma base_10 {S : Finset (ℕ × ℕ)} (hS : IsIndep 10 S) :
    S.card ≤ expectedAlpha 10 ∧ (S.card = expectedAlpha 10 → S ∈ Sol1 10) := by
  have hsplit := card_eq_strip2_add_unshiftDown hS
  have hst := strip2_card_le hS
  have hT_ind : IsIndep 8 (unshiftDown S) := unshiftDown_isIndep (n := 10) (by omega) hS
  have hT_le := (T8_and_minus_U00_bound hT_ind).1
  have hexp : expectedAlpha 10 = 22 := by decide
  refine ⟨by omega, fun hcard => ?_⟩
  have hst_eq : (S ∩ Strip2 10).card = 7 := by omega
  have hT_eq : (unshiftDown S).card = 15 := by omega
  set T := unshiftDown S with hT_def
  have hT1 := rotSet_isIndep hT_ind
  have hT2 := rotSet_isIndep hT1
  have hTst0 := strip2_card_le hT_ind
  have hTst1 := strip2_card_le hT1
  have hTst2 := strip2_card_le hT2
  -- Extract monotone δ on Strip2 10 (length 21 = 3*7)
  obtain ⟨δ, hδle, hmono, hzz_mem, _⟩ := strip2_mod1_delta (k := 3) hS hst_eq
  have hshift_mem : ∀ j ≤ 8, (0, j) ∈ T → (2, j) ∈ S := fun j hj h0j => by
    rcases Finset.mem_image.1 h0j with ⟨⟨a, b⟩, hab, heq⟩
    rcases Finset.mem_filter.1 hab with ⟨habS, ha2⟩
    simp only [Prod.mk.injEq] at heq
    have : (a, b) = (2, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
    exact this ▸ habS
  have hforb_row2 : ∀ j ≤ 8, (0, j) ∈ T →
      (∀ s < 7, 3 * s + δ s ≠ 2 * j + 1) ∧ (∀ s < 7, 3 * s + δ s ≠ 2 * j + 3) := by
    intro j hj h0j
    have h2j := hshift_mem j hj h0j
    constructor <;> intro s hs heq <;>
    · have hm := hzz_mem s hs; rw [heq] at hm
      exact hS.2 (2, j) h2j _ hm (by unfold Adj zz; omega)
  -- Helper: if any rotation T' of T has (T' ∩ Strip2 8).card ≤ 5, then T' ∈ Fam2 8 or T' = E8
  let E8 : Finset (ℕ × ℕ) := (V 8).filter (fun p => p.1 % 2 = 0 ∧ p.2 % 2 = 0)
  have hE8_rot : rotSet 8 E8 = E8 := by decide
  have hkill_E8 : T ≠ E8 := by
    intro hTE8
    have h00 : (0, 0) ∈ T := by rw [hTE8]; decide
    have h02 : (0, 2) ∈ T := by rw [hTE8]; decide
    have h04 : (0, 4) ∈ T := by rw [hTE8]; decide
    have ⟨hf0a, hf0b⟩ := hforb_row2 0 (by omega) h00
    have ⟨hf2a, hf2b⟩ := hforb_row2 2 (by omega) h02
    have ⟨_, hf4b⟩ := hforb_row2 4 (by omega) h04
    have h1 := hf0b 1 (by omega)
    have h2 := hf2a 1 (by omega)
    have h3 := hf2b 2 (by omega)
    have h4 := hf4b 3 (by omega)
    have hm12 := hmono 1 2 (by omega) (by omega)
    have hm23 := hmono 2 3 (by omega) (by omega)
    have hle1 := hδle 1 (by omega); have hle2 := hδle 2 (by omega); have hle3 := hδle 3 (by omega)
    omega
  have hcase1 : ∀ T' : Finset (ℕ × ℕ), IsIndep 8 T' → T'.card = 15 →
      (T' ∩ Strip2 8).card ≤ 5 → T' ∈ Fam2 8 ∨ T' = E8 := by
    intro T' hT' hT'card hT'st
    have hsp' := card_eq_strip2_add_unshiftDown hT'
    have hU' := T6_bound_and_char (unshiftDown_isIndep (n := 8) (by omega) hT')
    have hU'card : (unshiftDown T').card = 10 := by omega
    have hT'st5 : (T' ∩ Strip2 8).card = 5 := by omega
    rcases hU'.2 hU'card with hC0 | hE6
    · left; exact (ext_from_C0_mod2 (k := 2) (by omega) hT' hC0).2 hT'st5
    · right
      -- unshiftDown T' = E6 forbids ALL of row 1 of T', forcing T' ∩ Strip2 8 = {(0,0),(0,2),(0,4),(0,6),(0,8)}
      have hsh' : ∀ i j, 2 ≤ i → i + j ≤ 8 → ((i, j) ∈ T' ↔ (i - 2, j) ∈ E6) := by
        intro i j hi hij
        rw [← hE6]
        constructor
        · intro h; exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨h, hi⟩, rfl⟩
        · intro h
          rcases Finset.mem_image.1 h with ⟨⟨a, b⟩, hab, heq⟩
          rcases Finset.mem_filter.1 hab with ⟨habT, ha2⟩
          simp only [Prod.mk.injEq] at heq
          have : (a, b) = (i, j) := by ext <;> dsimp at ha2 ⊢ <;> omega
          exact this ▸ habT
      have hno_row1 : ∀ j ≤ 7, (1, j) ∉ T' := by
        intro j hj h1j
        have h2e : (2, 2 * (j / 2)) ∈ T' := (hsh' 2 (2 * (j / 2)) (by omega) (by omega)).2 (by
          simp only [E6, Finset.mem_filter, mem_V_iff]; exact ⟨by dsimp; omega, by decide, Nat.mul_mod_right 2 (j / 2)⟩)
        exact hT'.2 (1, j) h1j (2, 2 * (j / 2)) h2e (by unfold Adj; omega)
      -- Row 0 has size 5 in {(0,0), ..., (0,8)} → unique {(0,0),(0,2),(0,4),(0,6),(0,8)}
      let R0 : Finset ℕ := (Finset.range 9).filter (fun j => (0, j) ∈ T')
      have hR0_card : R0.card = 5 := by
        have heq : T' ∩ Strip2 8 = R0.image (fun j => (0, j)) := by
          ext ⟨i, j⟩
          simp only [Strip2, R0, Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_range, mem_V_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, hij, hi1⟩
            have hi0 : i = 0 := by by_contra h; exact hno_row1 j (by omega) (by convert h1; omega)
            subst hi0; exact ⟨j, ⟨by omega, h1⟩, rfl, rfl⟩
          · rintro ⟨a, ⟨ha, haT⟩, rfl, rfl⟩; exact ⟨haT, by omega, by omega⟩
        rw [← hT'st5, heq]
        exact (Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)).symm
      have hR0_even : R0 = {0, 2, 4, 6, 8} := by
        have hadjR : ∀ a ∈ R0, ∀ b ∈ R0, a + 1 ≠ b := fun a ha b hb h =>
          hT'.2 (0, a) (Finset.mem_filter.1 ha).2 (0, b) (Finset.mem_filter.1 hb).2 (by unfold Adj; omega)
        have hpair : ∀ k, (R0 ∩ {k, k + 1}).card ≤ 1 := fun k => Finset.card_le_one.2 fun a ha b hb => by
          rcases Finset.mem_inter.1 ha with ⟨haR, haK⟩; rcases Finset.mem_inter.1 hb with ⟨hbR, hbK⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at haK hbK
          rcases haK with rfl | rfl <;> rcases hbK with rfl | rfl
          · rfl
          · exact absurd rfl (hadjR _ haR _ hbR)
          · exact absurd rfl (hadjR _ hbR _ haR)
          · rfl
        have hpart : R0 = (R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3}) ∪ (R0 ∩ {4, 5}) ∪ (R0 ∩ {6, 7}) ∪ (R0 ∩ {8}) := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; have hx9 := Finset.mem_range.1 (Finset.mem_filter.1 hx).1
            interval_cases x <;> simp [hx]
          · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hc_le : R0.card ≤ (R0 ∩ {0, 1}).card + (R0 ∩ {2, 3}).card + (R0 ∩ {4, 5}).card +
            (R0 ∩ {6, 7}).card + (R0 ∩ {8}).card := by
          conv_lhs => rw [hpart]
          calc _ ≤ ((R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3}) ∪ (R0 ∩ {4, 5}) ∪ (R0 ∩ {6, 7})).card + (R0 ∩ {8}).card := Finset.card_union_le _ _
            _ ≤ ((R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3}) ∪ (R0 ∩ {4, 5})).card + (R0 ∩ {6, 7}).card + (R0 ∩ {8}).card := by have := Finset.card_union_le ((R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3}) ∪ (R0 ∩ {4, 5})) (R0 ∩ {6, 7}); omega
            _ ≤ ((R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3})).card + (R0 ∩ {4, 5}).card + (R0 ∩ {6, 7}).card + (R0 ∩ {8}).card := by have := Finset.card_union_le ((R0 ∩ {0, 1}) ∪ (R0 ∩ {2, 3})) (R0 ∩ {4, 5}); omega
            _ ≤ _ := by have := Finset.card_union_le (R0 ∩ {0, 1}) (R0 ∩ {2, 3}); omega
        have h8_le : (R0 ∩ {8}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        have hp0 : (R0 ∩ {0, 1}).card ≤ 1 := hpair 0
        have hp2 : (R0 ∩ {2, 3}).card ≤ 1 := hpair 2
        have hp4 : (R0 ∩ {4, 5}).card ≤ 1 := hpair 4
        have hp6 : (R0 ∩ {6, 7}).card ≤ 1 := hpair 6
        have h8_in : 8 ∈ R0 := by
          have : (R0 ∩ {8}).card = 1 := by omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 this
          have hm : x ∈ R0 ∩ {8} := by rw [hx]; simp
          rcases Finset.mem_inter.1 hm with ⟨h1, h2⟩; rw [Finset.mem_singleton] at h2; exact h2 ▸ h1
        have hstep_back : ∀ k, k + 2 ∈ R0 → (R0 ∩ {k, k + 1}).card = 1 → k ∈ R0 := fun k hk2 hc1 => by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
          have hm : x ∈ R0 ∩ {k, k + 1} := by rw [hx]; simp
          rcases Finset.mem_inter.1 hm with ⟨hxR, hxK⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
          rcases hxK with rfl | rfl
          · exact hxR
          · exact absurd rfl (hadjR (k + 1) hxR (k + 2) hk2)
        have h6_in : 6 ∈ R0 := hstep_back 6 h8_in (by show (R0 ∩ {6, 7}).card = 1; omega)
        have h4_in : 4 ∈ R0 := hstep_back 4 h6_in (by show (R0 ∩ {4, 5}).card = 1; omega)
        have h2_in : 2 ∈ R0 := hstep_back 2 h4_in (by show (R0 ∩ {2, 3}).card = 1; omega)
        have h0_in : 0 ∈ R0 := hstep_back 0 h2_in (by show (R0 ∩ {0, 1}).card = 1; omega)
        have hsub : ({0, 2, 4, 6, 8} : Finset ℕ) ⊆ R0 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hR0_card]; decide)).symm
      ext ⟨i, j⟩
      by_cases hij : i + j ≤ 8
      · by_cases hi2 : 2 ≤ i
        · rw [hsh' i j hi2 hij]; simp only [E6, E8, Finset.mem_filter, mem_V_iff]; omega
        · by_cases hi0 : i = 0
          · subst hi0
            have h1 : (0, j) ∈ T' ↔ j ∈ R0 := by simp only [R0, Finset.mem_filter, Finset.mem_range]; exact (and_iff_right (by omega)).symm
            rw [h1, hR0_even]; simp only [E8, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, mem_V_iff]
            exact ⟨fun h => ⟨by omega, by decide, by omega⟩, fun h => by omega⟩
          · have hi1 : i = 1 := by omega
            subst hi1; simp only [hno_row1 j (by omega), E8, Finset.mem_filter, mem_V_iff, false_iff]; omega
      · constructor
        · intro h; exact absurd (mem_V_iff.1 (hT'.1 h)) hij
        · intro h; exact absurd (mem_V_iff.1 (Finset.mem_filter.1 h).1) hij
  -- Now split on whether some rotation of T has strip size ≤ 5
  by_cases h0 : (T ∩ Strip2 8).card ≤ 5
  · rcases hcase1 T hT_ind hT_eq h0 with hF | hE
    · exact ext_from_Sol2 (k := 3) (by omega) hS hcard (Finset.mem_union_left _ (Finset.mem_union_left _ hF))
    · exact absurd hE hkill_E8
  · by_cases h1 : (rotSet 8 T ∩ Strip2 8).card ≤ 5
    · rcases hcase1 (rotSet 8 T) hT1 (by rw [rotSet_card hT_ind.1, hT_eq]) h1 with hF | hE
      · have hTsol : T ∈ Sol2 8 := by
          have : T = rotSet 8 (rotSet 8 (rotSet 8 T)) := (rotSet_rotSet_rotSet hT_ind.1).symm
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨rotSet 8 T, hF, rfl⟩)
        exact ext_from_Sol2 (k := 3) (by omega) hS hcard hTsol
      · exfalso; apply hkill_E8
        have := congr_arg (fun X => rotSet 8 (rotSet 8 X)) hE
        rw [rotSet_rotSet_rotSet hT_ind.1, hE8_rot, hE8_rot] at this; exact this
    · by_cases h2 : (rotSet 8 (rotSet 8 T) ∩ Strip2 8).card ≤ 5
      · rcases hcase1 (rotSet 8 (rotSet 8 T)) hT2 (by rw [rotSet_card hT1.1, rotSet_card hT_ind.1, hT_eq]) h2 with hF | hE
        · have hTsol : T ∈ Sol2 8 := by
            have : T = rotSet 8 (rotSet 8 (rotSet 8 T)) := (rotSet_rotSet_rotSet hT_ind.1).symm
            rw [this]; exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨rotSet 8 (rotSet 8 T), hF, rfl⟩))
          exact ext_from_Sol2 (k := 3) (by omega) hS hcard hTsol
        · exfalso; apply hkill_E8
          have := congr_arg (rotSet 8) hE
          rw [rotSet_rotSet_rotSet hT_ind.1, hE8_rot] at this; exact this
      · -- Case 2: all 3 rotations of T have strip size 6 → impossible!
        exfalso
        have hjump : ∀ U : Finset (ℕ × ℕ), IsIndep 8 U → (U ∩ Strip2 8).card = 6 →
            ∃ p ≤ 6, (∀ r < 6, zz (3 * r + if p ≤ r then 1 else 0) ∈ U) ∧
              (∀ t < 17, zz t ∈ U → t % 3 ≠ 2) := by
          intro U hU hU6
          let A := (Finset.range 17).filter (fun t => zz t ∈ U)
          have hAcard : A.card = 6 := by
            have h1 := card_inter_zz_eq (L := 17) U
            have h2 : Strip2 8 = (Finset.range 17).image zz := Strip2_eq_image_zz 8
            rw [← h2] at h1
            simpa [A] using h1.symm.trans hU6
          obtain ⟨p, hp, hAeq⟩ := gap3_mod2_exists_jump 5 A (gap3_of_indep_zz hU) hAcard
          refine ⟨p, hp, fun r hr => ?_, fun t ht htu => ?_⟩
          · have : 3 * r + (if p ≤ r then 1 else 0) ∈ A := by
              rw [hAeq]; exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
            exact (Finset.mem_filter.1 this).2
          · have : t ∈ A := Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, htu⟩
            rw [hAeq] at this
            rcases Finset.mem_image.1 this with ⟨r, _, heq⟩
            split_ifs at heq <;> omega
        obtain ⟨p0, hp0, hT0_mem, _⟩ := hjump T hT_ind (by omega)
        obtain ⟨_, _, _, hT1_mod⟩ := hjump (rotSet 8 T) hT1 (by omega)
        obtain ⟨_, _, _, hT2_mod⟩ := hjump (rotSet 8 (rotSet 8 T)) hT2 (by omega)
        -- Kill p0 = 0: zz 1 = (1, 0) ∈ T → rot 8 (1, 0) = (0, 7) = zz 14 ∈ rotSet 8 T (14 % 3 = 2!)
        have hp0_ne0 : p0 ≠ 0 := by
          intro h0'; subst h0'
          have h10 : (1, 0) ∈ T := by simpa [zz] using hT0_mem 0 (by omega)
          have h07 : zz 14 ∈ rotSet 8 T := Finset.mem_image.2 ⟨(1, 0), h10, by decide⟩
          exact hT1_mod 14 (by omega) h07 (by omega)
        -- Kill p0 = 6: zz 15 = (1, 7) ∈ T → rot 8 (rot 8 (1, 7)) = (0, 1) = zz 2 ∈ rotSet^2 8 T (2 % 3 = 2!)
        have hp0_ne6 : p0 ≠ 6 := by
          intro h6'; subst h6'
          have h17 : (1, 7) ∈ T := by simpa [zz] using hT0_mem 5 (by omega)
          have h01 : zz 2 ∈ rotSet 8 (rotSet 8 T) :=
            Finset.mem_image.2 ⟨rot 8 (1, 7), Finset.mem_image.2 ⟨(1, 7), h17, rfl⟩, by decide⟩
          exact hT2_mod 2 (by omega) h01 (by omega)
        -- Now 1 ≤ p0 ≤ 5: (0, 0) ∈ T and (0, 8) ∈ T → δ 1 = δ 2 = δ 3 = δ 4 = δ 5 = 1
        have h00 : (0, 0) ∈ T := by
          have := hT0_mem 0 (by omega); rw [if_neg (by omega)] at this; simpa [zz] using this
        have h08 : (0, 8) ∈ T := by
          have := hT0_mem 5 (by omega); rw [if_pos (by omega)] at this; simpa [zz] using this
        have h1 := (hforb_row2 0 (by omega) h00).2 1 (by omega)
        have h5 := (hforb_row2 8 (by omega) h08).1 5 (by omega)
        have hle5 := hδle 5 (by omega)
        have hm12 := hmono 1 2 (by omega) (by omega)
        have hm24 := hmono 2 4 (by omega) (by omega)
        have hm45 := hmono 4 5 (by omega) (by omega)
        have hd2 : δ 2 = 1 := by omega
        have hd4 : δ 4 = 1 := by omega
        have h13 : (1, 3) ∈ S := by have := hzz_mem 2 (by omega); rw [hd2] at this; simpa [zz] using this
        have h16 : (1, 6) ∈ S := by have := hzz_mem 4 (by omega); rw [hd4] at this; simpa [zz] using this
        -- Check p0 ∈ {1, 2, 3, 4, 5}: each gives (0, 2), (0, 3), or (0, 5) ∈ T
        have hp_cases : p0 = 1 ∨ p0 = 2 ∨ (3 ≤ p0 ∧ p0 ≤ 5) := by omega
        rcases hp_cases with rfl | rfl | ⟨h3, h5'⟩
        · have h02 : (0, 2) ∈ T := by simpa [zz] using hT0_mem 1 (by omega)
          exact hS.2 (1, 3) h13 (2, 2) (hshift_mem 2 (by omega) h02) (by decide)
        · have h05 : (0, 5) ∈ T := by simpa [zz] using hT0_mem 3 (by omega)
          exact hS.2 (1, 6) h16 (2, 5) (hshift_mem 5 (by omega) h05) (by decide)
        · have h03 : (0, 3) ∈ T := by
            have := hT0_mem 2 (by omega); rw [if_neg (by omega)] at this; simpa [zz] using this
          exact hS.2 (1, 3) h13 (2, 3) (hshift_mem 3 (by omega) h03) (by decide)

/-! ### Section 6: Strong Induction and Main Theorem -/

def Target (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  if n % 3 = 0 then {C0 n}
  else if n % 3 = 1 then Sol1 n
  else Sol2 n

lemma Target_card {n : ℕ} (hn : 9 ≤ n) :
    (Target n).card = if n % 3 = 0 then 1 else 27 := by
  unfold Target
  by_cases h0 : n % 3 = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : n % 3 = 1
    · rw [if_pos h1]; exact Sol1_card (by omega) h1
    · rw [if_neg h1]; exact Sol2_card (by omega) (by omega)

lemma Target_mem_isIndep_and_card {n : ℕ} (hn : 9 ≤ n) {S : Finset (ℕ × ℕ)} (hS : S ∈ Target n) :
    IsIndep n S ∧ S.card = expectedAlpha n := by
  unfold Target at hS
  by_cases h0 : n % 3 = 0
  · rw [if_pos h0, Finset.mem_singleton] at hS; subst hS
    refine ⟨colorClass_isIndep n 0, ?_⟩
    unfold C0 expectedAlpha; rw [colorClass_card n 0 (by omega), if_pos h0, if_pos rfl, if_pos h0]
  · rw [if_neg h0] at hS
    by_cases h1 : n % 3 = 1
    · rw [if_pos h1] at hS
      unfold Sol1 at hS
      rcases Finset.mem_union.1 hS with h01 | h2
      · rcases Finset.mem_union.1 h01 with hA | hB
        · rcases Finset.mem_image.1 hA with ⟨⟨r, b⟩, _, rfl⟩
          exact var1_isIndep_and_card (by omega) h1 r b
        · rcases Finset.mem_image.1 hB with ⟨U, hU, rfl⟩
          rcases Finset.mem_image.1 hU with ⟨⟨r, b⟩, _, rfl⟩
          have hv := var1_isIndep_and_card (n := n) (by omega) h1 r b
          exact ⟨rotSet_isIndep hv.1, by rw [rotSet_card hv.1.1, hv.2]⟩
      · rcases Finset.mem_image.1 h2 with ⟨U, hU, rfl⟩
        rcases Finset.mem_image.1 hU with ⟨⟨r, b⟩, _, rfl⟩
        have hv := var1_isIndep_and_card (n := n) (by omega) h1 r b
        have hv1 := rotSet_isIndep hv.1
        exact ⟨rotSet_isIndep hv1, by rw [rotSet_card hv1.1, rotSet_card hv.1.1, hv.2]⟩
    · rw [if_neg h1] at hS
      have h2m : n % 3 = 2 := by omega
      unfold Sol2 at hS
      rcases Finset.mem_union.1 hS with h01 | h2
      · rcases Finset.mem_union.1 h01 with hA | hB
        · rcases Finset.mem_image.1 hA with ⟨⟨l, r⟩, _, rfl⟩
          exact var2_isIndep_and_card (by omega) h2m l r
        · rcases Finset.mem_image.1 hB with ⟨U, hU, rfl⟩
          rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
          have hv := var2_isIndep_and_card (n := n) (by omega) h2m l r
          exact ⟨rotSet_isIndep hv.1, by rw [rotSet_card hv.1.1, hv.2]⟩
      · rcases Finset.mem_image.1 h2 with ⟨U, hU, rfl⟩
        rcases Finset.mem_image.1 hU with ⟨⟨l, r⟩, _, rfl⟩
        have hv := var2_isIndep_and_card (n := n) (by omega) h2m l r
        have hv1 := rotSet_isIndep hv.1
        exact ⟨rotSet_isIndep hv1, by rw [rotSet_card hv1.1, rotSet_card hv.1.1, hv.2]⟩

/-- Master strong induction: for every `n ≥ 9`, `expectedAlpha n` is the exact independence number
and `Target n` is the exact family of maximum independent sets. -/
lemma master_classification : ∀ n : ℕ, 9 ≤ n →
    ∀ S : Finset (ℕ × ℕ), IsIndep n S →
      S.card ≤ expectedAlpha n ∧ (S.card = expectedAlpha n → S ∈ Target n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn S hS
    by_cases h9 : n = 9
    · subst h9; obtain ⟨hle, hch⟩ := base_9 hS
      exact ⟨hle, fun hc => by unfold Target; simp [hch hc]⟩
    · by_cases h10 : n = 10
      · subst h10; obtain ⟨hle, hch⟩ := base_10 hS
        exact ⟨hle, fun hc => by unfold Target; simp [hch hc]⟩
      · by_cases h12 : n = 12
        · subst h12; obtain ⟨hle, hch⟩ := base_12 hS
          exact ⟨hle, fun hc => by unfold Target; simp [hch hc]⟩
        · -- General cases: n = 11, or n ≥ 13
          rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm0 | hm1 | hm2
          · -- n = 3*k ≥ 15: Step 1 from n - 2
            set k := n / 3
            have hnk : n = 3 * k := by omega
            have hk4 : 4 ≤ k := by omega
            have ih_prev : ∀ T, IsIndep (3 * k - 2) T →
                T.card ≤ expectedAlpha (3 * k - 2) ∧ (T.card = expectedAlpha (3 * k - 2) → T ∈ Sol1 (3 * k - 2)) := by
              intro T hT
              obtain ⟨hle, hch⟩ := ih (3 * k - 2) (by omega) (by omega) T hT
              refine ⟨hle, fun hc => ?_⟩
              have hm := hch hc
              unfold Target at hm; rw [if_neg (by omega), if_pos (by omega)] at hm; exact hm
            rw [hnk] at hS ⊢
            obtain ⟨hle, hch⟩ := step1_mod0 hk4 ih_prev hS
            exact ⟨hle, fun hc => by unfold Target; rw [if_pos (by omega), Finset.mem_singleton]; exact hch hc⟩
          · -- n = 3*k + 1 ≥ 13: Step 2 from n - 2
            set k := n / 3
            have hnk : n = 3 * k + 1 := by omega
            have hk4 : 4 ≤ k := by omega
            have ih_prev : ∀ T, IsIndep (3 * k - 1) T →
                T.card ≤ expectedAlpha (3 * k - 1) ∧ (T.card = expectedAlpha (3 * k - 1) → T ∈ Sol2 (3 * k - 1)) := by
              intro T hT
              obtain ⟨hle, hch⟩ := ih (3 * k - 1) (by omega) (by omega) T hT
              refine ⟨hle, fun hc => ?_⟩
              have hm := hch hc
              unfold Target at hm; rw [if_neg (by omega), if_neg (by omega)] at hm; exact hm
            rw [hnk] at hS ⊢
            obtain ⟨hle, hch⟩ := step2_mod1 hk4 ih_prev hS
            exact ⟨hle, fun hc => by unfold Target; rw [if_neg (by omega), if_pos (by omega)]; exact hch hc⟩
          · -- n = 3*k + 2 ≥ 11: Step 3 from 3*k and 3*k - 4
            set k := n / 3
            have hnk : n = 3 * k + 2 := by omega
            have hk3 : 3 ≤ k := by omega
            have ih_C0 : ∀ T, IsIndep (3 * k) T →
                T.card ≤ expectedAlpha (3 * k) ∧ (T.card = expectedAlpha (3 * k) → T = C0 (3 * k)) := by
              intro T hT
              obtain ⟨hle, hch⟩ := ih (3 * k) (by omega) (by omega) T hT
              refine ⟨hle, fun hc => ?_⟩
              have hm := hch hc
              unfold Target at hm; rw [if_pos (by omega), Finset.mem_singleton] at hm; exact hm
            have ih_cent : ∀ T, IsIndep (3 * k - 4) T → T.card ≤ expectedAlpha (3 * k - 4) := by
              intro T hT
              by_cases hk3' : k = 3
              · have heq5 : 3 * k - 4 = 5 := by omega
                rw [heq5] at hT ⊢
                have hexp5 : expectedAlpha 5 = 7 := by decide
                have hUclq : IsClique U00 := by decide
                have h1 : (T ∩ U00).card ≤ 1 := card_inter_clique_le_one hT hUclq
                have hT' : IsIndep 5 (T \ U00) :=
                  ⟨Finset.sdiff_subset.trans hT.1, fun p hp q hq =>
                    hT.2 p (Finset.sdiff_subset hp) q (Finset.sdiff_subset hq)⟩
                have h2 : (T \ U00).card ≤ 6 := T5_minus_U00_bound hT' Finset.sdiff_disjoint
                have h3 : T.card = (T ∩ U00).card + (T \ U00).card := by
                  rw [add_comm]; exact (Finset.card_sdiff_add_card_inter T U00).symm
                omega
              · by_cases hk4' : k = 4
                · have heq8 : 3 * k - 4 = 8 := by omega
                  rw [heq8] at hT ⊢
                  have hexp8 : expectedAlpha 8 = 15 := by decide
                  have h8 := (T8_and_minus_U00_bound hT).1
                  omega
                · exact (ih (3 * k - 4) (by omega) (by omega) T hT).1
            have ih_U00 : ∀ T, IsIndep (3 * k - 4) T → Disjoint T U00 →
                T.card ≤ expectedAlpha (3 * k - 4) - 1 := by
              intro T hT hdisj
              by_cases hk3' : k = 3
              · have heq5 : 3 * k - 4 = 5 := by omega
                rw [heq5] at hT ⊢
                have hexp5 : expectedAlpha 5 = 7 := by decide
                have := T5_minus_U00_bound hT hdisj; omega
              · by_cases hk4' : k = 4
                · have heq8 : 3 * k - 4 = 8 := by omega
                  rw [heq8] at hT ⊢
                  have hexp8 : expectedAlpha 8 = 15 := by decide
                  have := (T8_and_minus_U00_bound hT).2 hdisj; omega
                · obtain ⟨hle, hch⟩ := ih (3 * k - 4) (by omega) (by omega) T hT
                  by_contra hgt
                  have heq : T.card = expectedAlpha (3 * k - 4) := by omega
                  have hmem := hch heq
                  unfold Target at hmem; rw [if_neg (by omega), if_neg (by omega)] at hmem
                  exact Sol2_hits_U00 (n := 3 * k - 4) (by omega) (by omega) hmem hdisj
            rw [hnk] at hS ⊢
            obtain ⟨hle, hch⟩ := step3_mod2 hk3 ih_C0 ih_cent ih_U00 hS
            exact ⟨hle, fun hc => by unfold Target; rw [if_neg (by omega), if_neg (by omega)]; exact hch hc⟩

/-- Exact formula for `a n` for all `n ≥ 9`. -/
lemma a_eq_of_ge9 {n : ℕ} (hn : 9 ≤ n) :
    a n = if n % 3 = 0 then 1 else 27 := by
  have hmem_indep : ∀ S : Finset (ℕ × ℕ), S ∈ indepSets n ↔ IsIndep n S := fun S => by
    simp only [indepSets, Finset.mem_filter, Finset.mem_powerset, IsIndep]
  have hTarget_ne : (Target n).Nonempty := by
    rw [← Finset.card_pos, Target_card hn]; split_ifs <;> omega
  obtain ⟨S0, hS0⟩ := hTarget_ne
  have ⟨hS0_ind, hS0_card⟩ := Target_mem_isIndep_and_card hn hS0
  have hsup : (indepSets n).sup Finset.card = expectedAlpha n := by
    apply le_antisymm
    · refine Finset.sup_le fun S hS => ?_
      exact (master_classification n hn S ((hmem_indep S).1 hS)).1
    · rw [← hS0_card]
      exact Finset.le_sup (f := Finset.card) ((hmem_indep S0).2 hS0_ind)
  have hmax : (indepSets n).filter (fun S => S.card = (indepSets n).sup Finset.card) = Target n := by
    ext S
    simp only [Finset.mem_filter, hmem_indep, hsup]
    constructor
    · rintro ⟨hS, hcard⟩; exact (master_classification n hn S hS).2 hcard
    · intro hS; exact Target_mem_isIndep_and_card hn hS
  unfold a
  rw [hmax, Target_card hn]

/-- Main theorem matching `OMA.S_oeis_a297557.main`. -/
theorem main_proof : ∀ n : ℕ, 12 ≤ n → a n = a (n - 3) := by
  intro n hn
  rw [a_eq_of_ge9 (by omega), a_eq_of_ge9 (by omega)]
  have hmod : (n - 3) % 3 = n % 3 := by omega
  rw [hmod]

end OMA.A297557Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297557.main :=
  OMA.A297557Proof.main_proof
