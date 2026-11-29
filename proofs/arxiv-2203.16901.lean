import OMAStatements.S_arxiv_2203_16901
import Mathlib

/-!
Proof of the improved lower bound on the domination number of hypercubes `Q_n` for `6 ∣ n`.

For `n = 6`, a parity-bipartition argument using the mod-2 excess congruence proves `12 ≤ domNum 6`.
For `n ≥ 12` with `6 ∣ n`, Habsieger's mod-2 and mod-3 excess congruences give Lemma 1 on isolated
unit-excess vertices, and local surfeit accounting around vertices of excess `≥ 2` establishes
`(n - 3) * E ≥ 2^n - |S|`, which rearranges to `(n^2 - 2n - 2) * |S| ≥ (n - 2) * 2^n`.
-/

namespace OMA.P_arxiv_2203_16901

open Finset

abbrev Q (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (v : Q n) (i : Fin n) : Q n :=
  Function.update v i (!v i)

lemma flip_apply_self {n : ℕ} (v : Q n) (i : Fin n) : flip v i i = !v i := by
  simp [flip]

lemma flip_apply_ne {n : ℕ} (v : Q n) {i j : Fin n} (h : j ≠ i) : flip v i j = v j := by
  simp [flip, h]

lemma flip_flip {n : ℕ} (v : Q n) (i : Fin n) : flip (flip v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

lemma flip_comm {n : ℕ} (v : Q n) (i j : Fin n) :
    flip (flip v i) j = flip (flip v j) i := by
  ext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; simp [flip]
  · subst hi; simp [flip, hj]
  · subst hj; simp [flip, hi]
  · simp [flip, hi, hj]

lemma flip_ne {n : ℕ} (v : Q n) (i : Fin n) : flip v i ≠ v := by
  intro h
  have := congrFun h i
  rw [flip_apply_self] at this
  cases hvi : v i <;> simp_all

lemma flip_inj_idx {n : ℕ} (v : Q n) {i j : Fin n} (h : flip v i = flip v j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne v hij] at this
  cases hvi : v i <;> simp_all

lemma flip_inj_vec {n : ℕ} {u v : Q n} {i : Fin n} (h : flip u i = flip v i) : u = v := by
  calc u = flip (flip u i) i := (flip_flip u i).symm
    _ = flip (flip v i) i := by rw [h]
    _ = v := flip_flip v i

def diffSet {n : ℕ} (u v : Q n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i ≠ v i)

def hamDist {n : ℕ} (u v : Q n) : ℕ :=
  (diffSet u v).card

lemma mem_diffSet {n : ℕ} {u v : Q n} {i : Fin n} : i ∈ diffSet u v ↔ u i ≠ v i := by
  simp [diffSet]

lemma diffSet_symm {n : ℕ} (u v : Q n) : diffSet u v = diffSet v u := by
  ext i; simp [diffSet, ne_comm]

lemma diffSet_self {n : ℕ} (v : Q n) : diffSet v v = ∅ := by
  ext i; simp [diffSet]

lemma hamDist_symm {n : ℕ} (u v : Q n) : hamDist u v = hamDist v u := by
  simp [hamDist, diffSet_symm]

lemma hamDist_self {n : ℕ} (v : Q n) : hamDist v v = 0 := by
  simp [hamDist, diffSet_self]

lemma hamDist_eq_zero_iff {n : ℕ} {u v : Q n} : hamDist u v = 0 ↔ u = v := by
  simp [hamDist, diffSet, Finset.filter_eq_empty_iff, funext_iff]

lemma hamDist_triangle {n : ℕ} (u v w : Q n) :
    hamDist u w ≤ hamDist u v + hamDist v w := by
  have hsub : diffSet u w ⊆ diffSet u v ∪ diffSet v w := by
    intro i hi
    simp only [diffSet, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
    by_contra h
    push Not at h
    exact hi (h.1.trans h.2)
  calc hamDist u w ≤ (diffSet u v ∪ diffSet v w).card := Finset.card_le_card hsub
    _ ≤ hamDist u v + hamDist v w := Finset.card_union_le _ _

lemma diffSet_flip_right {n : ℕ} (u v : Q n) (i : Fin n) :
    diffSet u (flip v i) =
      if i ∈ diffSet u v then (diffSet u v).erase i else insert i (diffSet u v) := by
  ext j
  by_cases hj : j = i
  · subst hj
    by_cases h : j ∈ diffSet u v
    · simp only [h, ↓reduceIte, mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
      rw [mem_diffSet, flip_apply_self]
      rw [mem_diffSet] at h
      cases hu : u j <;> cases hv : v j <;> simp_all
    · simp only [h, ↓reduceIte, mem_insert, true_or, iff_true]
      rw [mem_diffSet, flip_apply_self]
      rw [mem_diffSet] at h
      cases hu : u j <;> cases hv : v j <;> simp_all
  · split_ifs with h <;> simp [mem_diffSet, flip_apply_ne v hj, hj]

lemma diffSet_flip_left {n : ℕ} (u v : Q n) (i : Fin n) :
    diffSet (flip u i) v =
      if i ∈ diffSet u v then (diffSet u v).erase i else insert i (diffSet u v) := by
  rw [diffSet_symm, diffSet_flip_right, diffSet_symm]

lemma hamDist_flip_self {n : ℕ} (v : Q n) (i : Fin n) : hamDist (flip v i) v = 1 := by
  have hds : diffSet (flip v i) v = {i} := by
    rw [diffSet_flip_left, diffSet_self]
    simp
  simp [hamDist, hds]

lemma hamDist_flip_right {n : ℕ} (u v : Q n) (i : Fin n) :
    hamDist u (flip v i) =
      if i ∈ diffSet u v then hamDist u v - 1 else hamDist u v + 1 := by
  rw [hamDist, diffSet_flip_right]
  split_ifs with h
  · exact Finset.card_erase_of_mem h
  · exact Finset.card_insert_of_notMem h

lemma hamDist_flip_left {n : ℕ} (u v : Q n) (i : Fin n) :
    hamDist (flip u i) v =
      if i ∈ diffSet u v then hamDist u v - 1 else hamDist u v + 1 := by
  rw [hamDist_symm, hamDist_flip_right, diffSet_symm, hamDist_symm]

lemma hamDist_eq_one_iff {n : ℕ} {u v : Q n} :
    hamDist u v = 1 ↔ ∃ i : Fin n, u = flip v i := by
  constructor
  · intro h
    rw [hamDist, Finset.card_eq_one] at h
    rcases h with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      have hmem : j ∈ diffSet u v := by rw [hi]; exact mem_singleton_self j
      rw [mem_diffSet] at hmem
      rw [flip_apply_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · have hnot : j ∉ diffSet u v := by rw [hi]; simp [hj]
      rw [mem_diffSet, not_not] at hnot
      rw [flip_apply_ne v hj, hnot]
  · rintro ⟨i, rfl⟩
    exact hamDist_flip_self v i

lemma hamDist_eq_two_iff {n : ℕ} {u v : Q n} :
    hamDist u v = 2 ↔ ∃ i j : Fin n, i ≠ j ∧ u = flip (flip v i) j := by
  constructor
  · intro h
    rw [hamDist, Finset.card_eq_two] at h
    rcases h with ⟨i, j, hij, hset⟩
    refine ⟨i, j, hij, ?_⟩
    ext k
    by_cases hki : k = i
    · subst hki
      have hmem : k ∈ diffSet u v := by rw [hset]; simp
      rw [mem_diffSet] at hmem
      rw [flip_apply_ne _ hij, flip_apply_self]
      cases hu : u k <;> cases hv : v k <;> simp_all
    · by_cases hkj : k = j
      · subst hkj
        have hmem : k ∈ diffSet u v := by rw [hset]; simp
        rw [mem_diffSet] at hmem
        rw [flip_apply_self, flip_apply_ne _ (Ne.symm hij)]
        cases hu : u k <;> cases hv : v k <;> simp_all
      · have hnot : k ∉ diffSet u v := by rw [hset]; simp [hki, hkj]
        rw [mem_diffSet, not_not] at hnot
        rw [flip_apply_ne _ hkj, flip_apply_ne _ hki, hnot]
  · rintro ⟨i, j, hij, rfl⟩
    rw [hamDist_flip_left, diffSet_flip_left, diffSet_self]
    have hj : j ∉ ({i} : Finset (Fin n)) := by simp [hij.symm]
    simp only [notMem_empty, ↓reduceIte, insert_empty_eq]
    rw [if_neg hj, hamDist_flip_self]

def closedBall {n : ℕ} (v : Q n) : Finset (Q n) :=
  insert v (Finset.univ.image (flip v))

def sphere1 {n : ℕ} (v : Q n) : Finset (Q n) :=
  Finset.univ.image (flip v)

def sphere2 {n : ℕ} (v : Q n) : Finset (Q n) :=
  Finset.univ.filter (fun u => hamDist u v = 2)

def annulus {n : ℕ} (v : Q n) : Finset (Q n) :=
  sphere1 v ∪ sphere2 v

lemma mem_sphere1 {n : ℕ} {u v : Q n} : u ∈ sphere1 v ↔ hamDist u v = 1 := by
  simp only [sphere1, mem_image, mem_univ, true_and, hamDist_eq_one_iff]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

lemma mem_sphere2 {n : ℕ} {u v : Q n} : u ∈ sphere2 v ↔ hamDist u v = 2 := by
  simp [sphere2]

lemma mem_closedBall {n : ℕ} {u v : Q n} : u ∈ closedBall v ↔ hamDist u v ≤ 1 := by
  simp only [closedBall, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [hamDist_self]
    · simp [hamDist_flip_self]
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · left; exact hamDist_eq_zero_iff.mp h0
    · right
      rcases hamDist_eq_one_iff.mp h1 with ⟨i, rfl⟩
      exact ⟨i, rfl⟩

lemma mem_closedBall_symm {n : ℕ} {u v : Q n} : u ∈ closedBall v ↔ v ∈ closedBall u := by
  rw [mem_closedBall, mem_closedBall, hamDist_symm]

lemma mem_sphere1_symm {n : ℕ} {u v : Q n} : u ∈ sphere1 v ↔ v ∈ sphere1 u := by
  rw [mem_sphere1, mem_sphere1, hamDist_symm]

lemma mem_annulus {n : ℕ} {u v : Q n} :
    u ∈ annulus v ↔ hamDist u v = 1 ∨ hamDist u v = 2 := by
  simp [annulus, mem_sphere1, mem_sphere2]

lemma card_sphere1 {n : ℕ} (v : Q n) : (sphere1 v).card = n := by
  rw [sphere1, Finset.card_image_of_injective _ (fun _ _ h => flip_inj_idx v h), Finset.card_fin]

lemma card_closedBall {n : ℕ} (v : Q n) : (closedBall v).card = n + 1 := by
  rw [closedBall, Finset.card_insert_of_notMem]
  · rw [← sphere1, card_sphere1]
  · intro h
    rw [← sphere1, mem_sphere1, hamDist_self] at h
    omega

lemma sphere1_disjoint_sphere2 {n : ℕ} (v : Q n) : Disjoint (sphere1 v) (sphere2 v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_sphere1] at hu1
  rw [mem_sphere2] at hu2
  omega

lemma diffSet_flip_flip_self {n : ℕ} (v : Q n) {a b : Fin n} (hab : a ≠ b) :
    diffSet (flip (flip v a) b) v = {a, b} := by
  rw [diffSet_flip_left, diffSet_flip_left, diffSet_self]
  have hb : b ∉ ({a} : Finset (Fin n)) := by simp [hab.symm]
  simp only [notMem_empty, ↓reduceIte, insert_empty_eq]
  rw [if_neg hb, Finset.pair_comm]

lemma diffSet_flip_flip_flip {n : ℕ} (x : Q n) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    diffSet (flip (flip (flip x i) j) k) x = {i, j, k} := by
  rw [diffSet_flip_left, diffSet_flip_flip_self x hij]
  have hk : k ∉ ({i, j} : Finset (Fin n)) := by simp [hki, hkj]
  rw [if_neg hk, Finset.insert_comm k i {j}]
  ext m; simp [or_comm]

lemma card_sphere2_mul_two {n : ℕ} (v : Q n) : 2 * (sphere2 v).card = n * (n - 1) := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hP : P.card = n * (n - 1) := by
    have h1 : P = Finset.univ.biUnion (fun i : Fin n => (Finset.univ.erase i).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp [P, ne_comm]
    rw [h1, Finset.card_biUnion]
    · have h2 : ∀ i : Fin n, ((Finset.univ.erase i).image (fun j => (i, j))).card = n - 1 := by
        intro i
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
      simp [h2]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨a, b⟩ ha hb
      simp only [mem_image] at ha hb
      rcases ha with ⟨_, _, h1⟩
      rcases hb with ⟨_, _, h2⟩
      exact hij ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
  have hfib : ∀ u ∈ sphere2 v, (P.filter (fun p => flip (flip v p.1) p.2 = u)).card = 2 := by
    intro u hu
    rw [mem_sphere2] at hu
    rcases hamDist_eq_two_iff.mp hu with ⟨i, j, hij, rfl⟩
    have hset : P.filter (fun p => flip (flip v p.1) p.2 = flip (flip v i) j) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, P, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, heq⟩
        have hds := diffSet_flip_flip_self v hab
        have hds2 := diffSet_flip_flip_self v hij
        have heq_ds : ({a, b} : Finset (Fin n)) = {i, j} := by
          rw [← hds, ← hds2, heq]
        have ha : a ∈ ({i, j} : Finset (Fin n)) := by rw [← heq_ds]; simp
        have hb : b ∈ ({i, j} : Finset (Fin n)) := by rw [← heq_ds]; simp
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact False.elim (hab rfl)
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact False.elim (hab rfl)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · subst ha hb; exact ⟨hij, rfl⟩
        · subst ha hb; exact ⟨hij.symm, flip_comm v _ _⟩
    rw [hset, Finset.card_pair]
    intro h
    exact hij (Prod.mk.inj h).1
  have hsum : P.card = ∑ u ∈ sphere2 v, (P.filter (fun p => flip (flip v p.1) p.2 = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_filter, P, mem_univ, true_and, mem_sphere2]
      constructor
      · intro hp
        refine ⟨flip (flip v p.1) p.2, ?_, hp, rfl⟩
        exact hamDist_eq_two_iff.mpr ⟨p.1, p.2, hp, rfl⟩
      · rintro ⟨u, _, hp, _⟩
        exact hp
    · intro u _ w _ huw
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpu hpw
      simp only [mem_filter] at hpu hpw
      exact huw (hpu.2.symm.trans hpw.2)
  rw [hP] at hsum
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  omega

lemma card_annulus {n : ℕ} (v : Q n) : (annulus v).card = n + (sphere2 v).card := by
  rw [annulus, Finset.card_union_of_disjoint (sphere1_disjoint_sphere2 v), card_sphere1]

lemma card_annulus_mod3 {n : ℕ} (hn : 3 ∣ n) (v : Q n) : (annulus v).card % 3 = 0 := by
  rcases hn with ⟨k, rfl⟩
  have hs := card_sphere2_mul_two v
  have hcard := card_annulus v
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (sphere2 v).card = 3 * (m * (3 * (m + m) - 1)) := by
      have : 2 * (sphere2 v).card = 2 * (3 * (m * (3 * (m + m) - 1))) := by
        calc 2 * (sphere2 v).card = 3 * (m + m) * (3 * (m + m) - 1) := hs
          _ = 2 * (3 * (m * (3 * (m + m) - 1))) := by ring
      omega
    rw [hcard, hm]
    omega
  · have hm : (sphere2 v).card = 3 * ((2 * m + 1) * (3 * m + 1)) := by
      have : 2 * (sphere2 v).card = 2 * (3 * ((2 * m + 1) * (3 * m + 1))) := by
        calc 2 * (sphere2 v).card = 3 * (2 * m + 1) * (3 * (2 * m + 1) - 1) := hs
          _ = 3 * (2 * m + 1) * (2 * (3 * m + 1)) := by congr 1; omega
          _ = 2 * (3 * ((2 * m + 1) * (3 * m + 1))) := by ring
      omega
    rw [hcard, hm]
    omega

lemma isDominating_iff {n : ℕ} (S : Finset (Q n)) :
    OMA.S_arxiv_2203_16901.IsDominating n S ↔ ∀ v : Q n, 1 ≤ (closedBall v ∩ S).card := by
  constructor
  · intro hS v
    rw [Finset.one_le_card]
    rcases hS v with hv | ⟨i, hi⟩
    · exact ⟨v, mem_inter.mpr ⟨mem_closedBall.mpr (by simp [hamDist_self]), hv⟩⟩
    · exact ⟨flip v i, mem_inter.mpr ⟨mem_closedBall.mpr (by simp [hamDist_flip_self]), hi⟩⟩
  · intro hS v
    obtain ⟨u, hu⟩ := Finset.one_le_card.mp (hS v)
    rw [mem_inter, mem_closedBall] at hu
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu.1 with h0 | h1
    · left; rw [← hamDist_eq_zero_iff.mp h0]; exact hu.2
    · right
      rcases hamDist_eq_one_iff.mp h1 with ⟨i, rfl⟩
      exact ⟨i, hu.2⟩

lemma hamDist_flip_flip_three {n : ℕ} (x : Q n) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    hamDist (flip x k) (flip (flip x i) j) = 3 := by
  have hd : diffSet (flip x k) (flip (flip x i) j) = {i, j, k} := by
    rw [diffSet_flip_left, diffSet_symm, diffSet_flip_flip_self x hij]
    have hk : k ∉ ({i, j} : Finset (Fin n)) := by simp [hki, hkj]
    rw [if_neg hk, Finset.insert_comm k i {j}]
    ext m; simp [or_comm]
  rw [hamDist, hd, Finset.card_insert_of_notMem, Finset.card_pair]
  · exact hkj.symm
  · simp [hij, hki.symm]

lemma card_inter_closedBall {n : ℕ} (s x : Q n) :
    (closedBall s ∩ closedBall x).card =
      if s = x then n + 1 else if hamDist s x = 1 ∨ hamDist s x = 2 then 2 else 0 := by
  split_ifs with hsx h12
  · subst hsx; simp [card_closedBall]
  · rcases h12 with h1 | h2
    · have hset : closedBall s ∩ closedBall x = {s, x} := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hus, hux⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hus with h0 | h1u
          · left; exact hamDist_eq_zero_iff.mp h0
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hux with hx0 | hx1
            · right; exact hamDist_eq_zero_iff.mp hx0
            · rcases hamDist_eq_one_iff.mp h1u with ⟨i, rfl⟩
              rcases hamDist_eq_one_iff.mp h1 with ⟨j, rfl⟩
              have hle : hamDist (flip (flip x j) i) x ≤ 1 := hux
              by_cases hij : i = j
              · subst hij; right; exact flip_flip x i
              · rw [hamDist_eq_two_iff.mpr ⟨j, i, Ne.symm hij, rfl⟩] at hle
                omega
        · rintro (rfl | rfl)
          · exact ⟨by simp [hamDist_self], le_of_eq h1⟩
          · exact ⟨by rw [hamDist_symm]; exact le_of_eq h1, by simp [hamDist_self]⟩
      rw [hset, Finset.card_pair hsx]
    · rcases hamDist_eq_two_iff.mp h2 with ⟨i, j, hij, rfl⟩
      have hset : closedBall (flip (flip x i) j) ∩ closedBall x = {flip x i, flip x j} := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hus, hux⟩
          have hux1 : hamDist u x = 1 := by
            have := hamDist_triangle (flip (flip x i) j) u x
            rw [hamDist_symm (flip (flip x i) j) u, h2] at this
            omega
          rcases hamDist_eq_one_iff.mp hux1 with ⟨k, rfl⟩
          have hk : k = i ∨ k = j := by
            by_contra hkn
            push Not at hkn
            have h3 := hamDist_flip_flip_three x hij hkn.1 hkn.2
            omega
          rcases hk with rfl | rfl
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · constructor
            · rw [hamDist_symm, hamDist_flip_self]
            · simp [hamDist_flip_self]
          · constructor
            · rw [flip_comm, hamDist_symm, hamDist_flip_self]
            · simp [hamDist_flip_self]
      rw [hset, Finset.card_pair]
      intro h
      exact hij (flip_inj_idx x h)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_inter, mem_closedBall, mem_closedBall] at hu
    have htri := hamDist_triangle s u x
    rw [hamDist_symm s u] at htri
    have hne0 : hamDist s x ≠ 0 := fun h0 => hsx (hamDist_eq_zero_iff.mp h0)
    push Not at h12
    omega

lemma card_inter_annulus {n : ℕ} (s x : Q n) :
    (closedBall s ∩ annulus x).card =
      if s = x ∨ hamDist s x = 1 then n
      else if hamDist s x = 2 ∨ hamDist s x = 3 then 3
      else 0 := by
  have hsplit : closedBall s ∩ annulus x =
      (closedBall s ∩ sphere1 x) ∪ (closedBall s ∩ sphere2 x) := by
    rw [annulus, Finset.inter_union_distrib_left]
  have hdisj : Disjoint (closedBall s ∩ sphere1 x) (closedBall s ∩ sphere2 x) :=
    (sphere1_disjoint_sphere2 x).mono inf_le_right inf_le_right
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  split_ifs with h01 h23
  · rcases h01 with rfl | h1
    · have h1e : closedBall s ∩ sphere1 s = sphere1 s := by
        ext u; simp [mem_inter, mem_closedBall, mem_sphere1]; omega
      have h2e : closedBall s ∩ sphere2 s = ∅ := by
        ext u; simp [mem_inter, mem_closedBall, mem_sphere2]; omega
      rw [h1e, h2e, card_sphere1, Finset.card_empty, add_zero]
    · rcases hamDist_eq_one_iff.mp h1 with ⟨i, rfl⟩
      have h1e : closedBall (flip x i) ∩ sphere1 x = {flip x i} := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_sphere1, mem_singleton]
        constructor
        · rintro ⟨hus, hux⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hus with h0 | h1u
          · exact hamDist_eq_zero_iff.mp h0
          · rcases hamDist_eq_one_iff.mp h1u with ⟨j, rfl⟩
            by_cases hij : j = i
            · subst hij; rw [flip_flip, hamDist_self] at hux; omega
            · have h2 : hamDist (flip (flip x i) j) x = 2 :=
                hamDist_eq_two_iff.mpr ⟨i, j, fun h => hij h.symm, rfl⟩
              omega
        · rintro rfl
          exact ⟨by simp [hamDist_self], hamDist_flip_self x i⟩
      have h2e : closedBall (flip x i) ∩ sphere2 x = (Finset.univ.erase i).image (fun j => flip (flip x i) j) := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_sphere2, mem_image, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨hus, hux⟩
          have h1u : hamDist u (flip x i) = 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hus with h0 | h1u
            · have := hamDist_eq_zero_iff.mp h0; subst this; rw [hamDist_flip_self] at hux; omega
            · exact h1u
          rcases hamDist_eq_one_iff.mp h1u with ⟨j, rfl⟩
          refine ⟨j, ?_, rfl⟩
          intro hji; subst hji
          rw [flip_flip, hamDist_self] at hux
          omega
        · rintro ⟨j, hji, rfl⟩
          exact ⟨by rw [hamDist_flip_self], hamDist_eq_two_iff.mpr ⟨i, j, Ne.symm hji, rfl⟩⟩
      rw [h1e, h2e, Finset.card_singleton, Finset.card_image_of_injective _ (fun _ _ h => flip_inj_idx _ h),
        Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
      have hn : 0 < n := i.pos
      omega
  · rcases h23 with h2 | h3
    · rcases hamDist_eq_two_iff.mp h2 with ⟨i, j, hij, rfl⟩
      have h1e : closedBall (flip (flip x i) j) ∩ sphere1 x = {flip x i, flip x j} := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_sphere1, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hus, hux⟩
          rcases hamDist_eq_one_iff.mp hux with ⟨k, rfl⟩
          have hk : k = i ∨ k = j := by
            by_contra hkn; push Not at hkn
            have h3 := hamDist_flip_flip_three x hij hkn.1 hkn.2
            omega
          rcases hk with rfl | rfl <;> simp
        · rintro (rfl | rfl)
          · refine ⟨?_, hamDist_flip_self x i⟩
            rw [hamDist_symm, hamDist_flip_self]
          · refine ⟨?_, hamDist_flip_self x j⟩
            rw [flip_comm, hamDist_symm, hamDist_flip_self]
      have h2e : closedBall (flip (flip x i) j) ∩ sphere2 x = {flip (flip x i) j} := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_sphere2, mem_singleton]
        constructor
        · rintro ⟨hus, hux⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hus with h0 | h1u
          · exact hamDist_eq_zero_iff.mp h0
          · rcases hamDist_eq_one_iff.mp h1u with ⟨k, rfl⟩
            by_cases hki : k = i
            · subst hki; rw [flip_comm, flip_flip, hamDist_flip_self] at hux; omega
            · by_cases hkj : k = j
              · subst hkj; rw [flip_flip, hamDist_flip_self] at hux; omega
              · have hc : hamDist (flip (flip (flip x i) j) k) x = 3 := by
                  rw [hamDist, diffSet_flip_flip_flip x hij hki hkj,
                    Finset.card_insert_of_notMem, Finset.card_pair]
                  · exact Ne.symm hkj
                  · simp [hij, Ne.symm hki]
                omega
        · rintro rfl
          exact ⟨by simp [hamDist_self], h2⟩
      rw [h1e, h2e, Finset.card_pair (fun h => hij (flip_inj_idx x h)), Finset.card_singleton]
    · have h1e : closedBall s ∩ sphere1 x = ∅ := by
        ext u; simp only [mem_inter, mem_closedBall, mem_sphere1, notMem_empty, iff_false, not_and]
        intro hus hux
        have := hamDist_triangle s u x
        rw [hamDist_symm s u] at this
        omega
      have h2e : closedBall s ∩ sphere2 x = (diffSet s x).image (flip s) := by
        ext u
        simp only [mem_inter, mem_closedBall, mem_sphere2, mem_image, mem_diffSet]
        constructor
        · rintro ⟨hus, hux⟩
          have h1u : hamDist u s = 1 := by
            have := hamDist_triangle s u x
            rw [hamDist_symm s u] at this
            omega
          rcases hamDist_eq_one_iff.mp h1u with ⟨i, rfl⟩
          refine ⟨i, ?_, rfl⟩
          by_contra hi
          have hi' : i ∉ diffSet s x := by rw [mem_diffSet, not_not]; exact hi
          have h4 := hamDist_flip_left s x i
          rw [if_neg hi', h3] at h4
          omega
        · rintro ⟨i, hi, rfl⟩
          refine ⟨by simp [hamDist_flip_self], ?_⟩
          have hi' : i ∈ diffSet s x := mem_diffSet.mpr hi
          have h4 := hamDist_flip_left s x i
          rw [if_pos hi', h3] at h4
          exact h4
      rw [h1e, h2e, Finset.card_empty, zero_add,
        Finset.card_image_of_injective _ (fun _ _ h => flip_inj_idx s h)]
      exact h3
  · push Not at h01 h23
    have hne0 : hamDist s x ≠ 0 := fun h => h01.1 (hamDist_eq_zero_iff.mp h)
    have hge4 : 4 ≤ hamDist s x := by omega
    have h1e : closedBall s ∩ sphere1 x = ∅ := by
      ext u; simp only [mem_inter, mem_closedBall, mem_sphere1, notMem_empty, iff_false, not_and]
      intro hus hux
      have := hamDist_triangle s u x; rw [hamDist_symm s u] at this; omega
    have h2e : closedBall s ∩ sphere2 x = ∅ := by
      ext u; simp only [mem_inter, mem_closedBall, mem_sphere2, notMem_empty, iff_false, not_and]
      intro hus hux
      have := hamDist_triangle s u x; rw [hamDist_symm s u] at this; omega
    rw [h1e, h2e, Finset.card_empty]

def exc {n : ℕ} (S : Finset (Q n)) (v : Q n) : ℕ :=
  (closedBall v ∩ S).card - 1

def excN {n : ℕ} (S : Finset (Q n)) (x : Q n) : ℕ :=
  ∑ v ∈ closedBall x, exc S v

lemma card_inter_S_eq {n : ℕ} (S : Finset (Q n)) (hS : OMA.S_arxiv_2203_16901.IsDominating n S)
    (v : Q n) : (closedBall v ∩ S).card = exc S v + 1 := by
  have h1 : 1 ≤ (closedBall v ∩ S).card := (isDominating_iff S).mp hS v
  simp only [exc]
  omega

lemma sum_exc {n : ℕ} (S : Finset (Q n)) (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    ∑ v : Q n, exc S v = (n + 1) * S.card - 2 ^ n := by
  have hcov : ∑ v : Q n, (closedBall v ∩ S).card = (n + 1) * S.card := by
    calc ∑ v : Q n, (closedBall v ∩ S).card
        = ∑ v : Q n, ∑ s ∈ S, (if s ∈ closedBall v then 1 else 0) := by
          congr 1; ext v
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext s; simp [Finset.inter_comm]
      _ = ∑ s ∈ S, ∑ v : Q n, (if s ∈ closedBall v then 1 else 0) := Finset.sum_comm
      _ = ∑ s ∈ S, (closedBall s).card := by
          congr 1; ext s
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext v; simp [mem_closedBall_symm]
      _ = ∑ _s ∈ S, (n + 1) := by congr 1; ext s; exact card_closedBall s
      _ = (n + 1) * S.card := by simp [mul_comm]
  have hadd : (∑ v : Q n, exc S v) + 2 ^ n = (n + 1) * S.card := by
    calc (∑ v : Q n, exc S v) + 2 ^ n
        = (∑ v : Q n, exc S v) + ∑ _v : Q n, (1 : ℕ) := by
          congr 1; simp
      _ = ∑ v : Q n, (exc S v + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v : Q n, (closedBall v ∩ S).card := by
          congr 1; ext v; exact (card_inter_S_eq S hS v).symm
      _ = (n + 1) * S.card := hcov
  omega

lemma excN_mod2 {n : ℕ} (hn : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (x : Q n) :
    excN S x % 2 = if x ∈ S then 0 else 1 := by
  have hsum : excN S x + (n + 1) = ∑ s ∈ S, (closedBall s ∩ closedBall x).card := by
    calc excN S x + (n + 1)
        = (∑ v ∈ closedBall x, exc S v) + ∑ _v ∈ closedBall x, (1 : ℕ) := by
          rw [excN, Finset.sum_const, smul_eq_mul, mul_one, card_closedBall]
      _ = ∑ v ∈ closedBall x, (exc S v + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v ∈ closedBall x, (closedBall v ∩ S).card := by
          congr 1; ext v; exact (card_inter_S_eq S hS v).symm
      _ = ∑ v ∈ closedBall x, ∑ s ∈ S, (if s ∈ closedBall v then 1 else 0) := by
          congr 1; ext v
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext s; simp [Finset.inter_comm]
      _ = ∑ s ∈ S, ∑ v ∈ closedBall x, (if v ∈ closedBall s then 1 else 0) := by
          rw [Finset.sum_comm]
          congr 1; ext s; congr 1; ext v; simp [mem_closedBall_symm]
      _ = ∑ s ∈ S, (closedBall s ∩ closedBall x).card := by
          congr 1; ext s
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext v; simp [Finset.inter_comm]
  have hmod : (∑ s ∈ S, (closedBall s ∩ closedBall x).card) % 2 = if x ∈ S then 1 else 0 := by
    have hp : ∀ s : Q n, (closedBall s ∩ closedBall x).card % 2 = (if s = x then 1 else 0) % 2 := by
      intro s
      rw [card_inter_closedBall]
      rcases hn with ⟨k, rfl⟩
      split_ifs <;> omega
    have hcon : (∑ s ∈ S, (closedBall s ∩ closedBall x).card) % 2 =
        (∑ s ∈ S, if s = x then 1 else 0) % 2 := by
      clear hsum hS
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, hp a, ih, ← Nat.add_mod]
    rw [hcon]
    by_cases hx : x ∈ S
    · simp [Finset.sum_ite_eq', hx]
    · simp [Finset.sum_ite_eq', hx]
  rcases hn with ⟨k, rfl⟩
  by_cases hx : x ∈ S <;> simp only [hx, ↓reduceIte] at hmod ⊢ <;> omega

lemma annulus_exc_mod3 {n : ℕ} (hn : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (x : Q n) :
    (∑ v ∈ annulus x, exc S v) % 3 = 0 := by
  have hsum : (∑ v ∈ annulus x, exc S v) + (annulus x).card =
      ∑ s ∈ S, (closedBall s ∩ annulus x).card := by
    calc (∑ v ∈ annulus x, exc S v) + (annulus x).card
        = (∑ v ∈ annulus x, exc S v) + ∑ _v ∈ annulus x, (1 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ v ∈ annulus x, (exc S v + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v ∈ annulus x, (closedBall v ∩ S).card := by
          congr 1; ext v; exact (card_inter_S_eq S hS v).symm
      _ = ∑ v ∈ annulus x, ∑ s ∈ S, (if s ∈ closedBall v then 1 else 0) := by
          congr 1; ext v
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext s; simp [Finset.inter_comm]
      _ = ∑ s ∈ S, ∑ v ∈ annulus x, (if v ∈ closedBall s then 1 else 0) := by
          rw [Finset.sum_comm]
          congr 1; ext s; congr 1; ext v; simp [mem_closedBall_symm]
      _ = ∑ s ∈ S, (closedBall s ∩ annulus x).card := by
          congr 1; ext s
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1; ext v; simp [Finset.inter_comm]
  have hmod : (∑ s ∈ S, (closedBall s ∩ annulus x).card) % 3 = 0 := by
    have hp : ∀ s : Q n, (closedBall s ∩ annulus x).card % 3 = 0 := by
      intro s
      rw [card_inter_annulus]
      rcases hn with ⟨k, rfl⟩
      split_ifs <;> omega
    clear hsum hS
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Nat.add_mod, hp a, ih]
  have ha := card_annulus_mod3 hn x
  omega

-- Base case n = 6: domNum 6 >= 12

def wt {n : ℕ} (v : Q n) : ℕ :=
  (Finset.univ.filter (fun i => v i = true)).card

lemma wt_flip_mod2 {n : ℕ} (v : Q n) (i : Fin n) : (wt (flip v i)) % 2 ≠ (wt v) % 2 := by
  have hds : Finset.univ.filter (fun j => flip v i j = true) =
      if v i = true then (Finset.univ.filter (fun j => v j = true)).erase i
      else insert i (Finset.univ.filter (fun j => v j = true)) := by
    ext j
    by_cases hj : j = i
    · subst hj
      by_cases hv : v j = true
      · simp [hv, flip]
      · simp [hv, flip]
    · by_cases hv : v i = true <;> simp [hv, flip_apply_ne v hj, hj]
  rw [wt, hds]
  split_ifs with hv
  · have hmem : i ∈ Finset.univ.filter (fun j => v j = true) := by simp [hv]
    have hc := Finset.card_erase_of_mem hmem
    have hpos : 0 < (Finset.univ.filter (fun j => v j = true)).card := Finset.card_pos.mpr ⟨i, hmem⟩
    rw [hc, wt]; omega
  · have hnot : i ∉ Finset.univ.filter (fun j => v j = true) := by simp [hv]
    rw [Finset.card_insert_of_notMem hnot, wt]; omega

def evenSet (n : ℕ) : Finset (Q n) := Finset.univ.filter (fun v => wt v % 2 = 0)
def oddSet (n : ℕ) : Finset (Q n) := Finset.univ.filter (fun v => wt v % 2 = 1)

lemma mem_evenSet {n : ℕ} {v : Q n} : v ∈ evenSet n ↔ wt v % 2 = 0 := by simp [evenSet]
lemma mem_oddSet {n : ℕ} {v : Q n} : v ∈ oddSet n ↔ wt v % 2 = 1 := by simp [oddSet]

lemma card_even_odd_six : (evenSet 6).card = 32 ∧ (oddSet 6).card = 32 := by
  have hEO : (evenSet 6).card = (oddSet 6).card := by
    refine Finset.card_bij (fun v _ => flip v 0) ?_ ?_ ?_
    · intro v hv
      rw [mem_evenSet] at hv; rw [mem_oddSet]
      have := wt_flip_mod2 v 0; omega
    · intro u _ v _ huv; exact flip_inj_vec huv
    · intro w hw
      rw [mem_oddSet] at hw
      refine ⟨flip w 0, ?_, flip_flip w 0⟩
      rw [mem_evenSet]
      have := wt_flip_mod2 w 0; omega
  have hun : evenSet 6 ∪ oddSet 6 = Finset.univ := by
    ext v; simp [mem_evenSet, mem_oddSet]; omega
  have hdisj : Disjoint (evenSet 6) (oddSet 6) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_evenSet] at h1; rw [mem_oddSet] at h2; omega
  have htot : (evenSet 6).card + (oddSet 6).card = 64 := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  omega

lemma card_dom_six_ge_twelve (S : Finset (Q 6))
    (hS : OMA.S_arxiv_2203_16901.IsDominating 6 S) : 12 ≤ S.card := by
  by_contra hlt
  have hle11 : S.card ≤ 11 := by omega
  suffices hmain : ∀ T : Finset (Q 6), OMA.S_arxiv_2203_16901.IsDominating 6 T →
      T.card ≤ 11 → (evenSet 6 ∩ T).card ≤ 5 → False by
    by_cases hE5 : (evenSet 6 ∩ S).card ≤ 5
    · exact hmain S hS hle11 hE5
    · let S' := S.image (fun v => flip v 0)
      have hS' : OMA.S_arxiv_2203_16901.IsDominating 6 S' := by
        intro v
        rcases hS (flip v 0) with h0 | ⟨i, hi⟩
        · left; exact mem_image.mpr ⟨flip v 0, h0, flip_flip v 0⟩
        · right
          refine ⟨i, mem_image.mpr ⟨Function.update (flip v 0) i (!(flip v 0 i)), hi, ?_⟩⟩
          change flip (flip (flip v 0) i) 0 = flip v i
          rw [flip_comm, flip_flip]
      have hcard' : S'.card = S.card :=
        Finset.card_image_of_injective S (fun _ _ h => flip_inj_vec h)
      have hE' : (evenSet 6 ∩ S').card = (oddSet 6 ∩ S).card := by
        refine Finset.card_bij (fun v _ => flip v 0) ?_ ?_ ?_
        · intro v hv
          rw [mem_inter, mem_evenSet] at hv
          rcases mem_image.mp hv.2 with ⟨u, hu, rfl⟩
          rw [mem_inter, mem_oddSet]
          have := wt_flip_mod2 u 0
          rw [flip_flip]
          exact ⟨by omega, hu⟩
        · intro u _ v _ huv; exact flip_inj_vec huv
        · intro w hw
          rw [mem_inter, mem_oddSet] at hw
          refine ⟨flip w 0, ?_, flip_flip w 0⟩
          rw [mem_inter, mem_evenSet]
          have := wt_flip_mod2 w 0
          exact ⟨by omega, mem_image.mpr ⟨w, hw.2, rfl⟩⟩
      have hpart : (evenSet 6 ∩ S).card + (oddSet 6 ∩ S).card = S.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [mem_union, mem_inter, mem_evenSet, mem_oddSet]
          constructor
          · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
          · intro hv; by_cases h : wt v % 2 = 0 <;> [left; right] <;> exact ⟨by omega, hv⟩
        · rw [Finset.disjoint_left]; intro v h1 h2
          rw [mem_inter, mem_evenSet] at h1; rw [mem_inter, mem_oddSet] at h2; omega
      exact hmain S' hS' (by omega) (by rw [hE']; omega)
  intro T hT hT11 hM0
  rcases card_even_odd_six with ⟨hEven, hOdd⟩
  let M0 := (evenSet 6 ∩ T).card
  let M1 := (oddSet 6 ∩ T).card
  have hM_sum : M0 + M1 = T.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [mem_union, mem_inter, mem_evenSet, mem_oddSet]
      constructor
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
      · intro hv; by_cases h : wt v % 2 = 0 <;> [left; right] <;> exact ⟨by omega, hv⟩
    · rw [Finset.disjoint_left]; intro v h1 h2
      rw [mem_inter, mem_evenSet] at h1; rw [mem_inter, mem_oddSet] at h2; omega
  have hEvenOut : (evenSet 6 \ T).card = 32 - M0 := by
    rw [Finset.card_sdiff, hEven, show T ∩ evenSet 6 = evenSet 6 ∩ T from Finset.inter_comm _ _]
  have hLB : 32 - M0 ≤ ∑ x ∈ evenSet 6 \ T, excN T x := by
    rw [← hEvenOut, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hm := excN_mod2 (by decide : 2 ∣ 6) T hT x
    rw [if_neg hx.2] at hm
    omega
  have h_nbr_parity : ∀ u v : Q 6, v ∈ sphere1 u → wt v % 2 ≠ wt u % 2 := by
    intro u v hv
    rw [mem_sphere1] at hv
    rcases hamDist_eq_one_iff.mp hv with ⟨i, rfl⟩
    exact wt_flip_mod2 u i
  have h_even_ball : ∀ x ∈ evenSet 6 \ T,
      excN T x = exc T x + ∑ u ∈ oddSet 6, if u ∈ sphere1 x then exc T u else 0 := by
    intro x hx
    rw [Finset.mem_sdiff, mem_evenSet] at hx
    have hcb : closedBall x = insert x (sphere1 x) := rfl
    rw [excN, hcb, Finset.sum_insert]
    · refine congrArg (exc T x + ·) ?_
      have hsub : sphere1 x ⊆ oddSet 6 := by
        intro u hu
        rw [mem_oddSet]
        have h1 := h_nbr_parity x u hu
        omega
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨hsub hu, hu⟩
      · intro _ _ _ _ h; exact h
      · intro u hu; rw [mem_filter] at hu; exact ⟨u, hu.2, rfl⟩
      · intro _ _; rfl
    · intro h; rw [mem_sphere1, hamDist_self] at h; omega
  have h_swap : ∑ x ∈ evenSet 6 \ T, ∑ u ∈ oddSet 6, (if u ∈ sphere1 x then exc T u else 0) =
      ∑ u ∈ oddSet 6, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    refine congrArg (exc T u * ·) (congrArg Finset.card ?_)
    ext x
    simp only [mem_inter, mem_filter]
    rw [mem_sphere1_symm]
    exact and_comm
  have h_odd_in : ∀ u ∈ oddSet 6 ∩ T, (sphere1 u ∩ (evenSet 6 \ T)).card = 6 - exc T u := by
    intro u hu
    rw [mem_inter, mem_oddSet] at hu
    have hsub : sphere1 u ⊆ evenSet 6 := by
      intro x hx; rw [mem_evenSet]; have h1 := h_nbr_parity u x hx; omega
    have hsp : sphere1 u ∩ (evenSet 6 \ T) = sphere1 u \ T := by
      ext x; simp only [mem_inter, mem_sdiff]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
    rw [hsp, Finset.card_sdiff, card_sphere1]
    have hcb : closedBall u ∩ T = insert u (sphere1 u ∩ T) := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; left; rfl; right; exact ⟨hx, ht⟩
      · rintro (rfl | ⟨hx, ht⟩); exact ⟨Or.inl rfl, hu.2⟩; exact ⟨Or.inr hx, ht⟩
    have hnot : u ∉ sphere1 u ∩ T := fun h => by
      have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
    have hcard_c : (closedBall u ∩ T).card = 1 + (sphere1 u ∩ T).card := by
      rw [hcb, Finset.card_insert_of_notMem hnot]; omega
    have := card_inter_S_eq T hT u
    rw [Finset.inter_comm T (sphere1 u)]
    omega
  have h_odd_out : ∀ u ∈ oddSet 6 \ T, (sphere1 u ∩ (evenSet 6 \ T)).card = 5 - exc T u := by
    intro u hu
    rw [mem_sdiff, mem_oddSet] at hu
    have hsub : sphere1 u ⊆ evenSet 6 := by
      intro x hx; rw [mem_evenSet]; have h1 := h_nbr_parity u x hx; omega
    have hsp : sphere1 u ∩ (evenSet 6 \ T) = sphere1 u \ T := by
      ext x; simp only [mem_inter, mem_sdiff]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
    rw [hsp, Finset.card_sdiff, card_sphere1]
    have hcb : closedBall u ∩ T = sphere1 u ∩ T := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; exact False.elim (hu.2 ht); exact ⟨hx, ht⟩
      · rintro ⟨hx, ht⟩; exact ⟨Or.inr hx, ht⟩
    have := card_inter_S_eq T hT u
    rw [hcb] at this
    rw [Finset.inter_comm T (sphere1 u)]
    omega
  let e := ∑ x ∈ evenSet 6 ∩ T, exc T x
  have he_eq : e = ∑ u ∈ oddSet 6 ∩ T, exc T u := by
    have hL : e = ∑ x ∈ evenSet 6 ∩ T, (sphere1 x ∩ (oddSet 6 ∩ T)).card := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [mem_inter, mem_evenSet] at hx
      have hsub : sphere1 x ⊆ oddSet 6 := by
        intro u hu; rw [mem_oddSet]; have h1 := h_nbr_parity x u hu; omega
      have hsp : sphere1 x ∩ (oddSet 6 ∩ T) = sphere1 x ∩ T := by
        ext u; simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
      have hcb : closedBall x ∩ T = insert x (sphere1 x ∩ T) := by
        ext u; simp only [closedBall, mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hu, ht⟩; left; rfl; right; exact ⟨hu, ht⟩
        · rintro (rfl | ⟨hu, ht⟩); exact ⟨Or.inl rfl, hx.2⟩; exact ⟨Or.inr hu, ht⟩
      have hnot : x ∉ sphere1 x ∩ T := fun h => by
        have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
      have hcard_c : (closedBall x ∩ T).card = 1 + (sphere1 x ∩ T).card := by
        rw [hcb, Finset.card_insert_of_notMem hnot]; omega
      have := card_inter_S_eq T hT x
      rw [hsp]; omega
    have hR : ∑ u ∈ oddSet 6 ∩ T, exc T u = ∑ u ∈ oddSet 6 ∩ T, (sphere1 u ∩ (evenSet 6 ∩ T)).card := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [mem_inter, mem_oddSet] at hu
      have hsub : sphere1 u ⊆ evenSet 6 := by
        intro x hx; rw [mem_evenSet]; have h1 := h_nbr_parity u x hx; omega
      have hsp : sphere1 u ∩ (evenSet 6 ∩ T) = sphere1 u ∩ T := by
        ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
      have hcb : closedBall u ∩ T = insert u (sphere1 u ∩ T) := by
        ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hx, ht⟩; left; rfl; right; exact ⟨hx, ht⟩
        · rintro (rfl | ⟨hx, ht⟩); exact ⟨Or.inl rfl, hu.2⟩; exact ⟨Or.inr hx, ht⟩
      have hnot : u ∉ sphere1 u ∩ T := fun h => by
        have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
      have hcard_c : (closedBall u ∩ T).card = 1 + (sphere1 u ∩ T).card := by
        rw [hcb, Finset.card_insert_of_notMem hnot]; omega
      have := card_inter_S_eq T hT u
      rw [hsp]; omega
    rw [hL, hR]
    calc ∑ x ∈ evenSet 6 ∩ T, (sphere1 x ∩ (oddSet 6 ∩ T)).card
        = ∑ x ∈ evenSet 6 ∩ T, ∑ u ∈ oddSet 6 ∩ T, (if u ∈ sphere1 x then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          refine congrArg Finset.card ?_; ext u; simp [mem_inter, mem_filter, and_comm]
      _ = ∑ u ∈ oddSet 6 ∩ T, ∑ x ∈ evenSet 6 ∩ T, (if x ∈ sphere1 u then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by
            by_cases h1 : u ∈ sphere1 x <;> by_cases h2 : x ∈ sphere1 u <;> simp [h1, h2]
            · exact absurd (mem_sphere1_symm.mp h1) h2
            · exact absurd (mem_sphere1_symm.mpr h2) h1
      _ = ∑ u ∈ oddSet 6 ∩ T, (sphere1 u ∩ (evenSet 6 ∩ T)).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          refine congrArg Finset.card ?_; ext x; simp [mem_inter, mem_filter, and_comm]
  let E0 := ∑ x ∈ evenSet 6, exc T x
  let E1 := ∑ u ∈ oddSet 6, exc T u
  have hE0_val : E0 + 32 = M0 + 6 * M1 := by
    have hcov : ∑ x ∈ evenSet 6, (closedBall x ∩ T).card = M0 + 6 * M1 := by
      have h1 : ∑ x ∈ evenSet 6, (closedBall x ∩ T).card =
          ∑ x ∈ evenSet 6, ((if x ∈ T then 1 else 0) + ∑ u ∈ oddSet 6 ∩ T, (if u ∈ sphere1 x then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [mem_evenSet] at hx
        have hsub : sphere1 x ⊆ oddSet 6 := by
          intro u hu; rw [mem_oddSet]; have h1 := h_nbr_parity x u hu; omega
        have hcb : closedBall x ∩ T =
            (if x ∈ T then {x} else ∅) ∪ (sphere1 x ∩ (oddSet 6 ∩ T)) := by
          ext u; simp only [closedBall, mem_inter, mem_insert, mem_union]
          split_ifs with hxt
          · simp only [mem_singleton]; constructor
            · rintro ⟨rfl | hu, ht⟩; left; rfl; right; exact ⟨hu, hsub hu, ht⟩
            · rintro (rfl | ⟨hu, _, ht⟩); exact ⟨Or.inl rfl, hxt⟩; exact ⟨Or.inr hu, ht⟩
          · simp only [notMem_empty, false_or]; constructor
            · rintro ⟨rfl | hu, ht⟩; exact False.elim (hxt ht); exact ⟨hu, hsub hu, ht⟩
            · rintro ⟨hu, _, ht⟩; exact ⟨Or.inr hu, ht⟩
        have hdisj : Disjoint (if x ∈ T then {x} else ∅) (sphere1 x ∩ (oddSet 6 ∩ T)) := by
          split_ifs <;> simp [mem_sphere1, hamDist_self]
        rw [hcb, Finset.card_union_of_disjoint hdisj]
        refine congrArg₂ (· + ·) ?_ ?_
        · split_ifs <;> simp
        · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          refine congrArg Finset.card ?_; ext u; simp [mem_inter, mem_filter, and_comm]
      rw [h1, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        refine congrArg Finset.card ?_; ext x; simp [Finset.mem_filter, Finset.mem_inter]
      · rw [Finset.sum_comm]
        calc ∑ u ∈ oddSet 6 ∩ T, ∑ x ∈ evenSet 6, (if u ∈ sphere1 x then 1 else 0)
            = ∑ u ∈ oddSet 6 ∩ T, (sphere1 u ∩ evenSet 6).card := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              refine congrArg Finset.card ?_; ext x
              simp only [mem_filter, mem_inter]; rw [mem_sphere1_symm]; exact and_comm
          _ = ∑ _u ∈ oddSet 6 ∩ T, 6 := by
              refine Finset.sum_congr rfl ?_
              intro u hu
              rw [mem_inter, mem_oddSet] at hu
              have hsub : sphere1 u ⊆ evenSet 6 := by
                intro x hx; rw [mem_evenSet]; have h1 := h_nbr_parity u x hx; omega
              rw [Finset.inter_eq_left.mpr hsub, card_sphere1]
          _ = 6 * M1 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc E0 + 32 = (∑ x ∈ evenSet 6, exc T x) + ∑ _x ∈ evenSet 6, (1 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hEven]
      _ = ∑ x ∈ evenSet 6, (exc T x + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ x ∈ evenSet 6, (closedBall x ∩ T).card := by
          refine Finset.sum_congr rfl fun x _ => (card_inter_S_eq T hT x).symm
      _ = M0 + 6 * M1 := hcov
  have hE1_val : E1 + 32 = 6 * M0 + M1 := by
    have hcov : ∑ u ∈ oddSet 6, (closedBall u ∩ T).card = 6 * M0 + M1 := by
      have h1 : ∑ u ∈ oddSet 6, (closedBall u ∩ T).card =
          ∑ u ∈ oddSet 6, ((if u ∈ T then 1 else 0) + ∑ x ∈ evenSet 6 ∩ T, (if x ∈ sphere1 u then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        rw [mem_oddSet] at hu
        have hsub : sphere1 u ⊆ evenSet 6 := by
          intro x hx; rw [mem_evenSet]; have h1 := h_nbr_parity u x hx; omega
        have hcb : closedBall u ∩ T =
            (if u ∈ T then {u} else ∅) ∪ (sphere1 u ∩ (evenSet 6 ∩ T)) := by
          ext x; simp only [closedBall, mem_inter, mem_insert, mem_union]
          split_ifs with hut
          · simp only [mem_singleton]; constructor
            · rintro ⟨rfl | hx, ht⟩; left; rfl; right; exact ⟨hx, hsub hx, ht⟩
            · rintro (rfl | ⟨hx, _, ht⟩); exact ⟨Or.inl rfl, hut⟩; exact ⟨Or.inr hx, ht⟩
          · simp only [notMem_empty, false_or]; constructor
            · rintro ⟨rfl | hx, ht⟩; exact False.elim (hut ht); exact ⟨hx, hsub hx, ht⟩
            · rintro ⟨hx, _, ht⟩; exact ⟨Or.inr hx, ht⟩
        have hdisj : Disjoint (if u ∈ T then {u} else ∅) (sphere1 u ∩ (evenSet 6 ∩ T)) := by
          split_ifs <;> simp [mem_sphere1, hamDist_self]
        rw [hcb, Finset.card_union_of_disjoint hdisj]
        refine congrArg₂ (· + ·) ?_ ?_
        · split_ifs <;> simp
        · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          refine congrArg Finset.card ?_; ext x; simp [mem_inter, mem_filter, and_comm]
      rw [h1, Finset.sum_add_distrib, add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        calc ∑ x ∈ evenSet 6 ∩ T, ∑ u ∈ oddSet 6, (if x ∈ sphere1 u then 1 else 0)
            = ∑ x ∈ evenSet 6 ∩ T, (sphere1 x ∩ oddSet 6).card := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              refine congrArg Finset.card ?_; ext u
              simp only [mem_filter, mem_inter]; rw [mem_sphere1_symm]; exact and_comm
          _ = ∑ _x ∈ evenSet 6 ∩ T, 6 := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [mem_inter, mem_evenSet] at hx
              have hsub : sphere1 x ⊆ oddSet 6 := by
                intro u hu; rw [mem_oddSet]; have h1 := h_nbr_parity x u hu; omega
              rw [Finset.inter_eq_left.mpr hsub, card_sphere1]
          _ = 6 * M0 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        refine congrArg Finset.card ?_; ext u; simp [Finset.mem_filter, Finset.mem_inter]
    calc E1 + 32 = (∑ u ∈ oddSet 6, exc T u) + ∑ _u ∈ oddSet 6, (1 : ℕ) := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hOdd]
      _ = ∑ u ∈ oddSet 6, (exc T u + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ u ∈ oddSet 6, (closedBall u ∩ T).card := by
          refine Finset.sum_congr rfl fun u _ => (card_inter_S_eq T hT u).symm
      _ = 6 * M0 + M1 := hcov
  have hE0_split : (∑ x ∈ evenSet 6 \ T, exc T x) + e = E0 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (evenSet 6) T)]
    exact Finset.sum_congr (Finset.sdiff_union_inter (evenSet 6) T) fun _ _ => rfl
  have hE1_split : (∑ u ∈ oddSet 6 \ T, exc T u) + (∑ u ∈ oddSet 6 ∩ T, exc T u) = E1 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (oddSet 6) T)]
    exact Finset.sum_congr (Finset.sdiff_union_inter (oddSet 6) T) fun _ _ => rfl
  have hUB_odd : ∑ u ∈ oddSet 6, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card ≤ 5 * e + 4 * (E1 - e) := by
    have hsp : oddSet 6 = (oddSet 6 \ T) ∪ (oddSet 6 ∩ T) := (Finset.sdiff_union_inter (oddSet 6) T).symm
    rw [hsp, Finset.sum_union (Finset.disjoint_sdiff_inter (oddSet 6) T)]
    have h1 : ∑ u ∈ oddSet 6 \ T, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card ≤ 4 * (E1 - e) := by
      have hle : ∑ u ∈ oddSet 6 \ T, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card ≤
          ∑ u ∈ oddSet 6 \ T, 4 * exc T u := by
        refine Finset.sum_le_sum ?_
        intro u hu
        rw [h_odd_out u hu]
        rcases eq_or_ne (exc T u) 0 with h0 | hpos
        · simp [h0]
        · have : 5 - exc T u ≤ 4 := by omega
          nlinarith
      rw [← Finset.mul_sum] at hle
      have hdiff : ∑ u ∈ oddSet 6 \ T, exc T u = E1 - e := by rw [← he_eq] at hE1_split; omega
      rw [hdiff] at hle
      exact hle
    have h2 : ∑ u ∈ oddSet 6 ∩ T, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card ≤ 5 * e := by
      have hle : ∑ u ∈ oddSet 6 ∩ T, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card ≤
          ∑ u ∈ oddSet 6 ∩ T, 5 * exc T u := by
        refine Finset.sum_le_sum ?_
        intro u hu
        rw [h_odd_in u hu]
        rcases eq_or_ne (exc T u) 0 with h0 | hpos
        · simp [h0]
        · have : 6 - exc T u ≤ 5 := by omega
          nlinarith
      rw [← Finset.mul_sum, ← he_eq] at hle
      exact hle
    omega
  have hsum_even : ∑ x ∈ evenSet 6 \ T, excN T x =
      (∑ x ∈ evenSet 6 \ T, exc T x) + ∑ u ∈ oddSet 6, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card := by
    calc ∑ x ∈ evenSet 6 \ T, excN T x
        = ∑ x ∈ evenSet 6 \ T, (exc T x + ∑ u ∈ oddSet 6, if u ∈ sphere1 x then exc T u else 0) :=
          Finset.sum_congr rfl h_even_ball
      _ = (∑ x ∈ evenSet 6 \ T, exc T x) +
          ∑ x ∈ evenSet 6 \ T, ∑ u ∈ oddSet 6, (if u ∈ sphere1 x then exc T u else 0) :=
          Finset.sum_add_distrib
      _ = (∑ x ∈ evenSet 6 \ T, exc T x) +
          ∑ u ∈ oddSet 6, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card := by
          rw [h_swap]
  have he_le_E0 : e ≤ E0 := by rw [← hE0_split]; exact Nat.le_add_left e _
  have he_le_E1 : e ≤ E1 := by rw [he_eq, ← hE1_split]; exact Nat.le_add_left _ _
  have h1 : 32 - M0 ≤ E0 + 4 * E1 := by
    calc 32 - M0 ≤ ∑ x ∈ evenSet 6 \ T, excN T x := hLB
      _ = (∑ x ∈ evenSet 6 \ T, exc T x) + ∑ u ∈ oddSet 6, exc T u * (sphere1 u ∩ (evenSet 6 \ T)).card := hsum_even
      _ ≤ (E0 - e) + (5 * e + 4 * (E1 - e)) := by
          have hsub : ∑ x ∈ evenSet 6 \ T, exc T x = E0 - e := by omega
          rw [hsub]
          exact Nat.add_le_add_left hUB_odd _
      _ = E0 + 4 * E1 := by omega
  have h2 : E0 + 4 * E1 + 160 = 25 * M0 + 10 * M1 := by omega
  have h3 : 26 * M0 + 10 * M1 ≥ 192 := by omega
  have h4 : 26 * M0 + 10 * M1 ≤ 190 := by
    have : M0 ≤ 5 := hM0
    have : M0 + M1 ≤ 11 := by rw [hM_sum]; exact hT11
    omega
  omega

-- Part 4: Algebraic surfeit reduction and Lemma 1 (no-V2 in ball of radius 2)

def excTotal {n : ℕ} (S : Finset (Q n)) : ℤ :=
  ∑ v : Q n, (exc S v : ℤ)

def V1 {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  Finset.univ.filter (fun u => exc S u = 1)

def V2 {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  Finset.univ.filter (fun w => 2 ≤ exc S w)

def A1 {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  (Finset.univ \ S).filter (fun x => excN S x = 1)

def Vzeta {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  (Finset.univ \ S).filter (fun x => 3 ≤ excN S x)

def Vzeta2 {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  (Vzeta S).filter (fun x => ∃ w ∈ closedBall x, w ∈ V2 S)

def Vzeta0 {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  Vzeta S \ Vzeta2 S

def r2 {n : ℕ} (S : Finset (Q n)) (u : Q n) : ℕ :=
  (closedBall u ∩ Vzeta2 S).card

def r0 {n : ℕ} (S : Finset (Q n)) (u : Q n) : ℕ :=
  (closedBall u ∩ Vzeta0 S).card

def def3 {n : ℕ} (S : Finset (Q n)) (u : Q n) : ℤ :=
  max 0 (6 - 3 * (r2 S u : ℤ) - 2 * (r0 S u : ℤ))

@[simp] lemma mem_V1 {n : ℕ} {S : Finset (Q n)} {u : Q n} : u ∈ V1 S ↔ exc S u = 1 := by simp [V1]
@[simp] lemma mem_V2 {n : ℕ} {S : Finset (Q n)} {w : Q n} : w ∈ V2 S ↔ 2 ≤ exc S w := by simp [V2]
@[simp] lemma mem_A1 {n : ℕ} {S : Finset (Q n)} {x : Q n} :
    x ∈ A1 S ↔ x ∉ S ∧ excN S x = 1 := by simp [A1]
@[simp] lemma mem_Vzeta {n : ℕ} {S : Finset (Q n)} {x : Q n} :
    x ∈ Vzeta S ↔ x ∉ S ∧ 3 ≤ excN S x := by simp [Vzeta]
@[simp] lemma mem_Vzeta2 {n : ℕ} {S : Finset (Q n)} {x : Q n} :
    x ∈ Vzeta2 S ↔ x ∈ Vzeta S ∧ ∃ w ∈ closedBall x, w ∈ V2 S := by simp [Vzeta2]
@[simp] lemma mem_Vzeta0 {n : ℕ} {S : Finset (Q n)} {x : Q n} :
    x ∈ Vzeta0 S ↔ x ∈ Vzeta S ∧ ∀ w ∈ closedBall x, w ∉ V2 S := by
  simp only [Vzeta0, mem_sdiff, mem_Vzeta2, not_and, not_exists]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ w hw hw2 => h2 w hw hw2⟩⟩

lemma univ_sdiff_S_eq_A1_union_Vzeta {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    Finset.univ \ S = A1 S ∪ Vzeta S := by
  ext x
  simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_A1, mem_Vzeta]
  constructor
  · intro hx
    have hm := excN_mod2 hn2 S hS x
    rw [if_neg hx] at hm
    rcases Nat.lt_trichotomy (excN S x) 2 with hlt | heq | hgt
    · left; exact ⟨hx, by omega⟩
    · exfalso; omega
    · right; exact ⟨hx, hgt⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma disjoint_A1_Vzeta {n : ℕ} (S : Finset (Q n)) : Disjoint (A1 S) (Vzeta S) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [mem_A1] at h1; rw [mem_Vzeta] at h2; omega

lemma card_closedBall_inter_V1_of_A1 {n : ℕ} (S : Finset (Q n)) {x : Q n} (hx : x ∈ A1 S) :
    (closedBall x ∩ V1 S).card = 1 := by
  rw [mem_A1, excN] at hx
  have hle : ∀ v ∈ closedBall x, exc S v ≤ 1 := by
    intro v hv
    have := Finset.single_le_sum (fun a _ => Nat.zero_le (exc S a)) hv
    rw [← hx.2]
    exact this
  have heq : ∑ v ∈ closedBall x, exc S v = ∑ v ∈ closedBall x, (if v ∈ V1 S then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    have := hle v hv
    by_cases hv1 : v ∈ V1 S
    · simp [hv1, mem_V1.mp hv1]
    · have hne : exc S v ≠ 1 := fun h => hv1 (mem_V1.mpr h)
      simp only [hv1, ↓reduceIte]; omega
  rw [← hx.2, heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine congrArg Finset.card ?_
  ext v; simp [mem_filter, mem_inter]

lemma excTotal_eq {n : ℕ} (S : Finset (Q n)) :
    excTotal S = (V1 S).card + ∑ w ∈ V2 S, (exc S w : ℤ) := by
  rw [excTotal]
  have hsub : V1 S ∪ V2 S ⊆ Finset.univ := Finset.subset_univ _
  have hdisj : Disjoint (V1 S) (V2 S) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_V1] at h1; rw [mem_V2] at h2; omega
  have hzero : ∀ v ∈ Finset.univ \ (V1 S ∪ V2 S), (exc S v : ℤ) = 0 := by
    intro v hv
    simp only [mem_sdiff, mem_univ, mem_union, mem_V1, mem_V2, true_and, not_or] at hv
    omega
  have hV1 : ∑ u ∈ V1 S, (exc S u : ℤ) = (V1 S).card := by
    have : ∑ u ∈ V1 S, (exc S u : ℤ) = ∑ _u ∈ V1 S, (1 : ℤ) :=
      Finset.sum_congr rfl fun u hu => by rw [mem_V1.mp hu]; rfl
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero, zero_add,
    Finset.sum_union hdisj, hV1]

lemma r2_add_r0 {n : ℕ} (S : Finset (Q n)) (u : Q n) :
    (closedBall u ∩ Vzeta S).card = r2 S u + r0 S u := by
  have hsp : Vzeta S = Vzeta2 S ∪ Vzeta0 S := by
    ext x; simp only [mem_union, mem_Vzeta2, mem_Vzeta0]
    constructor
    · intro hx
      by_cases hex : ∃ w ∈ closedBall x, w ∈ V2 S
      · left; exact ⟨hx, hex⟩
      · right; exact ⟨hx, fun w hw hw2 => hex ⟨w, hw, hw2⟩⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (Vzeta2 S) (Vzeta0 S) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rw [mem_Vzeta2] at h1; rw [mem_Vzeta0] at h2
    rcases h1.2 with ⟨w, hw, hw2⟩
    exact h2.2 w hw hw2
  rw [r2, r0, hsp, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact Finset.disjoint_of_subset_right Finset.inter_subset_right
    (Finset.disjoint_of_subset_left Finset.inter_subset_right hdisj)

lemma surfeit_lower_bound {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    3 * ((n - 3 : ℤ) * excTotal S - ((2 ^ n : ℤ) - S.card)) ≥
      3 * (n - 3 : ℤ) * (∑ w ∈ V2 S, (exc S w : ℤ)) - 3 * (Vzeta2 S).card -
        ∑ u ∈ V1 S, def3 S u := by
  have hE := excTotal_eq S
  have hS_diff : (2 ^ n : ℤ) - S.card = (A1 S).card + (Vzeta S).card := by
    have hsub : S ⊆ Finset.univ := Finset.subset_univ _
    have hc1 : (Finset.univ \ S).card = 2 ^ n - S.card := by
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [Finset.inter_eq_left.mpr hsub]
    have hc2 : (Finset.univ \ S).card = (A1 S).card + (Vzeta S).card := by
      rw [univ_sdiff_S_eq_A1_union_Vzeta hn2 S hS, Finset.card_union_of_disjoint (disjoint_A1_Vzeta S)]
    have hle : S.card ≤ 2 ^ n := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using Finset.card_le_univ S
    have hc_eq : 2 ^ n - S.card = (A1 S).card + (Vzeta S).card := by omega
    have hz : ((2 ^ n - S.card : ℕ) : ℤ) = ((A1 S).card : ℤ) + ((Vzeta S).card : ℤ) := by exact_mod_cast hc_eq
    rw [Int.ofNat_sub hle] at hz
    push_cast at hz
    exact hz
  have hA1_eq : ((A1 S).card : ℤ) = ∑ u ∈ V1 S, ((closedBall u ∩ A1 S).card : ℤ) := by
    have hnat : (A1 S).card = ∑ u ∈ V1 S, (closedBall u ∩ A1 S).card := by
      calc (A1 S).card = ∑ x ∈ A1 S, (closedBall x ∩ V1 S).card := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_congr rfl fun x hx => (card_closedBall_inter_V1_of_A1 S hx).symm
        _ = ∑ x ∈ A1 S, ∑ u ∈ V1 S, (if u ∈ closedBall x then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine congrArg Finset.card ?_; ext u; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ u ∈ V1 S, ∑ x ∈ A1 S, (if x ∈ closedBall u then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
            by_cases h1 : u ∈ closedBall x <;> by_cases h2 : x ∈ closedBall u <;> simp [h1, h2]
            · exact absurd (mem_closedBall_symm.mp h1) h2
            · exact absurd (mem_closedBall_symm.mpr h2) h1
        _ = ∑ u ∈ V1 S, (closedBall u ∩ A1 S).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine congrArg Finset.card ?_; ext x; simp [mem_inter, mem_filter, and_comm]
    exact_mod_cast hnat
  have hV1_ball : ∀ u ∈ V1 S,
      ((closedBall u ∩ A1 S).card : ℤ) = (n - 1 : ℤ) - (closedBall u ∩ Vzeta S).card := by
    intro u hu
    rw [mem_V1] at hu
    have hpart : (closedBall u ∩ A1 S).card + (closedBall u ∩ Vzeta S).card = (closedBall u \ S).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        rw [← Finset.inter_union_distrib_left, ← univ_sdiff_S_eq_A1_union_Vzeta hn2 S hS]
        ext x; simp [mem_inter, mem_sdiff]
      · exact Finset.disjoint_of_subset_right Finset.inter_subset_right
          (Finset.disjoint_of_subset_left Finset.inter_subset_right (disjoint_A1_Vzeta S))
    have hcb : (closedBall u \ S).card + (closedBall u ∩ S).card = n + 1 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (closedBall u) S),
        Finset.sdiff_union_inter, card_closedBall]
    have hS_u : (closedBall u ∩ S).card = 2 := by
      have := card_inter_S_eq S hS u
      omega
    omega
  have hVzeta_split : ((Vzeta S).card : ℤ) = (Vzeta2 S).card + (Vzeta0 S).card := by
    have hsub : Vzeta2 S ⊆ Vzeta S := Finset.filter_subset _ _
    have hdisj : Disjoint (Vzeta2 S) (Vzeta0 S) := by
      rw [Vzeta0, Finset.disjoint_left]
      intro x h1 h2; exact (mem_sdiff.mp h2).2 h1
    have hnat : (Vzeta S).card = (Vzeta2 S).card + (Vzeta0 S).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      rw [Vzeta0]
      exact (Finset.union_sdiff_of_subset hsub).symm
    exact_mod_cast hnat
  have hVzeta0_bound : 3 * ((Vzeta0 S).card : ℤ) ≤ ∑ u ∈ V1 S, (r0 S u : ℤ) := by
    have hnat : 3 * (Vzeta0 S).card ≤ ∑ u ∈ V1 S, r0 S u := by
      calc 3 * (Vzeta0 S).card = ∑ _y ∈ Vzeta0 S, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Vzeta0 S, (closedBall y ∩ V1 S).card := by
            refine Finset.sum_le_sum ?_
            intro y hy
            rw [mem_Vzeta0, mem_Vzeta] at hy
            have hle1 : ∀ v ∈ closedBall y, exc S v ≤ 1 := by
              intro v hv
              by_contra hgt
              have hv2 : v ∈ V2 S := mem_V2.mpr (by omega)
              exact hy.2 v hv hv2
            have heq : excN S y = (closedBall y ∩ V1 S).card := by
              calc excN S y = ∑ v ∈ closedBall y, exc S v := rfl
                _ = ∑ v ∈ closedBall y, (if v ∈ V1 S then 1 else 0) := by
                    refine Finset.sum_congr rfl fun v hv => ?_
                    have := hle1 v hv
                    by_cases hv1 : v ∈ V1 S
                    · simp [hv1, mem_V1.mp hv1]
                    · have hne : exc S v ≠ 1 := fun h => hv1 (mem_V1.mpr h)
                      simp [hv1]; omega
                _ = (closedBall y ∩ V1 S).card := by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                    refine congrArg Finset.card ?_; ext v; simp [mem_inter, mem_filter, and_comm]
            rw [← heq]
            exact hy.1.2
        _ = ∑ y ∈ Vzeta0 S, ∑ u ∈ V1 S, (if u ∈ closedBall y then 1 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine congrArg Finset.card ?_; ext u; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ u ∈ V1 S, ∑ y ∈ Vzeta0 S, (if y ∈ closedBall u then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : u ∈ closedBall y <;> by_cases h2 : y ∈ closedBall u <;> simp [h1, h2]
            · exact absurd (mem_closedBall_symm.mp h1) h2
            · exact absurd (mem_closedBall_symm.mpr h2) h1
        _ = ∑ u ∈ V1 S, r0 S u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [r0, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            refine congrArg Finset.card ?_; ext y; simp [mem_inter, mem_filter, and_comm]
    exact_mod_cast hnat
  have hsum_A1 : ((V1 S).card : ℤ) * (n - 3 : ℤ) - ((A1 S).card : ℤ) =
      ∑ u ∈ V1 S, ((r2 S u : ℤ) + (r0 S u : ℤ) - 2) := by
    have hleft : ((V1 S).card : ℤ) * (n - 3 : ℤ) = ∑ _u ∈ V1 S, (n - 3 : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hleft, hA1_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hV1_ball u hu, r2_add_r0]
    push_cast; ring
  have h_eq_base : (n - 3 : ℤ) * excTotal S - ((2 ^ n : ℤ) - S.card) =
      (n - 3 : ℤ) * (∑ w ∈ V2 S, (exc S w : ℤ)) - (Vzeta2 S).card - (Vzeta0 S).card +
        ∑ u ∈ V1 S, ((r2 S u : ℤ) + (r0 S u : ℤ) - 2) := by
    rw [hE, hS_diff, hVzeta_split, ← hsum_A1]
    ring
  have hdef_le : ∀ u ∈ V1 S,
      3 * ((r2 S u : ℤ) + (r0 S u : ℤ) - 2) - (r0 S u : ℤ) ≥ -def3 S u := by
    intro u _
    rw [def3]
    omega
  have hsum_def : ∑ u ∈ V1 S, (3 * ((r2 S u : ℤ) + (r0 S u : ℤ) - 2) - (r0 S u : ℤ)) ≥
      - ∑ u ∈ V1 S, def3 S u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum hdef_le
  have hsum_expand : ∑ u ∈ V1 S, (3 * ((r2 S u : ℤ) + (r0 S u : ℤ) - 2) - (r0 S u : ℤ)) =
      3 * (∑ u ∈ V1 S, ((r2 S u : ℤ) + (r0 S u : ℤ) - 2)) - ∑ u ∈ V1 S, (r0 S u : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

-- Lemma 1 helpers

lemma inter_sphere1_closedBall_sphere2 {n : ℕ} (u : Q n) {i j : Fin n} (hij : i ≠ j) :
    sphere1 u ∩ closedBall (flip (flip u i) j) = {flip u i, flip u j} := by
  ext x
  simp only [mem_inter, mem_sphere1, mem_closedBall, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx1, hx2⟩
    rcases hamDist_eq_one_iff.mp hx1 with ⟨k, rfl⟩
    by_cases hki : k = i
    · left; subst hki; rfl
    · by_cases hkj : k = j
      · right; subst hkj; rfl
      · have h3 : hamDist (flip (flip u i) j) (flip u k) = 3 := by
          rw [hamDist_flip_right, diffSet_flip_flip_self u hij]
          have hk : k ∉ ({i, j} : Finset (Fin n)) := by simp [hki, hkj]
          rw [if_neg hk, hamDist_eq_two_iff.mpr ⟨i, j, hij, rfl⟩]
        rw [hamDist_symm] at h3
        omega
  · rintro (rfl | rfl)
    · refine ⟨hamDist_flip_self u i, ?_⟩
      rw [hamDist_symm, hamDist_flip_self]
    · refine ⟨hamDist_flip_self u j, ?_⟩
      rw [flip_comm, hamDist_symm, hamDist_flip_self]

lemma injOn_inter_sphere1_closedBall {n : ℕ} (u : Q n) :
    Set.InjOn (fun v : Q n => sphere1 u ∩ closedBall v) (sphere2 u : Set (Q n)) := by
  intro v1 hv1 v2 hv2 heq
  dsimp only at heq
  rw [Finset.mem_coe, mem_sphere2] at hv1 hv2
  rcases hamDist_eq_two_iff.mp hv1 with ⟨i, j, hij, rfl⟩
  rcases hamDist_eq_two_iff.mp hv2 with ⟨a, b, hab, rfl⟩
  rw [inter_sphere1_closedBall_sphere2 u hij, inter_sphere1_closedBall_sphere2 u hab] at heq
  have hi : flip u i ∈ ({flip u a, flip u b} : Finset (Q n)) := by rw [← heq]; simp
  have hj : flip u j ∈ ({flip u a, flip u b} : Finset (Q n)) := by rw [← heq]; simp
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with hia | hib <;> rcases hj with hja | hjb
  · exact absurd (flip_inj_idx u (hia.trans hja.symm)) hij
  · rw [flip_inj_idx u hia, flip_inj_idx u hjb]
  · rw [flip_inj_idx u hib, flip_inj_idx u hja, flip_comm]
  · exact absurd (flip_inj_idx u (hib.trans hjb.symm)) hij

lemma closedBall_subset_closedBall_union_sphere2 {n : ℕ} (u x : Q n) (hx : x ∈ sphere1 u) :
    closedBall x ⊆ closedBall u ∪ sphere2 u := by
  intro v hv
  rw [mem_closedBall] at hv
  rw [mem_sphere1] at hx
  have htri := hamDist_triangle v x u
  rw [mem_union, mem_closedBall, mem_sphere2]
  omega

lemma closedBall_inter_closedBall_sphere1 {n : ℕ} (u x : Q n) (hx : x ∈ sphere1 u) :
    closedBall x ∩ closedBall u = {u, x} := by
  rw [mem_sphere1] at hx
  rcases hamDist_eq_one_iff.mp hx with ⟨i, rfl⟩
  ext v
  simp only [mem_inter, mem_closedBall, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hv1, hv2⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv2 with h0 | h1
    · left; exact hamDist_eq_zero_iff.mp h0
    · right
      rcases hamDist_eq_one_iff.mp h1 with ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij; rfl
      · have h2 : hamDist (flip u j) (flip u i) = 2 := by
          rw [hamDist_flip_left, diffSet_flip_right, diffSet_self]
          simp only [notMem_empty, ↓reduceIte, insert_empty_eq]
          have hj : j ∉ ({i} : Finset (Fin n)) := by simp [hij]
          rw [if_neg hj, hamDist_symm, hamDist_flip_self]
        omega
  · rintro (rfl | rfl)
    · exact ⟨by rw [hamDist_symm, hamDist_flip_self], by simp [hamDist_self]⟩
    · exact ⟨by simp [hamDist_self], by rw [hamDist_flip_self]⟩

def l1K {n : ℕ} (S : Finset (Q n)) (u : Q n) : Finset (Q n) :=
  (sphere1 u ∩ S) ∪ (sphere1 u ∩ Vzeta S)

def l1Deg2 {n : ℕ} (S : Finset (Q n)) (u x : Q n) : ℕ :=
  (sphere1 x ∩ (sphere2 u ∩ V1 S)).card

private lemma l1K_subset {n : ℕ} (S : Finset (Q n)) (u : Q n) : l1K S u ⊆ sphere1 u :=
  Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left

private lemma l1_hx_zero {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (u x : Q n)
    (hx : x ∈ sphere1 u) (hnot : x ∉ l1K S u) : x ∈ A1 S := by
  have hxS : x ∉ S := fun h => hnot (Finset.mem_union_left _ (mem_inter.mpr ⟨hx, h⟩))
  have hxZ : x ∉ Vzeta S := fun h => hnot (Finset.mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
  have hun := univ_sdiff_S_eq_A1_union_Vzeta hn2 S hS
  have hmem : x ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ x, hxS⟩
  rw [hun, mem_union] at hmem
  exact hmem.resolve_right hxZ

private lemma l1_hx_exc0 {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    {x : Q n} (hx : x ∈ sphere1 u) (hnot : x ∉ l1K S u) : exc S x = 0 := by
  have hA := mem_A1.mp (l1_hx_zero hn2 S hS u x hx hnot)
  have hu1 := mem_V1.mp hu
  have hxb : x ∈ closedBall x := mem_closedBall.mpr (by rw [hamDist_self]; omega)
  have hub : u ∈ closedBall x := mem_closedBall.mpr (by rw [mem_sphere1] at hx; rw [hamDist_symm]; omega)
  have hne : u ≠ x := by intro heq; subst heq; rw [mem_sphere1, hamDist_self] at hx; omega
  have hsub : {u, x} ⊆ closedBall x := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hsum : ∑ a ∈ ({u, x} : Finset (Q n)), exc S a ≤ ∑ a ∈ closedBall x, exc S a :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum
  change _ ≤ excN S x at hsum
  omega

private lemma l1_hv_mem_K {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    {v : Q n} (hv : v ∈ sphere2 u) (hv1 : exc S v = 1) :
    sphere1 u ∩ closedBall v ⊆ l1K S u := by
  intro x hx
  rw [mem_inter] at hx
  by_contra hnot
  have hA := mem_A1.mp (l1_hx_zero hn2 S hS u x hx.1 hnot)
  have hu1 := mem_V1.mp hu
  have hv_ball : v ∈ closedBall x := mem_closedBall_symm.mp hx.2
  have hu_ball : u ∈ closedBall x := mem_closedBall_symm.mp (mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega))
  have hne : v ≠ u := by
    intro heq; subst heq; rw [mem_sphere2, hamDist_self] at hv; omega
  have hsub : {u, v} ⊆ closedBall x := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hsum : ∑ a ∈ ({u, v} : Finset (Q n)), exc S a ≤ ∑ a ∈ closedBall x, exc S a :=
    Finset.sum_le_sum_of_subset (f := fun a => exc S a) hsub
  rw [Finset.sum_pair hne.symm] at hsum
  change _ ≤ excN S x at hsum
  omega

private lemma l1_ha_sum {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1) :
    (sphere1 u ∩ V1 S).card = ∑ x ∈ l1K S u, exc S x := by
  have hK_sub := l1K_subset S u
  have hsub : sphere1 u ∩ V1 S ⊆ l1K S u := by
    intro x hx
    rw [mem_inter, mem_V1] at hx
    by_contra hnot
    have := l1_hx_exc0 hn2 S hS hu hx.1 hnot
    omega
  have h1 : (sphere1 u ∩ V1 S).card = ∑ x ∈ l1K S u, (if x ∈ V1 S then 1 else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    refine congrArg Finset.card ?_
    ext x; simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨hsub (mem_inter.mpr h), h.2⟩, fun h => ⟨hK_sub h.1, h.2⟩⟩
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_le : exc S x ≤ 1 := hle1 x (by have := mem_sphere1.mp (hK_sub hx); omega)
  by_cases hv1 : x ∈ V1 S
  · simp [hv1, mem_V1.mp hv1]
  · have hne : exc S x ≠ 1 := fun h => hv1 (mem_V1.mpr h)
    simp [hv1]; omega

private lemma l1_hab_mod3 {n : ℕ} (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (u : Q n)
    (hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1) :
    ((sphere1 u ∩ V1 S).card + (sphere2 u ∩ V1 S).card) % 3 = 0 := by
  have hsum_sp : ∀ (s : Finset (Q n)), (∀ v ∈ s, hamDist v u ≤ 2) →
      ∑ v ∈ s, exc S v = (s ∩ V1 S).card := by
    intro s hs
    have h1 : ∑ v ∈ s, exc S v = ∑ v ∈ s, (if v ∈ V1 S then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hle := hle1 v (hs v hv)
      by_cases hv1 : v ∈ V1 S
      · simp [hv1, mem_V1.mp hv1]
      · have hne : exc S v ≠ 1 := fun h => hv1 (mem_V1.mpr h)
        simp only [hv1, ↓reduceIte]; omega
    rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    refine congrArg Finset.card ?_; ext v; simp [mem_filter, mem_inter]
  have hdisj : Disjoint (sphere1 u) (sphere2 u) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_sphere1] at h1; rw [mem_sphere2] at h2; omega
  have hsum_ann : ∑ v ∈ annulus u, exc S v = (sphere1 u ∩ V1 S).card + (sphere2 u ∩ V1 S).card := by
    rw [annulus, Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact hsum_sp (sphere1 u) (fun v hv => by rw [mem_sphere1] at hv; omega)
    · exact hsum_sp (sphere2 u) (fun v hv => by rw [mem_sphere2] at hv; omega)
  rw [← hsum_ann]
  exact annulus_exc_mod3 hn3 S hS u

private lemma l1_hb_le {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S) :
    (sphere2 u ∩ V1 S).card ≤ (l1K S u).card.choose 2 := by
  rw [← Finset.card_powersetCard 2 (l1K S u)]
  refine Finset.card_le_card_of_injOn (fun v => sphere1 u ∩ closedBall v) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, mem_inter, mem_V1] at hv
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨l1_hv_mem_K hn2 S hS hu hv.1 hv.2, ?_⟩
    rcases hamDist_eq_two_iff.mp (mem_sphere2.mp hv.1) with ⟨i, j, hij, rfl⟩
    dsimp only
    rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]
  · exact (injOn_inter_sphere1_closedBall u).mono (fun v hv => by
      rw [Finset.mem_coe, mem_inter] at hv; exact hv.1)

private lemma l1_hdeg_sum {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S) :
    ∑ x ∈ l1K S u, l1Deg2 S u x = 2 * (sphere2 u ∩ V1 S).card := by
  have hK_sub := l1K_subset S u
  calc ∑ x ∈ l1K S u, l1Deg2 S u x
      = ∑ x ∈ l1K S u, ∑ v ∈ sphere2 u ∩ V1 S, (if v ∈ sphere1 x then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [l1Deg2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        refine congrArg Finset.card ?_; ext v; simp [mem_inter, mem_filter, and_comm]
    _ = ∑ v ∈ sphere2 u ∩ V1 S, ∑ x ∈ l1K S u, (if x ∈ sphere1 u ∩ closedBall v then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ∈ sphere1 u := hK_sub hx
        have hvu : v ∈ sphere2 u := (mem_inter.mp hv).1
        have hne : v ≠ x := by
          intro heq; subst heq; rw [mem_sphere1] at hxu; rw [mem_sphere2] at hvu; omega
        by_cases hvx : v ∈ sphere1 x
        · have hxb : x ∈ sphere1 u ∩ closedBall v :=
            mem_inter.mpr ⟨hxu, mem_closedBall.mpr (by rw [mem_sphere1] at hvx; rw [hamDist_symm]; omega)⟩
          simp [hvx, hxb]
        · have hxb : x ∉ sphere1 u ∩ closedBall v := fun hc => hvx (by
            have hc2 := (mem_inter.mp hc).2
            rw [mem_closedBall] at hc2
            rw [mem_sphere1, hamDist_symm]
            have hne0 : hamDist x v ≠ 0 := fun h0 => hne (hamDist_eq_zero_iff.mp h0).symm
            omega)
          simp [hvx, hxb]
    _ = ∑ v ∈ sphere2 u ∩ V1 S, (l1K S u ∩ (sphere1 u ∩ closedBall v)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        refine congrArg Finset.card ?_; ext x; simp [mem_inter, mem_filter, and_comm]
    _ = ∑ _v ∈ sphere2 u ∩ V1 S, 2 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [mem_inter, mem_V1] at hv
        have hsub := l1_hv_mem_K hn2 S hS hu hv.1 hv.2
        rw [Finset.inter_eq_right.mpr hsub]
        rcases hamDist_eq_two_iff.mp (mem_sphere2.mp hv.1) with ⟨i, j, hij, rfl⟩
        rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]
    _ = 2 * (sphere2 u ∩ V1 S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma l1_hdeg_le {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    {x : Q n} (hx : x ∈ l1K S u) :
    l1Deg2 S u x ≤ (l1K S u).card - 1 := by
  have hK_sub := l1K_subset S u
  rw [l1Deg2, ← Finset.card_erase_of_mem hx, ← Nat.choose_one_right ((l1K S u).erase x).card,
    ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun v => (sphere1 u ∩ closedBall v).erase x) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, mem_inter, mem_inter, mem_V1] at hv
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    have hx_in : x ∈ sphere1 u ∩ closedBall v :=
      mem_inter.mpr ⟨hK_sub hx, mem_closedBall.mpr (by
        have := mem_sphere1.mp hv.1; rw [hamDist_symm]; omega)⟩
    have hcard2 : (sphere1 u ∩ closedBall v).card = 2 := by
      rcases hamDist_eq_two_iff.mp (mem_sphere2.mp hv.2.1) with ⟨i, j, hij, rfl⟩
      rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]
    refine ⟨Finset.erase_subset_erase x (l1_hv_mem_K hn2 S hS hu hv.2.1 hv.2.2), ?_⟩
    dsimp only
    rw [Finset.card_erase_of_mem hx_in, hcard2]
  · intro v1 hv1 v2 hv2 heq
    dsimp only at heq
    rw [Finset.mem_coe, mem_inter, mem_inter] at hv1 hv2
    have h1 : x ∈ sphere1 u ∩ closedBall v1 :=
      mem_inter.mpr ⟨hK_sub hx, mem_closedBall.mpr (by
        have := mem_sphere1.mp hv1.1; rw [hamDist_symm]; omega)⟩
    have h2 : x ∈ sphere1 u ∩ closedBall v2 :=
      mem_inter.mpr ⟨hK_sub hx, mem_closedBall.mpr (by
        have := mem_sphere1.mp hv2.1; rw [hamDist_symm]; omega)⟩
    have heq' : sphere1 u ∩ closedBall v1 = sphere1 u ∩ closedBall v2 := by
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    exact injOn_inter_sphere1_closedBall u (Finset.mem_coe.mpr hv1.2.1) (Finset.mem_coe.mpr hv2.2.1) heq'

private lemma l1_hexcN_K {n : ℕ} (S : Finset (Q n)) {u : Q n} (hu : u ∈ V1 S)
    (hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1)
    {x : Q n} (hx : x ∈ l1K S u) :
    excN S x = 1 + exc S x + l1Deg2 S u x := by
  have hu1 := mem_V1.mp hu
  have hxu : x ∈ sphere1 u := l1K_subset S u hx
  have hne : u ≠ x := by intro heq; subst heq; rw [mem_sphere1, hamDist_self] at hxu; omega
  have hcb : closedBall x = {u, x} ∪ (sphere1 x ∩ sphere2 u) := by
    ext v
    simp only [mem_union, mem_insert, mem_singleton, mem_inter]
    constructor
    · intro hv
      have hvu := closedBall_subset_closedBall_union_sphere2 u x hxu hv
      rw [mem_union] at hvu
      rcases hvu with h1 | h2
      · left
        have h12 := closedBall_inter_closedBall_sphere1 u x hxu
        have hmem : v ∈ closedBall x ∩ closedBall u := mem_inter.mpr ⟨hv, h1⟩
        rw [h12, mem_insert, mem_singleton] at hmem
        exact hmem
      · right
        have hvx : v ≠ x := by
          intro heq; subst heq; rw [mem_sphere1] at hxu; rw [mem_sphere2] at h2; omega
        rw [mem_closedBall] at hv
        have hne0 : hamDist v x ≠ 0 := fun h0 => hvx (hamDist_eq_zero_iff.mp h0)
        exact ⟨mem_sphere1.mpr (by omega), h2⟩
    · rintro ((rfl | rfl) | ⟨hv1, _⟩)
      · exact mem_closedBall.mpr (by rw [mem_sphere1] at hxu; rw [hamDist_symm]; omega)
      · exact mem_closedBall.mpr (by rw [hamDist_self]; omega)
      · exact mem_closedBall.mpr (by rw [mem_sphere1] at hv1; omega)
  have hdisj : Disjoint ({u, x} : Finset (Q n)) (sphere1 x ∩ sphere2 u) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_inter, mem_sphere2] at h2
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl
    · rw [hamDist_self] at h2; omega
    · rw [mem_sphere1] at hxu; omega
  rw [excN, hcb, Finset.sum_union hdisj, Finset.sum_pair hne, hu1]
  have hdeg_eq : ∑ v ∈ sphere1 x ∩ sphere2 u, exc S v = l1Deg2 S u x := by
    have h1 : ∑ v ∈ sphere1 x ∩ sphere2 u, exc S v =
        ∑ v ∈ sphere1 x ∩ sphere2 u, (if v ∈ sphere2 u ∩ V1 S then 1 else 0) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv2 : v ∈ sphere2 u := (mem_inter.mp hv).2
      have hle := hle1 v (by rw [mem_sphere2] at hv2; omega)
      by_cases hv1 : v ∈ V1 S
      · simp [hv2, hv1, mem_V1.mp hv1]
      · have hne' : exc S v ≠ 1 := fun h => hv1 (mem_V1.mpr h)
        simp [hv2, hv1]; omega
    rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, l1Deg2]
    refine congrArg Finset.card ?_
    ext v; simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  rw [hdeg_eq]

private lemma l1_hK_cond {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1)
    {x : Q n} (hx : x ∈ l1K S u) :
    (x ∈ S → (exc S x + l1Deg2 S u x) % 2 = 1 ∧ 1 ≤ exc S x + l1Deg2 S u x) ∧
    (x ∈ Vzeta S → (exc S x + l1Deg2 S u x) % 2 = 0 ∧ 2 ≤ exc S x + l1Deg2 S u x) := by
  have h := l1_hexcN_K S hu hle1 hx
  constructor
  · intro hxS
    have hm := excN_mod2 hn2 S hS x
    rw [if_pos hxS] at hm
    omega
  · intro hxZ
    have hxZ' := mem_Vzeta.mp hxZ
    have hm := excN_mod2 hn2 S hS x
    rw [if_neg hxZ'.1] at hm
    omega

private lemma l1_hu_excN {n : ℕ} (S : Finset (Q n)) {u : Q n} (hu : u ∈ V1 S)
    (hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1) :
    excN S u = 1 + (sphere1 u ∩ V1 S).card := by
  have hcb : closedBall u = insert u (sphere1 u) := rfl
  have hnot : u ∉ sphere1 u := fun h => by rw [mem_sphere1, hamDist_self] at h; omega
  rw [excN, hcb, Finset.sum_insert hnot, mem_V1.mp hu]
  congr 1
  have h1 : ∑ x ∈ sphere1 u, exc S x = ∑ x ∈ sphere1 u, (if x ∈ V1 S then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hle1 x (by rw [mem_sphere1] at hx; omega)
    by_cases hv1 : x ∈ V1 S
    · simp [hv1, mem_V1.mp hv1]
    · have hne' : exc S x ≠ 1 := fun h => hv1 (mem_V1.mpr h)
      simp only [hv1, ↓reduceIte]; omega
  rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine congrArg Finset.card ?_; ext x; simp [mem_filter, mem_inter]

private lemma lemma1_in_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hno : ∀ v : Q n, hamDist v u ≤ 2 → v ∉ V2 S) (hle2 : (closedBall u ∩ Vzeta S).card ≤ 2)
    (huS : u ∈ S) : False := by
  have hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1 := fun v hv => by
    by_contra hgt; exact hno v hv (mem_V2.mpr (by omega))
  let K := l1K S u
  let a := (sphere1 u ∩ V1 S).card
  let b := (sphere2 u ∩ V1 S).card
  let deg2 := l1Deg2 S u
  have hK_sub := l1K_subset S u
  have ha_sum : a = ∑ x ∈ K, exc S x := l1_ha_sum hn2 S hS hu hle1
  have hab_mod3 : (a + b) % 3 = 0 := l1_hab_mod3 hn3 S hS u hle1
  have hb_le : b ≤ K.card.choose 2 := l1_hb_le hn2 S hS hu
  have hdeg_sum : ∑ x ∈ K, deg2 x = 2 * b := l1_hdeg_sum hn2 S hS hu
  have hdeg_le : ∀ x ∈ K, deg2 x ≤ K.card - 1 := fun x hx => l1_hdeg_le hn2 S hS hu hx
  have hK_cond : ∀ x ∈ K,
      (x ∈ S → (exc S x + deg2 x) % 2 = 1 ∧ 1 ≤ exc S x + deg2 x) ∧
      (x ∈ Vzeta S → (exc S x + deg2 x) % 2 = 0 ∧ 2 ≤ exc S x + deg2 x) :=
    fun x hx => l1_hK_cond hn2 S hS hu hle1 hx
  have hu_excN : excN S u = 1 + a := l1_hu_excN S hu hle1
  have hu_even := excN_mod2 hn2 S hS u
  rw [if_pos huS, hu_excN] at hu_even
  have ha_odd : a % 2 = 1 := by omega
  have hspS : (sphere1 u ∩ S).card = 1 := by
    have hcb_S : closedBall u ∩ S = insert u (sphere1 u ∩ S) := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; left; rfl; right; exact ⟨hx, ht⟩
      · rintro (rfl | ⟨hx, ht⟩); exact ⟨Or.inl rfl, huS⟩; exact ⟨Or.inr hx, ht⟩
    have hnot : u ∉ sphere1 u ∩ S := fun h => by
      have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
    have hc := card_inter_S_eq S hS u
    rw [hcb_S, Finset.card_insert_of_notMem hnot, mem_V1.mp hu] at hc
    omega
  have hspZ : (sphere1 u ∩ Vzeta S).card = (closedBall u ∩ Vzeta S).card := by
    congr 1; ext x
    simp only [closedBall, mem_inter, mem_insert]
    constructor
    · rintro ⟨hx, hZ⟩; exact ⟨Or.inr hx, hZ⟩
    · rintro ⟨rfl | hx, hZ⟩
      · exact absurd huS (mem_Vzeta.mp hZ).1
      · exact ⟨hx, hZ⟩
  have hK_le : K.card ≤ 1 + (closedBall u ∩ Vzeta S).card := by
    rw [← hspS, ← hspZ]
    exact Finset.card_union_le _ _
  have ha_le : a ≤ K.card := by
    have hsub : sphere1 u ∩ V1 S ⊆ K := by
      intro x hx; rw [mem_inter, mem_V1] at hx
      by_contra hnot; have := l1_hx_exc0 hn2 S hS hu hx.1 hnot; omega
    exact Finset.card_le_card hsub
  by_cases hZ2 : (closedBall u ∩ Vzeta S).card ≤ 1
  · have hK2 : K.card ≤ 2 := by omega
    have ha1 : a = 1 := by omega
    have hKc : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 := by omega
    have hb1 : b ≤ 1 := le_trans hb_le (by
      rcases hKc with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2])
    omega
  · have hZ_eq2 : (closedBall u ∩ Vzeta S).card = 2 := by omega
    have hspZ2 : (sphere1 u ∩ Vzeta S).card = 2 := by omega
    rcases Finset.card_eq_one.mp hspS with ⟨s, hs⟩
    rcases Finset.card_eq_two.mp hspZ2 with ⟨y1, y2, hy12, hy⟩
    have hs_mem : s ∈ S := (mem_inter.mp (hs ▸ mem_singleton_self s)).2
    have hy1_mem : y1 ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_insert_self y1 {y2})).2
    have hy2_mem : y2 ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y2))).2
    have hsy1 : s ≠ y1 := fun h => by subst h; exact (mem_Vzeta.mp hy1_mem).1 hs_mem
    have hsy2 : s ≠ y2 := fun h => by subst h; exact (mem_Vzeta.mp hy2_mem).1 hs_mem
    have hK_eq : K = {s, y1, y2} := by
      dsimp only [K, l1K]; rw [hs, hy]
      ext x; simp only [mem_union, mem_insert, mem_singleton]
    have hK3 : K.card = 3 := by
      rw [hK_eq, Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hsy1, hsy2⟩), Finset.card_pair hy12]
    have hb3 : b ≤ 3 := by simpa [hK3] using hb_le
    have hsK : s ∈ K := by rw [hK_eq]; exact mem_insert_self s {y1, y2}
    have hy1K : y1 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_self y1 {y2})
    have hy2K : y2 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self y2))
    have hc_s := (hK_cond s hsK).1 hs_mem
    have hc_y1 := (hK_cond y1 hy1K).2 hy1_mem
    have hc_y2 := (hK_cond y2 hy2K).2 hy2_mem
    have hs_not : s ∉ ({y1, y2} : Finset (Q n)) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hsy1, hsy2⟩
    have hsum_K : (exc S s + deg2 s) + (exc S y1 + deg2 y1) + (exc S y2 + deg2 y2) = a + 2 * b := by
      have hs1 : ∑ x ∈ K, (exc S x + deg2 x) = a + 2 * b := by
        rw [Finset.sum_add_distrib, ha_sum, hdeg_sum]
      rw [hK_eq, Finset.sum_insert hs_not, Finset.sum_pair hy12] at hs1
      linarith only [hs1]
    have ha_cases : a = 1 ∨ a = 3 := by omega
    rcases ha_cases with ha1 | ha3
    · have hb2 : b = 2 := by omega
      have hdeg_s_le : deg2 s ≤ 1 := by omega
      have hdeg_y1_le : deg2 y1 ≤ 2 := by have := hdeg_le y1 hy1K; omega
      have hdeg_y2_le : deg2 y2 ≤ 2 := by have := hdeg_le y2 hy2K; omega
      have hdeg_s_pos : deg2 s = 1 := by
        by_contra h0
        have hs0 : deg2 s = 0 := by omega
        have hsub_y : (sphere2 u ∩ V1 S).card ≤ (Finset.powersetCard 2 ({y1, y2} : Finset (Q n))).card := by
          refine Finset.card_le_card_of_injOn (fun v => sphere1 u ∩ closedBall v) ?_ ?_
          · intro v hv
            rw [Finset.mem_coe, mem_inter, mem_V1] at hv
            rw [Finset.mem_coe, Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro x hx
              have hxK := l1_hv_mem_K hn2 S hS hu hv.1 hv.2 hx
              change x ∈ K at hxK
              rw [hK_eq, mem_insert, mem_insert, mem_singleton] at hxK
              rcases hxK with hxs | rfl | rfl
              · exfalso
                rw [hxs] at hx
                have hv_in : v ∈ sphere1 s ∩ (sphere2 u ∩ V1 S) := by
                  refine mem_inter.mpr ⟨?_, mem_inter.mpr ⟨hv.1, mem_V1.mpr hv.2⟩⟩
                  have hxb := (mem_inter.mp hx).2
                  have hxs' : s ∈ sphere1 u := hK_sub hsK
                  have hne_vs : v ≠ s := fun heq => by subst heq; rw [mem_sphere1] at hxs'; rw [mem_sphere2] at hv; omega
                  rw [mem_closedBall] at hxb
                  rw [mem_sphere1, hamDist_symm]
                  have hne0 : hamDist s v ≠ 0 := fun h0' => hne_vs (hamDist_eq_zero_iff.mp h0').symm
                  omega
                have := Finset.card_pos.mpr ⟨v, hv_in⟩
                change 0 < deg2 s at this
                omega
              · simp
              · simp
            · rcases hamDist_eq_two_iff.mp (mem_sphere2.mp hv.1) with ⟨i, j, hij, rfl⟩
              dsimp only
              rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]
          · exact (injOn_inter_sphere1_closedBall u).mono (fun v hv => (mem_inter.mp hv).1)
        have hpow1 : (Finset.powersetCard 2 ({y1, y2} : Finset (Q n))).card = 1 := by
          rw [Finset.card_powersetCard, Finset.card_pair hy12]; norm_num
        change b ≤ _ at hsub_y
        omega
      have hdeg_sum_val : deg2 s + deg2 y1 + deg2 y2 = 4 := by
        have hs' := hdeg_sum
        rw [hK_eq, Finset.sum_insert hs_not, Finset.sum_pair hy12, hb2] at hs'
        linarith only [hs']
      have h_one_y : (deg2 y1 = 1 ∧ exc S y1 = 1) ∨ (deg2 y2 = 1 ∧ exc S y2 = 1) := by omega
      have h_contr : ∀ y ∈ sphere1 u ∩ Vzeta S, exc S y = 1 → False := by
        intro y hy hy1
        have hy_sp : y ∈ sphere1 u := (mem_inter.mp hy).1
        have hy_Z : y ∈ Vzeta S := (mem_inter.mp hy).2
        have hy_notS : y ∉ S := (mem_Vzeta.mp hy_Z).1
        have hu_in_yS : u ∈ closedBall y ∩ S := mem_inter.mpr
          ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hy_sp; rw [hamDist_symm]; omega), huS⟩
        have hyS_card : (closedBall y ∩ S).card = 2 := by
          have := card_inter_S_eq S hS y; omega
        have hpos_erase : 0 < ((closedBall y ∩ S).erase u).card := by
          rw [Finset.card_erase_of_mem hu_in_yS, hyS_card]; omega
        rcases Finset.card_pos.mp hpos_erase with ⟨t, ht⟩
        rw [Finset.mem_erase, mem_inter] at ht
        have htu : t ≠ u := ht.1
        have hty : t ∈ closedBall y := ht.2.1
        have htS : t ∈ S := ht.2.2
        have hty_ne : t ≠ y := fun h => by subst h; exact hy_notS htS
        have ht_sp2 : t ∈ sphere2 u := by
          have hvu := closedBall_subset_closedBall_union_sphere2 u y hy_sp hty
          rw [mem_union] at hvu
          rcases hvu with h1 | h2
          · exfalso
            have h12 := closedBall_inter_closedBall_sphere1 u y hy_sp
            have hmem : t ∈ closedBall y ∩ closedBall u := mem_inter.mpr ⟨hty, h1⟩
            rw [h12, mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl <;> contradiction
          · exact h2
        rcases hamDist_eq_two_iff.mp (mem_sphere2.mp ht_sp2) with ⟨i, j, hij, rfl⟩
        have hy_in_t : y ∈ sphere1 u ∩ closedBall (flip (flip u i) j) :=
          mem_inter.mpr ⟨hy_sp, mem_closedBall_symm.mp hty⟩
        rw [inter_sphere1_closedBall_sphere2 u hij, mem_insert, mem_singleton] at hy_in_t
        let w := if y = flip u i then flip u j else flip u i
        have hwy : w ≠ y := by
          dsimp only [w]; split_ifs with h
          · rw [h]; exact fun heq => hij (flip_inj_idx u heq).symm
          · exact fun heq => h heq.symm
        have hw_sp1 : w ∈ sphere1 u := by
          dsimp only [w]; split_ifs <;> exact mem_sphere1.mpr (hamDist_flip_self u _)
        have hw_t : flip (flip u i) j ∈ closedBall w := by
          dsimp only [w]; split_ifs
          · rw [mem_closedBall, flip_comm, hamDist_flip_self]
          · rw [mem_closedBall, hamDist_flip_self]
        have hw_u : u ∈ closedBall w := mem_closedBall.mpr (by have := mem_sphere1.mp hw_sp1; rw [hamDist_symm]; omega)
        have hsub_wS : {u, flip (flip u i) j} ⊆ closedBall w ∩ S := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hw_u, huS⟩
          · exact mem_inter.mpr ⟨hw_t, htS⟩
        have hwS2 : 2 ≤ (closedBall w ∩ S).card := by
          have := Finset.card_le_card hsub_wS
          rw [Finset.card_pair htu.symm] at this
          exact this
        have hw_exc : exc S w = 1 := by
          have hc := card_inter_S_eq S hS w
          have hle := hle1 w (by rw [mem_sphere1] at hw_sp1; omega)
          omega
        have hpair : {y, w} ⊆ sphere1 u ∩ V1 S := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hy_sp, mem_V1.mpr hy1⟩
          · exact mem_inter.mpr ⟨hw_sp1, mem_V1.mpr hw_exc⟩
        have ha2 := Finset.card_le_card hpair
        rw [Finset.card_pair hwy.symm] at ha2
        change 2 ≤ a at ha2
        omega
      rcases h_one_y with ⟨_, hy1e⟩ | ⟨_, hy2e⟩
      · exact h_contr y1 (by rw [hy]; exact mem_insert_self y1 {y2}) hy1e
      · exact h_contr y2 (by rw [hy]; exact mem_insert_of_mem (mem_singleton_self y2)) hy2e
    · have hb3 : b = 3 := by omega
      have hdeg_s_le : deg2 s ≤ 2 := by have := hdeg_le s hsK; omega
      have hdeg_y1_le : deg2 y1 ≤ 2 := by have := hdeg_le y1 hy1K; omega
      have hdeg_y2_le : deg2 y2 ≤ 2 := by have := hdeg_le y2 hy2K; omega
      have he_y1 : exc S y1 ≤ 1 := hle1 y1 (by have := mem_sphere1.mp (hK_sub hy1K); omega)
      have he_y2 : exc S y2 ≤ 1 := hle1 y2 (by have := mem_sphere1.mp (hK_sub hy2K); omega)
      have he_s : exc S s ≤ 1 := hle1 s (by have := mem_sphere1.mp (hK_sub hsK); omega)
      have he_sum : exc S s + exc S y1 + exc S y2 = 3 := by
        rw [ha_sum, hK_eq, Finset.sum_insert hs_not, Finset.sum_pair hy12, ← add_assoc] at ha3
        exact ha3
      have hdeg_sum_val : deg2 s + deg2 y1 + deg2 y2 = 6 := by
        have hs' := hdeg_sum
        rw [hK_eq, Finset.sum_insert hs_not, Finset.sum_pair hy12, ← add_assoc, hb3] at hs'
        exact hs'
      have hy1_1 : exc S y1 = 1 := by linarith only [he_s, he_y1, he_y2, he_sum]
      have dy1_2 : deg2 y1 = 2 := by linarith only [hdeg_s_le, hdeg_y1_le, hdeg_y2_le, hdeg_sum_val]
      have heven := hc_y1.1
      rw [hy1_1, dy1_2] at heven
      norm_num at heven

private lemma lemma1_not_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hno : ∀ v : Q n, hamDist v u ≤ 2 → v ∉ V2 S) (hle2 : (closedBall u ∩ Vzeta S).card ≤ 2)
    (huS : u ∉ S) : False := by
  have hle1 : ∀ v : Q n, hamDist v u ≤ 2 → exc S v ≤ 1 := fun v hv => by
    by_contra hgt; exact hno v hv (mem_V2.mpr (by omega))
  let K := l1K S u
  let a := (sphere1 u ∩ V1 S).card
  let b := (sphere2 u ∩ V1 S).card
  let deg2 := l1Deg2 S u
  have hK_sub := l1K_subset S u
  have ha_sum : a = ∑ x ∈ K, exc S x := l1_ha_sum hn2 S hS hu hle1
  have hab_mod3 : (a + b) % 3 = 0 := l1_hab_mod3 hn3 S hS u hle1
  have hb_le : b ≤ K.card.choose 2 := l1_hb_le hn2 S hS hu
  have hdeg_sum : ∑ x ∈ K, deg2 x = 2 * b := l1_hdeg_sum hn2 S hS hu
  have hdeg_le : ∀ x ∈ K, deg2 x ≤ K.card - 1 := fun x hx => l1_hdeg_le hn2 S hS hu hx
  have hK_cond : ∀ x ∈ K,
      (x ∈ S → (exc S x + deg2 x) % 2 = 1 ∧ 1 ≤ exc S x + deg2 x) ∧
      (x ∈ Vzeta S → (exc S x + deg2 x) % 2 = 0 ∧ 2 ≤ exc S x + deg2 x) :=
    fun x hx => l1_hK_cond hn2 S hS hu hle1 hx
  have hu_excN : excN S u = 1 + a := l1_hu_excN S hu hle1
  have hspS : (sphere1 u ∩ S).card = 2 := by
    have hcb_S : closedBall u ∩ S = sphere1 u ∩ S := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; exact absurd ht huS; exact ⟨hx, ht⟩
      · rintro ⟨hx, ht⟩; exact ⟨Or.inr hx, ht⟩
    have hc := card_inter_S_eq S hS u
    rw [hcb_S, mem_V1.mp hu] at hc
    omega
  rcases Finset.card_eq_two.mp hspS with ⟨s1, s2, hs12, hs_eq⟩
  have hs1_sp : s1 ∈ sphere1 u := (mem_inter.mp (hs_eq ▸ mem_insert_self s1 {s2})).1
  have hs2_sp : s2 ∈ sphere1 u := (mem_inter.mp (hs_eq ▸ mem_insert_of_mem (mem_singleton_self s2))).1
  have hs1_S : s1 ∈ S := (mem_inter.mp (hs_eq ▸ mem_insert_self s1 {s2})).2
  have hs2_S : s2 ∈ S := (mem_inter.mp (hs_eq ▸ mem_insert_of_mem (mem_singleton_self s2))).2
  rcases hamDist_eq_one_iff.mp (mem_sphere1.mp hs1_sp) with ⟨i1, rfl⟩
  rcases hamDist_eq_one_iff.mp (mem_sphere1.mp hs2_sp) with ⟨i2, rfl⟩
  have hi12 : i1 ≠ i2 := fun h => hs12 (by rw [h])
  let v12 := flip (flip u i1) i2
  have hv12_sp2 : v12 ∈ sphere2 u := mem_sphere2.mpr (hamDist_eq_two_iff.mpr ⟨i1, i2, hi12, rfl⟩)
  have hv12_s1 : flip u i1 ∈ closedBall v12 := mem_closedBall.mpr (by
    rw [hamDist_symm, hamDist_flip_self])
  have hv12_s2 : flip u i2 ∈ closedBall v12 := mem_closedBall.mpr (by
    dsimp only [v12]; rw [flip_comm, hamDist_symm, hamDist_flip_self])
  have hv12_exc : exc S v12 = 1 := by
    have hsub : {flip u i1, flip u i2} ⊆ closedBall v12 ∩ S := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [mem_inter]; exact ⟨hv12_s1, hs1_S⟩
      · rw [mem_inter]; exact ⟨hv12_s2, hs2_S⟩
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair hs12] at hc2
    have hle := hle1 v12 (by rw [mem_sphere2] at hv12_sp2; omega)
    have hc := card_inter_S_eq S hS v12
    omega
  have hv12_V1 : v12 ∈ sphere2 u ∩ V1 S := mem_inter.mpr ⟨hv12_sp2, mem_V1.mpr hv12_exc⟩
  have hb_pos : 1 ≤ b := Finset.card_pos.mpr ⟨v12, hv12_V1⟩
  have hdeg_s1_pos : 1 ≤ deg2 (flip u i1) := by
    refine Finset.card_pos.mpr ⟨v12, mem_inter.mpr ⟨?_, hv12_V1⟩⟩
    rw [mem_sphere1]
    exact hamDist_flip_self (flip u i1) i2
  have hdeg_s2_pos : 1 ≤ deg2 (flip u i2) := by
    refine Finset.card_pos.mpr ⟨v12, mem_inter.mpr ⟨?_, hv12_V1⟩⟩
    rw [mem_sphere1]
    dsimp only [v12]; rw [flip_comm]; exact hamDist_flip_self (flip u i2) i1
  by_cases huZ : u ∈ Vzeta S
  · have huZ' := mem_Vzeta.mp huZ
    have hu_odd := excN_mod2 hn2 S hS u
    rw [if_neg huS, hu_excN] at hu_odd
    have ha_even : 2 ≤ a ∧ a % 2 = 0 := by omega
    have hspZ : (sphere1 u ∩ Vzeta S).card ≤ 1 := by
      have hsub : insert u (sphere1 u ∩ Vzeta S) ⊆ closedBall u ∩ Vzeta S := by
        intro x hx; rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), huZ⟩
        · rw [mem_inter] at hx; exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega), hx.2⟩
      have hnot : u ∉ sphere1 u ∩ Vzeta S := fun h => by
        have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega
    have hK_le : K.card ≤ 3 := by
      dsimp only [K, l1K]
      have := Finset.card_union_le (sphere1 u ∩ S) (sphere1 u ∩ Vzeta S)
      omega
    have ha_le : a ≤ K.card := by
      have hsub : sphere1 u ∩ V1 S ⊆ K := by
        intro x hx; rw [mem_inter, mem_V1] at hx
        by_contra hnot; have := l1_hx_exc0 hn2 S hS hu hx.1 hnot; omega
      exact Finset.card_le_card hsub
    have ha2 : a = 2 := by omega
    have hb_le3 : b ≤ 3 := le_trans hb_le (by
      have hKc : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
      rcases hKc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3])
    have hb1 : b = 1 := by omega
    by_cases hZ0 : (sphere1 u ∩ Vzeta S).card = 0
    · have hK_eq : K = {flip u i1, flip u i2} := by
        dsimp only [K, l1K]; rw [hs_eq, Finset.card_eq_zero.mp hZ0, Finset.union_empty]
      have hK2 : K.card = 2 := by rw [hK_eq, Finset.card_pair hs12]
      have hs1_K : flip u i1 ∈ K := by rw [hK_eq]; exact mem_insert_self _ _
      have hs2_K : flip u i2 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_singleton_self _)
      have hdeg1 := hdeg_le (flip u i1) hs1_K
      have hdeg2 := hdeg_le (flip u i2) hs2_K
      have he_s1 : exc S (flip u i1) = 1 := by
        have := ha_sum
        rw [hK_eq, Finset.sum_pair hs12] at this
        have hle_a := hle1 (flip u i1) (by rw [mem_sphere1] at hs1_sp; omega)
        have hle_b := hle1 (flip u i2) (by rw [mem_sphere1] at hs2_sp; omega)
        omega
      have hc_s1 := (hK_cond (flip u i1) hs1_K).1 hs1_S
      omega
    · have hspZ1 : (sphere1 u ∩ Vzeta S).card = 1 := by omega
      rcases Finset.card_eq_one.mp hspZ1 with ⟨y, hy⟩
      have hy_mem : y ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
      have hys1 : y ≠ flip u i1 := fun h => by subst h; exact (mem_Vzeta.mp hy_mem).1 hs1_S
      have hys2 : y ≠ flip u i2 := fun h => by subst h; exact (mem_Vzeta.mp hy_mem).1 hs2_S
      have hK_eq : K = {y, flip u i1, flip u i2} := by
        dsimp only [K, l1K]; rw [hs_eq, hy]; ext x
        simp only [mem_union, mem_insert, mem_singleton, or_comm]
      have hy_not : y ∉ ({flip u i1, flip u i2} : Finset (Q n)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hys1, hys2⟩
      have hsum_deg : deg2 y + deg2 (flip u i1) + deg2 (flip u i2) = 2 := by
        have := hdeg_sum
        rw [hK_eq, Finset.sum_insert hy_not, Finset.sum_pair hs12] at this
        omega
      have hyK : y ∈ K := by rw [hK_eq]; exact mem_insert_self _ _
      have hc_y := (hK_cond y hyK).2 hy_mem
      have hy_le := hle1 y (by have := mem_sphere1.mp (hK_sub hyK); omega)
      omega
  · have hu_A1 : u ∈ A1 S := by
      have hun := univ_sdiff_S_eq_A1_union_Vzeta hn2 S hS
      have hmem : u ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ u, huS⟩
      rw [hun, mem_union] at hmem
      exact hmem.resolve_right huZ
    have ha0 : a = 0 := by
      have := (mem_A1.mp hu_A1).2
      omega
    have hK_exc0 : ∀ x ∈ K, exc S x = 0 := by
      intro x hx
      have h0 : ∑ y ∈ K, exc S y = 0 := ha_sum.symm.trans ha0
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun y _ => Nat.zero_le (exc S y)) hx).trans h0.le)
    have hspZ : (sphere1 u ∩ Vzeta S).card ≤ 2 := by
      have hsub : sphere1 u ∩ Vzeta S ⊆ closedBall u ∩ Vzeta S := by
        intro x hx; rw [mem_inter] at hx
        rw [mem_inter]; exact ⟨mem_closedBall.mpr (by have := mem_sphere1.mp hx.1; omega), hx.2⟩
      exact (Finset.card_le_card hsub).trans hle2
    have hspZ_cases : (sphere1 u ∩ Vzeta S).card = 0 ∨ (sphere1 u ∩ Vzeta S).card = 1 ∨
        (sphere1 u ∩ Vzeta S).card = 2 := by omega
    rcases hspZ_cases with hZ0 | hZ1 | hZ2
    · have hK_eq : K = {flip u i1, flip u i2} := by
        dsimp only [K, l1K]; rw [hs_eq, Finset.card_eq_zero.mp hZ0, Finset.union_empty]
      have hK2 : K.card = 2 := by rw [hK_eq, Finset.card_pair hs12]
      have hb1 : b ≤ 1 := by simpa [hK2] using hb_le
      omega
    · rcases Finset.card_eq_one.mp hZ1 with ⟨y, hy⟩
      have hy_mem : y ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
      have hys1 : y ≠ flip u i1 := fun h => by subst h; exact (mem_Vzeta.mp hy_mem).1 hs1_S
      have hys2 : y ≠ flip u i2 := fun h => by subst h; exact (mem_Vzeta.mp hy_mem).1 hs2_S
      have hK_eq : K = {y, flip u i1, flip u i2} := by
        dsimp only [K, l1K]; rw [hs_eq, hy]; ext x
        simp only [mem_union, mem_insert, mem_singleton, or_comm]
      have hy_not : y ∉ ({flip u i1, flip u i2} : Finset (Q n)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hys1, hys2⟩
      have hK3 : K.card = 3 := by
        rw [hK_eq, Finset.card_insert_of_notMem hy_not, Finset.card_pair hs12]
      have hb3 : b ≤ 3 := by simpa [hK3] using hb_le
      have hb_eq3 : b = 3 := by omega
      have hy_K : y ∈ K := by rw [hK_eq]; exact mem_insert_self _ _
      have hs1_K : flip u i1 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_self _ _)
      have hs2_K : flip u i2 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have h1 := (hK_cond (flip u i1) hs1_K).1 hs1_S
      have h2 := (hK_cond (flip u i2) hs2_K).1 hs2_S
      have h3 := (hK_cond y hy_K).2 hy_mem
      rw [hK_exc0 _ hs1_K] at h1
      rw [hK_exc0 _ hs2_K] at h2
      rw [hK_exc0 _ hy_K] at h3
      have hd1 := hdeg_le (flip u i1) hs1_K
      have hd2 := hdeg_le (flip u i2) hs2_K
      have hd3 := hdeg_le y hy_K
      have hsum_deg : deg2 y + deg2 (flip u i1) + deg2 (flip u i2) = 6 := by
        have := hdeg_sum
        rw [hK_eq, Finset.sum_insert hy_not, Finset.sum_pair hs12] at this
        omega
      omega
    · rcases Finset.card_eq_two.mp hZ2 with ⟨y1, y2, hy12, hy⟩
      have hy1_mem : y1 ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_insert_self y1 {y2})).2
      have hy2_mem : y2 ∈ Vzeta S := (mem_inter.mp (hy ▸ mem_insert_of_mem (mem_singleton_self y2))).2
      have hy1s1 : y1 ≠ flip u i1 := fun h => by subst h; exact (mem_Vzeta.mp hy1_mem).1 hs1_S
      have hy1s2 : y1 ≠ flip u i2 := fun h => by subst h; exact (mem_Vzeta.mp hy1_mem).1 hs2_S
      have hy2s1 : y2 ≠ flip u i1 := fun h => by subst h; exact (mem_Vzeta.mp hy2_mem).1 hs1_S
      have hy2s2 : y2 ≠ flip u i2 := fun h => by subst h; exact (mem_Vzeta.mp hy2_mem).1 hs2_S
      have hK_eq : K = {y1, y2, flip u i1, flip u i2} := by
        dsimp only [K, l1K]; rw [hs_eq, hy]; ext x
        simp only [mem_union, mem_insert, mem_singleton, or_comm, or_left_comm]
      have hy1_not : y1 ∉ ({y2, flip u i1, flip u i2} : Finset (Q n)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hy12, hy1s1, hy1s2⟩
      have hy2_not : y2 ∉ ({flip u i1, flip u i2} : Finset (Q n)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hy2s1, hy2s2⟩
      have hK4 : K.card = 4 := by
        rw [hK_eq, Finset.card_insert_of_notMem hy1_not,
          Finset.card_insert_of_notMem hy2_not, Finset.card_pair hs12]
      have hb6 : b ≤ 6 := by
        have h42 : (4 : ℕ).choose 2 = 6 := by decide
        rw [hK4, h42] at hb_le
        exact hb_le
      have hy1_K : y1 ∈ K := by rw [hK_eq]; exact mem_insert_self _ _
      have hy2_K : y2 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_self _ _)
      have hs1_K : flip u i1 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      have hs2_K : flip u i2 ∈ K := by rw [hK_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hc1 := (hK_cond y1 hy1_K).2 hy1_mem
      have hc2 := (hK_cond y2 hy2_K).2 hy2_mem
      have hc3 := (hK_cond (flip u i1) hs1_K).1 hs1_S
      have hc4 := (hK_cond (flip u i2) hs2_K).1 hs2_S
      rw [hK_exc0 _ hy1_K] at hc1
      rw [hK_exc0 _ hy2_K] at hc2
      rw [hK_exc0 _ hs1_K] at hc3
      rw [hK_exc0 _ hs2_K] at hc4
      have hd1 := hdeg_le y1 hy1_K
      have hd2 := hdeg_le y2 hy2_K
      have hd3 := hdeg_le (flip u i1) hs1_K
      have hd4 := hdeg_le (flip u i2) hs2_K
      have hsum_deg : deg2 y1 + deg2 y2 + deg2 (flip u i1) + deg2 (flip u i2) = 2 * b := by
        have := hdeg_sum
        rw [hK_eq, Finset.sum_insert hy1_not, Finset.sum_insert hy2_not, Finset.sum_pair hs12] at this
        omega
      have hb_eq3 : b = 3 := by omega
      have hd3_1 : deg2 (flip u i1) = 1 := by omega
      have hd4_1 : deg2 (flip u i2) = 1 := by omega
      have h_erase_le : ((sphere2 u ∩ V1 S).erase v12).card ≤
          (Finset.powersetCard 2 ({y1, y2} : Finset (Q n))).card := by
        refine Finset.card_le_card_of_injOn (fun v => sphere1 u ∩ closedBall v) ?_ ?_
        · intro v hv
          rw [Finset.mem_coe, Finset.mem_erase, mem_inter, mem_V1] at hv
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro x hx
            have hxK := l1_hv_mem_K hn2 S hS hu hv.2.1 hv.2.2 hx
            change x ∈ K at hxK
            rw [hK_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hxK
            rcases hxK with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exfalso
              have h_uniq1 : sphere1 (flip u i1) ∩ (sphere2 u ∩ V1 S) = {v12} := by
                refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨?_, hv12_V1⟩, ?_⟩
                · rw [mem_sphere1]; exact hamDist_flip_self (flip u i1) i2
                · intro z hz
                  by_contra hne
                  have hpair : {v12, z} ⊆ sphere1 (flip u i1) ∩ (sphere2 u ∩ V1 S) := by
                    intro q hq; rw [mem_insert, mem_singleton] at hq
                    rcases hq with rfl | rfl
                    · exact mem_inter.mpr ⟨mem_sphere1.mpr (hamDist_flip_self _ _), hv12_V1⟩
                    · exact hz
                  have hle2' := Finset.card_le_card hpair
                  rw [Finset.card_pair (Ne.symm hne)] at hle2'
                  change 2 ≤ deg2 (flip u i1) at hle2'
                  omega
              have hv_in1 : v ∈ sphere1 (flip u i1) ∩ (sphere2 u ∩ V1 S) := by
                refine mem_inter.mpr ⟨?_, mem_inter.mpr ⟨hv.2.1, mem_V1.mpr hv.2.2⟩⟩
                have hxb := (mem_inter.mp hx).2
                have hne_vs : v ≠ flip u i1 := fun heq => by
                  subst heq; rw [mem_sphere1] at hs1_sp; rw [mem_sphere2] at hv; omega
                rw [mem_closedBall] at hxb
                rw [mem_sphere1, hamDist_symm]
                have hne0 : hamDist (flip u i1) v ≠ 0 := fun h0' => hne_vs (hamDist_eq_zero_iff.mp h0').symm
                omega
              rw [h_uniq1, mem_singleton] at hv_in1
              exact hv.1 hv_in1
            · exfalso
              have h_uniq2 : sphere1 (flip u i2) ∩ (sphere2 u ∩ V1 S) = {v12} := by
                refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨?_, hv12_V1⟩, ?_⟩
                · rw [mem_sphere1]; dsimp only [v12]; rw [flip_comm]; exact hamDist_flip_self (flip u i2) i1
                · intro z hz
                  by_contra hne
                  have hpair : {v12, z} ⊆ sphere1 (flip u i2) ∩ (sphere2 u ∩ V1 S) := by
                    intro q hq; rw [mem_insert, mem_singleton] at hq
                    rcases hq with rfl | rfl
                    · exact mem_inter.mpr ⟨mem_sphere1.mpr (by dsimp only [v12]; rw [flip_comm]; exact hamDist_flip_self _ _), hv12_V1⟩
                    · exact hz
                  have hle2' := Finset.card_le_card hpair
                  rw [Finset.card_pair (Ne.symm hne)] at hle2'
                  change 2 ≤ deg2 (flip u i2) at hle2'
                  omega
              have hv_in2 : v ∈ sphere1 (flip u i2) ∩ (sphere2 u ∩ V1 S) := by
                refine mem_inter.mpr ⟨?_, mem_inter.mpr ⟨hv.2.1, mem_V1.mpr hv.2.2⟩⟩
                have hxb := (mem_inter.mp hx).2
                have hne_vs : v ≠ flip u i2 := fun heq => by
                  subst heq; rw [mem_sphere1] at hs2_sp; rw [mem_sphere2] at hv; omega
                rw [mem_closedBall] at hxb
                rw [mem_sphere1, hamDist_symm]
                have hne0 : hamDist (flip u i2) v ≠ 0 := fun h0' => hne_vs (hamDist_eq_zero_iff.mp h0').symm
                omega
              rw [h_uniq2, mem_singleton] at hv_in2
              exact hv.1 hv_in2
          · rcases hamDist_eq_two_iff.mp (mem_sphere2.mp hv.2.1) with ⟨i, j, hij, rfl⟩
            dsimp only
            rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]
        · exact (injOn_inter_sphere1_closedBall u).mono (fun v hv => by
            rw [Finset.mem_coe, Finset.mem_erase, mem_inter] at hv; exact hv.2.1)
      have hpow1 : (Finset.powersetCard 2 ({y1, y2} : Finset (Q n))).card = 1 := by
        rw [Finset.card_powersetCard, Finset.card_pair hy12]; norm_num
      rw [Finset.card_erase_of_mem hv12_V1, hpow1] at h_erase_le
      change b - 1 ≤ 1 at h_erase_le
      omega

lemma def3_eq_zero_of_no_V2_ball2 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hno : ∀ v : Q n, hamDist v u ≤ 2 → v ∉ V2 S) :
    3 ≤ (closedBall u ∩ Vzeta S).card := by
  by_contra hlt
  have hle2 : (closedBall u ∩ Vzeta S).card ≤ 2 := by omega
  by_cases huS : u ∈ S
  · exact lemma1_in_S hn2 hn3 S hS hu hno hle2 huS
  · exact lemma1_not_S hn2 hn3 S hS hu hno hle2 huS

lemma def3_eq_zero_of_no_V2 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1 S)
    (hno : ∀ v : Q n, hamDist v u ≤ 2 → v ∉ V2 S) :
    def3 S u = 0 := by
  have h3 := def3_eq_zero_of_no_V2_ball2 hn2 hn3 S hS hu hno
  rw [r2_add_r0] at h3
  rw [def3]
  omega

-- Part 5: Local charging around V2 and final theorem

lemma closedBall_inter_S_card_sub {n : ℕ} (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    (sphere1 w ∩ S).card = if w ∈ S then exc S w else exc S w + 1 := by
  have hc := card_inter_S_eq S hS w
  by_cases hw : w ∈ S
  · rw [if_pos hw]
    have hcb : closedBall w ∩ S = insert w (sphere1 w ∩ S) := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; left; rfl; right; exact ⟨hx, ht⟩
      · rintro (rfl | ⟨hx, ht⟩); exact ⟨Or.inl rfl, hw⟩; exact ⟨Or.inr hx, ht⟩
    have hnot : w ∉ sphere1 w ∩ S := fun h => by
      have h1 := (mem_inter.mp h).1; rw [mem_sphere1, hamDist_self] at h1; omega
    rw [hcb, Finset.card_insert_of_notMem hnot] at hc
    omega
  · rw [if_neg hw]
    have hcb : closedBall w ∩ S = sphere1 w ∩ S := by
      ext x; simp only [closedBall, mem_inter, mem_insert]; constructor
      · rintro ⟨rfl | hx, ht⟩; exact absurd ht hw; exact ⟨hx, ht⟩
      · rintro ⟨hx, ht⟩; exact ⟨Or.inr hx, ht⟩
    rw [hcb] at hc
    exact hc

lemma sphere1_sdiff_S_card {n : ℕ} (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    (sphere1 w \ S).card = n - (if w ∈ S then exc S w else exc S w + 1) := by
  have hc := closedBall_inter_S_card_sub S hS w
  have hpart : (sphere1 w \ S).card + (sphere1 w ∩ S).card = n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (sphere1 w) S),
      Finset.sdiff_union_inter, card_sphere1]
  omega

noncomputable def ownerZ {n : ℕ} (S : Finset (Q n)) (y : Q n) : Q n :=
  if h : y ∈ Vzeta2 S then
    if y ∈ V2 S then y else Classical.choose (mem_Vzeta2.mp h).2
  else y

lemma ownerZ_mem_V2 {n : ℕ} {S : Finset (Q n)} {y : Q n} (hy : y ∈ Vzeta2 S) :
    ownerZ S y ∈ V2 S := by
  rw [ownerZ, dif_pos hy]
  split_ifs with h2
  · exact h2
  · exact (Classical.choose_spec (mem_Vzeta2.mp hy).2).2

lemma ownerZ_mem_closedBall {n : ℕ} {S : Finset (Q n)} {y : Q n} (hy : y ∈ Vzeta2 S) :
    y ∈ closedBall (ownerZ S y) := by
  rw [ownerZ, dif_pos hy]
  split_ifs with h2
  · exact mem_closedBall.mpr (by rw [hamDist_self]; omega)
  · exact mem_closedBall_symm.mp (Classical.choose_spec (mem_Vzeta2.mp hy).2).1

lemma ownerZ_mem_sphere1_of_ne {n : ℕ} {S : Finset (Q n)} {y : Q n} (hy : y ∈ Vzeta2 S)
    (hne : y ≠ ownerZ S y) : y ∈ sphere1 (ownerZ S y) := by
  have hb := mem_closedBall.mp (ownerZ_mem_closedBall hy)
  have hne0 : hamDist y (ownerZ S y) ≠ 0 := fun h0 => hne (hamDist_eq_zero_iff.mp h0)
  exact mem_sphere1.mpr (by omega)

noncomputable def Yw {n : ℕ} (S : Finset (Q n)) (w : Q n) : Finset (Q n) :=
  (Vzeta2 S).filter (fun y => ownerZ S y = w)

lemma sum_card_Yw_eq {n : ℕ} (S : Finset (Q n)) :
    ∑ w ∈ V2 S, (Yw S w).card = (Vzeta2 S).card := by
  have hmaps : ∀ y ∈ Vzeta2 S, ownerZ S y ∈ V2 S := fun _ hy => ownerZ_mem_V2 hy
  simpa [Yw] using (Finset.card_eq_sum_card_fiberwise (f := ownerZ S) hmaps).symm

lemma bound_Yw {n : ℕ} (S : Finset (Q n)) (hS : OMA.S_arxiv_2203_16901.IsDominating n S)
    {w : Q n} (hw : w ∈ V2 S) :
    (Yw S w).card ≤ n - exc S w := by
  have hs := closedBall_inter_S_card_sub S hS w
  have hs_le : (sphere1 w ∩ S).card ≤ n := by
    simpa [card_sphere1] using Finset.card_le_card (Finset.inter_subset_left (s₁ := sphere1 w) (s₂ := S))
  have hsd := sphere1_sdiff_S_card S hS w
  by_cases hwS : w ∈ S
  · have hsub : Yw S w ⊆ sphere1 w \ S := by
      intro y hy
      rw [Yw, mem_filter] at hy
      have hyZ := (mem_Vzeta2.mp hy.1).1
      have hy_notS : y ∉ S := (mem_Vzeta.mp hyZ).1
      have hne : y ≠ w := fun heq => by subst heq; exact hy_notS hwS
      have hsp := ownerZ_mem_sphere1_of_ne hy.1 (hy.2 ▸ hne)
      rw [hy.2] at hsp
      exact mem_sdiff.mpr ⟨hsp, hy_notS⟩
    rw [if_pos hwS] at hsd
    exact (Finset.card_le_card hsub).trans hsd.le
  · have hsub : Yw S w ⊆ insert w (sphere1 w \ S) := by
      intro y hy
      rw [Yw, mem_filter] at hy
      have hyZ := (mem_Vzeta2.mp hy.1).1
      have hy_notS : y ∉ S := (mem_Vzeta.mp hyZ).1
      rw [mem_insert]
      by_cases hne : y = w
      · left; exact hne
      · right
        have hsp := ownerZ_mem_sphere1_of_ne hy.1 (hy.2 ▸ hne)
        rw [hy.2] at hsp
        exact mem_sdiff.mpr ⟨hsp, hy_notS⟩
    rw [if_neg hwS] at hs hsd
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

def V1Pos {n : ℕ} (S : Finset (Q n)) : Finset (Q n) :=
  (V1 S).filter (fun u => 0 < def3 S u)

lemma r2_le_one_of_pos_def3 {n : ℕ} {S : Finset (Q n)} {u : Q n} (h : 0 < def3 S u) :
    r2 S u ≤ 1 := by
  rw [def3] at h
  omega

lemma exists_V2_of_pos_def3 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1Pos S) :
    ∃ w : Q n, hamDist w u ≤ 2 ∧ w ∈ V2 S := by
  rw [V1Pos, mem_filter] at hu
  by_contra hno
  push Not at hno
  have h0 := def3_eq_zero_of_no_V2 hn2 hn3 S hS hu.1 hno
  omega

lemma Vzeta2_nonempty_of_r2_eq_one {n : ℕ} {S : Finset (Q n)} {u : Q n} (hr : r2 S u = 1) :
    (closedBall u ∩ Vzeta2 S).Nonempty :=
  Finset.card_pos.mp (by rw [← r2, hr]; omega)

noncomputable def ownerU {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (u : Q n) : Q n :=
  if hu : u ∈ V1Pos S then
    if hc1 : ∃ w ∈ closedBall u, w ∈ V2 S then Classical.choose hc1
    else if hr2 : r2 S u = 1 then
      ownerZ S (Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2))
    else Classical.choose (exists_V2_of_pos_def3 hn2 hn3 S hS hu)
  else u

lemma ownerU_mem_V2 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u : Q n} (hu : u ∈ V1Pos S) :
    ownerU hn2 hn3 S hS u ∈ V2 S := by
  rw [ownerU, dif_pos hu]
  split_ifs with hc1 hr2
  · exact (Classical.choose_spec hc1).2
  · have hy := (mem_inter.mp (Classical.choose_spec (Vzeta2_nonempty_of_r2_eq_one hr2))).2
    exact ownerZ_mem_V2 hy
  · exact (Classical.choose_spec (exists_V2_of_pos_def3 hn2 hn3 S hS hu)).2

noncomputable def Uw {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) : Finset (Q n) :=
  (V1Pos S).filter (fun u => ownerU hn2 hn3 S hS u = w)

lemma sum_Uw_def3_eq {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    ∑ w ∈ V2 S, ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u = ∑ u ∈ V1 S, def3 S u := by
  have hmaps : ∀ u ∈ V1Pos S, ownerU hn2 hn3 S hS u ∈ V2 S :=
    fun _ hu => ownerU_mem_V2 hn2 hn3 S hS hu
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun u => def3 S u)
  have hcongr : ∑ w ∈ V2 S, ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u =
      ∑ u ∈ V1Pos S, def3 S u := by
    simpa [Uw] using hfib
  rw [hcongr, V1Pos, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hpos : 0 < def3 S u
  · simp [hpos]
  · have hge : 0 ≤ def3 S u := by rw [def3]; omega
    have h0 : def3 S u = 0 := by omega
    simp [h0]

lemma def3_nonneg {n : ℕ} (S : Finset (Q n)) (u : Q n) : 0 ≤ def3 S u := by
  rw [def3]; omega

lemma R1_of_ownerU {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ∃ w' ∈ closedBall u, w' ∈ V2 S) :
    u ∈ sphere1 w := by
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have how : ownerU hn2 hn3 S hS u = Classical.choose hc1 := by
    rw [ownerU, dif_pos hu.1, dif_pos hc1]
  have hw_ball : w ∈ closedBall u := by rw [← hu.2, how]; exact (Classical.choose_spec hc1).1
  have hw_V2 : w ∈ V2 S := by rw [← hu.2, how]; exact (Classical.choose_spec hc1).2
  have hne : u ≠ w := fun heq => by
    subst heq; have h1 := mem_V1.mp huV1; have h2 := mem_V2.mp hw_V2; omega
  have hb := mem_closedBall.mp hw_ball
  have hne0 : hamDist u w ≠ 0 := fun h0 => hne (hamDist_eq_zero_iff.mp h0)
  rw [hamDist_symm] at hb
  exact mem_sphere1.mpr (by omega)

lemma mem_Vzeta2_of_sphere1_V2_not_S {n : ℕ} (_hn2 : 2 ∣ n) (S : Finset (Q n))
    (_hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (huV1 : u ∈ V1 S) (hwV2 : w ∈ V2 S) (huw : u ∈ sphere1 w) (huS : u ∉ S) :
    u ∈ Vzeta2 S := by
  have hu_ball : w ∈ closedBall u := mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at huw; omega)
  have hu_self : u ∈ closedBall u := mem_closedBall.mpr (by rw [hamDist_self]; omega)
  have hne : u ≠ w := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at huw; omega
  have hsub : {u, w} ⊆ closedBall u := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hsum : exc S u + exc S w ≤ excN S u := by
    have hs := Finset.sum_le_sum_of_subset (f := fun a => exc S a) hsub
    rw [Finset.sum_pair hne] at hs
    exact hs
  have h1 := mem_V1.mp huV1
  have h2 := mem_V2.mp hwV2
  exact mem_Vzeta2.mpr ⟨mem_Vzeta.mpr ⟨huS, by omega⟩, w, hu_ball, hwV2⟩

lemma not_S_V2_Vzeta2 {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w : Q n}
    (hwV2 : w ∈ V2 S) (hwS : w ∉ S) : w ∈ Vzeta2 S := by
  have hw_ball : w ∈ closedBall w := mem_closedBall.mpr (by rw [hamDist_self]; omega)
  have hle : exc S w ≤ excN S w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw_ball
  have hmod := excN_mod2 hn2 S hS w
  rw [if_neg hwS] at hmod
  have h2 := mem_V2.mp hwV2
  exact mem_Vzeta2.mpr ⟨mem_Vzeta.mpr ⟨hwS, by omega⟩, w, hw_ball, hwV2⟩

lemma R1_out_empty_of_not_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ∃ w' ∈ closedBall u, w' ∈ V2 S)
    (hwS : w ∉ S) (huS : u ∉ S) : False := by
  have hsp := R1_of_ownerU hn2 hn3 S hS hu hc1
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have hwV2 : w ∈ V2 S := hu.2 ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have huZ : u ∈ Vzeta2 S := mem_Vzeta2_of_sphere1_V2_not_S hn2 S hS huV1 hwV2 hsp huS
  have hwZ : w ∈ Vzeta2 S := not_S_V2_Vzeta2 hn2 S hS hwV2 hwS
  have hne : u ≠ w := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at hsp; omega
  have hsub : {u, w} ⊆ closedBall u ∩ Vzeta2 S := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), huZ⟩
    · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hsp; omega), hwZ⟩
  have hr2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hr2
  have hpos := (mem_filter.mp hu.1).2
  have hle1 := r2_le_one_of_pos_def3 hpos
  change 2 ≤ r2 S u at hr2
  omega

lemma mem_sphere2_symm {n : ℕ} {u v : Q n} : v ∈ sphere2 u ↔ u ∈ sphere2 v := by
  simp only [mem_sphere2, hamDist_symm]

lemma card_inter_sphere1_closedBall_eq_two {n : ℕ} (u v : Q n) (hv : v ∈ sphere2 u) :
    (sphere1 u ∩ closedBall v).card = 2 := by
  rw [mem_sphere2] at hv
  rcases hamDist_eq_two_iff.mp hv with ⟨i, j, hij, rfl⟩
  rw [inter_sphere1_closedBall_sphere2 u hij, Finset.card_pair (fun h => hij (flip_inj_idx u h))]

lemma sphere1_two_dist_two {n : ℕ} {w u v : Q n} (hu : u ∈ sphere1 w) (hv : v ∈ sphere1 w)
    (hne : u ≠ v) : v ∈ sphere2 u := by
  rw [mem_sphere1] at hu hv
  rcases hamDist_eq_one_iff.mp hu with ⟨i, rfl⟩
  rcases hamDist_eq_one_iff.mp hv with ⟨j, rfl⟩
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  rw [mem_sphere2, hamDist_flip_left, diffSet_flip_right, diffSet_self]
  simp only [notMem_empty, ↓reduceIte, insert_empty_eq]
  have hni : j ∉ ({i} : Finset (Fin n)) := by simp [hij.symm]
  rw [if_neg hni, hamDist_symm, hamDist_flip_self]

lemma mem_Vzeta2_of_not_S_V2_V1 {n : ℕ} (hn2 : 2 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {x w u : Q n}
    (hxS : x ∉ S) (hxw : w ∈ closedBall x) (hw : w ∈ V2 S)
    (hxu : u ∈ closedBall x) (hu : u ∈ V1 S) : x ∈ Vzeta2 S := by
  have hun := univ_sdiff_S_eq_A1_union_Vzeta hn2 S hS
  have hmem : x ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ x, hxS⟩
  rw [hun, mem_union] at hmem
  rcases hmem with hA | hZ
  · exfalso
    have hA1 := mem_A1.mp hA
    have hu1 := mem_V1.mp hu
    have hw2 := mem_V2.mp hw
    have hne : u ≠ w := fun heq => by subst heq; omega
    have hsub : {u, w} ⊆ closedBall x := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun a => exc S a) hsub
    rw [Finset.sum_pair hne] at hsum
    change _ ≤ excN S x at hsum
    omega
  · exact mem_Vzeta2.mpr ⟨hZ, w, hxw, hw⟩

lemma Uw_not_hc1_sphere2 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ¬∃ w' ∈ closedBall u, w' ∈ V2 S) :
    u ∈ sphere2 w := by
  rw [Uw, mem_filter] at hu
  have how : ownerU hn2 hn3 S hS u = w := hu.2
  have hwV2 : w ∈ V2 S := how ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have hw_not_ball : w ∉ closedBall u := fun hb => hc1 ⟨w, hb, hwV2⟩
  rw [mem_closedBall] at hw_not_ball
  have htri : hamDist u w ≤ 2 := by
    by_cases hr2 : r2 S u = 1
    · have how_eq : ownerU hn2 hn3 S hS u =
          ownerZ S (Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)) := by
        rw [ownerU, dif_pos hu.1, dif_neg hc1, dif_pos hr2]
      set y := Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)
      have hy := Classical.choose_spec (Vzeta2_nonempty_of_r2_eq_one hr2)
      rw [mem_inter] at hy
      have hyw : y ∈ closedBall w := by
        rw [← how, how_eq]; exact ownerZ_mem_closedBall hy.2
      have h1 : hamDist u y ≤ 1 := by rw [hamDist_symm]; exact mem_closedBall.mp hy.1
      have h2 := mem_closedBall.mp hyw
      have ht := hamDist_triangle u y w
      omega
    · have how_eq : ownerU hn2 hn3 S hS u =
          Classical.choose (exists_V2_of_pos_def3 hn2 hn3 S hS hu.1) := by
        dsimp only [ownerU]
        rw [dif_pos hu.1, dif_neg hc1, dif_neg hr2]
      have hspec := Classical.choose_spec (exists_V2_of_pos_def3 hn2 hn3 S hS hu.1)
      rw [← how, how_eq]
      rw [hamDist_symm]
      exact hspec.1
  rw [hamDist_symm] at hw_not_ball
  exact mem_sphere2.mpr (by omega)

lemma Uw_not_hc1_in_S_props {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ¬∃ w' ∈ closedBall u, w' ∈ V2 S)
    (huS : u ∈ S) :
    w ∉ S ∧ 1 ≤ r2 S u ∧
      ∃ s ∈ sphere1 w ∩ S, s ∈ sphere1 u ∧ closedBall s ∩ S = {s, u} := by
  have hsp2 := Uw_not_hc1_sphere2 hn2 hn3 S hS hu hc1
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have hpos : 0 < def3 S u := (mem_filter.mp hu.1).2
  have hwV2 : w ∈ V2 S := hu.2 ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have hu_sp2_w : w ∈ sphere2 u := mem_sphere2_symm.mp hsp2
  have hpair_card : (sphere1 u ∩ closedBall w).card = 2 :=
    card_inter_sphere1_closedBall_eq_two u w hu_sp2_w
  have h_no_all_notS : ∃ s ∈ sphere1 u ∩ closedBall w, s ∈ S := by
    by_contra hnone
    push Not at hnone
    have hsub : sphere1 u ∩ closedBall w ⊆ closedBall u ∩ Vzeta2 S := by
      intro x hx
      rw [mem_inter] at hx
      have hxu : x ∈ closedBall u := mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega)
      have hux : u ∈ closedBall x := mem_closedBall_symm.mp hxu
      have hwx : w ∈ closedBall x := mem_closedBall_symm.mp hx.2
      exact mem_inter.mpr ⟨hxu, mem_Vzeta2_of_not_S_V2_V1 hn2 S hS (hnone x (mem_inter.mpr hx))
        hwx hwV2 hux huV1⟩
    have hr2_ge := Finset.card_le_card hsub
    rw [hpair_card] at hr2_ge
    change 2 ≤ r2 S u at hr2_ge
    have hr2_le := r2_le_one_of_pos_def3 hpos
    omega
  rcases h_no_all_notS with ⟨s, hs_inter, hsS⟩
  rw [mem_inter] at hs_inter
  have hsu : s ∈ sphere1 u := hs_inter.1
  have hsw_ne : s ≠ w := by
    intro heq; subst heq
    rw [mem_sphere1, hamDist_symm] at hsu; rw [mem_sphere2] at hsp2; omega
  have hsw : s ∈ sphere1 w := by
    have hb := mem_closedBall.mp hs_inter.2
    have hne0 : hamDist s w ≠ 0 := fun h0 => hsw_ne (hamDist_eq_zero_iff.mp h0)
    exact mem_sphere1.mpr (by omega)
  have hsu_ne : s ≠ u := by
    intro heq; subst heq; rw [mem_sphere1, hamDist_self] at hsu; omega
  have hwS : w ∉ S := by
    intro hwS_mem
    have hwu_ne : w ≠ u := by
      intro heq; subst heq; rw [mem_sphere2, hamDist_self] at hsp2; omega
    have hs_not_V2 : s ∉ V2 S := fun hs2 =>
      hc1 ⟨s, mem_closedBall.mpr (by rw [mem_sphere1] at hsu; omega), hs2⟩
    have hsub3 : {s, u, w} ⊆ closedBall s ∩ S := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), hsS⟩
      · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hsu; omega), huS⟩
      · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hsw; omega), hwS_mem⟩
    have h3 : ({s, u, w} : Finset (Q n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hsu_ne, hsw_ne]), Finset.card_pair hwu_ne.symm]
    have hle := Finset.card_le_card hsub3
    rw [h3] at hle
    have hcs := card_inter_S_eq S hS s
    have : 2 ≤ exc S s := by omega
    exact hs_not_V2 (mem_V2.mpr this)
  have hr2_ge1 : 1 ≤ r2 S u := by
    have hsp1_card : (sphere1 u ∩ S).card = 1 := by
      have := closedBall_inter_S_card_sub S hS u
      rw [if_pos huS, mem_V1.mp huV1] at this; exact this
    have h_not_sub : ¬(sphere1 u ∩ closedBall w ⊆ sphere1 u ∩ S) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hpair_card, hsp1_card] at this
      omega
    rw [Finset.not_subset] at h_not_sub
    rcases h_not_sub with ⟨y, hy_in, hy_notS⟩
    have hyS : y ∉ S := fun h => hy_notS (mem_inter.mpr ⟨(mem_inter.mp hy_in).1, h⟩)
    rw [mem_inter] at hy_in
    have hyu : y ∈ closedBall u := mem_closedBall.mpr (by rw [mem_sphere1] at hy_in; omega)
    have hyZ : y ∈ Vzeta2 S := mem_Vzeta2_of_not_S_V2_V1 hn2 S hS hyS
      (mem_closedBall_symm.mp hy_in.2) hwV2 (mem_closedBall_symm.mp hyu) huV1
    exact Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨hyu, hyZ⟩⟩
  have hcb_s : closedBall s ∩ S = {s, u} := by
    have hs_not_V2 : s ∉ V2 S := fun hs2 =>
      hc1 ⟨s, mem_closedBall.mpr (by rw [mem_sphere1] at hsu; omega), hs2⟩
    have hsub2 : {s, u} ⊆ closedBall s ∩ S := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), hsS⟩
      · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hsu; omega), huS⟩
    have hcard_s : (closedBall s ∩ S).card ≤ 2 := by
      have hcs := card_inter_S_eq S hS s
      have : exc S s ≤ 1 := by by_contra hgt; exact hs_not_V2 (mem_V2.mpr (by omega))
      omega
    exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hsu_ne]; exact hcard_s)).symm
  exact ⟨hwS, hr2_ge1, s, mem_inter.mpr ⟨hsw, hsS⟩, hsu, hcb_s⟩

lemma TypeA_props {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ¬∃ w' ∈ closedBall u, w' ∈ V2 S)
    (hr2_ne : r2 S u ≠ 1) :
    r2 S u = 0 ∧ u ∉ S ∧ sphere1 u ∩ S = sphere1 u ∩ closedBall w ∧
      sphere1 u ∩ closedBall w ⊆ sphere1 w ∩ S := by
  have hsp2 := Uw_not_hc1_sphere2 hn2 hn3 S hS hu hc1
  have huS : u ∉ S := fun h => by
    have hr := (Uw_not_hc1_in_S_props hn2 hn3 S hS hu hc1 h).2.1
    rw [Uw, mem_filter] at hu
    have hr_le := r2_le_one_of_pos_def3 (mem_filter.mp hu.1).2
    omega
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have hr2_0 : r2 S u = 0 := by have := r2_le_one_of_pos_def3 (mem_filter.mp hu.1).2; omega
  have hwV2 : w ∈ V2 S := hu.2 ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have hsub : sphere1 u ∩ closedBall w ⊆ sphere1 u ∩ S := by
    intro s hs
    rw [mem_inter] at hs
    refine mem_inter.mpr ⟨hs.1, ?_⟩
    by_contra hsS
    have hsu : s ∈ closedBall u := mem_closedBall.mpr (by rw [mem_sphere1] at hs; omega)
    have hsZ := mem_Vzeta2_of_not_S_V2_V1 hn2 S hS hsS
      (mem_closedBall_symm.mp hs.2) hwV2 (mem_closedBall_symm.mp hsu) huV1
    have hpos : 0 < r2 S u := Finset.card_pos.mpr ⟨s, mem_inter.mpr ⟨hsu, hsZ⟩⟩
    omega
  have hcard_uw : (sphere1 u ∩ closedBall w).card = 2 :=
    card_inter_sphere1_closedBall_eq_two u w (mem_sphere2_symm.mp hsp2)
  have hcard_uS : (sphere1 u ∩ S).card = 2 := by
    have := closedBall_inter_S_card_sub S hS u
    rw [if_neg huS, mem_V1.mp huV1] at this; exact this
  have heq : sphere1 u ∩ S = sphere1 u ∩ closedBall w :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_uw, hcard_uS])).symm
  have hsub_w : sphere1 u ∩ closedBall w ⊆ sphere1 w ∩ S := by
    intro s hs
    have hs' := hs
    rw [← heq, mem_inter] at hs'
    rw [mem_inter] at hs
    have hne : s ≠ w := by
      intro heq'; subst heq'; rw [mem_sphere1, hamDist_symm] at hs; rw [mem_sphere2] at hsp2; omega
    have hb := mem_closedBall.mp hs.2
    have hne0 : hamDist s w ≠ 0 := fun h0 => hne (hamDist_eq_zero_iff.mp h0)
    exact mem_inter.mpr ⟨mem_sphere1.mpr (by omega), hs'.2⟩
  exact ⟨hr2_0, huS, heq, hsub_w⟩

lemma U2_exists_nbr_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {u w : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hc1 : ¬∃ w' ∈ closedBall u, w' ∈ V2 S)
    (hr2 : r2 S u = 1) (_huS : u ∉ S) :
    ∃ s ∈ sphere1 w ∩ S, u ∈ sphere1 s := by
  have hsp2 := Uw_not_hc1_sphere2 hn2 hn3 S hS hu hc1
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have hwV2 : w ∈ V2 S := hu.2 ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have hcard_uw : (sphere1 u ∩ closedBall w).card = 2 :=
    card_inter_sphere1_closedBall_eq_two u w (mem_sphere2_symm.mp hsp2)
  have hex : ∃ s ∈ sphere1 u ∩ closedBall w, s ∈ S := by
    by_contra hnone; push Not at hnone
    have hsub : sphere1 u ∩ closedBall w ⊆ closedBall u ∩ Vzeta2 S := by
      intro x hx; rw [mem_inter] at hx
      have hxu : x ∈ closedBall u := mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega)
      exact mem_inter.mpr ⟨hxu, mem_Vzeta2_of_not_S_V2_V1 hn2 S hS (hnone x (mem_inter.mpr hx))
        (mem_closedBall_symm.mp hx.2) hwV2 (mem_closedBall_symm.mp hxu) huV1⟩
    have hle := Finset.card_le_card hsub
    rw [hcard_uw] at hle
    change 2 ≤ r2 S u at hle
    omega
  rcases hex with ⟨s, hs, hsS⟩
  rw [mem_inter] at hs
  have hne : s ≠ w := fun heq => by subst heq; rw [mem_sphere1, hamDist_symm] at hs; rw [mem_sphere2] at hsp2; omega
  have hb := mem_closedBall.mp hs.2
  have hne0 : hamDist s w ≠ 0 := fun h0 => hne (hamDist_eq_zero_iff.mp h0)
  exact ⟨s, mem_inter.mpr ⟨mem_sphere1.mpr (by omega), hsS⟩, mem_sphere1_symm.mp hs.1⟩

lemma R1_out_sum_le {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∉ S),
      def3 S u ≤ 6 := by
  set R1out := (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∉ S)
  by_cases hwS : w ∈ S
  · have hr2_eq1 : ∀ u ∈ R1out, r2 S u = 1 := by
      intro u hu
      rw [mem_filter] at hu
      have hsp := R1_of_ownerU hn2 hn3 S hS hu.1 hu.2.1
      rw [Uw, mem_filter] at hu
      have huV1 : u ∈ V1 S := (mem_filter.mp (hu.1).1).1
      have hwV2 : w ∈ V2 S := (hu.1).2 ▸ ownerU_mem_V2 hn2 hn3 S hS (hu.1).1
      have huZ := mem_Vzeta2_of_sphere1_V2_not_S hn2 S hS huV1 hwV2 hsp hu.2.2
      have h1 : 1 ≤ r2 S u := Finset.card_pos.mpr
        ⟨u, mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), huZ⟩⟩
      have h2 := r2_le_one_of_pos_def3 (mem_filter.mp (hu.1).1).2
      omega
    have h_card_le3 : ∀ u ∈ R1out, R1out.card - 2 ≤ r0 S u ∧ r0 S u ≤ 1 := by
      intro u hu
      have hur2 := hr2_eq1 u hu
      have hu_pos : 0 < def3 S u := by
        rw [mem_filter, Uw, mem_filter] at hu
        exact (mem_filter.mp (hu.1).1).2
      have hr0_le1 : r0 S u ≤ 1 := by rw [def3, hur2] at hu_pos; omega
      have hu_spw : u ∈ sphere1 w := R1_of_ownerU hn2 hn3 S hS (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
      have huV1 : u ∈ V1 S := by
        rw [mem_filter, Uw, mem_filter] at hu; exact (mem_filter.mp (hu.1).1).1
      have h_phi : ∀ v ∈ R1out.erase u, ∃ x : Q n,
          sphere1 u ∩ closedBall v = {w, x} ∧ x ≠ w ∧ x ∈ l1K S u := by
        intro v hv
        rw [Finset.mem_erase] at hv
        have hv_spw : v ∈ sphere1 w := R1_of_ownerU hn2 hn3 S hS (mem_filter.mp hv.2).1 (mem_filter.mp hv.2).2.1
        have hvu_sp2 : v ∈ sphere2 u := sphere1_two_dist_two hu_spw hv_spw hv.1.symm
        have hv_exc1 : exc S v = 1 := by
          rw [mem_filter, Uw, mem_filter] at hv
          exact mem_V1.mp (mem_filter.mp (hv.2.1).1).1
        have hcard2 := card_inter_sphere1_closedBall_eq_two u v hvu_sp2
        have hw_in : w ∈ sphere1 u ∩ closedBall v :=
          mem_inter.mpr ⟨mem_sphere1_symm.mp hu_spw, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv_spw; omega)⟩
        have herase1 : ((sphere1 u ∩ closedBall v).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hw_in, hcard2]
        rcases Finset.card_eq_one.mp herase1 with ⟨x, hx⟩
        have hx_mem : x ∈ (sphere1 u ∩ closedBall v).erase w := by rw [hx]; exact mem_singleton_self x
        rw [Finset.mem_erase] at hx_mem
        have hsubK := l1_hv_mem_K hn2 S hS huV1 hvu_sp2 hv_exc1 hx_mem.2
        have heq : sphere1 u ∩ closedBall v = {w, x} := by
          rw [← Finset.insert_erase hw_in, hx]
        exact ⟨x, heq, hx_mem.1, hsubK⟩
      let phi : Q n → Q n := fun v =>
        if h : v ∈ R1out.erase u then Classical.choose (h_phi v h) else u
      have hinj : Set.InjOn phi (R1out.erase u : Set (Q n)) := by
        intro v1 hv1 v2 hv2 heq
        rw [Finset.mem_coe] at hv1 hv2
        have h1 := Classical.choose_spec (h_phi v1 hv1)
        have h2 := Classical.choose_spec (h_phi v2 hv2)
        have hp1 : phi v1 = Classical.choose (h_phi v1 hv1) := dif_pos hv1
        have hp2 : phi v2 = Classical.choose (h_phi v2 hv2) := dif_pos hv2
        rw [hp1, hp2] at heq
        have hinter : sphere1 u ∩ closedBall v1 = sphere1 u ∩ closedBall v2 := by
          rw [h1.1, h2.1, heq]
        have hv1_sp2 : v1 ∈ (sphere2 u : Set (Q n)) := by
          rw [Finset.mem_coe]; exact sphere1_two_dist_two hu_spw
            (R1_of_ownerU hn2 hn3 S hS (mem_filter.mp (Finset.mem_erase.mp hv1).2).1
              (mem_filter.mp (Finset.mem_erase.mp hv1).2).2.1) (Finset.mem_erase.mp hv1).1.symm
        have hv2_sp2 : v2 ∈ (sphere2 u : Set (Q n)) := by
          rw [Finset.mem_coe]; exact sphere1_two_dist_two hu_spw
            (R1_of_ownerU hn2 hn3 S hS (mem_filter.mp (Finset.mem_erase.mp hv2).2).1
              (mem_filter.mp (Finset.mem_erase.mp hv2).2).2.1) (Finset.mem_erase.mp hv2).1.symm
        exact injOn_inter_sphere1_closedBall u hv1_sp2 hv2_sp2 hinter
      set Img := (R1out.erase u).image phi
      have hImg_card : Img.card = R1out.card - 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hu]
      have hImg_sub : Img ⊆ (sphere1 u ∩ S).erase w ∪ (sphere1 u ∩ Vzeta0 S) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨v, hv, hx_eq⟩
        have hp : x = Classical.choose (h_phi v hv) := by rw [← hx_eq]; exact dif_pos hv
        have hspec := Classical.choose_spec (h_phi v hv)
        rw [← hp] at hspec
        have hK := hspec.2.2
        dsimp only [l1K] at hK
        rw [mem_union] at hK
        rcases hK with hxS | hxZ
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hspec.2.1, hxS⟩)
        · rw [mem_inter] at hxZ
          have hx_notZ2 : x ∉ Vzeta2 S := by
            intro hx2
            have hu_memZ2 : u ∈ closedBall u ∩ Vzeta2 S := by
              rw [mem_filter] at hu
              have hsp := R1_of_ownerU hn2 hn3 S hS hu.1 hu.2.1
              rw [Uw, mem_filter] at hu
              have huV1' := (mem_filter.mp (hu.1).1).1
              have hwV2' := (hu.1).2 ▸ ownerU_mem_V2 hn2 hn3 S hS (hu.1).1
              exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega),
                mem_Vzeta2_of_sphere1_V2_not_S hn2 S hS huV1' hwV2' hsp hu.2.2⟩
            have hxu : x ∈ closedBall u ∩ Vzeta2 S :=
              mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hxZ; omega), hx2⟩
            have hne_xu : x ≠ u := fun heq => by
              subst heq; rw [mem_sphere1, hamDist_self] at hxZ; omega
            have h2le := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxu, Finset.singleton_subset_iff.mpr hu_memZ2⟩)
            rw [Finset.card_pair hne_xu] at h2le
            change 2 ≤ r2 S u at h2le
            omega
          exact Finset.mem_union_right _ (mem_inter.mpr ⟨hxZ.1, mem_sdiff.mpr ⟨hxZ.2, hx_notZ2⟩⟩)
      have hcard_sw : ((sphere1 u ∩ S).erase w).card = 1 := by
        have hsp1_S := closedBall_inter_S_card_sub S hS u
        rw [if_neg (mem_filter.mp hu).2.2, mem_V1.mp huV1] at hsp1_S
        have hw_sp1 : w ∈ sphere1 u ∩ S := mem_inter.mpr ⟨mem_sphere1_symm.mp hu_spw, hwS⟩
        rw [Finset.card_erase_of_mem hw_sp1, hsp1_S]
      have hcard_Z0 : (sphere1 u ∩ Vzeta0 S).card ≤ r0 S u := by
        refine Finset.card_le_card fun x hx => ?_
        rw [mem_inter] at hx
        exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega), hx.2⟩
      have hle_sum := (Finset.card_le_card hImg_sub).trans (Finset.card_union_le _ _)
      rw [hImg_card, hcard_sw] at hle_sum
      exact ⟨by omega, hr0_le1⟩
    by_cases h0 : R1out.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
    · have hmem : ∃ u, u ∈ R1out := Finset.card_pos.mp (by omega)
      rcases hmem with ⟨u0, hu0⟩
      have hc := h_card_le3 u0 hu0
      have hle3 : R1out.card ≤ 3 := by omega
      rcases (by omega : R1out.card = 1 ∨ R1out.card = 2 ∨ R1out.card = 3) with hc1 | hc2 | hc3
      · have hle : ∑ u ∈ R1out, def3 S u ≤ ∑ _u ∈ R1out, (3 : ℤ) :=
          Finset.sum_le_sum fun u hu => by have := hr2_eq1 u hu; rw [def3, this]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hc1] at hle; exact hle.trans (by decide)
      · have hle : ∑ u ∈ R1out, def3 S u ≤ ∑ _u ∈ R1out, (3 : ℤ) :=
          Finset.sum_le_sum fun u hu => by have := hr2_eq1 u hu; rw [def3, this]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hc2] at hle; norm_num at hle ⊢; exact hle
      · have hle : ∑ u ∈ R1out, def3 S u ≤ ∑ _u ∈ R1out, (1 : ℤ) :=
          Finset.sum_le_sum fun u hu => by
            have hr := hr2_eq1 u hu
            have h0' := (h_card_le3 u hu).1
            rw [hc3] at h0'
            rw [def3, hr]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hc3] at hle; omega
  · have h_empty : R1out = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [mem_filter] at hu
      exact R1_out_empty_of_not_S hn2 hn3 S hS hu.1 hu.2.1 hwS hu.2.2
    rw [h_empty, Finset.sum_empty]; norm_num

lemma N2_subset_Vzeta0 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w s : Q n}
    (hs1 : 1 ≤ exc S s)
    (N2s : Finset (Q n))
    (hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s) :
    N2s.card ≤ r0 S s := by
  have hsub : N2s ⊆ closedBall s ∩ Vzeta0 S := by
    intro v hv
    rcases hN2 v hv with ⟨hu, hnc, hvS, hvs⟩
    have hv_ball : v ∈ closedBall s := mem_closedBall.mpr (by rw [mem_sphere1] at hvs; omega)
    have hsv : s ∈ closedBall v := mem_closedBall_symm.mp hv_ball
    have hvv : v ∈ closedBall v := mem_closedBall.mpr (by rw [hamDist_self]; omega)
    have hne : v ≠ s := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at hvs; omega
    have hvV1 : exc S v = 1 := by
      rw [Uw, mem_filter] at hu; exact mem_V1.mp (mem_filter.mp hu.1).1
    have hexcN_ge2 : 2 ≤ excN S v := by
      have hsub2 : {v, s} ⊆ closedBall v := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      have hs' := Finset.sum_le_sum_of_subset (f := fun a => exc S a) hsub2
      rw [Finset.sum_pair hne] at hs'
      change _ ≤ excN S v at hs'
      omega
    have hm := excN_mod2 hn2 S hS v
    rw [if_neg hvS] at hm
    have hvZ : v ∈ Vzeta S := mem_Vzeta.mpr ⟨hvS, by omega⟩
    have hvZ0 : v ∈ Vzeta0 S := mem_Vzeta0.mpr ⟨hvZ, fun w' hw' hw2 => hnc ⟨w', hw', hw2⟩⟩
    exact mem_inter.mpr ⟨hv_ball, hvZ0⟩
  exact Finset.card_le_card hsub

lemma N2_elem_r0_bounds {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w s : Q n}
    (hs : s ∈ sphere1 w ∩ S)
    (N2s : Finset (Q n))
    (hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s) :
    (∀ v ∈ N2s, r2 S v = 1 → N2s.card - 2 ≤ r0 S v) ∧
    (∀ v ∈ N2s, r2 S v ≠ 1 → r2 S v = 0 ∧ N2s.card - 1 ≤ r0 S v) ∧
    N2s.card ≤ 3 := by
  have h_core : ∀ v ∈ N2s,
      (r2 S v = 1 → N2s.card - 2 ≤ r0 S v) ∧
      (r2 S v ≠ 1 → r2 S v = 0 ∧ N2s.card - 1 ≤ r0 S v) := by
    intro v hv
    rcases hN2 v hv with ⟨hv_U, hv_nc, hvS, hv_sp⟩
    have hv_sp2 : v ∈ sphere2 w := Uw_not_hc1_sphere2 hn2 hn3 S hS hv_U hv_nc
    have hv_V1 : v ∈ V1 S := by
      rw [Uw, mem_filter] at hv_U; exact (mem_filter.mp hv_U.1).1
    have h_psi : ∀ v' ∈ N2s.erase v, ∃ x : Q n,
        sphere1 v ∩ closedBall v' = {s, x} ∧ x ≠ s ∧ x ∈ l1K S v := by
      intro v' hv'
      rw [Finset.mem_erase] at hv'
      rcases hN2 v' hv'.2 with ⟨hv'_U, _, _, hv'_sp⟩
      have hv'_sp2 : v' ∈ sphere2 v := sphere1_two_dist_two hv_sp hv'_sp hv'.1.symm
      have hv'_exc1 : exc S v' = 1 := by
        rw [Uw, mem_filter] at hv'_U; exact mem_V1.mp (mem_filter.mp hv'_U.1).1
      have hcard2 := card_inter_sphere1_closedBall_eq_two v v' hv'_sp2
      have hs_in : s ∈ sphere1 v ∩ closedBall v' :=
        mem_inter.mpr ⟨mem_sphere1_symm.mp hv_sp,
          mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv'_sp; omega)⟩
      have herase1 : ((sphere1 v ∩ closedBall v').erase s).card = 1 := by
        rw [Finset.card_erase_of_mem hs_in, hcard2]
      rcases Finset.card_eq_one.mp herase1 with ⟨x, hx⟩
      have hx_mem : x ∈ (sphere1 v ∩ closedBall v').erase s := by rw [hx]; exact mem_singleton_self x
      rw [Finset.mem_erase] at hx_mem
      have hsubK := l1_hv_mem_K hn2 S hS hv_V1 hv'_sp2 hv'_exc1 hx_mem.2
      have heq : sphere1 v ∩ closedBall v' = {s, x} := by
        rw [← Finset.insert_erase hs_in, hx]
      exact ⟨x, heq, hx_mem.1, hsubK⟩
    let psi : Q n → Q n := fun v' =>
      if h : v' ∈ N2s.erase v then Classical.choose (h_psi v' h) else v
    have hinj : Set.InjOn psi (N2s.erase v : Set (Q n)) := by
      intro v1 hv1 v2 hv2 heq
      rw [Finset.mem_coe] at hv1 hv2
      have h1 := Classical.choose_spec (h_psi v1 hv1)
      have h2 := Classical.choose_spec (h_psi v2 hv2)
      have hp1 : psi v1 = Classical.choose (h_psi v1 hv1) := dif_pos hv1
      have hp2 : psi v2 = Classical.choose (h_psi v2 hv2) := dif_pos hv2
      rw [hp1, hp2] at heq
      have hinter : sphere1 v ∩ closedBall v1 = sphere1 v ∩ closedBall v2 := by
        rw [h1.1, h2.1, heq]
      have hv1_sp2 : v1 ∈ (sphere2 v : Set (Q n)) := by
        rw [Finset.mem_coe]
        exact sphere1_two_dist_two hv_sp (hN2 v1 (Finset.mem_erase.mp hv1).2).2.2.2
          (Finset.mem_erase.mp hv1).1.symm
      have hv2_sp2 : v2 ∈ (sphere2 v : Set (Q n)) := by
        rw [Finset.mem_coe]
        exact sphere1_two_dist_two hv_sp (hN2 v2 (Finset.mem_erase.mp hv2).2).2.2.2
          (Finset.mem_erase.mp hv2).1.symm
      exact injOn_inter_sphere1_closedBall v hv1_sp2 hv2_sp2 hinter
    set Img := (N2s.erase v).image psi
    have hImg_card : Img.card = N2s.card - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hv]
    have hImg_subK : Img ⊆ l1K S v := by
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨v', hv', rfl⟩
      have hp : psi v' = Classical.choose (h_psi v' hv') := dif_pos hv'
      rw [hp]; exact (Classical.choose_spec (h_psi v' hv')).2.2
    have hs_not_Img : s ∉ Img := by
      intro hx; rw [Finset.mem_image] at hx; rcases hx with ⟨v', hv', hEq⟩
      have hp : psi v' = Classical.choose (h_psi v' hv') := dif_pos hv'
      rw [hp] at hEq
      exact (Classical.choose_spec (h_psi v' hv')).2.1 hEq
    have hs_sp1 : s ∈ sphere1 v ∩ S := mem_inter.mpr ⟨mem_sphere1_symm.mp hv_sp, (mem_inter.mp hs).2⟩
    have hsp1_S_card : (sphere1 v ∩ S).card = 2 := by
      have := closedBall_inter_S_card_sub S hS v
      rw [if_neg hvS, mem_V1.mp hv_V1] at this; exact this
    constructor
    · intro hr2
      have h_no_Z2 : ∀ x ∈ Img, x ∉ Vzeta2 S := by
        intro x hx hxZ2
        rw [Finset.mem_image] at hx; rcases hx with ⟨v', hv', hx_eq⟩
        have hp : psi v' = Classical.choose (h_psi v' hv') := dif_pos hv'
        rw [← hx_eq, hp] at hxZ2
        set x0 := Classical.choose (h_psi v' hv')
        have hspec := Classical.choose_spec (h_psi v' hv')
        have hx0_in : x0 ∈ sphere1 v ∩ closedBall v' := by
          rw [hspec.1]; exact mem_insert_of_mem (mem_singleton_self x0)
        have hx0_v : x0 ∈ closedBall v ∩ Vzeta2 S :=
          mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_inter] at hx0_in; rw [mem_sphere1] at hx0_in; omega), hxZ2⟩
        have how_v : ownerU hn2 hn3 S hS v = w := by rw [Uw, mem_filter] at hv_U; exact hv_U.2
        have hv_V1Pos : v ∈ V1Pos S := by rw [Uw, mem_filter] at hv_U; exact hv_U.1
        have how_eq : ownerU hn2 hn3 S hS v =
            ownerZ S (Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)) := by
          rw [ownerU, dif_pos hv_V1Pos, dif_neg hv_nc, dif_pos hr2]
        set y := Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)
        have hy := Classical.choose_spec (Vzeta2_nonempty_of_r2_eq_one hr2)
        have hy_w : y ∈ closedBall w := by
          rw [← how_v, how_eq]; exact ownerZ_mem_closedBall (mem_inter.mp hy).2
        have hcb1 : (closedBall v ∩ Vzeta2 S) = {y} :=
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => by
            by_contra hne
            have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz, Finset.singleton_subset_iff.mpr hy⟩)
            rw [Finset.card_pair hne] at h2
            change 2 ≤ r2 S v at h2; omega⟩)
        have hx0_eq_y : x0 = y := by
          have := hx0_v; rw [hcb1, mem_singleton] at this; exact this
        rw [hx0_eq_y] at hx0_in
        have hy_v' : y ∈ closedBall v' := (mem_inter.mp hx0_in).2
        have hy_not_w : y ≠ w := fun heq => by
          have hwV2 : w ∈ V2 S := how_v ▸ ownerU_mem_V2 hn2 hn3 S hS hv_V1Pos
          exact hv_nc ⟨w, heq ▸ (mem_inter.mp hy).1, hwV2⟩
        have hy_spw : y ∈ sphere1 w := by
          have hb := mem_closedBall.mp hy_w
          have hne0 : hamDist y w ≠ 0 := fun h0 => hy_not_w (hamDist_eq_zero_iff.mp h0)
          exact mem_sphere1.mpr (by omega)
        have hsy_ne : s ≠ y := fun heq => by
          subst heq; exact (mem_Vzeta.mp (mem_Vzeta2.mp (mem_inter.mp hy).2).1).1 (mem_inter.mp hs).2
        rcases hN2 v' (Finset.mem_erase.mp hv').2 with ⟨hv'_U, hv'_nc, _, hv'_sp⟩
        have hv'_sp2 : v' ∈ sphere2 w := Uw_not_hc1_sphere2 hn2 hn3 S hS hv'_U hv'_nc
        have hsub_v : {s, y} ⊆ sphere1 w ∩ closedBall v := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_inter.mp hs).1, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv_sp; omega)⟩
          · exact mem_inter.mpr ⟨hy_spw, (mem_inter.mp hy).1⟩
        have hsub_v' : {s, y} ⊆ sphere1 w ∩ closedBall v' := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_inter.mp hs).1, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv'_sp; omega)⟩
          · exact mem_inter.mpr ⟨hy_spw, hy_v'⟩
        have heq_v : sphere1 w ∩ closedBall v = {s, y} :=
          (Finset.eq_of_subset_of_card_le hsub_v
            (by rw [Finset.card_pair hsy_ne, card_inter_sphere1_closedBall_eq_two w v hv_sp2])).symm
        have heq_v' : sphere1 w ∩ closedBall v' = {s, y} :=
          (Finset.eq_of_subset_of_card_le hsub_v'
            (by rw [Finset.card_pair hsy_ne, card_inter_sphere1_closedBall_eq_two w v' hv'_sp2])).symm
        have hvv' := injOn_inter_sphere1_closedBall w
          (Finset.mem_coe.mpr hv_sp2)
          (Finset.mem_coe.mpr hv'_sp2)
          (heq_v.trans heq_v'.symm)
        exact (Finset.mem_erase.mp hv').1 hvv'.symm
      have hImg_sub : Img ⊆ (sphere1 v ∩ S).erase s ∪ (sphere1 v ∩ Vzeta0 S) := by
        intro x hx
        have hK := hImg_subK hx
        dsimp only [l1K] at hK
        rw [mem_union] at hK
        rcases hK with hxS | hxZ
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => hs_not_Img (h ▸ hx), hxS⟩)
        · exact Finset.mem_union_right _ (mem_inter.mpr
            ⟨(mem_inter.mp hxZ).1, mem_sdiff.mpr ⟨(mem_inter.mp hxZ).2, h_no_Z2 x hx⟩⟩)
      have hcard_es : ((sphere1 v ∩ S).erase s).card = 1 := by
        rw [Finset.card_erase_of_mem hs_sp1, hsp1_S_card]
      have hcard_Z0 : (sphere1 v ∩ Vzeta0 S).card ≤ r0 S v := by
        refine Finset.card_le_card fun x hx => ?_
        rw [mem_inter] at hx
        exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hx; omega), hx.2⟩
      have hle := (Finset.card_le_card hImg_sub).trans (Finset.card_union_le _ _)
      rw [hImg_card, hcard_es] at hle
      omega
    · intro hr2_ne
      have hTA := TypeA_props hn2 hn3 S hS hv_U hv_nc hr2_ne
      have hr2_0 : r2 S v = 0 := hTA.1
      have h_no_Z2 : ∀ x ∈ Img, x ∉ Vzeta2 S := by
        intro x hx hxZ2
        have hK := hImg_subK hx
        dsimp only [l1K] at hK
        rw [mem_union] at hK
        have hx_cb : x ∈ closedBall v := by
          rcases hK with h1 | h2
          · rw [mem_inter] at h1; exact mem_closedBall.mpr (by rw [mem_sphere1] at h1; omega)
          · rw [mem_inter] at h2; exact mem_closedBall.mpr (by rw [mem_sphere1] at h2; omega)
        have hpos : 0 < r2 S v := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hx_cb, hxZ2⟩⟩
        omega
      have h_no_S : ∀ x ∈ Img, x ∉ S := by
        intro x hx hxS
        rw [Finset.mem_image] at hx; rcases hx with ⟨v', hv', hx_eq⟩
        have hp : x = Classical.choose (h_psi v' hv') := by rw [← hx_eq]; exact dif_pos hv'
        have hspec := Classical.choose_spec (h_psi v' hv')
        rw [← hp] at hspec
        have hx0_in : x ∈ sphere1 v ∩ closedBall v' := by
          rw [hspec.1]; exact mem_insert_of_mem (mem_singleton_self x)
        have hx0_S : x ∈ sphere1 v ∩ S := mem_inter.mpr ⟨(mem_inter.mp hx0_in).1, hxS⟩
        rw [hTA.2.2.1] at hx0_S
        have hx0_w := hTA.2.2.2 hx0_S
        rcases hN2 v' (Finset.mem_erase.mp hv').2 with ⟨hv'_U, hv'_nc, _, hv'_sp⟩
        have hv'_sp2 : v' ∈ sphere2 w := Uw_not_hc1_sphere2 hn2 hn3 S hS hv'_U hv'_nc
        have hne_sx0 : s ≠ x := hspec.2.1.symm
        have hsub_v : {s, x} ⊆ sphere1 w ∩ closedBall v := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_inter.mp hs).1, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv_sp; omega)⟩
          · exact mem_inter.mpr ⟨(mem_inter.mp hx0_w).1, mem_closedBall.mpr (by rw [mem_inter] at hx0_in; rw [mem_sphere1] at hx0_in; omega)⟩
        have hsub_v' : {s, x} ⊆ sphere1 w ∩ closedBall v' := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_inter.mp hs).1, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv'_sp; omega)⟩
          · exact mem_inter.mpr ⟨(mem_inter.mp hx0_w).1, (mem_inter.mp hx0_in).2⟩
        have heq_v : sphere1 w ∩ closedBall v = {s, x} :=
          (Finset.eq_of_subset_of_card_le hsub_v
            (by rw [Finset.card_pair hne_sx0, card_inter_sphere1_closedBall_eq_two w v hv_sp2])).symm
        have heq_v' : sphere1 w ∩ closedBall v' = {s, x} :=
          (Finset.eq_of_subset_of_card_le hsub_v'
            (by rw [Finset.card_pair hne_sx0, card_inter_sphere1_closedBall_eq_two w v' hv'_sp2])).symm
        have hvv' := injOn_inter_sphere1_closedBall w
          (Finset.mem_coe.mpr hv_sp2)
          (Finset.mem_coe.mpr hv'_sp2)
          (heq_v.trans heq_v'.symm)
        exact (Finset.mem_erase.mp hv').1 hvv'.symm
      have hImg_sub : Img ⊆ closedBall v ∩ Vzeta0 S := by
        intro x hx
        have hK := hImg_subK hx
        dsimp only [l1K] at hK
        rw [mem_union] at hK
        rcases hK with hxS | hxZ
        · exact absurd (mem_inter.mp hxS).2 (h_no_S x hx)
        · rw [mem_inter] at hxZ
          exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [mem_sphere1] at hxZ; omega),
            mem_sdiff.mpr ⟨hxZ.2, h_no_Z2 x hx⟩⟩
      have hle := Finset.card_le_card hImg_sub
      rw [hImg_card] at hle
      exact ⟨hr2_0, hle⟩
  refine ⟨fun v hv hr => (h_core v hv).1 hr, fun v hv hr => (h_core v hv).2 hr, ?_⟩
  by_contra hgt
  have hge4 : 4 ≤ N2s.card := by omega
  rcases Finset.card_pos.mp (by omega : 0 < N2s.card) with ⟨v, hv⟩
  have hpos : 0 < def3 S v := by
    have hvU := (hN2 v hv).1
    rw [Uw, mem_filter] at hvU
    exact (mem_filter.mp hvU.1).2
  by_cases hr2 : r2 S v = 1
  · have hr0 := (h_core v hv).1 hr2
    rw [def3, hr2] at hpos
    omega
  · have hTA := (h_core v hv).2 hr2
    rw [def3, hTA.1] at hpos
    omega

lemma U1_r0_ge_N2 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w s u : Q n}
    (hu : u ∈ Uw hn2 hn3 S hS w) (hnc : ¬∃ w' ∈ closedBall u, w' ∈ V2 S)
    (hr2 : r2 S u = 1) (huS : u ∈ S)
    (hs_w : s ∈ sphere1 w ∩ S) (hs_u : s ∈ sphere1 u) (hcb_s : closedBall s ∩ S = {s, u})
    (N2s : Finset (Q n))
    (hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s) :
    N2s.card ≤ r0 S u := by
  rw [Uw, mem_filter] at hu
  have huV1 : u ∈ V1 S := (mem_filter.mp hu.1).1
  have how_u : ownerU hn2 hn3 S hS u = w := hu.2
  have hwV2 : w ∈ V2 S := how_u ▸ ownerU_mem_V2 hn2 hn3 S hS hu.1
  have how_eq : ownerU hn2 hn3 S hS u =
      ownerZ S (Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)) := by
    rw [ownerU, dif_pos hu.1, dif_neg hnc, dif_pos hr2]
  set y := Classical.choose (Vzeta2_nonempty_of_r2_eq_one hr2)
  have hy := Classical.choose_spec (Vzeta2_nonempty_of_r2_eq_one hr2)
  have hcb_u_Z2 : closedBall u ∩ Vzeta2 S = {y} :=
    (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz => by
      by_contra hne
      have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz, Finset.singleton_subset_iff.mpr hy⟩)
      rw [Finset.card_pair hne] at h2
      change 2 ≤ r2 S u at h2; omega⟩)
  have hy_w : y ∈ closedBall w := by rw [← how_u, how_eq]; exact ownerZ_mem_closedBall (mem_inter.mp hy).2
  have hy_not_w : y ≠ w := fun heq => hnc ⟨w, heq ▸ (mem_inter.mp hy).1, hwV2⟩
  have hy_spw : y ∈ sphere1 w := by
    have hb := mem_closedBall.mp hy_w
    have hne0 : hamDist y w ≠ 0 := fun h0 => hy_not_w (hamDist_eq_zero_iff.mp h0)
    exact mem_sphere1.mpr (by omega)
  have hsy_ne : s ≠ y := fun heq => by
    subst heq; exact (mem_Vzeta.mp (mem_Vzeta2.mp (mem_inter.mp hy).2).1).1 (mem_inter.mp hs_w).2
  have hsy_sp2 : y ∈ sphere2 s := sphere1_two_dist_two (mem_inter.mp hs_w).1 hy_spw hsy_ne
  have hwu_ne : w ≠ u := fun heq => by
    subst heq; exact hnc ⟨w, mem_closedBall.mpr (by rw [hamDist_self]; omega), hwV2⟩
  have hsub_sy : {w, u} ⊆ sphere1 s ∩ closedBall y := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_inter.mpr ⟨mem_sphere1_symm.mp (mem_inter.mp hs_w).1, mem_closedBall_symm.mp hy_w⟩
    · exact mem_inter.mpr ⟨mem_sphere1_symm.mp hs_u, mem_closedBall_symm.mp (mem_inter.mp hy).1⟩
  have heq_sy : sphere1 s ∩ closedBall y = {w, u} :=
    (Finset.eq_of_subset_of_card_le hsub_sy
      (by rw [Finset.card_pair hwu_ne, card_inter_sphere1_closedBall_eq_two s y hsy_sp2])).symm
  have h_psi : ∀ v ∈ N2s, ∃ x : Q n, sphere1 u ∩ closedBall v = {s, x} ∧ x ≠ s ∧ x ∈ l1K S u := by
    intro v hv
    rcases hN2 v hv with ⟨hv_U, _, hvS, hv_sp⟩
    have hvu_ne : v ≠ u := fun heq => by subst heq; exact hvS huS
    have hvu_sp2 : v ∈ sphere2 u := sphere1_two_dist_two (mem_sphere1_symm.mp hs_u) hv_sp hvu_ne.symm
    have hv_exc1 : exc S v = 1 := by
      rw [Uw, mem_filter] at hv_U; exact mem_V1.mp (mem_filter.mp hv_U.1).1
    have hs_in : s ∈ sphere1 u ∩ closedBall v :=
      mem_inter.mpr ⟨hs_u, mem_closedBall.mpr (by rw [mem_sphere1, hamDist_symm] at hv_sp; omega)⟩
    have herase1 : ((sphere1 u ∩ closedBall v).erase s).card = 1 := by
      rw [Finset.card_erase_of_mem hs_in, card_inter_sphere1_closedBall_eq_two u v hvu_sp2]
    rcases Finset.card_eq_one.mp herase1 with ⟨x, hx⟩
    have hx_mem : x ∈ (sphere1 u ∩ closedBall v).erase s := by rw [hx]; exact mem_singleton_self x
    rw [Finset.mem_erase] at hx_mem
    have heq : sphere1 u ∩ closedBall v = {s, x} := by rw [← Finset.insert_erase hs_in, hx]
    exact ⟨x, heq, hx_mem.1, l1_hv_mem_K hn2 S hS huV1 hvu_sp2 hv_exc1 hx_mem.2⟩
  let psi : Q n → Q n := fun v => if h : v ∈ N2s then Classical.choose (h_psi v h) else u
  have hinj : Set.InjOn psi (N2s : Set (Q n)) := by
    intro v1 hv1 v2 hv2 heq
    rw [Finset.mem_coe] at hv1 hv2
    have h1 := Classical.choose_spec (h_psi v1 hv1)
    have h2 := Classical.choose_spec (h_psi v2 hv2)
    have hp1 : psi v1 = Classical.choose (h_psi v1 hv1) := dif_pos hv1
    have hp2 : psi v2 = Classical.choose (h_psi v2 hv2) := dif_pos hv2
    rw [hp1, hp2] at heq
    have hinter : sphere1 u ∩ closedBall v1 = sphere1 u ∩ closedBall v2 := by rw [h1.1, h2.1, heq]
    have hv1_sp2 : v1 ∈ (sphere2 u : Set (Q n)) := by
      rw [Finset.mem_coe]
      exact sphere1_two_dist_two (mem_sphere1_symm.mp hs_u) (hN2 v1 hv1).2.2.2
        (fun h => (hN2 v1 hv1).2.2.1 (h ▸ huS))
    have hv2_sp2 : v2 ∈ (sphere2 u : Set (Q n)) := by
      rw [Finset.mem_coe]
      exact sphere1_two_dist_two (mem_sphere1_symm.mp hs_u) (hN2 v2 hv2).2.2.2
        (fun h => (hN2 v2 hv2).2.2.1 (h ▸ huS))
    exact injOn_inter_sphere1_closedBall u hv1_sp2 hv2_sp2 hinter
  set Img := N2s.image psi
  have hImg_sub : Img ⊆ closedBall u ∩ Vzeta0 S := by
    intro x hx
    rw [Finset.mem_image] at hx; rcases hx with ⟨v, hv, rfl⟩
    have hp : psi v = Classical.choose (h_psi v hv) := dif_pos hv
    rw [hp]
    set x0 := Classical.choose (h_psi v hv)
    have hspec := Classical.choose_spec (h_psi v hv)
    have hx0_not_S : x0 ∉ S := by
      intro hx0S
      have hcard1 : (sphere1 u ∩ S).card = 1 := by
        have := closedBall_inter_S_card_sub S hS u
        rw [if_pos huS, mem_V1.mp huV1] at this; exact this
      have hx0_in : x0 ∈ sphere1 u ∩ closedBall v := by
        rw [hspec.1]; exact mem_insert_of_mem (mem_singleton_self x0)
      have hx0_sp1 : x0 ∈ sphere1 u ∩ S := mem_inter.mpr ⟨(mem_inter.mp hx0_in).1, hx0S⟩
      have hs_sp1 : s ∈ sphere1 u ∩ S := mem_inter.mpr ⟨hs_u, (mem_inter.mp hs_w).2⟩
      have h2le := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hx0_sp1, Finset.singleton_subset_iff.mpr hs_sp1⟩)
      rw [Finset.card_pair hspec.2.1] at h2le
      omega
    have hK := hspec.2.2
    dsimp only [l1K] at hK
    rw [mem_union] at hK
    rcases hK with hxS | hxZ
    · exact absurd (mem_inter.mp hxS).2 hx0_not_S
    · rw [mem_inter] at hxZ
      have hx0_cb : x0 ∈ closedBall u := mem_closedBall.mpr (by
        have h1 : Classical.choose (h_psi v hv) ∈ sphere1 u := hxZ.1
        rw [mem_sphere1] at h1
        change hamDist x0 u = 1 at h1
        omega)
      have hx0_not_Z2 : x0 ∉ Vzeta2 S := by
        intro hxZ2
        have hx0_eq : x0 = y := by
          have := mem_inter.mpr ⟨hx0_cb, hxZ2⟩
          rw [hcb_u_Z2, mem_singleton] at this; exact this
        have hx0_in : x0 ∈ sphere1 u ∩ closedBall v := by
          rw [hspec.1]; exact mem_insert_of_mem (mem_singleton_self x0)
        have hy_v : y ∈ closedBall v := by rw [← hx0_eq]; exact (mem_inter.mp hx0_in).2
        rcases hN2 v hv with ⟨hv_U, hv_nc, hvS, hv_sp⟩
        have hv_in_sy : v ∈ sphere1 s ∩ closedBall y := mem_inter.mpr ⟨hv_sp, mem_closedBall_symm.mp hy_v⟩
        rw [heq_sy, mem_insert, mem_singleton] at hv_in_sy
        rcases hv_in_sy with rfl | rfl
        · have hv_sp2 := Uw_not_hc1_sphere2 hn2 hn3 S hS hv_U hv_nc
          rw [mem_sphere2, hamDist_self] at hv_sp2; omega
        · exact hvS huS
      exact mem_inter.mpr ⟨hx0_cb, mem_sdiff.mpr ⟨hxZ.2, hx0_not_Z2⟩⟩
  calc N2s.card = Img.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ r0 S u := Finset.card_le_card hImg_sub

private lemma Uw_sum_split {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u =
      ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S), def3 S u +
      ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∉ S), def3 S u +
      ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S), def3 S u +
      ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S), def3 S u +
      ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1), def3 S u := by
  set U := Uw hn2 hn3 S hS w
  have h1 := (Finset.sum_filter_add_sum_filter_not U (fun u => ∃ w' ∈ closedBall u, w' ∈ V2 S) (def3 S)).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (U.filter (fun u => ∃ w' ∈ closedBall u, w' ∈ V2 S)) (fun u => u ∈ S) (def3 S)).symm
  have h3 := (Finset.sum_filter_add_sum_filter_not
    (U.filter (fun u => ¬∃ w' ∈ closedBall u, w' ∈ V2 S)) (fun u => r2 S u = 1) (def3 S)).symm
  have h4 := (Finset.sum_filter_add_sum_filter_not
    ((U.filter (fun u => ¬∃ w' ∈ closedBall u, w' ∈ V2 S)).filter (fun u => r2 S u = 1))
    (fun u => u ∈ S) (def3 S)).symm
  simp only [Finset.filter_filter, and_assoc, ne_eq] at h2 h3 h4 ⊢
  omega

private lemma sum_U2_le_sum_sphere1 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    2 * ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S),
      def3 S u ≤
      ∑ s ∈ sphere1 w ∩ S,
        ∑ v ∈ ((Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S)).filter (fun v => v ∈ sphere1 s),
          2 * def3 S v := by
  set U2 := (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S)
  have h1 : 2 * ∑ u ∈ U2, def3 S u = ∑ u ∈ U2, 2 * def3 S u := Finset.mul_sum _ _ _
  have h2 : ∑ u ∈ U2, 2 * def3 S u ≤
      ∑ u ∈ U2, ∑ s ∈ sphere1 w ∩ S, (if u ∈ sphere1 s then 2 * def3 S u else 0) := by
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mem_filter] at hu
    rcases U2_exists_nbr_S hn2 hn3 S hS hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 with ⟨s, hs_w, hus⟩
    have hnn : ∀ s ∈ sphere1 w ∩ S, 0 ≤ (if u ∈ sphere1 s then 2 * def3 S u else 0) := fun _ _ => by
      split_ifs
      · have := def3_nonneg S u; omega
      · rfl
    have hsle := Finset.single_le_sum hnn hs_w
    simp only [hus, ↓reduceIte] at hsle
    exact hsle
  rw [h1]
  refine h2.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter]

private lemma sum_TypeA_eq_sum_sphere1 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    2 * ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1),
      def3 S u =
      ∑ s ∈ sphere1 w ∩ S,
        ∑ v ∈ ((Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1)).filter (fun v => v ∈ sphere1 s),
          def3 S v := by
  set TA := (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1)
  have h1 : 2 * ∑ u ∈ TA, def3 S u =
      ∑ u ∈ TA, ∑ s ∈ sphere1 w ∩ S, (if u ∈ sphere1 s then def3 S u else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mem_filter] at hu
    have hTA := TypeA_props hn2 hn3 S hS hu.1 hu.2.1 hu.2.2
    have hsp2 := Uw_not_hc1_sphere2 hn2 hn3 S hS hu.1 hu.2.1
    have hsub_sp1 : sphere1 u ∩ closedBall w ⊆ sphere1 w ∩ S := hTA.2.2.2
    have hcard2 : (sphere1 u ∩ closedBall w).card = 2 :=
      card_inter_sphere1_closedBall_eq_two u w (mem_sphere2_symm.mp hsp2)
    have hfilt : (sphere1 w ∩ S).filter (fun s => u ∈ sphere1 s) = sphere1 u ∩ closedBall w := by
      ext s
      simp only [mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨hsw, hsS⟩, hus⟩
        have hsu : s ∈ sphere1 u := mem_sphere1_symm.mp hus
        have hsu_S : s ∈ sphere1 u ∩ S := mem_inter.mpr ⟨hsu, hsS⟩
        rw [hTA.2.2.1, mem_inter] at hsu_S
        exact hsu_S
      · intro hs
        have hsw := hsub_sp1 (mem_inter.mpr hs)
        rw [mem_inter] at hsw
        exact ⟨hsw, mem_sphere1_symm.mp hs.1⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, hcard2]
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter]

private lemma sum_R1in_eq_sum_sphere1 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    2 * ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S),
      def3 S u =
      ∑ s ∈ sphere1 w ∩ S,
        if s ∈ (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S)
        then 2 * def3 S s else 0 := by
  set R1in := (Uw hn2 hn3 S hS w).filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S)
  have hsub : R1in ⊆ sphere1 w ∩ S := fun u hu => by
    rw [mem_filter] at hu
    exact mem_inter.mpr ⟨R1_of_ownerU hn2 hn3 S hS hu.1 hu.2.1, hu.2.2⟩
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp only [mem_filter, mem_inter]
  exact ⟨fun h => ⟨⟨(mem_inter.mp (hsub h)).1, (mem_inter.mp (hsub h)).2⟩, h⟩, fun h => h.2⟩

private lemma sum_U1_le_sum_sphere1 {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) (w : Q n) :
    2 * ∑ u ∈ (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S),
      def3 S u ≤
      ∑ s ∈ sphere1 w ∩ S,
        ∑ u ∈ ((Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S)).filter (fun u => s ∈ sphere1 u),
          2 * def3 S u := by
  set U1 := (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S)
  have h1 : 2 * ∑ u ∈ U1, def3 S u = ∑ u ∈ U1, 2 * def3 S u := Finset.mul_sum _ _ _
  have h2 : ∑ u ∈ U1, 2 * def3 S u ≤
      ∑ u ∈ U1, ∑ s ∈ sphere1 w ∩ S, (if s ∈ sphere1 u then 2 * def3 S u else 0) := by
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mem_filter] at hu
    rcases (Uw_not_hc1_in_S_props hn2 hn3 S hS hu.1 hu.2.1 hu.2.2.2).2.2 with ⟨s, hs_w, hsu, _⟩
    have hnn : ∀ s ∈ sphere1 w ∩ S, 0 ≤ (if s ∈ sphere1 u then 2 * def3 S u else 0) := fun _ _ => by
      split_ifs
      · have := def3_nonneg S u; omega
      · rfl
    have hsle := Finset.single_le_sum hnn hs_w
    simp only [hsu, ↓reduceIte] at hsle
    exact hsle
  rw [h1]
  refine h2.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter]

private lemma N2s_sum_bound_core {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w s : Q n} (hs : s ∈ sphere1 w ∩ S) :
    let U2 := (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S)
    let TA := (Uw hn2 hn3 S hS w).filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1)
    let U2s := U2.filter (fun v => v ∈ sphere1 s)
    let TAs := TA.filter (fun v => v ∈ sphere1 s)
    let m := U2s.card + TAs.card
    m ≤ 3 ∧
      (∑ v ∈ U2s, 2 * def3 S v) + (∑ v ∈ TAs, def3 S v) ≤
        (if m = 0 then 0 else if m = 1 then 6 * (U2s.card : ℤ) + 6 * (TAs.card : ℤ)
         else if m = 2 then 6 * (U2s.card : ℤ) + 4 * (TAs.card : ℤ)
         else 2 * (U2s.card : ℤ) + 2 * (TAs.card : ℤ)) := by
  intro U2 TA U2s TAs m
  set N2s := (U2 ∪ TA).filter (fun v => v ∈ sphere1 s)
  have hdisj : Disjoint U2s TAs := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_filter, mem_filter] at h1 h2
    exact h2.1.2.2 h1.1.2.2.1
  have hN2_eq : N2s = U2s ∪ TAs := by
    ext v; simp only [N2s, U2s, TAs, mem_filter, mem_union]; tauto
  have hm_eq : N2s.card = m := by rw [hN2_eq, Finset.card_union_of_disjoint hdisj]
  have hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s := by
    intro v hv
    rw [hN2_eq, mem_union] at hv
    rcases hv with h1 | h2
    · rw [mem_filter, mem_filter] at h1
      exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.2, h1.2⟩
    · rw [mem_filter, mem_filter] at h2
      have hTA := TypeA_props hn2 hn3 S hS h2.1.1 h2.1.2.1 h2.1.2.2
      exact ⟨h2.1.1, h2.1.2.1, hTA.2.1, h2.2⟩
  have hbounds := N2_elem_r0_bounds hn2 hn3 S hS hs N2s hN2
  have hm3 : m ≤ 3 := by rw [← hm_eq]; exact hbounds.2.2
  refine ⟨hm3, ?_⟩
  have hU2_pt : ∀ v ∈ U2s, 2 * def3 S v ≤ if m ≤ 2 then 6 else 2 := by
    intro v hv
    have hvN : v ∈ N2s := by rw [hN2_eq]; exact Finset.mem_union_left _ hv
    rw [mem_filter, mem_filter] at hv
    have hr2 := hv.1.2.2.1
    have hr0 := hbounds.1 v hvN hr2
    rw [hm_eq] at hr0
    rw [def3, hr2]
    split_ifs <;> omega
  have hTA_pt : ∀ v ∈ TAs, def3 S v ≤ if m = 1 then 6 else if m = 2 then 4 else 2 := by
    intro v hv
    have hvN : v ∈ N2s := by rw [hN2_eq]; exact Finset.mem_union_right _ hv
    have hm1_ge : 1 ≤ m := by
      have : 0 < TAs.card := Finset.card_pos.mpr ⟨v, hv⟩
      dsimp only [m]; omega
    rw [mem_filter, mem_filter] at hv
    have hTA := hbounds.2.1 v hvN hv.1.2.2
    rw [hm_eq] at hTA
    rw [def3, hTA.1]
    split_ifs <;> omega
  have hU2_sum : ∑ v ∈ U2s, 2 * def3 S v ≤ (U2s.card : ℤ) * (if m ≤ 2 then 6 else 2) := by
    calc ∑ v ∈ U2s, 2 * def3 S v ≤ ∑ _v ∈ U2s, (if m ≤ 2 then (6 : ℤ) else 2) :=
          Finset.sum_le_sum hU2_pt
      _ = (U2s.card : ℤ) * (if m ≤ 2 then 6 else 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hTA_sum : ∑ v ∈ TAs, def3 S v ≤ (TAs.card : ℤ) * (if m = 1 then 6 else if m = 2 then 4 else 2) := by
    calc ∑ v ∈ TAs, def3 S v ≤ ∑ _v ∈ TAs, (if m = 1 then (6 : ℤ) else if m = 2 then 4 else 2) :=
          Finset.sum_le_sum hTA_pt
      _ = (TAs.card : ℤ) * (if m = 1 then 6 else if m = 2 then 4 else 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with hm0 | hm1 | hm2 | hm3'
  · have hU0 : U2s.card = 0 := by omega
    have hT0 : TAs.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hU0, Finset.card_eq_zero.mp hT0, Finset.sum_empty, Finset.sum_empty]
    simp [hm0]
  · simp [hm1] at hU2_sum hTA_sum ⊢; linarith
  · simp [hm2] at hU2_sum hTA_sum ⊢; linarith
  · have hn0 : m ≠ 0 := by omega
    have hn1 : m ≠ 1 := by omega
    have hn2' : m ≠ 2 := by omega
    have hnot2 : ¬(m ≤ 2) := by omega
    simp [hn0, hn1, hn2', hnot2] at hU2_sum hTA_sum ⊢; linarith

private lemma local_charge_w_in_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn12 : 12 ≤ n)
    (S : Finset (Q n)) (hS : OMA.S_arxiv_2203_16901.IsDominating n S)
    {w : Q n} (hw : w ∈ V2 S) (hwS : w ∈ S) :
    2 * ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u + 6 * ((Yw S w).card : ℤ) ≤
      6 * ((n : ℤ) - 3) * (exc S w : ℤ) := by
  have hsplit := Uw_sum_split hn2 hn3 S hS w
  set U := Uw hn2 hn3 S hS w
  set R1in := U.filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S)
  set R1out := U.filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∉ S)
  set U1 := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S)
  set U2 := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S)
  set TA := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1)
  have hR1out : 2 * ∑ u ∈ R1out, def3 S u ≤ 12 := by
    have h := R1_out_sum_le hn2 hn3 S hS w
    change ∑ u ∈ R1out, def3 S u ≤ 6 at h
    omega
  have hU1_empty : U1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu; rw [mem_filter] at hu
    exact (Uw_not_hc1_in_S_props hn2 hn3 S hS hu.1 hu.2.1 hu.2.2.2).1 hwS
  have hU1 : 2 * ∑ u ∈ U1, def3 S u = 0 := by rw [hU1_empty, Finset.sum_empty]; norm_num
  have hR1in := sum_R1in_eq_sum_sphere1 hn2 hn3 S hS w
  have hU2 := sum_U2_le_sum_sphere1 hn2 hn3 S hS w
  have hTA := sum_TypeA_eq_sum_sphere1 hn2 hn3 S hS w
  change 2 * ∑ u ∈ R1in, def3 S u = ∑ s ∈ sphere1 w ∩ S, if s ∈ R1in then 2 * def3 S s else 0 at hR1in
  change 2 * ∑ u ∈ U2, def3 S u ≤ ∑ s ∈ sphere1 w ∩ S, ∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v at hU2
  change 2 * ∑ u ∈ TA, def3 S u = ∑ s ∈ sphere1 w ∩ S, ∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v at hTA
  have hs_bound : ∀ s ∈ sphere1 w ∩ S,
      (∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
      (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
      (if s ∈ R1in then 2 * def3 S s else 0) ≤ 16 := by
    intro s hs
    have hcore := N2s_sum_bound_core hn2 hn3 S hS hs
    set U2s := U2.filter (fun v => v ∈ sphere1 s)
    set TAs := TA.filter (fun v => v ∈ sphere1 s)
    set N2s := (U2 ∪ TA).filter (fun v => v ∈ sphere1 s)
    have hdisj : Disjoint U2s TAs := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [mem_filter, mem_filter] at h1 h2; exact h2.1.2.2 h1.1.2.2.1
    have hN2_eq : N2s = U2s ∪ TAs := by ext v; simp only [N2s, U2s, TAs, mem_filter, mem_union]; tauto
    have hm_eq : N2s.card = U2s.card + TAs.card := by rw [hN2_eq, Finset.card_union_of_disjoint hdisj]
    have hs1 : 1 ≤ exc S s := by
      have hsw_ne : w ≠ s := fun heq => by
        subst heq; have h1 := (mem_inter.mp hs).1; rw [mem_sphere1, hamDist_self] at h1; omega
      have hsub2 : {w, s} ⊆ closedBall s ∩ S := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by have := (mem_inter.mp hs).1; rw [mem_sphere1, hamDist_symm] at this; omega), hwS⟩
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), (mem_inter.mp hs).2⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hsw_ne] at h2
      have hcs := card_inter_S_eq S hS s
      omega
    have hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s := by
      intro v hv; rw [hN2_eq, mem_union] at hv
      rcases hv with h1 | h2
      · rw [mem_filter, mem_filter] at h1; exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.2, h1.2⟩
      · rw [mem_filter, mem_filter] at h2
        exact ⟨h2.1.1, h2.1.2.1, (TypeA_props hn2 hn3 S hS h2.1.1 h2.1.2.1 h2.1.2.2).2.1, h2.2⟩
    have hr0_s : U2s.card + TAs.card ≤ r0 S s := by
      rw [← hm_eq]; exact N2_subset_Vzeta0 hn2 hn3 S hS hs1 N2s hN2
    have hdef_s : (if s ∈ R1in then 2 * def3 S s else 0) ≤
        2 * max 0 (6 - 2 * ((U2s.card + TAs.card : ℕ) : ℤ)) := by
      split_ifs
      · rw [def3]; omega
      · omega
    rcases hcore with ⟨hm3, hN2_bnd⟩
    set a := U2s.card
    set b := TAs.card
    change (∑ v ∈ U2s, 2 * def3 S v) + (∑ v ∈ TAs, def3 S v) ≤
      if a + b = 0 then (0 : ℤ)
      else if a + b = 1 then 6 * (a : ℤ) + 6 * (b : ℤ)
      else if a + b = 2 then 6 * (a : ℤ) + 4 * (b : ℤ)
      else 2 * (a : ℤ) + 2 * (b : ℤ) at hN2_bnd
    rcases (by omega : a + b = 0 ∨ a + b = 1 ∨ a + b = 2 ∨ a + b = 3) with hm0 | hm1 | hm2 | hm3'
    · rw [if_pos hm0] at hN2_bnd
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hU0 : ∑ v ∈ U2s, 2 * def3 S v = 0 := by rw [Finset.card_eq_zero.mp ha0, Finset.sum_empty]
      have hT0 : ∑ v ∈ TAs, def3 S v = 0 := by rw [Finset.card_eq_zero.mp hb0, Finset.sum_empty]
      rw [hm0] at hdef_s
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) ≤ 16
      omega
    · rw [if_neg (by omega), if_pos hm1] at hN2_bnd
      rw [hm1] at hdef_s
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) ≤ 16
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos hm2] at hN2_bnd
      rw [hm2] at hdef_s
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) ≤ 16
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hN2_bnd
      rw [hm3'] at hdef_s
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) ≤ 16
      omega
  have hsum_sp : ∑ s ∈ sphere1 w ∩ S,
      ((∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
       (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
       (if s ∈ R1in then 2 * def3 S s else 0)) ≤ 16 * ((sphere1 w ∩ S).card : ℤ) := by
    calc _ ≤ ∑ _s ∈ sphere1 w ∩ S, (16 : ℤ) := Finset.sum_le_sum hs_bound
      _ = 16 * ((sphere1 w ∩ S).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSp_card : (sphere1 w ∩ S).card = exc S w := by
    have := closedBall_inter_S_card_sub S hS w; rw [if_pos hwS] at this; exact this
  have hYw := bound_Yw S hS hw
  have hYw_le : 6 * ((Yw S w).card : ℤ) ≤ 6 * ((n : ℤ) - (exc S w : ℤ)) := by
    have hcs := closedBall_inter_S_card_sub S hS w
    have hsp_le : (sphere1 w ∩ S).card ≤ n := by
      simpa [card_sphere1] using Finset.card_le_card (Finset.inter_subset_left (s₁ := sphere1 w) (s₂ := S))
    rw [if_pos hwS] at hcs
    omega
  have hw2 : 2 ≤ exc S w := mem_V2.mp hw
  have h_distrib :
      (∑ s ∈ sphere1 w ∩ S,
        ((∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
         (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
         (if s ∈ R1in then 2 * def3 S s else 0))) =
      (∑ s ∈ sphere1 w ∩ S, ∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
      (∑ s ∈ sphere1 w ∩ S, ∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
      (∑ s ∈ sphere1 w ∩ S, if s ∈ R1in then 2 * def3 S s else 0) := by
    simp only [Finset.sum_add_distrib]
  have h_tot : 2 * ∑ u ∈ U, def3 S u ≤ 16 * (exc S w : ℤ) + 12 := by
    rw [h_distrib, hSp_card] at hsum_sp
    rw [hsplit]
    linarith [hR1in, hR1out, hU1, hU2, hTA, hsum_sp]
  have h_alg : 16 * (exc S w : ℤ) + 12 + 6 * ((n : ℤ) - (exc S w : ℤ)) ≤
      6 * ((n : ℤ) - 3) * (exc S w : ℤ) := by
    have h1 : (0 : ℤ) ≤ 6 * ((n : ℤ) - 12) * ((exc S w : ℤ) - 2) := by
      apply mul_nonneg
      · apply mul_nonneg (by norm_num) (by omega)
      · omega
    have h2 : (0 : ℤ) ≤ 2 * ((exc S w : ℤ) - 2) := by omega
    have h3 : (0 : ℤ) ≤ 6 * ((n : ℤ) - 12) := by omega
    nlinarith
  omega

private lemma local_charge_w_not_S {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn12 : 12 ≤ n)
    (S : Finset (Q n)) (hS : OMA.S_arxiv_2203_16901.IsDominating n S)
    {w : Q n} (hw : w ∈ V2 S) (hwS : w ∉ S) :
    2 * ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u + 6 * ((Yw S w).card : ℤ) ≤
      6 * ((n : ℤ) - 3) * (exc S w : ℤ) := by
  have hsplit := Uw_sum_split hn2 hn3 S hS w
  set U := Uw hn2 hn3 S hS w
  set R1in := U.filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∈ S)
  set R1out := U.filter (fun u => (∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ u ∉ S)
  set U1 := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∈ S)
  set U2 := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u = 1 ∧ u ∉ S)
  set TA := U.filter (fun u => ¬(∃ w' ∈ closedBall u, w' ∈ V2 S) ∧ r2 S u ≠ 1)
  have hR1out_empty : R1out = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu; rw [mem_filter] at hu
    exact R1_out_empty_of_not_S hn2 hn3 S hS hu.1 hu.2.1 hwS hu.2.2
  have hR1out : 2 * ∑ u ∈ R1out, def3 S u = 0 := by rw [hR1out_empty, Finset.sum_empty]; norm_num
  have hR1in := sum_R1in_eq_sum_sphere1 hn2 hn3 S hS w
  have hU1 := sum_U1_le_sum_sphere1 hn2 hn3 S hS w
  have hU2 := sum_U2_le_sum_sphere1 hn2 hn3 S hS w
  have hTA := sum_TypeA_eq_sum_sphere1 hn2 hn3 S hS w
  change 2 * ∑ u ∈ R1in, def3 S u = ∑ s ∈ sphere1 w ∩ S, if s ∈ R1in then 2 * def3 S s else 0 at hR1in
  change 2 * ∑ u ∈ U1, def3 S u ≤ ∑ s ∈ sphere1 w ∩ S, ∑ u ∈ U1.filter (fun u => s ∈ sphere1 u), 2 * def3 S u at hU1
  change 2 * ∑ u ∈ U2, def3 S u ≤ ∑ s ∈ sphere1 w ∩ S, ∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v at hU2
  change 2 * ∑ u ∈ TA, def3 S u = ∑ s ∈ sphere1 w ∩ S, ∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v at hTA
  have hs_bound : ∀ s ∈ sphere1 w ∩ S,
      (∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
      (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
      (if s ∈ R1in then 2 * def3 S s else 0) +
      (∑ u ∈ U1.filter (fun u => s ∈ sphere1 u), 2 * def3 S u) ≤ 12 := by
    intro s hs
    have hcore := N2s_sum_bound_core hn2 hn3 S hS hs
    set U2s := U2.filter (fun v => v ∈ sphere1 s)
    set TAs := TA.filter (fun v => v ∈ sphere1 s)
    set U1s := U1.filter (fun u => s ∈ sphere1 u)
    set N2s := (U2 ∪ TA).filter (fun v => v ∈ sphere1 s)
    have hdisj : Disjoint U2s TAs := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [mem_filter, mem_filter] at h1 h2; exact h2.1.2.2 h1.1.2.2.1
    have hN2_eq : N2s = U2s ∪ TAs := by ext v; simp only [N2s, U2s, TAs, mem_filter, mem_union]; tauto
    have hm_eq : N2s.card = U2s.card + TAs.card := by rw [hN2_eq, Finset.card_union_of_disjoint hdisj]
    have hN2 : ∀ v ∈ N2s, v ∈ Uw hn2 hn3 S hS w ∧ ¬(∃ w' ∈ closedBall v, w' ∈ V2 S) ∧ v ∉ S ∧ v ∈ sphere1 s := by
      intro v hv; rw [hN2_eq, mem_union] at hv
      rcases hv with h1 | h2
      · rw [mem_filter, mem_filter] at h1; exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.2, h1.2⟩
      · rw [mem_filter, mem_filter] at h2
        exact ⟨h2.1.1, h2.1.2.1, (TypeA_props hn2 hn3 S hS h2.1.1 h2.1.2.1 h2.1.2.2).2.1, h2.2⟩
    have hR1in_bnd : (if s ∈ R1in then 2 * def3 S s else 0) ≤
        2 * max 0 (3 - 2 * ((U2s.card + TAs.card : ℕ) : ℤ)) := by
      split_ifs with hsR
      · rw [mem_filter] at hsR
        have hs_U := hsR.1
        dsimp only [U] at hs_U
        rw [Uw, mem_filter] at hs_U
        have hs1 : 1 ≤ exc S s := by rw [mem_V1.mp (mem_filter.mp hs_U.1).1]
        have hwZ2 := not_S_V2_Vzeta2 hn2 S hS hw hwS
        have hw_s : w ∈ closedBall s := mem_closedBall.mpr (by have := (mem_inter.mp hs).1; rw [mem_sphere1, hamDist_symm] at this; omega)
        have hr2_ge1 : 1 ≤ r2 S s := Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨hw_s, hwZ2⟩⟩
        have hr0_s : U2s.card + TAs.card ≤ r0 S s := by
          rw [← hm_eq]; exact N2_subset_Vzeta0 hn2 hn3 S hS hs1 N2s hN2
        rw [def3]; omega
      · omega
    have hU1s_card : U1s.card ≤ 1 := by
      rw [Finset.card_le_one]; intro u1 hu1 u2 hu2
      rw [mem_filter, mem_filter] at hu1 hu2
      have hne1 : u1 ≠ s := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at hu1; omega
      have hne2 : u2 ≠ s := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at hu2; omega
      have hs_not_V2 : s ∉ V2 S := fun hs2 =>
        hu1.1.2.1 ⟨s, mem_closedBall.mpr (by have := hu1.2; rw [mem_sphere1] at this; omega), hs2⟩
      have hcard_s : (closedBall s ∩ S).card ≤ 2 := by
        have := card_inter_S_eq S hS s
        have : exc S s ≤ 1 := by by_contra hgt; exact hs_not_V2 (mem_V2.mpr (by omega))
        omega
      have hsub1 : {s, u1} ⊆ closedBall s ∩ S := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), (mem_inter.mp hs).2⟩
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by have := hu1.2; rw [mem_sphere1, hamDist_symm] at this; omega), hu1.1.2.2.2⟩
      have hsub2 : {s, u2} ⊆ closedBall s ∩ S := by
        intro a ha; simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), (mem_inter.mp hs).2⟩
        · exact mem_inter.mpr ⟨mem_closedBall.mpr (by have := hu2.2; rw [mem_sphere1, hamDist_symm] at this; omega), hu2.1.2.2.2⟩
      have h1 : closedBall s ∩ S = {s, u1} :=
        (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair hne1.symm]; exact hcard_s)).symm
      have h2 : closedBall s ∩ S = {s, u2} :=
        (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne2.symm]; exact hcard_s)).symm
      have hu2_in : u2 ∈ ({s, u1} : Finset (Q n)) := by rw [← h1, h2]; exact mem_insert_of_mem (mem_singleton_self u2)
      simp only [mem_insert, mem_singleton] at hu2_in
      exact (hu2_in.resolve_left hne2).symm
    have hU1s_bnd : ∑ u ∈ U1s, 2 * def3 S u ≤ 2 * max 0 (3 - 2 * ((U2s.card + TAs.card : ℕ) : ℤ)) := by
      rcases (by omega : U1s.card = 0 ∨ U1s.card = 1) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; omega
      · rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
        have hu_mem : u ∈ U1s := by rw [hu_eq]; exact mem_singleton_self u
        rw [hu_eq, Finset.sum_singleton]
        rw [mem_filter, mem_filter] at hu_mem
        have hne_su : s ≠ u := fun heq => by subst heq; rw [mem_sphere1, hamDist_self] at hu_mem; omega
        have hs_not_V2 : s ∉ V2 S := fun hs2 =>
          hu_mem.1.2.1 ⟨s, mem_closedBall.mpr (by have := hu_mem.2; rw [mem_sphere1] at this; omega), hs2⟩
        have hcard_s : (closedBall s ∩ S).card ≤ 2 := by
          have := card_inter_S_eq S hS s
          have : exc S s ≤ 1 := by by_contra hgt; exact hs_not_V2 (mem_V2.mpr (by omega))
          omega
        have hsub : {s, u} ⊆ closedBall s ∩ S := by
          intro a ha; simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact mem_inter.mpr ⟨mem_closedBall.mpr (by rw [hamDist_self]; omega), (mem_inter.mp hs).2⟩
          · exact mem_inter.mpr ⟨mem_closedBall.mpr (by have := hu_mem.2; rw [mem_sphere1, hamDist_symm] at this; omega), hu_mem.1.2.2.2⟩
        have hcb_s : closedBall s ∩ S = {s, u} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_su]; exact hcard_s)).symm
        have hr0_u := U1_r0_ge_N2 hn2 hn3 S hS hu_mem.1.1 hu_mem.1.2.1 hu_mem.1.2.2.1 hu_mem.1.2.2.2
          hs hu_mem.2 hcb_s N2s hN2
        rw [hm_eq] at hr0_u
        rw [def3, hu_mem.1.2.2.1]
        omega
    rcases hcore with ⟨hm3, hN2_bnd⟩
    set a := U2s.card
    set b := TAs.card
    change (∑ v ∈ U2s, 2 * def3 S v) + (∑ v ∈ TAs, def3 S v) ≤
      if a + b = 0 then (0 : ℤ)
      else if a + b = 1 then 6 * (a : ℤ) + 6 * (b : ℤ)
      else if a + b = 2 then 6 * (a : ℤ) + 4 * (b : ℤ)
      else 2 * (a : ℤ) + 2 * (b : ℤ) at hN2_bnd
    rcases (by omega : a + b = 0 ∨ a + b = 1 ∨ a + b = 2 ∨ a + b = 3) with hm0 | hm1 | hm2 | hm3'
    · rw [if_pos hm0] at hN2_bnd
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hU0 : ∑ v ∈ U2s, 2 * def3 S v = 0 := by rw [Finset.card_eq_zero.mp ha0, Finset.sum_empty]
      have hT0 : ∑ v ∈ TAs, def3 S v = 0 := by rw [Finset.card_eq_zero.mp hb0, Finset.sum_empty]
      rw [hm0] at hR1in_bnd hU1s_bnd
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) + ∑ u ∈ U1s, 2 * def3 S u ≤ 12
      omega
    · rw [if_neg (by omega), if_pos hm1] at hN2_bnd
      rw [hm1] at hR1in_bnd hU1s_bnd
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) + ∑ u ∈ U1s, 2 * def3 S u ≤ 12
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos hm2] at hN2_bnd
      rw [hm2] at hR1in_bnd hU1s_bnd
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) + ∑ u ∈ U1s, 2 * def3 S u ≤ 12
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hN2_bnd
      rw [hm3'] at hR1in_bnd hU1s_bnd
      change ∑ v ∈ U2s, 2 * def3 S v + ∑ v ∈ TAs, def3 S v + (if s ∈ R1in then 2 * def3 S s else 0) + ∑ u ∈ U1s, 2 * def3 S u ≤ 12
      omega
  have hsum_sp : ∑ s ∈ sphere1 w ∩ S,
      ((∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
       (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
       (if s ∈ R1in then 2 * def3 S s else 0) +
       (∑ u ∈ U1.filter (fun u => s ∈ sphere1 u), 2 * def3 S u)) ≤ 12 * ((sphere1 w ∩ S).card : ℤ) := by
    calc _ ≤ ∑ _s ∈ sphere1 w ∩ S, (12 : ℤ) := Finset.sum_le_sum hs_bound
      _ = 12 * ((sphere1 w ∩ S).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSp_card : (sphere1 w ∩ S).card = exc S w + 1 := by
    have := closedBall_inter_S_card_sub S hS w; rw [if_neg hwS] at this; exact this
  have hYw := bound_Yw S hS hw
  have hYw_le : 6 * ((Yw S w).card : ℤ) ≤ 6 * ((n : ℤ) - (exc S w : ℤ)) := by
    have hcs := closedBall_inter_S_card_sub S hS w
    have hsp_le : (sphere1 w ∩ S).card ≤ n := by
      simpa [card_sphere1] using Finset.card_le_card (Finset.inter_subset_left (s₁ := sphere1 w) (s₂ := S))
    rw [if_neg hwS] at hcs
    omega
  have hw2 : 2 ≤ exc S w := mem_V2.mp hw
  have h_distrib :
      (∑ s ∈ sphere1 w ∩ S,
        ((∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
         (∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
         (if s ∈ R1in then 2 * def3 S s else 0) +
         (∑ u ∈ U1.filter (fun u => s ∈ sphere1 u), 2 * def3 S u))) =
      (∑ s ∈ sphere1 w ∩ S, ∑ v ∈ U2.filter (fun v => v ∈ sphere1 s), 2 * def3 S v) +
      (∑ s ∈ sphere1 w ∩ S, ∑ v ∈ TA.filter (fun v => v ∈ sphere1 s), def3 S v) +
      (∑ s ∈ sphere1 w ∩ S, if s ∈ R1in then 2 * def3 S s else 0) +
      (∑ s ∈ sphere1 w ∩ S, ∑ u ∈ U1.filter (fun u => s ∈ sphere1 u), 2 * def3 S u) := by
    simp only [Finset.sum_add_distrib]
  have h_tot : 2 * ∑ u ∈ U, def3 S u ≤ 12 * ((exc S w : ℤ) + 1) := by
    rw [h_distrib, hSp_card] at hsum_sp
    push_cast at hsum_sp
    rw [hsplit]
    linarith [hR1in, hR1out, hU1, hU2, hTA, hsum_sp]
  have h_alg : 12 * ((exc S w : ℤ) + 1) + 6 * ((n : ℤ) - (exc S w : ℤ)) ≤
      6 * ((n : ℤ) - 3) * (exc S w : ℤ) := by
    have h1 : (0 : ℤ) ≤ 6 * ((n : ℤ) - 12) * ((exc S w : ℤ) - 2) := by
      apply mul_nonneg
      · apply mul_nonneg (by norm_num) (by omega)
      · omega
    have h2 : (0 : ℤ) ≤ 6 * ((exc S w : ℤ) - 2) := by omega
    have h3 : (0 : ℤ) ≤ 6 * ((n : ℤ) - 12) := by omega
    nlinarith
  omega

lemma local_charge_le {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn12 : 12 ≤ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) {w : Q n} (hw : w ∈ V2 S) :
    2 * ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u + 6 * ((Yw S w).card : ℤ) ≤
      6 * ((n : ℤ) - 3) * (exc S w : ℤ) := by
  by_cases hwS : w ∈ S
  · exact local_charge_w_in_S hn2 hn3 hn12 S hS hw hwS
  · exact local_charge_w_not_S hn2 hn3 hn12 S hS hw hwS

lemma surfeit_nonneg {n : ℕ} (hn2 : 2 ∣ n) (hn3 : 3 ∣ n) (hn12 : 12 ≤ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    0 ≤ ((n : ℤ) - 3) * excTotal S - ((2 ^ n : ℤ) - S.card) := by
  have hlb := surfeit_lower_bound hn2 S hS
  have hYw := sum_card_Yw_eq S
  have hUw := sum_Uw_def3_eq hn2 hn3 S hS
  have hsum : ∑ w ∈ V2 S, (2 * ∑ u ∈ Uw hn2 hn3 S hS w, def3 S u + 6 * ((Yw S w).card : ℤ)) ≤
      ∑ w ∈ V2 S, 6 * ((n : ℤ) - 3) * (exc S w : ℤ) :=
    Finset.sum_le_sum fun w hw => local_charge_le hn2 hn3 hn12 S hS hw
  have hYwZ : ∑ w ∈ V2 S, ((Yw S w).card : ℤ) = ((Vzeta2 S).card : ℤ) := by exact_mod_cast hYw
  have hg : ∑ w ∈ V2 S, 6 * ((n : ℤ) - 3) * (exc S w : ℤ) =
      2 * (3 * ((n : ℤ) - 3) * ∑ w ∈ V2 S, (exc S w : ℤ)) := by
    rw [← Finset.mul_sum]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hUw, hYwZ, hg] at hsum
  omega

lemma card_dom_ge {n : ℕ} (hn0 : 0 < n) (hn6 : 6 ∣ n) (S : Finset (Q n))
    (hS : OMA.S_arxiv_2203_16901.IsDominating n S) :
    ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ) ^ 2 - 2 * n - 2) ≤ (S.card : ℝ) := by
  have hn_ge6 : 6 ≤ n := Nat.le_of_dvd hn0 hn6
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 2 * n - 2 := by
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge6
    nlinarith
  rw [div_le_iff₀ hden_pos]
  by_cases hn12 : 12 ≤ n
  · have hn2 : 2 ∣ n := dvd_trans ⟨3, by norm_num⟩ hn6
    have hn3 : 3 ∣ n := dvd_trans ⟨2, by norm_num⟩ hn6
    have hsur := surfeit_nonneg hn2 hn3 hn12 S hS
    have hexc := sum_exc S hS
    have hle_2n : 2 ^ n ≤ (n + 1) * S.card := by
      have hcov : ∑ v : Q n, (closedBall v ∩ S).card = (n + 1) * S.card := by
        calc ∑ v : Q n, (closedBall v ∩ S).card
            = ∑ v : Q n, ∑ s ∈ S, (if s ∈ closedBall v then 1 else 0) := by
              congr 1; ext v
              rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
              congr 1; ext s; simp [Finset.inter_comm]
          _ = ∑ s ∈ S, ∑ v : Q n, (if s ∈ closedBall v then 1 else 0) := Finset.sum_comm
          _ = ∑ s ∈ S, (closedBall s).card := by
              congr 1; ext s
              rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
              congr 1; ext v; simp [mem_closedBall_symm]
          _ = ∑ _s ∈ S, (n + 1) := by congr 1; ext s; exact card_closedBall s
          _ = (n + 1) * S.card := by simp [mul_comm]
      calc 2 ^ n = ∑ _v : Q n, (1 : ℕ) := by simp
        _ ≤ ∑ v : Q n, (closedBall v ∩ S).card :=
            Finset.sum_le_sum fun v _ => (isDominating_iff S).mp hS v
        _ = (n + 1) * S.card := hcov
    have hexcZ : excTotal S = ((n : ℤ) + 1) * (S.card : ℤ) - (2 ^ n : ℤ) := by
      have hZ1 : (∑ v : Q n, (exc S v : ℤ)) = (((n + 1) * S.card - 2 ^ n : ℕ) : ℤ) := by
        exact_mod_cast hexc
      rw [excTotal, hZ1, Int.ofNat_sub hle_2n]
      push_cast
      rfl
    rw [hexcZ] at hsur
    have hZ : ((n : ℤ) - 2) * (2 ^ n : ℤ) ≤ ((n : ℤ) ^ 2 - 2 * (n : ℤ) - 2) * (S.card : ℤ) := by
      nlinarith
    have hR : ((n : ℝ) - 2) * 2 ^ n ≤ ((n : ℝ) ^ 2 - 2 * n - 2) * (S.card : ℝ) := by
      exact_mod_cast hZ
    linarith
  · have hn_eq6 : n = 6 := by
      rcases hn6 with ⟨k, rfl⟩
      have : k = 1 := by omega
      subst this; norm_num
    subst hn_eq6
    have h12 : (12 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_dom_six_ge_twelve S hS
    norm_num
    linarith

lemma main_proof : ∀ n : ℕ, 0 < n → 6 ∣ n →
    ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ) ^ 2 - 2 * n - 2) ≤ (OMA.S_arxiv_2203_16901.domNum n : ℝ) := by
  intro n hn0 hn6
  let A := {k : ℕ | ∃ S : Finset (Q n), S.card = k ∧ OMA.S_arxiv_2203_16901.IsDominating n S}
  have hne : A.Nonempty := by
    refine ⟨(Finset.univ : Finset (Q n)).card, Finset.univ, rfl, fun v => Or.inl (Finset.mem_univ v)⟩
  rcases Nat.sInf_mem hne with ⟨S, hScard, hSdom⟩
  change ((n : ℝ) - 2) * 2 ^ n / ((n : ℝ) ^ 2 - 2 * n - 2) ≤ ((sInf A : ℕ) : ℝ)
  rw [← hScard]
  exact card_dom_ge hn0 hn6 S hSdom

end OMA.P_arxiv_2203_16901

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_16901.main :=
  OMA.P_arxiv_2203_16901.main_proof
