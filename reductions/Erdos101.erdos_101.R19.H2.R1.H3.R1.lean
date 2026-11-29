import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1

/-!
Choose two seed secants for each point on a counted line. For a fixed seed,
every point whose support uses it lies on a secant to another seed. Each such
secant contains at most four points.
This bounds the cost of separating the supports into four disjoint seed sets
by a constant times the product of the point count and the seed count.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1

open Finset
open scoped Classical

/-- Separate the supports of a linear family of four-element blocks.
A fixed vertex conflicts with at most 16 times the seed size other vertices.
Each conflicting pair spoils at most one block. On a remaining block order the
two marked vertices first. A uniform four-coloring of the seeds respects this
order on all four supports with probability at least 4 to the power −16.
A vertex with monochromatic nonempty support inherits its seed color. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] (P W M : Finset α) (G : Finset β)
    (B : β → Finset α) (S : α → Finset α),
    (∀ f ∈ G, B f ⊆ P ∧ (B f).card = 4 ∧ 2 ≤ ((B f) ∩ M).card) →
    (∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ p ∈ B f, ∀ q ∈ B f, p ∈ B g → q ∈ B g → p = q) →
    (∀ p ∈ G.biUnion B, (S p).Nonempty ∧ S p ⊆ W ∧ (S p).card ≤ 4) →
    (∀ a ∈ W, ((G.biUnion B).filter fun p => a ∈ S p).card ≤ 4 * W.card) →
    ∃ (c d : α → Fin 4) (F : Finset β), F ⊆ G ∧
      G.card ≤ 16 * P.card * W.card + 4 ^ 16 * F.card ∧
      ∀ f ∈ F, ∀ i : Fin 4, ∃ p ∈ B f, d p = i ∧
        (i.val < 2 → p ∈ M) ∧ ∀ a ∈ S p, c a = i

/-- Four-partite transversal estimate. Each point class can be reconstructed
using only its own seed set. Every counted line meets all four classes, and the
first two classes consist entirely of points on two full coordinate fibers. -/
def H2 : Prop :=
  let onGraph (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P F : Finset (ℝ × ℝ))
    (W A : Fin 4 → Finset (ℝ × ℝ)),
    let column (x : ℝ) := (P.filter fun p => p.1 = x).card
    let row (y : ℝ) := (P.filter fun p => p.2 = y).card
    N ≤ P.card → ((∀ x, column x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits P f).card ≤ 4) →
    (univ.biUnion W) ⊆ P → (univ.biUnion W).card ^ 3 ≤ P.card ^ 2 →
    (∀ i j, i ≠ j → Disjoint (W i) (W j) ∧ Disjoint (A i) (A j)) →
    (∀ i, A i ⊆ P) →
    (∀ i : Fin 4, i.val < 2 → ∀ p ∈ A i, column p.1 = 3 ∧ row p.2 = 3) →
    (∀ i, ∀ p ∈ A i, ∃ g h : ℝ × ℝ,
      (hits P g).card = 4 ∧ (hits P h).card = 4 ∧ g ≠ h ∧ onGraph g p ∧ onGraph h p ∧
      2 ≤ (hits ((W i).erase p) g).card ∧ 2 ≤ (hits ((W i).erase p) h).card) →
    (∀ f ∈ F, ∀ i, ∃ p ∈ A i, onGraph f p) →
    (F.card : ℝ) < ε * (P.card : ℝ) ^ 2

lemma slope_intersection {f g p q : ℝ × ℝ} (hfg : f ≠ g)
    (hp : p.2 = f.1 * p.1 + f.2) (hp' : p.2 = g.1 * p.1 + g.2)
    (hq : q.2 = f.1 * q.1 + f.2) (hq' : q.2 = g.1 * q.1 + g.2) : p = q := by
  have hs : f.1 ≠ g.1 := by
    intro he
    apply hfg
    exact Prod.ext he (by rw [he] at hp; linarith)
  have hz : (f.1 - g.1) * (p.1 - q.1) = 0 := by nlinarith only [hp, hp', hq, hq']
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs))
  exact Prod.ext hx (by rw [hx] at hp; linarith)

private lemma chord_eq {a b g : ℝ × ℝ} (hne : a ≠ b)
    (ha : a.2 = g.1 * a.1 + g.2) (hb : b.2 = g.1 * b.1 + g.2) :
    ((b.2 - a.2) / (b.1 - a.1), a.2 - (b.2 - a.2) / (b.1 - a.1) * a.1) = g := by
  have hx : b.1 ≠ a.1 := by
    intro h
    exact hne (Prod.ext h.symm (by rw [h] at hb; linarith))
  have hs : (b.2 - a.2) / (b.1 - a.1) = g.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
    rw [ha, hb]
    ring
  exact Prod.ext hs (by dsimp; rw [hs, ha]; ring)

private lemma seed_error (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n w : ℕ, N ≤ n → w ^ 3 ≤ n ^ 2 →
      16 * (n : ℝ) * (w : ℝ) ≤ ε / 2 * (n : ℝ) ^ 2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((32 / ε) ^ 3)
  refine ⟨N, fun n w hn hw => ?_⟩
  have hn' : (32 / ε) ^ 3 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < (32 / ε) ^ 3).trans hn'
  have hscale : 32 ^ 3 < ε ^ 3 * (n : ℝ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos he _)] at hn'
    simpa [mul_comm] using hn'
  have hw' : (w : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by exact_mod_cast hw
  have hcube : (32 * (w : ℝ)) ^ 3 ≤ (ε * (n : ℝ)) ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hw' (by norm_num : 0 ≤ (32 : ℝ)^3),
      mul_lt_mul_of_pos_right hscale (sq_pos_of_pos hnpos)]
  have hlin : 32 * (w : ℝ) ≤ ε * n := by
    by_contra! h
    exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ h (by positivity) (by decide))
  nlinarith only [mul_le_mul_of_nonneg_right hlin hnpos.le]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R1.H3 := by
  classical
  intro extract sparse ε he
  let K : ℕ := 4 ^ 16
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  obtain ⟨N, hN⟩ := sparse (ε / (2 * K)) (by positivity)
  obtain ⟨L, hL⟩ := seed_error ε he
  refine ⟨max N L, ?_⟩
  intro P W G column row hn cap sub size rich recovered
  let onG (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (U : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := U.filter (onG f)
  let B := hits P
  let V := G.biUnion B
  let M := P.filter (fun p => column p.1 = 3 ∧ row p.2 = 3)
  let chord (a b : ℝ × ℝ) : ℝ × ℝ :=
    ((b.2-a.2)/(b.1-a.1), a.2-(b.2-a.2)/(b.1-a.1)*a.1)
  let recov (U : Finset (ℝ × ℝ)) (p : ℝ × ℝ) := ∃ g h,
    (B g).card = 4 ∧ (B h).card = 4 ∧ g ≠ h ∧ onG g p ∧ onG h p ∧
    2 ≤ (hits (U.erase p) g).card ∧ 2 ≤ (hits (U.erase p) h).card
  have hpP {p} (hp : p ∈ V) : p ∈ P := by
    obtain ⟨f, _, hf⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hf).1
  have certificate (p : ℝ × ℝ) (hp : p ∈ V) :
      ∃ T : Finset (ℝ × ℝ), T.Nonempty ∧ T ⊆ W ∧ T.card ≤ 4 ∧
        (∀ a ∈ T, ∃ b ∈ W, p ∈ B (chord a b)) ∧
        ∀ U : Finset (ℝ × ℝ), T ⊆ U → recov U p := by
    obtain ⟨f,hf,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨g,h,hg,hh,hne,hgp,hhp,sg,sh⟩ := recovered f hf p hp'
    have base (l : ℝ × ℝ) (hl : onG l p) (s : 2 ≤ (hits (W.erase p) l).card) :
        ∃ T : Finset (ℝ × ℝ), T.Nonempty ∧ T ⊆ W ∧ T.card = 2 ∧
          (∀ a ∈ T, ∃ b ∈ W, p ∈ B (chord a b)) ∧
          ∀ U : Finset (ℝ × ℝ), T ⊆ U → 2 ≤ (hits (U.erase p) l).card := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp s
      obtain ⟨hea, hag⟩ := mem_filter.mp ha
      obtain ⟨heb, hbg⟩ := mem_filter.mp hb
      obtain ⟨hpa, haW⟩ := mem_erase.mp hea
      obtain ⟨hpb, hbW⟩ := mem_erase.mp heb
      have hpl : p ∈ B l := mem_filter.mpr ⟨hpP hp, hl⟩
      refine ⟨{a,b}, ⟨a, by simp⟩, insert_subset_iff.mpr ⟨haW, singleton_subset_iff.mpr hbW⟩, card_pair hab, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨b, hbW, by rw [show chord x b = l from chord_eq hab hag hbg]; exact hpl⟩
        · exact ⟨a, haW, by rw [show chord x a = l from chord_eq hab.symm hbg hag]; exact hpl⟩
      · intro U hU
        rw [← card_pair hab]
        apply card_le_card
        apply insert_subset_iff.mpr
        exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hpa, hU (by simp)⟩, hag⟩,
          singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hpb, hU (by simp)⟩, hbg⟩)⟩
    obtain ⟨T,hT,tW,tc,tb,tu⟩ := base g hgp sg
    obtain ⟨D,_,dW,dc,db,du⟩ := base h hhp sh
    refine ⟨T ∪ D, hT.mono subset_union_left, union_subset tW dW, ?_, ?_, ?_⟩
    · calc
        _ ≤ T.card + D.card := card_union_le ..
        _ = _ := by rw [tc, dc]
    · intro a ha
      exact (mem_union.mp ha).elim (tb a) (db a)
    · intro U hU
      exact ⟨g,h,hg,hh,hne,hgp,hhp,tu U (subset_union_left.trans hU),
        du U (subset_union_right.trans hU)⟩
  let S (p : ℝ × ℝ) := if hp : p ∈ V then (certificate p hp).choose else ∅
  have spec (p) (hp : p ∈ V) := (certificate p hp).choose_spec
  have simple (p) (hp : p ∈ V) : S p = (certificate p hp).choose := dif_pos hp
  have freq (a) (_ : a ∈ W) : (V.filter fun p => a ∈ S p).card ≤ 4 * W.card := by
    calc
      _ ≤ (W.biUnion fun b => B (chord a b)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hv,ha⟩ := mem_filter.mp hp
        rw [simple p hv] at ha
        exact mem_biUnion.mpr ((spec p hv).2.2.2.1 a ha)
      _ ≤ ∑ b ∈ W, (B (chord a b)).card := card_biUnion_le
      _ ≤ ∑ _b ∈ W, 4 := sum_le_sum (fun b _ => cap.2.2 (chord a b))
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨c,d,F,hFG,bound,rain⟩ := extract _ _ P W M G B S (by
    intro f hf
    have hi : B f ∩ M = (B f).filter (fun p => column p.1 = 3 ∧ row p.2 = 3) := by
      ext p
      simp only [M, B, hits, mem_inter, mem_filter]
      tauto
    exact ⟨filter_subset .., (rich f hf).1, by rw [hi]; exact (rich f hf).2⟩) (by
    intro f _ g _ hfg p hp q hq hp' hq'
    exact slope_intersection hfg (mem_filter.mp hp).2 (mem_filter.mp hp').2
      (mem_filter.mp hq).2 (mem_filter.mp hq').2) (by
    intro p hp
    rw [simple p hp]
    exact ⟨(spec p hp).1, (spec p hp).2.1, (spec p hp).2.2.1⟩) freq
  let U (i : Fin 4) := W.filter fun a => c a = i
  let A (i : Fin 4) := V.filter fun p => d p = i ∧ (i.val < 2 → p ∈ M) ∧ S p ⊆ U i
  have uW : univ.biUnion U ⊆ W := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  have hsmall := hN P F U A ((le_max_left ..).trans hn) cap (uW.trans sub)
    ((Nat.pow_le_pow_left (card_le_card uW) 3).trans size) (by
      intro i j hij
      constructor
      · apply disjoint_left.mpr
        intro a ha hb
        exact hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      · apply disjoint_left.mpr
        intro a ha hb
        exact hij ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)) (by
      intro i p hp
      exact hpP (mem_filter.mp hp).1) (by
      intro i hi p hp
      exact (mem_filter.mp ((mem_filter.mp hp).2.2.1 hi)).2) (by
      intro i p hp
      obtain ⟨hv,_,_,hs⟩ := mem_filter.mp hp
      rw [simple p hv] at hs
      exact (spec p hv).2.2.2.2 _ hs) (by
      intro f hf i
      obtain ⟨p,hp,hd,hm,hc⟩ := rain f hf i
      have hv : p ∈ V := mem_biUnion.mpr ⟨f,hFG hf,hp⟩
      refine ⟨p, mem_filter.mpr ⟨hv,hd,hm,?_⟩, (mem_filter.mp hp).2⟩
      intro a ha
      have hs := (spec p hv).2.1
      rw [← simple p hv] at hs
      exact mem_filter.mpr ⟨hs ha,hc a ha⟩)
  have err := hL P.card W.card ((le_max_right ..).trans hn) size
  have bound' : (G.card : ℝ) ≤ 16 * (P.card : ℝ) * (W.card : ℝ) + (K : ℝ) * (F.card : ℝ) := by
    exact_mod_cast bound
  have small' := mul_lt_mul_of_pos_left hsmall hK
  have hid : (K : ℝ) * (ε / (2 * K) * (P.card : ℝ)^2) = ε / 2 * (P.card : ℝ)^2 := by
    field_simp
  rw [hid] at small'
  calc
    _ ≤ _ := bound'
    _ < _ := add_lt_add_of_le_of_lt err small'
    _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1
