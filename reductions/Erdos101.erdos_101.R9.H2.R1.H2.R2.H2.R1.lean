import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2

/-! Normalizing three anchors gives an affine pair-counting problem for five pencils. Lines through
the exceptional points contribute at most linearly in the size of the point set. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1

open scoped Classical

/-- Use three noncollinear anchors as a projective basis and write the points
off the coordinate sides as (x,y,1). The three anchor pencils are the level
sets of x, y and y/x. The sides contain at most twelve points. Removing these and the two remaining anchors costs
at most fourteen points. Exclude their joins to distinct anchors from the
choice of endpoints, costing at most 14 + 5 * 14 * 4 points altogether.
Each four-point line to an anchor then supplies a triple of retained points. -/
def H1 : Prop :=
  ∀ (V S : Finset (Fin 3 → ℝ)),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    (∀ v ∈ V, v ≠ 0) → (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) → S ⊆ V → S.card = 5 →
    ∃ (P : Finset (ℝ × ℝ)) (A E : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ × ℝ),
      let fiber := fun (a : Fin 3 → ℝ) (p : ℝ × ℝ) => P.filter fun q =>
        a 0 * (p.2 - q.2) + a 1 * (q.1 - p.1) + a 2 * (p.1 * q.2 - p.2 * q.1) = 0
      E.card ≤ 294 ∧ P.card ≤ V.card ∧ V.card ≤ P.card + 14 ∧
      A.card = 5 ∧ (∀ i : Fin 3, Pi.single i 1 ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ t : ℝ, a ≠ t • b) ∧
      (∀ p ∈ P, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ (∀ a ∈ A, ∀ p ∈ P, (fiber a p).card ≤ 3) ∧
      (∀ m k : ℝ, (P.filter fun p => p.2 = m * p.1 + k).card ≤ 4) ∧
      Set.MapsTo f (↑(V \ E)) (↑P) ∧ Set.InjOn f (↑(V \ E)) ∧
      (∀ v ∈ V \ E, (∀ a ∈ S, a ≠ v ∧ ∃ l, four l ∧ inc l a ∧ inc l v) →
        ∀ a ∈ A, (fiber a (f v)).card = 3) ∧
      ∀ w, four w → Disjoint (V.filter (inc w)) E →
        ∃ m k : ℝ, ∀ v ∈ V.filter (inc w), (f v).2 = m * (f v).1 + k

/-- Count ordered pairs on four-point affine lines when both endpoints belong
to full triples in each of the five pencils. The determinant defining a
fiber tests collinearity with its center, including centers at infinity. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (P : Finset (ℝ × ℝ)) (A : Finset (Fin 3 → ℝ)),
    let fiber := fun (a : Fin 3 → ℝ) (p : ℝ × ℝ) => P.filter fun q =>
      a 0 * (p.2 - q.2) + a 1 * (q.1 - p.1) + a 2 * (p.1 * q.2 - p.2 * q.1) = 0
    let full := fun p => ∀ a ∈ A, (fiber a p).card = 3
    let line := fun (m k : ℝ) => P.filter fun p => p.2 = m * p.1 + k
    N ≤ P.card → A.card = 5 → (∀ i : Fin 3, Pi.single i 1 ∈ A) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ t : ℝ, a ≠ t • b) → (∀ p ∈ P, p.1 ≠ 0 ∧ p.2 ≠ 0) → (∀ a ∈ A, ∀ p ∈ P, (fiber a p).card ≤ 3) →
    (∀ m k, (line m k).card ≤ 4) →
    (((P ×ˢ P).filter fun q => q.1 ≠ q.2 ∧ full q.1 ∧ full q.2 ∧
      ∃ m k, (line m k).card = 4 ∧ q.1 ∈ line m k ∧ q.2 ∈ line m k).card : ℝ) <
      δ * (P.card : ℝ) ^ 2

/-- A line meeting an exceptional point is determined by that point and
one other point on the line. -/
lemma count_exceptional {α β : Type} [DecidableEq α] [DecidableEq β]
    (V E : Finset α) (B : Finset β) (pts : β → Finset α)
    (hit : ∀ w ∈ B, ∃ p ∈ E, p ∈ pts w)
    (other : ∀ w ∈ B, ∀ p ∈ pts w, ∃ q ∈ V, q ∈ pts w ∧ p ≠ q)
    (det : ∀ w ∈ B, ∀ z ∈ B, ∀ p ∈ pts w, ∀ q ∈ pts w,
      p ≠ q → p ∈ pts z → q ∈ pts z → w = z) :
    B.card ≤ E.card * V.card := by
  classical
  choose p hpE hp using fun w : B => hit w w.property
  choose q hqV hq hpq using fun w : B => other w w.property (p w) (hp w)
  let pair (w : B) : E × V := (⟨p w, hpE w⟩, ⟨q w, hqV w⟩)
  have hinj : Function.Injective pair := by
    intro w z he
    have he₁ : p w = p z := congrArg (fun t => t.1.val) he
    have he₂ : q w = q z := congrArg (fun t => t.2.val) he
    exact Subtype.ext (det w w.property z z.property _ (hp w) _ (hq w) (hpq w)
      (he₁ ▸ hp z) (he₂ ▸ hq z))
  simpa using Fintype.card_le_of_injective pair hinj

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H2 := by
  classical
  intro chart sparse η hη
  obtain ⟨M, bound⟩ := sparse (η / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (588 / η)
  refine ⟨max (M + 14) K, ?_⟩
  intro V
  dsimp only
  intro hN hn hi hcap S hSV hS L hL hlines
  let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let pts := fun w => V.filter (inc w)
  obtain ⟨P, A, E, f, hE, hPV, hVP, hA, hbasis, hAsep, htorus, hfiber, hline, hmap, hinj, hfull, haff⟩ :=
    chart V S hn hi hcap hSV hS
  have hM : M ≤ P.card := by omega
  let fiber := fun (a : Fin 3 → ℝ) (p : ℝ × ℝ) => P.filter fun q =>
    a 0 * (p.2 - q.2) + a 1 * (q.1 - p.1) + a 2 * (p.1 * q.2 - p.2 * q.1) = 0
  let full := fun p => ∀ a ∈ A, (fiber a p).card = 3
  let line := fun (m k : ℝ) => P.filter fun p => p.2 = m * p.1 + k
  let pairs := (P ×ˢ P).filter fun q => q.1 ≠ q.2 ∧ full q.1 ∧ full q.2 ∧
    ∃ m k, (line m k).card = 4 ∧ q.1 ∈ line m k ∧ q.2 ∈ line m k
  have small : (pairs.card : ℝ) < η / 2 * (P.card : ℝ) ^ 2 :=
    bound P A hM hA hbasis hAsep htorus hfiber hline
  have det {w z p q} (hw : w ∈ L) (hz : z ∈ L) (hp : p ∈ pts w) (hq : q ∈ pts w)
      (hpq : p ≠ q) (hp' : p ∈ pts z) (hq' : q ∈ pts z) : w = z := by
    obtain ⟨hpV, hwp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqV, hwq⟩ := Finset.mem_filter.mp hq
    obtain ⟨t, ht⟩ := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (hn q hqV) (hi p hpV q hqV hpq) (hlines z hz).1.1 hwp hwq
      (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2
    exact Classical.byContradiction fun h => hL w hw z hz h t ht
  let G := L.filter fun w => Disjoint (pts w) E
  let B := L \ G
  have bad : B.card ≤ E.card * V.card := by
    apply count_exceptional V E B pts
    · intro w hw
      obtain ⟨hwL, hwG⟩ := Finset.mem_sdiff.mp hw
      have hnd : ¬ Disjoint (pts w) E := fun hd => hwG (Finset.mem_filter.mpr ⟨hwL, hd⟩)
      obtain ⟨p, hp, hpE⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨p, hpE, hp⟩
    · intro w hw p _
      have hc : (pts w).card = 4 := (hlines w (Finset.mem_sdiff.mp hw).1).1.2
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < (pts w).card) p
      exact ⟨q, (Finset.mem_filter.mp hq).1, hq, Ne.symm hqp⟩
    · intro w hw z hz p hp q hq
      exact det (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hz).1 hp hq
  have good (w : G) : w.val ∈ L ∧ Disjoint (pts w.val) E := Finset.mem_filter.mp w.property
  have kept (w : G) {v} (hv : v ∈ pts w.val) : v ∈ V \ E :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, Finset.disjoint_left.mp (good w).2 hv⟩
  choose b hb c hc hbc hwb hwc link using fun w : G => (hlines w.val (good w).1).2
  have mb (w : G) : b w ∈ pts w.val := Finset.mem_filter.mpr ⟨hb w, hwb w⟩
  have mc (w : G) : c w ∈ pts w.val := Finset.mem_filter.mpr ⟨hc w, hwc w⟩
  let pair (w : G) := (f (b w), f (c w))
  have member (w : G) : pair w ∈ pairs := by
    have hw := (hlines w.val (good w).1).1
    obtain ⟨m, k, he⟩ := haff w.val hw (good w).2
    have onLine {v} (hv : v ∈ pts w.val) : f v ∈ line m k :=
      Finset.mem_filter.mpr ⟨hmap (kept w hv), he v hv⟩
    have cardle := Finset.card_le_card_of_injOn f (fun v hv => onLine hv :
      Set.MapsTo f (↑(pts w.val)) (↑(line m k)))
      (fun _ hu _ hv => hinj (kept w hu) (kept w hv))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hmap (kept w (mb w)), hmap (kept w (mc w))⟩,
      fun h => hbc w (hinj (kept w (mb w)) (kept w (mc w)) h), ?_, ?_,
      m, k, le_antisymm (hline m k) (hw.2 ▸ cardle), onLine (mb w), onLine (mc w)⟩
    · exact hfull _ (kept w (mb w)) fun a ha => link w a ha _ (by simp)
    · exact hfull _ (kept w (mc w)) fun a ha => link w a ha _ (by simp)
  let index (w : G) : pairs := ⟨pair w, member w⟩
  have unique : Function.Injective index := by
    intro w z he
    have he₁ := hinj (kept w (mb w)) (kept z (mb z)) (congrArg (fun t => t.val.1) he)
    have he₂ := hinj (kept w (mc w)) (kept z (mc z)) (congrArg (fun t => t.val.2) he)
    exact Subtype.ext (det (good w).1 (good z).1 (mb w) (mc w) (hbc w)
      (he₁ ▸ mb z) (he₂ ▸ mc z))
  have goodCard : G.card ≤ pairs.card := by simpa using Fintype.card_le_of_injective index unique
  have sumCards : B.card + G.card = L.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hlarge : 588 ≤ η * (V.card : ℝ) := by
    have hKV : (K : ℝ) ≤ V.card := by exact_mod_cast (le_max_right (M + 14) K).trans hN
    linarith [mul_le_mul_of_nonneg_left hKV hη.le, (div_lt_iff₀ hη).mp hK]
  have hbadNat := bad.trans (Nat.mul_le_mul_right V.card hE)
  have hbadReal : (B.card : ℝ) ≤ 294 * (V.card : ℝ) := by exact_mod_cast hbadNat
  have hbadHalf : (B.card : ℝ) ≤ η / 2 * (V.card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (Nat.cast_nonneg (α := ℝ) V.card)]
  have hgoodHalf : (G.card : ℝ) < η / 2 * (V.card : ℝ) ^ 2 := calc
    _ ≤ (pairs.card : ℝ) := by exact_mod_cast goodCard
    _ < _ := small.trans_le (by gcongr)
  rw [← sumCards, Nat.cast_add]
  linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1
