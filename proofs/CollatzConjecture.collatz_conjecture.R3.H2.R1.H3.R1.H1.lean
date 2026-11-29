import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

-- Proof of CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H1 (Crandall 1978 Power-Law Predecessor Tree)
-- Credit: @Twalways

/-!
# Crandall (1978) Binary Predecessor Tree (`>= 2^L` distinct odd predecessors `<= 64^L * b`)

For every odd integer `x` with `¬ 3 ∣ x`:
* If `x % 6 = 5`, the three inverse Collatz children `(8x - 1)/3`, `(32x - 1)/3`, `(128x - 1)/3`
  are all odd, `< 64 * x`, satisfy `oddPart (3 * c + 1) = x`, and cover all three residues mod `3`,
  so exactly two are not divisible by `3`.
* If `x % 6 = 1`, the three inverse Collatz children `(4x - 1)/3`, `(16x - 1)/3`, `(64x - 1)/3`
  have the same properties.

Iterating these two children (`leftChild`, `rightChild`) to depth `L` from any `b` with `b % 6 = 5`
produces an injection `Finset.range (2 ^ L) -> Finset.range (64 ^ L * b + 1)` into the odd
non-multiples-of-3 reaching `b`, proving Crandall's `X^(1/6)` predecessor lower bound.
-/

open CollatzConjecture

private def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

private lemma oddPart_of_odd {x : ℕ} (hx : x % 2 = 1) : oddPart x = x := by
  cases x with
  | zero => omega
  | succ k =>
    unfold oddPart
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma oddPart_two_mul {m : ℕ} (hm : 0 < m) : oddPart (2 * m) = oddPart m := by
  cases h : 2 * m with
  | zero => omega
  | succ k =>
    conv_lhs => unfold oddPart
    have hev : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = m := by omega
    simp [hev, hdiv]

private lemma oddPart_two_pow_mul : ∀ k x : ℕ, x % 2 = 1 → oddPart (2 ^ k * x) = x
  | 0, x, hx => by simpa using oddPart_of_odd hx
  | k + 1, x, hx => by
    have hpos : 0 < 2 ^ k * x := Nat.mul_pos (pow_pos (by decide : 0 < 2) k) (by omega)
    rw [pow_succ', mul_assoc, oddPart_two_mul hpos]
    exact oddPart_two_pow_mul k x hx

private lemma collatz_even_pow : ∀ e x : ℕ, collatzStep^[e] (2 ^ e * x) = x
  | 0, x => by simp
  | e + 1, x => by
    rw [Function.iterate_succ_apply]
    have he : Even (2 ^ (e + 1) * x) := by
      rw [pow_succ', mul_assoc]
      exact even_two_mul _
    have hstep : collatzStep (2 ^ (e + 1) * x) = 2 ^ e * x := by
      simp only [collatzStep, if_pos he]
      rw [pow_succ', mul_assoc]
      omega
    rw [hstep]
    exact collatz_even_pow e x

private lemma collatz_odd_reach {c x e : ℕ} (hc : c % 2 = 1) (h3 : 3 * c + 1 = 2 ^ e * x) :
    ∃ t : ℕ, collatzStep^[t] c = x := by
  refine ⟨e + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have ho : ¬ Even c := by rw [Nat.even_iff]; omega
  have hstep : collatzStep c = 2 ^ e * x := by
    simp only [collatzStep, if_neg ho, h3]
  rw [hstep]
  exact collatz_even_pow e x

private def childPair (x : ℕ) : ℕ × ℕ :=
  if x % 6 = 5 then
    let c1 := (8 * x - 1) / 3
    let c2 := (32 * x - 1) / 3
    let c3 := (128 * x - 1) / 3
    if c1 % 3 = 0 then (c2, c3)
    else if c2 % 3 = 0 then (c1, c3)
    else (c1, c2)
  else
    let z1 := (4 * x - 1) / 3
    let z2 := (16 * x - 1) / 3
    let z3 := (64 * x - 1) / 3
    if z1 % 3 = 0 then (z2, z3)
    else if z2 % 3 = 0 then (z1, z3)
    else (z1, z2)

private lemma childPair_spec {x : ℕ} (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) :
    let (u, v) := childPair x
    u % 2 = 1 ∧ v % 2 = 1 ∧ ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧
    u < v ∧ v < 64 * x ∧
    oddPart (3 * u + 1) = x ∧ oddPart (3 * v + 1) = x ∧
    (∃ t : ℕ, collatzStep^[t] u = x) ∧ (∃ t : ℕ, collatzStep^[t] v = x) := by
  have hmod6 : x % 6 = 5 ∨ x % 6 = 1 := by omega
  rcases hmod6 with h5 | h1
  · simp only [childPair, if_pos h5]
    set c1 := (8 * x - 1) / 3
    set c2 := (32 * x - 1) / 3
    set c3 := (128 * x - 1) / 3
    have hc1_eq : 3 * c1 + 1 = 2 ^ 3 * x := by omega
    have hc2_eq : 3 * c2 + 1 = 2 ^ 5 * x := by omega
    have hc3_eq : 3 * c3 + 1 = 2 ^ 7 * x := by omega
    have hc1_odd : c1 % 2 = 1 := by omega
    have hc2_odd : c2 % 2 = 1 := by omega
    have hc3_odd : c3 % 2 = 1 := by omega
    have hr1 : ∃ t, collatzStep^[t] c1 = x := collatz_odd_reach hc1_odd hc1_eq
    have hr2 : ∃ t, collatzStep^[t] c2 = x := collatz_odd_reach hc2_odd hc2_eq
    have hr3 : ∃ t, collatzStep^[t] c3 = x := collatz_odd_reach hc3_odd hc3_eq
    have ho1 : oddPart (3 * c1 + 1) = x := by rw [hc1_eq]; exact oddPart_two_pow_mul 3 x hodd
    have ho2 : oddPart (3 * c2 + 1) = x := by rw [hc2_eq]; exact oddPart_two_pow_mul 5 x hodd
    have ho3 : oddPart (3 * c3 + 1) = x := by rw [hc3_eq]; exact oddPart_two_pow_mul 7 x hodd
    by_cases h10 : c1 % 3 = 0
    · simp only [if_pos h10]
      exact ⟨hc2_odd, hc3_odd, by omega, by omega, by omega, by omega, ho2, ho3, hr2, hr3⟩
    · simp only [if_neg h10]
      by_cases h20 : c2 % 3 = 0
      · simp only [if_pos h20]
        exact ⟨hc1_odd, hc3_odd, by omega, by omega, by omega, by omega, ho1, ho3, hr1, hr3⟩
      · simp only [if_neg h20]
        exact ⟨hc1_odd, hc2_odd, by omega, by omega, by omega, by omega, ho1, ho2, hr1, hr2⟩
  · have hne5 : x % 6 ≠ 5 := by omega
    simp only [childPair, if_neg hne5]
    set z1 := (4 * x - 1) / 3
    set z2 := (16 * x - 1) / 3
    set z3 := (64 * x - 1) / 3
    have hz1_eq : 3 * z1 + 1 = 2 ^ 2 * x := by omega
    have hz2_eq : 3 * z2 + 1 = 2 ^ 4 * x := by omega
    have hz3_eq : 3 * z3 + 1 = 2 ^ 6 * x := by omega
    have hz1_odd : z1 % 2 = 1 := by omega
    have hz2_odd : z2 % 2 = 1 := by omega
    have hz3_odd : z3 % 2 = 1 := by omega
    have hr1 : ∃ t, collatzStep^[t] z1 = x := collatz_odd_reach hz1_odd hz1_eq
    have hr2 : ∃ t, collatzStep^[t] z2 = x := collatz_odd_reach hz2_odd hz2_eq
    have hr3 : ∃ t, collatzStep^[t] z3 = x := collatz_odd_reach hz3_odd hz3_eq
    have ho1 : oddPart (3 * z1 + 1) = x := by rw [hz1_eq]; exact oddPart_two_pow_mul 2 x hodd
    have ho2 : oddPart (3 * z2 + 1) = x := by rw [hz2_eq]; exact oddPart_two_pow_mul 4 x hodd
    have ho3 : oddPart (3 * z3 + 1) = x := by rw [hz3_eq]; exact oddPart_two_pow_mul 6 x hodd
    by_cases h10 : z1 % 3 = 0
    · simp only [if_pos h10]
      exact ⟨hz2_odd, hz3_odd, by omega, by omega, by omega, by omega, ho2, ho3, hr2, hr3⟩
    · simp only [if_neg h10]
      by_cases h20 : z2 % 3 = 0
      · simp only [if_pos h20]
        exact ⟨hz1_odd, hz3_odd, by omega, by omega, by omega, by omega, ho1, ho3, hr1, hr3⟩
      · simp only [if_neg h20]
        exact ⟨hz1_odd, hz2_odd, by omega, by omega, by omega, by omega, ho1, ho2, hr1, hr2⟩

private def treeNode (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => b
  | L + 1, w =>
      let p := childPair (treeNode b L (w / 2))
      if w % 2 = 0 then p.1 else p.2

private lemma treeNode_props (b : ℕ) (hb5 : b % 6 = 5) :
    ∀ L w : ℕ,
      treeNode b L w % 2 = 1 ∧
      ¬ 3 ∣ treeNode b L w ∧
      treeNode b L w ≤ 64 ^ L * b ∧
      ∃ t : ℕ, collatzStep^[t] (treeNode b L w) = b
  | 0, _ => by
      simp only [treeNode, pow_zero, one_mul]
      exact ⟨by omega, by omega, le_rfl, 0, rfl⟩
  | L + 1, w => by
      obtain ⟨hodd, h3, hle, t1, ht1⟩ := treeNode_props b hb5 L (w / 2)
      have hspec := childPair_spec hodd h3
      dsimp only at hspec
      obtain ⟨hu_odd, hv_odd, hu3, hv3, huv, hv64, _, _, hru, hrv⟩ := hspec
      simp only [treeNode]
      by_cases hw : w % 2 = 0
      · simp only [if_pos hw]
        obtain ⟨t2, ht2⟩ := hru
        refine ⟨hu_odd, hu3, ?_, t1 + t2, ?_⟩
        · calc (childPair (treeNode b L (w / 2))).1
              ≤ 64 * treeNode b L (w / 2) := by omega
            _ ≤ 64 * (64 ^ L * b) := Nat.mul_le_mul_left 64 hle
            _ = 64 ^ (L + 1) * b := by rw [pow_succ', mul_assoc]
        · rw [Function.iterate_add_apply, ht2, ht1]
      · simp only [if_neg hw]
        obtain ⟨t2, ht2⟩ := hrv
        refine ⟨hv_odd, hv3, ?_, t1 + t2, ?_⟩
        · calc (childPair (treeNode b L (w / 2))).2
              ≤ 64 * treeNode b L (w / 2) := by omega
            _ ≤ 64 * (64 ^ L * b) := Nat.mul_le_mul_left 64 hle
            _ = 64 ^ (L + 1) * b := by rw [pow_succ', mul_assoc]
        · rw [Function.iterate_add_apply, ht2, ht1]

private lemma treeNode_inj (b : ℕ) (hb5 : b % 6 = 5) :
    ∀ L w1 w2 : ℕ, w1 < 2 ^ L → w2 < 2 ^ L →
      treeNode b L w1 = treeNode b L w2 → w1 = w2
  | 0, w1, w2, h1, h2, _ => by simp at h1 h2; omega
  | L + 1, w1, w2, h1, h2, heq => by
      obtain ⟨hodd1, h31, _, _⟩ := treeNode_props b hb5 L (w1 / 2)
      obtain ⟨hodd2, h32, _, _⟩ := treeNode_props b hb5 L (w2 / 2)
      have hs1 := childPair_spec hodd1 h31
      have hs2 := childPair_spec hodd2 h32
      dsimp only at hs1 hs2
      have hparent1 : oddPart (3 * treeNode b (L + 1) w1 + 1) = treeNode b L (w1 / 2) := by
        simp only [treeNode]
        split_ifs
        · exact hs1.2.2.2.2.2.2.1
        · exact hs1.2.2.2.2.2.2.2.1
      have hparent2 : oddPart (3 * treeNode b (L + 1) w2 + 1) = treeNode b L (w2 / 2) := by
        simp only [treeNode]
        split_ifs
        · exact hs2.2.2.2.2.2.2.1
        · exact hs2.2.2.2.2.2.2.2.1
      have hparent_eq : treeNode b L (w1 / 2) = treeNode b L (w2 / 2) := by
        rw [← hparent1, ← hparent2, heq]
      have hdiv1 : w1 / 2 < 2 ^ L := by rw [pow_succ'] at h1; omega
      have hdiv2 : w2 / 2 < 2 ^ L := by rw [pow_succ'] at h2; omega
      have hdiv_eq : w1 / 2 = w2 / 2 := treeNode_inj b hb5 L (w1 / 2) (w2 / 2) hdiv1 hdiv2 hparent_eq
      have hlt_uv : (childPair (treeNode b L (w1 / 2))).1 < (childPair (treeNode b L (w1 / 2))).2 :=
        hs1.2.2.2.2.1
      simp only [treeNode, hdiv_eq] at heq
      have hmod_eq : w1 % 2 = w2 % 2 := by
        by_cases hw1 : w1 % 2 = 0 <;> by_cases hw2 : w2 % 2 = 0
        · omega
        · simp only [if_pos hw1, if_neg hw2] at heq
          rw [hdiv_eq] at hlt_uv
          omega
        · simp only [if_neg hw1, if_pos hw2] at heq
          rw [hdiv_eq] at hlt_uv
          omega
        · omega
      omega

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1.H1 := by
  classical
  intro b L hb5
  let Target := (Finset.range (64 ^ L * b + 1)).filter (fun m =>
    m % 2 = 1 ∧ ¬ 3 ∣ m ∧ ∃ t : ℕ, collatzStep^[t] m = b)
  have hsub : (Finset.range (2 ^ L)).image (treeNode b L) ⊆ Target := by
    intro m hm
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hodd, h3, hle, hreach⟩ := treeNode_props b hb5 L w
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd, h3, hreach⟩
  have hcard_img : ((Finset.range (2 ^ L)).image (treeNode b L)).card = 2 ^ L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro w1 hw1 w2 hw2 heq
    exact treeNode_inj b hb5 L w1 w2 (Finset.mem_range.mp hw1) (Finset.mem_range.mp hw2) heq
  have hle : 2 ^ L ≤ Target.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  exact hle
