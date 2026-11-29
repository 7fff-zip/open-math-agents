import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1
import Mathlib

/-!
# Step: four-term progressions of the image of `S ⊆ [1, N]` in `ZMod p`, `2 N < p`

Let `E` be the image of `S ⊆ [1, N]` in `ZMod p` with `2 N < p`. The pairs `(z₁, z₂) ∈ E × E` with
`2 z₂ - z₁ ∈ E` and `3 z₂ - 2 z₁ ∈ E` number `|S| + 2 P`, where `P` is the number of pairs `(x, d)` with `x ∈ S`,
`1 ≤ d ≤ N` and `x + d, x + 2 d, x + 3 d ∈ S` (`count4`).

Proof. Write `z₁ = x`, `z₂ = y` with `x, y ∈ S`, and let `s, s' ∈ S` be the residues of `2 y - x` and `3 y - 2 x`.
Then `s + x ≡ 2 y` and `s' + x ≡ s + y` mod `p`; all four sides are at most `2 N < p`, so these are equalities of
natural numbers (`cast_inj`). Hence `x, y, s, s'` is a progression in `S`: constant if `x = y` (`diag`),
increasing if `x < y` (`up`, from the pair `(x, y - x)`), decreasing if `x > y` (`down`, from the pair
`(s', x - y)`). The three families are pairwise disjoint and the three maps are injective.
-/

namespace E142Count4

open Finset

lemma cast_inj {p M a b : ℕ} (hp : M < p) (ha : a ≤ M) (hb : b ≤ M)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

/-- the constant progression at `x` -/
def diag (p : ℕ) (x : ℕ) : ZMod p × ZMod p := ((x : ZMod p), (x : ZMod p))

/-- the increasing orientation of the progression `x, x + d, x + 2 d, x + 3 d` -/
def up (p : ℕ) (z : ℕ × ℕ) : ZMod p × ZMod p := ((z.1 : ZMod p), ((z.1 + z.2 : ℕ) : ZMod p))

/-- the decreasing orientation of the progression `x, x + d, x + 2 d, x + 3 d` -/
def down (p : ℕ) (z : ℕ × ℕ) : ZMod p × ZMod p :=
  (((z.1 + 3 * z.2 : ℕ) : ZMod p), ((z.1 + 2 * z.2 : ℕ) : ZMod p))

theorem count4 : ∀ (N p : ℕ), 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    let E := S.image (fun x : ℕ => (x : ZMod p))
    ((E ×ˢ E).filter (fun z =>
      2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E)).card =
      S.card + 2 * ((S ×ˢ Finset.Icc 1 N).filter (fun z =>
        z.1 + z.2 ∈ S ∧ z.1 + 2 * z.2 ∈ S ∧ z.1 + 3 * z.2 ∈ S)).card := by
  intro N p hp S hS E
  have hSb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.1 (hS hx)
  have hE : ∀ x ∈ S, (x : ZMod p) ∈ E := fun x hx => Finset.mem_image.2 ⟨x, hx, rfl⟩
  have hEx : ∀ t ∈ E, ∃ x ∈ S, (x : ZMod p) = t := fun t ht => Finset.mem_image.1 ht
  obtain ⟨B, hB⟩ : ∃ B : Finset (ℕ × ℕ), B = (S ×ˢ Finset.Icc 1 N).filter (fun z =>
      z.1 + z.2 ∈ S ∧ z.1 + 2 * z.2 ∈ S ∧ z.1 + 3 * z.2 ∈ S) := ⟨_, rfl⟩
  rw [← hB]
  have hBmem : ∀ x d : ℕ, (x, d) ∈ B →
      x ∈ S ∧ 1 ≤ d ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S := by
    intro x d hz
    rw [hB] at hz
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hz
    obtain ⟨h5, h6⟩ := Finset.mem_product.1 h1
    exact ⟨h5, (Finset.mem_Icc.1 h6).1, h2, h3, h4⟩
  have hBmk : ∀ x d : ℕ, x ∈ S → 1 ≤ d → d ≤ N → x + d ∈ S → x + 2 * d ∈ S → x + 3 * d ∈ S →
      (x, d) ∈ B := by
    intro x d h1 h2 h3 h4 h5 h6
    rw [hB]
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨h2, h3⟩⟩, h4, h5, h6⟩
  have hset : (E ×ˢ E).filter (fun z => 2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E)
      = S.image (diag p) ∪ (B.image (up p) ∪ B.image (down p)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨z1, z2⟩ := z
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 h1
      obtain ⟨x, hx, rfl⟩ := hEx _ hz1
      obtain ⟨y, hy, rfl⟩ := hEx _ hz2
      obtain ⟨s, hs, hsz⟩ := hEx _ h2
      obtain ⟨s', hs', hsz'⟩ := hEx _ h3
      have hsz1 : (s : ZMod p) = 2 * (y : ZMod p) - (x : ZMod p) := hsz
      have hsz2 : (s' : ZMod p) = 3 * (y : ZMod p) - 2 * (x : ZMod p) := hsz'
      have bx := hSb x hx
      have by' := hSb y hy
      have bs := hSb s hs
      have bs' := hSb s' hs'
      have e1 : s + x = 2 * y := by
        refine cast_inj hp (M := 2 * N) (by omega) (by omega) ?_
        push_cast
        rw [hsz1]
        ring
      have e2 : s' + x = s + y := by
        refine cast_inj hp (M := 2 * N) (by omega) (by omega) ?_
        push_cast
        rw [hsz2, hsz1]
        ring
      rcases lt_trichotomy x y with hlt | heq | hgt
      · refine Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl
          (Finset.mem_image.2 ⟨(x, y - x), ?_, ?_⟩))))
        · refine hBmk x (y - x) hx (by omega) (by omega) ?_ ?_ ?_
          · rw [show x + (y - x) = y by omega]
            exact hy
          · rw [show x + 2 * (y - x) = s by omega]
            exact hs
          · rw [show x + 3 * (y - x) = s' by omega]
            exact hs'
        · show ((x : ZMod p), ((x + (y - x) : ℕ) : ZMod p)) = ((x : ZMod p), (y : ZMod p))
          rw [show x + (y - x) = y by omega]
      · subst heq
        exact Finset.mem_union.2 (Or.inl (Finset.mem_image.2 ⟨x, hx, rfl⟩))
      · refine Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inr
          (Finset.mem_image.2 ⟨(s', x - y), ?_, ?_⟩))))
        · refine hBmk s' (x - y) hs' (by omega) (by omega) ?_ ?_ ?_
          · rw [show s' + (x - y) = s by omega]
            exact hs
          · rw [show s' + 2 * (x - y) = y by omega]
            exact hy
          · rw [show s' + 3 * (x - y) = x by omega]
            exact hx
        · show (((s' + 3 * (x - y) : ℕ) : ZMod p), ((s' + 2 * (x - y) : ℕ) : ZMod p))
            = ((x : ZMod p), (y : ZMod p))
          rw [show s' + 3 * (x - y) = x by omega, show s' + 2 * (x - y) = y by omega]
    · intro hz
      rcases Finset.mem_union.1 hz with hD | hF
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hD
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hE x hx, hE x hx⟩, ?_, ?_⟩
        · show 2 * (x : ZMod p) - (x : ZMod p) ∈ E
          rw [show (2 : ZMod p) * (x : ZMod p) - (x : ZMod p) = (x : ZMod p) by ring]
          exact hE x hx
        · show 3 * (x : ZMod p) - 2 * (x : ZMod p) ∈ E
          rw [show (3 : ZMod p) * (x : ZMod p) - 2 * (x : ZMod p) = (x : ZMod p) by ring]
          exact hE x hx
      · rcases Finset.mem_union.1 hF with hP | hM
        · obtain ⟨⟨x, d⟩, hb, rfl⟩ := Finset.mem_image.1 hP
          obtain ⟨h1, h2, h3, h4, h5⟩ := hBmem x d hb
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hE x h1, hE _ h3⟩, ?_, ?_⟩
          · show 2 * ((x + d : ℕ) : ZMod p) - (x : ZMod p) ∈ E
            rw [show (2 : ZMod p) * ((x + d : ℕ) : ZMod p) - (x : ZMod p)
              = ((x + 2 * d : ℕ) : ZMod p) by push_cast; ring]
            exact hE _ h4
          · show 3 * ((x + d : ℕ) : ZMod p) - 2 * (x : ZMod p) ∈ E
            rw [show (3 : ZMod p) * ((x + d : ℕ) : ZMod p) - 2 * (x : ZMod p)
              = ((x + 3 * d : ℕ) : ZMod p) by push_cast; ring]
            exact hE _ h5
        · obtain ⟨⟨a, d⟩, hb, rfl⟩ := Finset.mem_image.1 hM
          obtain ⟨h1, h2, h3, h4, h5⟩ := hBmem a d hb
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hE _ h5, hE _ h4⟩, ?_, ?_⟩
          · show 2 * ((a + 2 * d : ℕ) : ZMod p) - ((a + 3 * d : ℕ) : ZMod p) ∈ E
            rw [show (2 : ZMod p) * ((a + 2 * d : ℕ) : ZMod p) - ((a + 3 * d : ℕ) : ZMod p)
              = ((a + d : ℕ) : ZMod p) by push_cast; ring]
            exact hE _ h3
          · show 3 * ((a + 2 * d : ℕ) : ZMod p) - 2 * ((a + 3 * d : ℕ) : ZMod p) ∈ E
            rw [show (3 : ZMod p) * ((a + 2 * d : ℕ) : ZMod p) - 2 * ((a + 3 * d : ℕ) : ZMod p)
              = ((a : ℕ) : ZMod p) by push_cast; ring]
            exact hE _ h1
  have hinjD : Set.InjOn (diag p) (S : Set ℕ) := by
    intro a ha b hb hab
    have ba := hSb a (Finset.mem_coe.1 ha)
    have bb := hSb b (Finset.mem_coe.1 hb)
    exact cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
  have hinjP : Set.InjOn (up p) (B : Set (ℕ × ℕ)) := by
    rintro ⟨a, d⟩ ha ⟨b, e⟩ hb hab
    obtain ⟨a1, a2, a3, a4, a5⟩ := hBmem a d (Finset.mem_coe.1 ha)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hBmem b e (Finset.mem_coe.1 hb)
    have ba := hSb a a1
    have bb := hSb b b1
    have ba3 := hSb _ a3
    have bb3 := hSb _ b3
    have e1 : a = b := cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
    have e2 : a + d = b + e :=
      cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).2
    rw [Prod.mk.injEq]
    exact ⟨e1, by omega⟩
  have hinjM : Set.InjOn (down p) (B : Set (ℕ × ℕ)) := by
    rintro ⟨a, d⟩ ha ⟨b, e⟩ hb hab
    obtain ⟨a1, a2, a3, a4, a5⟩ := hBmem a d (Finset.mem_coe.1 ha)
    obtain ⟨b1, b2, b3, b4, b5⟩ := hBmem b e (Finset.mem_coe.1 hb)
    have ba4 := hSb _ a4
    have bb4 := hSb _ b4
    have ba5 := hSb _ a5
    have bb5 := hSb _ b5
    have e1 : a + 3 * d = b + 3 * e :=
      cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
    have e2 : a + 2 * d = b + 2 * e :=
      cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).2
    rw [Prod.mk.injEq]
    exact ⟨by omega, by omega⟩
  have hdis1 : Disjoint (S.image (diag p)) (B.image (up p) ∪ B.image (down p)) := by
    rw [Finset.disjoint_left]
    intro z hzD hzF
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hzD
    have bx := hSb x hx
    rcases Finset.mem_union.1 hzF with hP | hM
    · obtain ⟨⟨a, d⟩, hb, hab⟩ := Finset.mem_image.1 hP
      obtain ⟨a1, a2, a3, a4, a5⟩ := hBmem a d hb
      have ba := hSb a a1
      have ba3 := hSb _ a3
      have e1 : a = x := cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
      have e2 : a + d = x := cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).2
      omega
    · obtain ⟨⟨a, d⟩, hb, hab⟩ := Finset.mem_image.1 hM
      obtain ⟨a1, a2, a3, a4, a5⟩ := hBmem a d hb
      have ba4 := hSb _ a4
      have ba5 := hSb _ a5
      have e1 : a + 3 * d = x :=
        cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
      have e2 : a + 2 * d = x :=
        cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).2
      omega
  have hdis2 : Disjoint (B.image (up p)) (B.image (down p)) := by
    rw [Finset.disjoint_left]
    intro z hzP hzM
    obtain ⟨⟨a, d⟩, hb, rfl⟩ := Finset.mem_image.1 hzP
    obtain ⟨⟨b, e⟩, hb', hab⟩ := Finset.mem_image.1 hzM
    obtain ⟨a1, a2, a3, a4, a5⟩ := hBmem a d hb
    obtain ⟨b1, b2, b3, b4, b5⟩ := hBmem b e hb'
    have ba := hSb a a1
    have ba3 := hSb _ a3
    have bb4 := hSb _ b4
    have bb5 := hSb _ b5
    have e1 : b + 3 * e = a :=
      cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).1
    have e2 : b + 2 * e = a + d :=
      cast_inj hp (M := 2 * N) (by omega) (by omega) (Prod.ext_iff.1 hab).2
    omega
  rw [hset, Finset.card_union_of_disjoint hdis1, Finset.card_union_of_disjoint hdis2,
    Finset.card_image_of_injOn hinjD, Finset.card_image_of_injOn hinjP,
    Finset.card_image_of_injOn hinjM]
  ring

end E142Count4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1.H2 :=
  E142Count4.count4
