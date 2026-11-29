import OMAReductions.R_Erdos360_erdos_360_R1_H4_R1_H4_R1
import Mathlib.Combinatorics.Additive.VerySmallDoubling
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The small-doubling cyclic-group leaf for Erdős 360. The product argument uses Lev’s endpoint quotient and Kneser’s theorem. -/

section

/- A reduction of the Deshouillers–Freiman leaf to the aperiodic case with a large character. -/

open scoped BigOperators Pointwise ComplexConjugate
open Finset

namespace DeshouillersFreiman

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem second_moment {α : Type*} (s : Finset α) (f : α → G) :
    ∑ χ : AddChar G ℂ, ‖∑ i ∈ s, χ (f i)‖ ^ 2 =
      (Fintype.card G : ℝ) * ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  classical
  have expand (χ : AddChar G ℂ) :
      ((‖∑ i ∈ s, χ (f i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, χ (f p.1 - f p.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv]
    congr 1
    exact (Complex.inv_eq_conj (χ.norm_apply _)).symm
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : AddChar G ℂ, ∑ p ∈ s ×ˢ s, χ (f p.1 - f p.2) := by
      apply Finset.sum_congr rfl
      intro χ _
      simpa only [Complex.ofReal_pow] using expand χ
    _ = ∑ p ∈ s ×ˢ s, ∑ χ : AddChar G ℂ, χ (f p.1 - f p.2) := Finset.sum_comm
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [← Finset.sum_filter]
      simp [mul_comm]

theorem character_moments (A : Finset G) :
    (∑ χ : AddChar G ℂ, ‖∑ a ∈ A, χ a‖ ^ 2 = (Fintype.card G : ℝ) * A.card) ∧
    (∑ χ : AddChar G ℂ, ‖∑ a ∈ A, χ a‖ ^ 4 = (Fintype.card G : ℝ) * A.addEnergy A) := by
  classical
  constructor
  · have h := second_moment A id
    have heq : ((A ×ˢ A).filter (fun p => p.1 = p.2)) = A.diag := Finset.diag_eq_filter.symm
    simpa only [id_eq, heq, Finset.diag_card] using h
  · have h := second_moment (A ×ˢ A) (fun p => p.1 + p.2)
    rw [Finset.addEnergy_eq_card_filter]
    convert h using 1
    apply Finset.sum_congr rfl
    intro χ _
    simp_rw [AddChar.map_add_eq_mul, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul,
      norm_mul]
    ring

end DeshouillersFreiman

open scoped Pointwise

namespace DeshouillersFreiman

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def Conclusion (A : Finset G) : Prop :=
  ∃ H : AddSubgroup G, H ≠ ⊤ ∧
    ((∃ (x d : G) (L : ℕ), 2 ≤ L ∧
        (∀ a ∈ A, ∃ k < L, a - (x + k • d) ∈ H) ∧
        (L - 1) * Nat.card H + A.card ≤ (A + A).card) ∨
     (∃ (u v w : G), (∀ a ∈ A, a - u ∈ H ∨ a - v ∈ H ∨ a - w ∈ H) ∧
        Nat.card H + A.card ≤ (A + A).card) ∨
     ∃ x : G, ∀ a ∈ A, a - x ∈ H)

omit [Fintype G] in
theorem of_lt_three_halves {A : Finset G} (hA : A.Nonempty)
    (hsize : 3 * A.card ≤ 2 * Nat.card G)
    (h : 2 * (A + A).card < 3 * A.card) : Conclusion A := by
  classical
  let B : Finset (Multiplicative G) := A
  have hB : ((B * B).card : ℚ) < 3 / 2 * B.card := by
    have h' : (2 : ℚ) * ((A + A).card : ℚ) < 3 * A.card := by exact_mod_cast h
    change ((A + A).card : ℚ) < 3 / 2 * A.card
    linarith
  obtain ⟨S, fS, hc, hsub⟩ := Finset.doubling_lt_three_halves hB
  let H : AddSubgroup G := S.toAddSubgroup
  have hc' : 2 * Nat.card H < 3 * A.card := by
    have he : Nat.card H = @Fintype.card S fS := @Nat.card_eq_fintype_card S fS
    rw [he]
    change ((@Fintype.card S fS : ℕ) : ℚ) < 3 / 2 * A.card at hc
    have : (2 : ℚ) * (@Fintype.card S fS : ℕ) < 3 * A.card := by linarith
    exact_mod_cast this
  have hp : H ≠ ⊤ := by
    intro ht
    rw [ht, AddSubgroup.card_top] at hc'
    omega
  obtain ⟨x, hx⟩ := hA
  refine ⟨H, hp, Or.inr (Or.inr ⟨x, ?_⟩)⟩
  intro a ha
  obtain ⟨v, hv, hvx⟩ := Set.mem_smul_set.mp ((hsub (Multiplicative.ofAdd x) hx).1 ha)
  change x + v.toAdd = a at hvx
  have : a - x = v.toAdd := by rw [← hvx]; abel
  rwa [this]

omit [Fintype G] in
theorem of_card_le_three {A : Finset G} (hA : A.Nonempty)
    (hsize : 3 * A.card ≤ 2 * Nat.card G) (h3 : A.card ≤ 3) : Conclusion A := by
  classical
  by_cases h : 2 * (A + A).card < 3 * A.card
  · exact of_lt_three_halves hA hsize h
  have hpos := hA.card_pos
  have hn : A.card + 1 ≤ (A + A).card := by omega
  have hp : (⊥ : AddSubgroup G) ≠ ⊤ := by
    intro he
    have he' := congrArg (fun H : AddSubgroup G => Nat.card H) he
    rw [AddSubgroup.card_bot, AddSubgroup.card_top] at he'
    omega
  refine ⟨⊥, hp, Or.inr (Or.inl ?_)⟩
  have hc : Nat.card (⊥ : AddSubgroup G) + A.card ≤ (A + A).card := by
    rw [AddSubgroup.card_bot]; omega
  have hs : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hs with hcard | hcard | hcard
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨u, u, u, by simp, hc⟩
  · obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨u, v, v, by simp, hc⟩
  · obtain ⟨u, v, w, _, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
    exact ⟨u, v, w, by simp, hc⟩

section Quotient

variable (K : AddSubgroup G) [DecidableEq (G ⧸ K)]

omit [Fintype G] [DecidableEq G] [DecidableEq (G ⧸ K)] in
private theorem card_preimage (s : Set (G ⧸ K)) :
    Nat.card ((QuotientAddGroup.mk' K) ⁻¹' s) = Nat.card K * Nat.card s :=
  (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet K s)).trans
    (Nat.card_prod _ _)

omit [DecidableEq G] in
private theorem card_le_image (A : Finset G) :
    A.card ≤ Nat.card K * (A.image (QuotientAddGroup.mk' K)).card := by
  let B := A.image (QuotientAddGroup.mk' K)
  have hs : (A : Set G) ⊆ (QuotientAddGroup.mk' K) ⁻¹' (B : Set (G ⧸ K)) :=
    fun _ ha => Finset.mem_image_of_mem _ ha
  have hh := Nat.card_mono (Set.toFinite _) hs
  rw [card_preimage] at hh
  change Nat.card A ≤ Nat.card K * Nat.card B at hh
  simpa only [Nat.card_eq_finsetCard] using hh

omit [Fintype G] [DecidableEq G] in
private theorem saturated {S : Finset G}
    (hp : K ≤ AddAction.stabilizer G (S : Set G)) :
    (QuotientAddGroup.mk' K) ⁻¹' (↑(S.image (QuotientAddGroup.mk' K)) : Set (G ⧸ K)) =
      (S : Set G) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    have h : x - y ∈ K := QuotientAddGroup.eq_iff_sub_mem.mp hxy.symm
    have hm := Set.vadd_mem_vadd_set (a := x - y) (show y ∈ (S : Set G) from hy)
    rw [AddAction.mem_stabilizer_iff.mp (hp h)] at hm
    simpa only [vadd_eq_add, sub_add_cancel] using hm
  · exact fun hx => Finset.mem_image_of_mem _ hx

omit [Fintype G] in
theorem sumset_card_quotient {A : Finset G}
    (hp : K ≤ AddAction.stabilizer G (↑(A + A) : Set G)) :
    (A + A).card = Nat.card K *
      (A.image (QuotientAddGroup.mk' K) + A.image (QuotientAddGroup.mk' K)).card := by
  have h := card_preimage K (↑((A + A).image (QuotientAddGroup.mk' K)) : Set (G ⧸ K))
  rw [saturated K hp] at h
  change Nat.card ↥(A + A) = Nat.card K * Nat.card ↥((A + A).image (QuotientAddGroup.mk' K)) at h
  simpa only [Nat.card_eq_finsetCard, Finset.image_add] using h

theorem of_quotient {A : Finset G}
    (hp : K ≤ AddAction.stabilizer G (↑(A + A) : Set G))
    (hq : Conclusion (A.image (QuotientAddGroup.mk' K))) : Conclusion A := by
  let f := QuotientAddGroup.mk' K
  let B := A.image f
  obtain ⟨H, hproper, hh⟩ := hq
  have hsur := QuotientAddGroup.mk'_surjective K
  have hc : Nat.card (H.comap f) = Nat.card K * Nat.card H := by
    exact card_preimage K (H : Set (G ⧸ K))
  have hbound {n : ℕ} (hn : n * Nat.card H + B.card ≤ (B+B).card) :
      n * Nat.card (H.comap f) + A.card ≤ (A+A).card := by
    calc
      _ ≤ n * (Nat.card K * Nat.card H) + Nat.card K * B.card := by
        rw [hc]; exact Nat.add_le_add_left (card_le_image K A) _
      _ = Nat.card K * (n * Nat.card H + B.card) := by ring
      _ ≤ Nat.card K * (B+B).card := Nat.mul_le_mul_left _ hn
      _ = _ := (sumset_card_quotient K hp).symm
  refine ⟨H.comap f, fun he => hproper (AddSubgroup.comap_injective hsur
    (show H.comap f = (⊤ : AddSubgroup (G ⧸ K)).comap f from he)), ?_⟩
  rcases hh with ⟨x, d, L, hL, hcover, hlen⟩ | ⟨u, v, w, hcover, hlen⟩ | ⟨x, hcover⟩
  · obtain ⟨x', rfl⟩ := hsur x
    obtain ⟨d', rfl⟩ := hsur d
    refine Or.inl ⟨x', d', L, hL, ?_, hbound hlen⟩
    intro a ha
    obtain ⟨k, hk, hm⟩ := hcover _ (Finset.mem_image_of_mem _ ha)
    exact ⟨k, hk, by simpa only [AddSubgroup.mem_comap, map_sub, map_add, map_nsmul] using hm⟩
  · obtain ⟨u', rfl⟩ := hsur u
    obtain ⟨v', rfl⟩ := hsur v
    obtain ⟨w', rfl⟩ := hsur w
    refine Or.inr (Or.inl ⟨u', v', w', ?_, ?_⟩)
    · intro a ha
      simpa only [AddSubgroup.mem_comap, map_sub] using hcover _ (Finset.mem_image_of_mem _ ha)
    · simpa only [one_mul] using hbound (n := 1) (by simpa only [one_mul] using hlen)
  · obtain ⟨x', rfl⟩ := hsur x
    refine Or.inr (Or.inr ⟨x', fun a ha => ?_⟩)
    simpa only [AddSubgroup.mem_comap, map_sub] using hcover _ (Finset.mem_image_of_mem _ ha)

omit [Fintype G] [DecidableEq G] in
theorem stabilizer_quotient {S : Finset G} (hk : K = AddAction.stabilizer G (S : Set G)) :
    AddAction.stabilizer (G ⧸ K) (↑(S.image (QuotientAddGroup.mk' K)) : Set (G ⧸ K)) = ⊥ := by
  let f := QuotientAddGroup.mk' K
  let T : Set (G ⧸ K) := ↑(S.image f)
  have sat : ∀ x : G, f x ∈ T ↔ x ∈ S := fun x =>
    Set.ext_iff.mp (saturated K hk.le) x
  apply le_antisymm _ bot_le
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
  change f x = 0
  apply (QuotientAddGroup.eq_zero_iff x).2
  rw [hk]
  apply AddAction.mem_stabilizer_set.mpr
  intro y
  change x + y ∈ S ↔ y ∈ S
  rw [← sat, ← sat, map_add]
  exact AddAction.mem_stabilizer_set.mp hq (f y)

end Quotient

end DeshouillersFreiman

end

section

/- Counting and structural consequences of a large subset of a small-doubling set. -/

open scoped Pointwise
open Finset

namespace DeshouillersFreiman

variable {G Q : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup Q] [DecidableEq Q]

/-- Translates of one fiber, one per occupied coset, are disjoint. -/
theorem fiber_mul_image_le {B S : Finset G} (f : G →+ Q) (c : Q)
    (hSB : S ⊆ B) (hf : ∀ s ∈ S, f s = c) :
    S.card * (B.image f).card ≤ (B+B).card := by
  classical
  let R := B.image f
  have hex (q : R) : ∃ b ∈ B, f b = q.val := mem_image.mp q.property
  let r (q : R) := (hex q).choose
  have hr (q : R) := (hex q).choose_spec
  let g (p : S × R) : ↥(B+B) := ⟨p.1.val + r p.2, add_mem_add (hSB p.1.property) (hr p.2).1⟩
  have hinj : Function.Injective g := by
    intro p p' he
    have h := congrArg Subtype.val he
    change p.1.val + r p.2 = p'.1.val + r p'.2 at h
    have hq := congrArg f h
    rw [map_add, map_add, hf _ p.1.property, hf _ p'.1.property, (hr p.2).2, (hr p'.2).2] at hq
    have heq : p.2 = p'.2 := Subtype.ext (add_left_cancel hq)
    rw [heq] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) heq
  simpa [R] using Fintype.card_le_of_injective g hinj

theorem heavy_fiber_at_most_two {B S : Finset G} (f : G →+ Q) (c : Q)
    (hSB : S ⊆ B) (hf : ∀ s ∈ S, f s = c)
    (hm : 7 * B.card < 10 * S.card) (hd : 25 * (B+B).card ≤ 51 * B.card) :
    (B.image f).card ≤ 2 := by
  by_contra! h
  have bound := (Nat.mul_le_mul_left S.card (show 3 ≤ (B.image f).card by omega)).trans
    (fiber_mul_image_le f c hSB hf)
  omega

/-- A large subset recovers every element of the original set from three of its elements. -/
theorem subset_double_sub_of_card {B S : Finset G} (hSB : S ⊆ B)
    (h : (B+B).card < (S+S).card + S.card) :
    B ⊆ (S+S)-S := by
  classical
  intro b hb
  let T := S.image (b + ·)
  have hT : T ⊆ B+B := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact add_mem_add hb (hSB hs)
  have hne : ¬ Disjoint (S+S) T := by
    intro hh
    have hle := card_le_card (Finset.union_subset (Finset.add_subset_add hSB hSB) hT)
    rw [card_union_of_disjoint hh] at hle
    have ht : T.card = S.card := card_image_of_injective _ (add_right_injective b)
    omega
  obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hne
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz'
  simpa using (Finset.sub_mem_sub hz hs)

/-- The preceding bound applies to an integer-rectifiable subset of mass above 70%
as soon as the ambient set has at least 17 elements. -/
theorem subset_double_sub_of_heavy {B S : Finset G} (hSB : S ⊆ B)
    (hb : 17 ≤ B.card) (hm : 7 * B.card < 10 * S.card)
    (hd : 25 * (B+B).card ≤ 51 * B.card)
    (hgrowth : 2 * S.card ≤ (S+S).card + 1) :
    B ⊆ (S+S)-S := by
  apply subset_double_sub_of_card hSB
  omega

/-- Covering a large subset by an L-term coset progression covers the whole
set by a progression with the same step and subgroup and at most 3L−2 terms. -/
theorem extend_progression_cover {B S : Finset G} (K : AddSubgroup G)
    (x d : G) (L : ℕ) (hSB : S ⊆ B) (h : (B+B).card < (S+S).card + S.card)
    (hcover : ∀ s ∈ S, ∃ k < L, s - (x + k • d) ∈ K) :
    ∀ b ∈ B, ∃ j < 3 * L - 2, b - (x - (L-1) • d + j • d) ∈ K := by
  intro b hb
  obtain ⟨z, hz, t, ht, rfl⟩ := mem_sub.mp (subset_double_sub_of_card hSB h hb)
  obtain ⟨s, hs, v, hv, rfl⟩ := mem_add.mp hz
  obtain ⟨i, hi, hsi⟩ := hcover s hs
  obtain ⟨j, hj, hvj⟩ := hcover v hv
  obtain ⟨k, hk, htk⟩ := hcover t ht
  let n := i+j+(L-1-k)
  have hn : n+k = i+j+(L-1) := by dsimp [n]; omega
  have hn' := congrArg (fun a : ℕ => a • d) hn
  simp only [add_nsmul] at hn'
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  have he : s + v - t - (x - (L-1) • d + n • d) =
      ((s-(x+i • d))+(v-(x+j • d)))-(t-(x+k • d)) := by
    rw [show n • d = i • d + j • d + (L-1) • d - k • d from eq_sub_of_add_eq hn']
    abel
  rw [he]
  exact K.sub_mem (K.add_mem hsi hvj) htk

/-- If a heavy fiber fills its entire coset when doubled, the two-coset
alternative already has the required bound on the subgroup order. -/
theorem of_heavy_fiber_full_sum [Fintype G] [IsAddCyclic G]
    {B S : Finset G} (K : AddSubgroup G) (x : G)
    (hSB : S ⊆ B) (hf : ∀ s ∈ S, s - x ∈ K)
    (hm : 7 * B.card < 10 * S.card) (hd : 25 * (B+B).card ≤ 51 * B.card)
    (hsparse : 1000000000 * (B+B).card ≤ Nat.card G)
    (hfull : Nat.card K ≤ (S+S).card) : Conclusion B := by
  classical
  let f := QuotientAddGroup.mk' K
  have he (s) (hs : s ∈ S) : f s = f x := QuotientAddGroup.eq_iff_sub_mem.mpr (hf s hs)
  have htwo := heavy_fiber_at_most_two f (f x) hSB he hm hd
  have hsum := card_le_card (Finset.add_subset_add hSB hSB)
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hq : 2 < Nat.card (G ⧸ K) := by
    by_contra! h
    have hle := Nat.mul_le_mul_right (Nat.card K) h
    rw [← K.card_eq_card_quotient_mul_card_addSubgroup] at hle
    omega
  have hproper : K ≠ ⊤ := by
    intro hh
    rw [hh, AddSubgroup.card_top] at hfull hKpos
    omega
  by_cases hall : ∀ b ∈ B, f b = f x
  · exact ⟨K, hproper, Or.inr (Or.inr ⟨x, fun a ha =>
      QuotientAddGroup.eq_iff_sub_mem.mp (hall a ha)⟩)⟩
  push Not at hall
  obtain ⟨b, hb, hbx⟩ := hall
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hfx : f x ∈ B.image f := he s hs ▸ Finset.mem_image_of_mem f (hSB hs)
  have hpair : ({f x, f b} : Finset _) = B.image f := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hfx (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem f hb))
    · simpa [hbx.symm] using htwo
  have hcover (a) (ha : a ∈ B) : f a = f x ∨ f a = f b := by
    have h := Finset.mem_image_of_mem f ha
    rwa [← hpair, mem_insert, mem_singleton] at h
  by_cases hdbl : f b + f b = f x + f x
  · let g := f + f
    have hker : g.ker ≠ ⊤ := by
      intro hh
      have hexp : AddMonoid.exponent (G ⧸ K) ∣ 2 := by
        apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
        intro z
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K z
        have hmem : a ∈ g.ker := hh ▸ AddSubgroup.mem_top a
        simpa [g, f, two_nsmul, AddMonoidHom.mem_ker] using hmem
      let : IsAddCyclic (G ⧸ K) := isAddCyclic_of_surjective f (QuotientAddGroup.mk'_surjective K)
      rw [IsAddCyclic.exponent_eq_card] at hexp
      exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hexp)
    refine ⟨g.ker, hker, Or.inr (Or.inr ⟨x, ?_⟩)⟩
    intro a ha
    change g (a-x) = 0
    rw [map_sub, sub_eq_zero]
    change f a + f a = f x + f x
    rcases hcover a ha with h | h
    · rw [h]
    · rwa [h]
  · let T := B.image (b + ·)
    have hT : T ⊆ B+B := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact add_mem_add hb ha
    have hdis : Disjoint (S+S) T := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨a, ha, a', ha', h⟩ := Finset.mem_add.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
      have hh := congrArg f h
      rw [map_add, map_add, he a ha, he a' ha'] at hh
      rcases hcover y hy with h | h
      · rw [h] at hh
        exact hbx (add_right_cancel hh).symm
      · rw [h] at hh
        exact hdbl hh.symm
    have hle := card_le_card (Finset.union_subset (Finset.add_subset_add hSB hSB) hT)
    rw [card_union_of_disjoint hdis] at hle
    have ht : T.card = B.card := card_image_of_injective _ (add_right_injective b)
    refine ⟨K, hproper, Or.inr (Or.inl ⟨x, b, b, ?_, by omega⟩)⟩
    intro a ha
    rcases hcover a ha with h | h
    · exact Or.inl (QuotientAddGroup.eq_iff_sub_mem.mp h)
    · exact Or.inr (Or.inl (QuotientAddGroup.eq_iff_sub_mem.mp h))

/-- A subset exceeding 70% of the original set closes the structural alternative
whenever its own doubling constant is below 3/2. -/
theorem of_heavy_subset_small_doubling [Fintype G] [IsAddCyclic G]
    {B S : Finset G} (hSB : S ⊆ B) (hm : 7 * B.card < 10 * S.card)
    (hd : 25 * (B+B).card ≤ 51 * B.card)
    (hsparse : 1000000000 * (B+B).card ≤ Nat.card G)
    (hsmall : 2 * (S+S).card < 3 * S.card) : Conclusion B := by
  classical
  let A : Finset (Multiplicative G) := S
  have hA : ((A*A).card : ℚ) < 3 / 2 * A.card := by
    change ((S+S).card : ℚ) < 3 / 2 * S.card
    have : (2 : ℚ) * (S+S).card < 3 * S.card := by exact_mod_cast hsmall
    linarith
  let H := Finset.invMulSubgroup A hA
  let K : AddSubgroup G := H.toAddSubgroup
  have hset : (H : Set (Multiplicative G)) = (↑(A⁻¹ * A) : Set (Multiplicative G)) := by
    simpa only [Finset.coe_mul, Finset.coe_inv] using Finset.invMulSubgroup_eq_inv_mul A hA
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  apply of_heavy_fiber_full_sum K x hSB _ hm hd hsparse
  · have hcard : Nat.card K = (A⁻¹ * A).card := by
      change Nat.card ↥(H : Set (Multiplicative G)) = (A⁻¹ * A).card
      rw [hset]
      exact Nat.card_eq_finsetCard _
    exact (hcard.trans (Finset.card_inv_mul_of_doubling_lt_three_halves hA)).le
  · intro s hs
    change Multiplicative.ofAdd (s-x) ∈ (H : Set (Multiplicative G))
    rw [hset]
    change Multiplicative.ofAdd (s-x) ∈ A⁻¹ * A
    have h := Finset.mul_mem_mul (show (Multiplicative.ofAdd x)⁻¹ ∈ A⁻¹ by
      exact Finset.inv_mem_inv hx) (show Multiplicative.ofAdd s ∈ A from hs)
    have he : Multiplicative.ofAdd (s-x) = (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd s := by
      change s - x = -x + s
      abel
    rwa [he]

end DeshouillersFreiman

namespace DeshouillersFreiman

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [IsAddCyclic G]

omit [Fintype G] [IsAddCyclic G] in
private theorem translate_disjoint_bound {B S T : Finset G} (hS : S ⊆ B) (hT : T ⊆ B)
    {b : G} (hb : b ∈ B) (h : ∀ s ∈ S, ∀ t ∈ S, ∀ v ∈ T, s+t ≠ b+v) :
    (S+S).card + T.card ≤ (B+B).card := by
  classical
  let U := T.image (b + ·)
  have hd : Disjoint (S+S) U := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨s, hs, t, ht, he⟩ := Finset.mem_add.mp hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz'
    exact h s hs t ht v hv he
  have hu : U ⊆ B+B := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.add_mem_add hb (hT hv)
  have hle := Finset.card_le_card (Finset.union_subset (Finset.add_subset_add hS hS) hu)
  rwa [Finset.card_union_of_disjoint hd, show U.card = T.card from
    Finset.card_image_of_injective _ (add_right_injective b)] at hle

/-- A heavy character fiber closes both the case of two antipodal values and the
case where the three sums of pairs of character values are distinct. -/
theorem of_heavy_character_fiber {B : Finset G} (χ : AddChar G ℂ) (hχ : χ ≠ 0)
    (c : ℂ) (hm : 7 * B.card < 10 * (B.filter (fun b => χ b = c)).card)
    (hc : (7 / 10 : ℝ) * B.card < ‖∑ b ∈ B, χ b‖)
    (hd : 25 * (B+B).card ≤ 51 * B.card)
    (hsparse : 1000000000 * (B+B).card ≤ Nat.card G) : Conclusion B := by
  classical
  let S := B.filter (fun b => χ b = c)
  change 7 * B.card < 10 * S.card at hm
  let f := (AddChar.circleEquivComplex.symm χ).toAddMonoidHom
  have feq (a b : G) : f a = f b ↔ χ a = χ b := by
    change (⟨χ a, _⟩ : Circle) = ⟨χ b, _⟩ ↔ _
    exact Subtype.ext_iff
  have hS : S ⊆ B := Finset.filter_subset _ _
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hval (s) (hs : s ∈ S) : χ s = c := (Finset.mem_filter.mp hs).2
  have hfx (s) (hs : s ∈ S) : f s = f x := (feq _ _).mpr ((hval s hs).trans (hval x hx).symm)
  have htwo := heavy_fiber_at_most_two f (f x) hS hfx hm hd
  by_cases hone : ∀ a ∈ B, f a = f x
  · refine ⟨f.ker, ?_, Or.inr (Or.inr ⟨x, fun a ha => ?_⟩)⟩
    · intro he
      apply hχ
      ext a
      have h : a ∈ f.ker := he ▸ AddSubgroup.mem_top a
      exact (feq a 0).mp (by simpa using (show f a = 0 from h)) |>.trans χ.map_zero_eq_one
    · change f (a-x) = 0
      rw [map_sub, hone a ha, sub_self]
  push Not at hone
  obtain ⟨b, hb, hbx⟩ := hone
  have hbval : χ b ≠ c := fun h => hbx ((feq _ _).mpr (h.trans (hval x hx).symm))
  have hn : c ≠ 0 := (hval x hx) ▸ (χ.val_isUnit x).ne_zero
  have hpair : ({f x, f b} : Finset _) = B.image f := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_image_of_mem f (hS hx))
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem f hb))
    · simpa [hbx.symm] using htwo
  have hcover (a) (ha : a ∈ B) : χ a = c ∨ χ a = χ b := by
    have h := Finset.mem_image_of_mem f ha
    rw [← hpair, mem_insert, mem_singleton] at h
    exact h.imp (fun he => ((feq _ _).mp he).trans (hval x hx)) ((feq _ _).mp)
  apply of_heavy_subset_small_doubling hS hm hd hsparse
  have hmix : c*c ≠ χ b*c := fun h => hbval (mul_right_cancel₀ hn h).symm
  by_cases he : c*c = χ b * χ b
  · have hneg : χ b = -c := by
      rcases mul_self_eq_mul_self_iff.mp he with h | h
      · exact False.elim (hbval h.symm)
      · linear_combination h
    let T := B \ S
    have ht (a) (ha : a ∈ T) : χ a = χ b := by
      obtain ⟨ha, hna⟩ := Finset.mem_sdiff.mp ha
      exact (hcover a ha).resolve_left (fun h => hna (Finset.mem_filter.mpr ⟨ha, h⟩))
    have hcount : T.card + S.card = B.card := Finset.card_sdiff_add_card_eq_card hS
    have hsum : ∑ a ∈ B, χ a = (((S.card : ℝ) - T.card : ℝ) : ℂ) * c := by
      rw [← Finset.sum_sdiff hS]
      change (∑ a ∈ T, χ a) + (∑ a ∈ S, χ a) = _
      rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hval, hneg]
      simp only [sum_const, nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
      ring
    have hnorm : ‖c‖ = 1 := hval x hx ▸ χ.norm_apply x
    have hnonneg : 0 ≤ (S.card : ℝ) - T.card := by
      have h : T.card ≤ S.card := by omega
      exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [hsum, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hnonneg] at hc
    have hmass : 7 * B.card < 10 * S.card - 10 * T.card := by
      have h : (7 : ℝ) * B.card + 10 * T.card < 10 * S.card := by linarith
      have h' : 7 * B.card + 10 * T.card < 10 * S.card := by exact_mod_cast h
      omega
    have hle := translate_disjoint_bound hS hS hb (fun s hs t ht v hv h => hmix (by
      have hh := congrArg χ h
      simpa only [AddChar.map_add_eq_mul, hval s hs, hval t ht, hval v hv] using hh))
    omega
  · have hle := translate_disjoint_bound hS (Finset.Subset.refl B) hb (fun s hs t ht v hv h => by
      have hh := congrArg χ h
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hval s hs, hval t ht] at hh
      rcases hcover v hv with h | h
      · exact hmix (h ▸ hh)
      · exact he (h ▸ hh))
    omega

end DeshouillersFreiman

end

section

/- A sharp mass estimate for an open semicircle. -/

open scoped BigOperators Pointwise ComplexConjugate
open Finset MeasureTheory Set

namespace DeshouillersFreiman

/-- A uniform parameter on (-1,1) selects a normal to an open semicircle.
For a unit point (x,y) in the upper half-plane, the parameter interval
which includes that point has length 1+x. -/
private theorem upper_dot_pos {x y t : ℝ} (hxy : x^2 + y^2 = 1)
    (hy : 0 ≤ y) (ht : |t| < 1) (h : -x < t) :
    0 < Real.sqrt (1-t^2) * x + t*y := by
  have ht' := abs_lt.mp ht
  have hp : 0 < 1-t^2 := by nlinarith [mul_pos (by linarith : 0 < 1-t) (by linarith : 0 < 1+t)]
  have hs := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt hp.le
  have he : (Real.sqrt (1-t^2)*x)^2 - (t*y)^2 = x^2-t^2 := by
    rw [mul_pow, mul_pow, hs2, show y^2 = 1-x^2 by linarith]
    ring
  by_cases hx : 0 ≤ x
  · by_cases htn : t < 0
    · have hd : 0 < x^2-t^2 := by nlinarith [mul_pos (by linarith : 0 < x+t) (by linarith : 0 < x-t)]
      have hneg := mul_nonpos_of_nonpos_of_nonneg htn.le hy
      have hpos := mul_nonneg hs.le hx
      by_contra! hh
      have hi : (Real.sqrt (1-t^2)*x)^2 ≤ (-(t*y))^2 :=
        pow_le_pow_left₀ hpos (by linarith) _
      nlinarith
    · rcases hx.eq_or_lt with hx|hx
      · have hy' : 0 < y := by nlinarith
        have htpos : 0 < t := by linarith
        rw [← hx, mul_zero, zero_add]
        exact mul_pos htpos hy'
      · exact add_pos_of_pos_of_nonneg (mul_pos hs hx) (mul_nonneg (le_of_not_gt htn) hy)
  · have hd : x^2-t^2 < 0 := by nlinarith [mul_pos (by linarith : 0 < t+x) (by linarith : 0 < t-x)]
    have htpos : 0 < t := by linarith
    have hty := mul_nonneg htpos.le hy
    by_contra! hh
    have hi : (t*y)^2 ≤ (-(Real.sqrt (1-t^2)*x))^2 := by
      apply pow_le_pow_left₀ hty (by linarith)
    nlinarith

private noncomputable def visibleInterval (z : ℂ) : Set ℝ :=
  if 0 ≤ z.im then Ioo (-z.re) 1 else Ioo (-1) z.re

private theorem visibleInterval_measurable (z : ℂ) : MeasurableSet (visibleInterval z) := by
  unfold visibleInterval
  split <;> exact measurableSet_Ioo

private theorem visibility_length {z : ℂ} (hz : ‖z‖ = 1) :
    volume.real (visibleInterval z) = 1 + z.re := by
  have hb := Complex.abs_re_le_norm z
  rw [hz, abs_le] at hb
  unfold visibleInterval
  split <;> rw [Real.volume_real_Ioo_of_le (by linarith)] <;> ring

private theorem visible_in_unit {z : ℂ} (hz : ‖z‖ = 1) :
    visibleInterval z ⊆ Ioo (-1) 1 := by
  have hb := Complex.abs_re_le_norm z
  rw [hz, abs_le] at hb
  intro t ht
  unfold visibleInterval at ht
  split at ht <;> obtain ⟨h, h'⟩ := ht <;> constructor <;> linarith

private noncomputable def normal (t : ℝ) : ℂ := ⟨Real.sqrt (1-t^2), -t⟩

private theorem norm_normal {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : ‖normal t‖ = 1 := by
  obtain ⟨h, h'⟩ := ht
  have hp : 0 ≤ 1-t^2 := by nlinarith [mul_pos (by linarith : 0 < 1-t) (by linarith : 0 < 1+t)]
  have hsq := Complex.sq_norm_sub_sq_re (normal t)
  change ‖normal t‖ ^ 2 - Real.sqrt (1-t^2)^2 = (-t)^2 at hsq
  nlinarith [Real.sq_sqrt hp, norm_nonneg (normal t)]

private theorem visible_pos {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : t ∈ visibleInterval z) :
    0 < (normal t * z).re := by
  have ht' := visible_in_unit hz ht
  have ht'' : |t| < 1 := abs_lt.mpr ht'
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  change 0 < Real.sqrt (1-t^2)*z.re - (-t)*z.im
  unfold visibleInterval at ht
  split at ht
  next hy =>
    have h := upper_dot_pos (x := z.re) (y := z.im) (by linarith) hy ht'' ht.1
    linarith
  next hy =>
    have h := upper_dot_pos (x := z.re) (y := -z.im) (t := -t) (by nlinarith)
      (by linarith) (by simpa using ht'') (by linarith [ht.2])
    simp only [neg_sq] at h
    linarith

/-- Freiman's semicircle estimate, in a form allowing repeated unit points.
Any strict lower bound on half the cardinality plus half the length of the
vector sum is attained by some open semicircle. -/
theorem freiman_semicircle {α : Type*} (B : Finset α) (f : α → ℂ)
    (hf : ∀ b ∈ B, ‖f b‖ = 1) {c : ℝ} (hc : 2*c < B.card + ‖∑ b ∈ B, f b‖)
    (hne : 0 < ‖∑ b ∈ B, f b‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ c < ((B.filter fun b => 0 < (u*f b).re).card : ℝ) := by
  classical
  let z := ∑ b ∈ B, f b
  change 0 < ‖z‖ at hne
  let v : ℂ := conj z / (‖z‖ : ℂ)
  have hv : ‖v‖ = 1 := by simp [v, Complex.norm_real, hne.ne']
  have hre : (v*z).re = ‖z‖ := by
    dsimp only [v]
    rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp
  let w b := v * f b
  have hw b (hb : b ∈ B) : ‖w b‖ = 1 := by simp [w, hv, hf b hb]
  let g (b : α) := (visibleInterval (w b)).indicator (fun _ => (1 : ℝ))
  have hint (a d r : ℝ) : Integrable ((Ioo a d).indicator (fun _ => r)) := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hg b : Integrable (g b) := by
    dsimp only [g, visibleInterval]
    split <;> apply hint
  have hgint b (hb : b ∈ B) : ∫ t, g b t = 1 + (w b).re := by
    simp [g, integral_indicator_const _ (visibleInterval_measurable _), visibility_length (hw b hb)]
  by_contra! h
  have hbound (t : ℝ) : ∑ b ∈ B, g b t ≤ (Ioo (-1 : ℝ) 1).indicator (fun _ => c) t := by
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hu : ‖normal t*v‖ = 1 := by simp [norm_normal ht, hv]
      apply le_trans _ (h (normal t*v) hu)
      rw [← Finset.sum_boole]
      apply Finset.sum_le_sum
      intro b hb
      by_cases hx : t ∈ visibleInterval (w b)
      · have hpos := visible_pos (hw b hb) hx
        rw [mul_assoc]
        change g b t ≤ if 0 < (normal t * w b).re then 1 else 0
        rw [if_pos hpos]
        exact le_of_eq (Set.indicator_of_mem hx _)
      · simp [g, hx]
        split <;> norm_num
    · rw [Set.indicator_of_notMem ht]
      apply le_of_eq (Finset.sum_eq_zero ?_)
      intro b hb
      exact Set.indicator_of_notMem (fun hh => ht (visible_in_unit (hw b hb) hh)) _
  have hmono := integral_mono (integrable_finsetSum B fun b _ => hg b) (hint (-1) 1 c) hbound
  rw [integral_finsetSum B (fun b _ => hg b), integral_indicator_const _ measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by norm_num)] at hmono
  rw [Finset.sum_congr rfl hgint, Finset.sum_add_distrib] at hmono
  have hsum : ∑ b ∈ B, (w b).re = ‖z‖ := by
    rw [← Complex.re_sum]
    simpa [w,z,Finset.mul_sum] using hre
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hsum, smul_eq_mul] at hmono
  change 2*c < B.card + ‖z‖ at hc
  linarith

end DeshouillersFreiman

end

section

/- Rectification of the values of a character in an open semicircle. -/

namespace DeshouillersFreiman

private theorem arg_mul_in_semicircle {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    (z*w).arg = z.arg + w.arg := by
  have hn (v : ℂ) (hv : 0 < v.re) : v ≠ 0 := fun he => by simp [he] at hv
  apply Complex.arg_mul (hn _ hz) (hn _ hw)
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  constructor <;> linarith

private theorem unit_arg_injective {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : z.arg = w.arg) : z = w := by
  have h₁ := Complex.norm_mul_exp_arg_mul_I z
  have h₂ := Complex.norm_mul_exp_arg_mul_I w
  rw [hz, h] at h₁
  rwa [hw, h₁] at h₂

/-- On the positive half of the circle, the real arguments preserve and reflect
all two-term additive relations in the quotient by the kernel. -/
theorem rectify_character_pairs {G : Type*} [AddCommGroup G] [Finite G] (χ : AddChar G ℂ)
    (u : ℂ) (hu : ‖u‖ = 1) {a b c d : G}
    (ha : 0 < (u * χ a).re) (hb : 0 < (u * χ b).re)
    (hc : 0 < (u * χ c).re) (hd : 0 < (u * χ d).re) :
    (u*χ a).arg + (u*χ b).arg = (u*χ c).arg + (u*χ d).arg ↔
      χ (a+b) = χ (c+d) := by
  rw [← arg_mul_in_semicircle ha hb, ← arg_mul_in_semicircle hc hd]
  have hprod (s t : G) : (u*χ s)*(u*χ t) = (u*u)*χ (s+t) := by
    rw [AddChar.map_add_eq_mul]; ring
  rw [hprod, hprod]
  have hn (e : G) : ‖(u*u)*χ e‖ = 1 := by simp [hu,χ.norm_apply]
  constructor
  · intro h
    have he := unit_arg_injective (hn _) (hn _) h
    have hu' : u ≠ 0 := by intro hu'; simp [hu'] at hu
    exact mul_left_cancel₀ (mul_ne_zero hu' hu') he
  · intro h
    rw [h]

end DeshouillersFreiman

end

section

/- Integer coordinates for a finite-order character on a semicircle. -/

open scoped Pointwise
open Finset

namespace DeshouillersFreiman

/-- Lift a character of order n to integer coordinates. On a positive
semicircle the coordinates span less than n/2, and equality of pair sums
is exactly equality after applying the character. -/
theorem integer_semicircle_coordinates {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (u : ℂ) (hu : ‖u‖ = 1) (S : Finset G)
    (hS : ∀ a ∈ S, 0 < (u*χ a).re) :
    ∃ j : G → ℤ,
      (∀ a ∈ S, ∀ b ∈ S, 2 * |j a-j b| < (addOrderOf χ : ℤ)) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        j a + j b = j c + j d ↔ χ (a+b) = χ (c+d) := by
  let n := addOrderOf χ
  have hn : (0 : ℝ) < n := by exact_mod_cast addOrderOf_pos χ
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  have grid (a : G) : ∃ k : ℤ, k • (2 * Real.pi) = n • ((u*χ a).arg-u.arg) := by
    apply Real.Angle.coe_eq_zero_iff.mp
    rw [Real.Angle.coe_nsmul, Real.Angle.coe_sub,
      Complex.arg_mul_coe_angle hu' (by intro h; have hv := χ.norm_apply a; simp [h] at hv), add_sub_cancel_left,
      ← Complex.arg_pow_coe_angle]
    have he := congrArg (fun ψ : AddChar G ℂ => ψ a) (addOrderOf_nsmul_eq_zero χ)
    change (χ a)^n = 1 at he
    simp [he]
  choose j hj using grid
  have eqn (a : G) : (j a : ℝ) * (2 * Real.pi) = (n : ℝ) * ((u*χ a).arg-u.arg) := by
    simpa [zsmul_eq_mul,nsmul_eq_mul] using hj a
  refine ⟨j, ?_, ?_⟩
  · intro a ha b hb
    have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hS a ha)))
    have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hS b hb)))
    have diff : ((j a : ℝ) - j b) * (2 * Real.pi) =
        n * ((u*χ a).arg - (u*χ b).arg) := by linarith only [eqn a, eqn b]
    have hlt : |(u*χ a).arg - (u*χ b).arg| < Real.pi := abs_lt.mpr ⟨by linarith,by linarith⟩
    have h := congrArg abs diff
    simp only [abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),abs_of_pos hn] at h
    have hi : 2 * |(j a : ℝ)-j b| < n := by
      apply lt_of_mul_lt_mul_right (a := Real.pi) _ Real.pi_pos.le
      nlinarith only [h, mul_lt_mul_of_pos_left hlt hn]
    exact_mod_cast hi
  · intro a ha b hb c hc d hd
    rw [← rectify_character_pairs χ u hu (hS a ha) (hS b hb) (hS c hc) (hS d hd)]
    have H : ((j a : ℝ)+j b-j c-j d) * (2*Real.pi) =
        n * ((u*χ a).arg+(u*χ b).arg-(u*χ c).arg-(u*χ d).arg) := by
      linarith only [eqn a, eqn b, eqn c, eqn d]
    constructor
    · intro h
      have hr : (j a : ℝ)+j b = j c + j d := by exact_mod_cast h
      rw [show (j a : ℝ)+j b-j c-j d = 0 by linarith,zero_mul] at H
      have he := (mul_eq_zero.mp H.symm).resolve_left hn.ne'
      linarith
    · intro h
      rw [show (u*χ a).arg+(u*χ b).arg-(u*χ c).arg-(u*χ d).arg = 0 by linarith, mul_zero] at H
      have he := (mul_eq_zero.mp H).resolve_right (by positivity)
      exact_mod_cast (show (j a : ℝ)+j b = j c+j d by linarith)

end DeshouillersFreiman

end

section

/- A large Fourier coefficient above any prescribed order at small density. -/

open scoped BigOperators Pointwise
open Finset

namespace DeshouillersFreiman

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem dual_cyclic [IsAddCyclic G] : IsAddCyclic (AddChar G ℂ) := by
  let : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e := zmodAddCyclicAddEquiv (G := G) inferInstance
  let F : AddChar (ZMod (Nat.card G)) ℂ →+ AddChar G ℂ :=
    { toFun := fun χ => χ.compAddMonoidHom e.symm.toAddMonoidHom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hF : Function.Surjective F := by
    intro ψ
    refine ⟨ψ.compAddMonoidHom e.toAddMonoidHom, ?_⟩
    ext x
    change ψ (e (e.symm x)) = ψ x
    rw [e.apply_symm_apply]
  let e' : ZMod (Nat.card G) ≃+ AddChar (ZMod (Nat.card G)) ℂ := AddChar.zmodAddEquiv
  exact isAddCyclic_of_surjective (F.comp e'.toAddMonoidHom)
    (show Function.Surjective (F ∘ e') from hF.comp e'.surjective)

private theorem exists_large_outside (A : Finset G) (T : Finset (AddChar G ℂ))
    (ha : A.Nonempty)
    (hd : 25 * (A+A).card ≤ 51 * A.card) (hs : 10000*T.card*A.card ≤ Fintype.card G) :
    ∃ χ ∉ T, (7/10 : ℝ)*A.card < ‖∑ a ∈ A, χ a‖ := by
  classical
  let n : ℝ := Fintype.card G
  let k : ℝ := A.card
  let E : ℝ := A.addEnergy A
  let F (χ : AddChar G ℂ) : ℝ := ‖∑ a ∈ A, χ a‖
  have hk : 0 < k := by dsimp [k]; exact_mod_cast ha.card_pos
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hsize : 10000*(T.card : ℝ)*k ≤ n := by dsimp [k,n]; exact_mod_cast hs
  have hdouble : 25 * ((A+A).card : ℝ) ≤ 51 * k := by dsimp [k]; exact_mod_cast hd
  have he : k ^ 2 * k ^ 2 ≤ ((A+A).card : ℝ) * E := by
    dsimp only [k, E]
    exact_mod_cast Finset.le_card_add_mul_addEnergy A A
  have he' : 25*k^3 ≤ 51*E := by
    apply le_of_mul_le_mul_left (a := k) _ hk
    have hE : 0 ≤ E := by dsimp [E]; positivity
    nlinarith [mul_le_mul_of_nonneg_right hdouble hE]
  obtain ⟨h2,h4⟩ := character_moments A
  change ∑ χ, F χ ^ 2 = n*k at h2
  change ∑ χ, F χ ^ 4 = n*E at h4
  by_contra! hall
  have hpt (χ : AddChar G ℂ) : F χ ^ 4 ≤
      (7/10*k)^2 * F χ ^ 2 + (if χ ∈ T then k^4 else 0) := by
    split_ifs with hχ
    · have hF : F χ ≤ k := by
        calc
          _ ≤ ∑ a ∈ A, ‖χ a‖ := norm_sum_le _ _
          _ = k := by simp [χ.norm_apply,k]
      have hp : F χ ^ 4 ≤ k ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hF _
      nlinarith [mul_nonneg (sq_nonneg (7/10*k)) (sq_nonneg (F χ))]
    · rw [add_zero, show F χ ^ 4 = F χ ^ 2 * F χ ^ 2 by ring]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hall χ hχ) _
  have hsum := Finset.sum_le_sum (s := univ) (fun χ _ => hpt χ)
  rw [h4, Finset.sum_add_distrib, ← Finset.mul_sum, h2] at hsum
  have hsT : (∑ χ : AddChar G ℂ, if χ ∈ T then k^4 else 0) = T.card*k^4 := by
    rw [← Finset.sum_filter]; simp
  rw [hsT] at hsum
  have hk3 : 0 < k^3 := by positivity
  nlinarith only [hsum, mul_le_mul_of_nonneg_left he' hn.le,
    mul_le_mul_of_nonneg_right hsize hk3.le, mul_pos hn hk3]

theorem exists_large_character_above [IsAddCyclic G] (M : ℕ) (A : Finset G) (ha : A.Nonempty)
    (hd : 25 * (A+A).card ≤ 51 * A.card) (hs : 10000*M^2*A.card ≤ Fintype.card G) :
    ∃ χ : AddChar G ℂ, M < addOrderOf χ ∧ (7/10 : ℝ)*A.card < ‖∑ a ∈ A, χ a‖ := by
  classical
  let := dual_cyclic (G := G)
  let U (j : ℕ) := univ.filter fun χ : AddChar G ℂ => (j+1) • χ = 0
  let T := (range M).biUnion U
  have hT : T.card ≤ M^2 := calc
    _ ≤ ∑ j ∈ range M, (U j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range M, M := by
      apply sum_le_sum
      intro j hj
      exact (IsAddCyclic.card_nsmul_eq_zero_le (α := AddChar G ℂ) (Nat.succ_pos j)).trans
        (mem_range.mp hj)
    _ = _ := by simp [pow_two]
  obtain ⟨χ,hn,hc⟩ := exists_large_outside A T ha hd
    ((Nat.mul_le_mul_right A.card (Nat.mul_le_mul_left 10000 hT)).trans hs)
  refine ⟨χ, ?_, hc⟩
  by_contra! h
  have hp := addOrderOf_pos χ
  apply hn
  apply mem_biUnion.mpr
  refine ⟨addOrderOf χ - 1, mem_range.mpr (by omega), ?_⟩
  simp [U,Nat.sub_add_cancel (by omega : 1 ≤ addOrderOf χ)]

end DeshouillersFreiman

end

section

/- Uniform quotient reduction at a freely chosen sparse density. -/

open scoped Pointwise
open Finset

namespace DeshouillersFreiman

def rectificationCutoff : ℕ := 36 * 8^64

def sparsityFactor : ℕ := 1000000000 * rectificationCutoff^2

theorem sparsityFactor_ge : 1000000000 ≤ sparsityFactor := by decide

def SparseAperiodic : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (B : Finset G), 4 ≤ B.card → sparsityFactor*(B+B).card ≤ Nat.card G →
    3*B.card ≤ 2*(B+B).card → 25*(B+B).card ≤ 51*B.card →
    AddAction.stabilizer G (↑(B+B) : Set G) = ⊥ →
    (∀ H : AddSubgroup G, H ≠ ⊤ → ¬ ∃ x, ∀ b ∈ B, b-x ∈ H) → Conclusion B

theorem of_sparse_aperiodic (core : SparseAperiodic) (G : Type)
    [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (A : Finset G) (ha : A.Nonempty)
    (hs : sparsityFactor * (A+A).card ≤ Nat.card G)
    (hd : 25 * (A+A).card ≤ 51 * A.card) : Conclusion A := by
  classical
  let K := AddAction.stabilizer G (↑(A+A) : Set G)
  let B := A.image (QuotientAddGroup.mk' K)
  let : IsAddCyclic (G ⧸ K) := isAddCyclic_of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hk : 0 < Nat.card K := Nat.card_pos
  have hsum : (A+A).card = Nat.card K * (B+B).card := sumset_card_quotient K le_rfl
  have hgroup : Nat.card G = Nat.card K * Nat.card (G ⧸ K) := by
    rw [mul_comm]; exact K.card_eq_card_quotient_mul_card_addSubgroup
  have hBsize : sparsityFactor * (B+B).card ≤ Nat.card (G ⧸ K) := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = sparsityFactor * (A+A).card := by rw [hsum]; ring
      _ ≤ _ := hs.trans hgroup.le
  have hBd : 25 * (B+B).card ≤ 51 * B.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = 25 * (A+A).card := by rw [hsum]; ring
      _ ≤ 51 * A.card := hd
      _ ≤ 51 * (Nat.card K * B.card) := Nat.mul_le_mul_left _ (card_le_image K A)
      _ = _ := by ring
  apply of_quotient K (A := A) le_rfl
  change Conclusion B
  have hne := ha.image (QuotientAddGroup.mk' K)
  have hle : B.card ≤ (B+B).card := Finset.card_le_card_add_right hne
  have hsize₀ := (Nat.mul_le_mul_right (B+B).card sparsityFactor_ge).trans hBsize
  have hsize : 3 * B.card ≤ 2 * Nat.card (G ⧸ K) := by omega
  by_cases hc : B.card ≤ 3
  · exact of_card_le_three hne hsize hc
  by_cases hlt : 2 * (B+B).card < 3 * B.card
  · exact of_lt_three_halves hne hsize hlt
  by_cases hcos : ∃ H : AddSubgroup (G ⧸ K), H ≠ ⊤ ∧ ∃ x, ∀ b ∈ B, b - x ∈ H
  · obtain ⟨H, hp, hx⟩ := hcos
    exact ⟨H, hp, Or.inr (Or.inr hx)⟩
  apply core _ B (by omega) hBsize (by omega) hBd
  · dsimp only [B]
    rw [← Finset.image_add]
    exact stabilizer_quotient K rfl
  · exact fun H hH hx => hcos ⟨H, hH, hx⟩

theorem h1_of_sparse_aperiodic (core : SparseAperiodic) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 := by
  refine ⟨1 / (3 * sparsityFactor), by norm_num [sparsityFactor, rectificationCutoff], by norm_num [sparsityFactor, rectificationCutoff], ?_⟩
  intro m inst A ha hs hd
  have hD : 25 * (A + A).card ≤ 51 * A.card := by
    have : (25 : ℝ) * (A + A).card ≤ 51 * A.card := by linarith
    exact_mod_cast this
  have hS : sparsityFactor * (A + A).card ≤ Nat.card (ZMod m) := by
    rw [Nat.card_zmod]
    have : (sparsityFactor : ℝ) * (A+A).card ≤ m := by
      norm_num [sparsityFactor,rectificationCutoff] at hs ⊢
      linarith
    exact_mod_cast this
  obtain ⟨H, hp, h⟩ := of_sparse_aperiodic core _ A ha hS hD
  refine ⟨H, hp, ?_⟩
  rcases h with ⟨x, d, L, hL, hc, hl⟩ | ⟨u, v, w, hc, hl⟩ | hx
  · refine Or.inl ⟨x, d, L, hL, ?_, ?_⟩
    · simpa only [nsmul_eq_mul] using hc
    · apply le_sub_iff_add_le.mpr
      exact_mod_cast hl
  · exact Or.inr (Or.inl ⟨u, v, w, hc, le_sub_iff_add_le.mpr (by exact_mod_cast hl)⟩)
  · exact Or.inr (Or.inr hx)

end DeshouillersFreiman

end

section

/- Reduction to a generating subset occupying an open semicircle. -/

open scoped Pointwise BigOperators
open Finset

namespace DeshouillersFreiman

/-- The part in an open semicircle determines every element of a remaining
counterexample. Its differences therefore generate the whole group. -/
def SemicircleCoreAt (sizeCondition : ℕ → Prop) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (B : Finset G), 4 ≤ B.card →
    1000000000 * (B+B).card ≤ Nat.card G →
    3 * B.card ≤ 2 * (B+B).card → 25 * (B+B).card ≤ 51 * B.card →
    AddAction.stabilizer G (↑(B+B) : Set G) = ⊥ →
    ∀ (χ : AddChar G ℂ) (u : ℂ), rectificationCutoff < addOrderOf χ → ‖u‖ = 1 →
    (7 / 10 : ℝ) * B.card < ‖∑ b ∈ B, χ b‖ →
    (∀ c : ℂ, 10 * (B.filter (fun b => χ b = c)).card ≤ 7 * B.card) →
    let S := B.filter fun b => 0 < (u * χ b).re
    17 * B.card < 20 * S.card →
    3 * S.card ≤ 2 * (S+S).card →
    5 * (S+S).card < 12 * S.card →
    B ⊆ (S+S)-S →
    (∀ H : AddSubgroup G, H ≠ ⊤ → ¬ ∃ x, ∀ s ∈ S, s-x ∈ H) →
    ∀ j : G → ℤ,
    (∀ a ∈ S, ∀ b ∈ S, 2 * |j a-j b| < (addOrderOf χ : ℤ)) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      j a + j b = j c + j d ↔ χ (a+b) = χ (c+d)) →
    sizeCondition (S.image j).card → Conclusion B

abbrev SemicircleCore := SemicircleCoreAt (fun _ => True)

theorem h1_of_semicircle_core (remaining : SemicircleCore) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 := by
  classical
  apply h1_of_sparse_aperiodic
  intro G _ _ _ _ B hb hsBig hlo hd hstab hgen
  have hs := (Nat.mul_le_mul_right (B+B).card sparsityFactor_ge).trans hsBig
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hs' : 10000 * rectificationCutoff^2 * B.card ≤ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 1000000000))
      (Finset.card_le_card_add_right hne)).trans hsBig
  obtain ⟨χ, hord, hc⟩ := exists_large_character_above rectificationCutoff B hne hd hs'
  have hχ : χ ≠ 0 := by intro h; simp [h,rectificationCutoff] at hord
  by_cases hh : ∃ c : ℂ, 7 * B.card < 10 * (B.filter (fun b => χ b = c)).card
  · obtain ⟨c, h⟩ := hh
    exact of_heavy_character_fiber χ hχ c h hc hd hs
  have hf (c : ℂ) : 10 * (B.filter fun b => χ b = c).card ≤ 7 * B.card :=
    le_of_not_gt fun h => hh ⟨c, h⟩
  obtain ⟨u, hu, hm⟩ := freiman_semicircle B χ (fun b _ => χ.norm_apply b)
    (c := 17 / 20 * B.card) (by linarith) (lt_of_le_of_lt (by positivity) hc)
  let S := B.filter fun b => 0 < (u*χ b).re
  have hmass : 17 * B.card < 20 * S.card := by
    change (17 / 20 : ℝ) * B.card < S.card at hm
    have hh : (17 : ℝ) * B.card < 20 * S.card := by linarith
    exact_mod_cast hh
  have hsub : S ⊆ B := Finset.filter_subset _ _
  by_cases hsmall : 2 * (S+S).card < 3 * S.card
  · exact of_heavy_subset_small_doubling hsub (by omega) hd hs hsmall
  have hlow := le_of_not_gt hsmall
  have hhigh := Finset.card_le_card (Finset.add_subset_add hsub hsub)
  have hrec := subset_double_sub_of_card hsub (by omega : (B+B).card < (S+S).card + S.card)
  have hupp : 5 * (S+S).card < 12 * S.card := by omega
  obtain ⟨j, hj, hpairs⟩ := integer_semicircle_coordinates χ u hu S
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine remaining G B hb hs hlo hd hstab χ u hord hu hc hf hmass hlow hupp hrec ?_ j hj hpairs trivial
  intro H hH
  rintro ⟨x, hx⟩
  apply hgen H hH
  refine ⟨x, ?_⟩
  intro b hb'
  obtain ⟨z, hz, t, ht, rfl⟩ := Finset.mem_sub.mp (hrec hb')
  obtain ⟨s, hs', r, hr, rfl⟩ := Finset.mem_add.mp hz
  rw [show s + r - t - x = (s-x)+(r-x)-(t-x) by abel]
  exact H.sub_mem (H.add_mem (hx s hs') (hx r hr)) (hx t ht)

end DeshouillersFreiman

end

section

/- A second application of the integer-coordinate inverse theorem straightens
the entire set once its large subset has a short coset-progression cover. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

/-- The finite-group consequence of Lev's inverse theorem for ℤ × F.
The coordinate j supplies the graph embedding into that product. -/
def RectifiableInverse : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (A : Finset G) (j : G → ℤ),
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b = c+d → j a+j b = j c+j d) →
    let s := (A.image j).card
    4 ≤ s → 5*(A+A).card < 12*A.card → s*(A+A).card < 3*(s-1)*A.card →
    ∃ (K : AddSubgroup G) (x d : G) (L : ℕ), 3 ≤ L ∧
      (∀ a ∈ A, ∃ i < L, a-(x+i • d) ∈ K) ∧
      (L-1)*Nat.card K + A.card ≤ (A+A).card

private theorem three_values {T : Finset ℕ} (hne : T.Nonempty) (hc : T.card ≤ 3) :
    ∃ i j k : ℕ, ∀ a ∈ T, a = i ∨ a = j ∨ a = k := by
  have hp := hne.card_pos
  have h : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases h with h | h | h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨i,i,i, by simp⟩
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨i,j,j, by simp⟩
  · obtain ⟨i,j,k,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨i,j,k, by simp⟩

theorem of_rectifiable_heavy_cover (inv : RectifiableInverse)
    {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [IsAddCyclic G]
    {B S : Finset G} (hSB : S ⊆ B) (hB : B.Nonempty)
    (hsparse : 1000000000 * (B+B).card ≤ Nat.card G)
    (hlo : 3*B.card ≤ 2*(B+B).card) (hd : 25*(B+B).card ≤ 51*B.card)
    (hmass : 17*B.card < 20*S.card)
    (hrec : (B+B).card < (S+S).card + S.card)
    (hgen : ∀ H : AddSubgroup G, H ≠ ⊤ → ¬ ∃ x, ∀ s ∈ S, s-x ∈ H)
    (K : AddSubgroup G) (x d : G) (L : ℕ) (hL : 3 ≤ L)
    (hcover : ∀ a ∈ S, ∃ i < L, a-(x+i • d) ∈ K)
    (hshort : (L-1)*Nat.card K + S.card ≤ (S+S).card) : Conclusion B := by
  classical
  let f := QuotientAddGroup.mk' K
  have hq (a z : G) : f a = f z ↔ a-z ∈ K := QuotientAddGroup.eq_iff_sub_mem
  have hle := Finset.card_le_card (Finset.add_subset_add hSB hSB)
  have hK : 2*Nat.card K ≤ (L-1)*Nat.card K :=
    Nat.mul_le_mul_right _ (by omega)
  have hp := hB.card_pos
  have hKsize : Nat.card K + B.card ≤ (B+B).card := by omega
  have hKproper : K ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hKsize; omega
  let C := AddSubgroup.zmultiples (f d)
  have hall : C.comap f = ⊤ := by
    by_contra h
    apply hgen _ h ⟨x, ?_⟩
    intro s hs
    obtain ⟨i,_,hi⟩ := hcover s hs
    have he := (hq _ _).2 hi
    change f (s-x) ∈ C
    rw [map_sub,he,map_add,map_nsmul,add_sub_cancel_left]
    exact C.nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hord : addOrderOf (f d) = Nat.card (G ⧸ K) := by
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro z
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective K z
    exact (show a ∈ C.comap f by rw [hall]; trivial)
  have hrange : 2*(3*L-3) < addOrderOf (f d) := by
    rw [hord]
    have hsz := K.card_eq_card_quotient_mul_card_addSubgroup
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.card K)
    have he : 2*(3*L-3)*Nat.card K = 6*((L-1)*Nat.card K) := by
      rw [show 2*(3*L-3) = 6*(L-1) by omega, Nat.mul_assoc]
    rw [he, ← hsz]
    omega
  let y := x-(L-1) • d
  have hbc := extend_progression_cover K x d L hSB hrec hcover
  let j (a : G) := if ha : a ∈ B then (hbc a ha).choose else 0
  have hj (a : G) (ha : a ∈ B) : j a < 3*L-2 ∧ f a = f y + j a • f d := by
    obtain ⟨hr, hcos⟩ := (hbc a ha).choose_spec
    simpa only [j, dif_pos ha, map_add, map_nsmul, y] using And.intro hr ((hq _ _).2 hcos)
  let J (a : G) : ℤ := j a
  have hcoord {a b c e : G} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (he : e ∈ B)
      (h : a+b=c+e) : J a+J b=J c+J e := by
    have hh := congrArg f h
    rw [map_add,map_add,(hj a ha).2,(hj b hb).2,(hj c hc).2,(hj e he).2] at hh
    have hm : (j a + j b) • f d = (j c + j e) • f d := by
      simp only [add_nsmul]
      exact add_left_cancel (a := f y + f y) (by convert hh using 1 <;> abel)
    have heq : j a + j b = j c + j e := nsmul_injOn_Iio_addOrderOf
      (show j a + j b < addOrderOf (f d) by have := (hj a ha).1; have := (hj b hb).1; omega)
      (show j c + j e < addOrderOf (f d) by have := (hj c hc).1; have := (hj e he).1; omega) hm
    dsimp [J]
    exact_mod_cast heq
  let t := (B.image j).card
  have hJ : (B.image J).card = t := by
    change (B.image ((Nat.cast : ℕ → ℤ) ∘ j)).card = (B.image j).card
    rw [← Finset.image_image, Finset.card_image_of_injective _ Nat.cast_injective]
  by_cases hfour : 4 ≤ t
  · have hnum : t*(B+B).card < 3*(t-1)*B.card := by
      have hmul := Nat.mul_le_mul_left t hd
      have hprod := Nat.mul_le_mul_right B.card hfour
      have hsub : t-1+1=t := by omega
      have heq := congrArg (· * B.card) hsub
      nlinarith
    obtain ⟨H,z,e,M,hM,hcov,hsmall⟩ := inv G B J
      (fun _ ha _ hb _ hc _ he hh => hcoord ha hb hc he hh) (hJ.symm ▸ hfour) (by omega) (by rwa [hJ])
    have hpos : Nat.card H ≤ (M-1)*Nat.card H := by
      simpa only [one_mul] using Nat.mul_le_mul_right (Nat.card H) (show 1 ≤ M-1 by omega)
    have hproper : H ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hpos hsmall; omega
    exact ⟨H,hproper,Or.inl ⟨z,e,M,by omega,hcov,hsmall⟩⟩
  · obtain ⟨i,r,k,hvals⟩ := three_values (hB.image j) (by change t ≤ 3; omega)
    refine ⟨K,hKproper,Or.inr (Or.inl ⟨y+i • d,y+r • d,y+k • d,?_,hKsize⟩)⟩
    intro a ha
    have mk (v : ℕ) (hv : j a = v) : a-(y+v • d) ∈ K := by
      apply (hq _ _).1
      rw [map_add,map_nsmul,← hv,(hj a ha).2]
    exact (hvals _ (Finset.mem_image_of_mem _ ha)).imp (mk i) (fun h => h.imp (mk r) (mk k))

end DeshouillersFreiman

namespace DeshouillersFreiman

/-- At doubling 2.04, five occupied coordinates suffice for two applications
of the product inverse theorem. Smaller projections remain a separate case. -/
theorem h1_of_rectifiable_inverse_and_small_projection
    (inv : RectifiableInverse) (small : SemicircleCoreAt (fun q => 2 ≤ q ∧ q ≤ 4)) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 := by
  classical
  apply h1_of_semicircle_core
  intro G _ _ _ _ B hb hs hlo hd hstab χ u hord hu hc hf
  dsimp only
  intro hmass hlow hupp hrec hgen j hj hpairs _
  let S := B.filter fun b => 0 < (u*χ b).re
  let q := (S.image j).card
  by_cases hq : q ≤ 4
  · have hSmass : 17*B.card < 20*S.card := hmass
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := hne
    have htwo : 2 ≤ q := by
      by_contra! h
      have hpos := ((show S.Nonempty from ⟨a,ha⟩).image j).card_pos
      change 0 < q at hpos
      obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (S.image j).card = 1 by change q=1; omega)
      have same (b : G) (hb' : b ∈ S) : j b = v := by
        have hh := mem_image_of_mem j hb'
        rwa [hv, mem_singleton] at hh
      have hsubset : S ⊆ B.filter (fun b => χ b = χ a) := by
        intro b hb'
        refine mem_filter.mpr ⟨(mem_filter.mp hb').1, ?_⟩
        have hh := (hpairs b hb' a ha a ha a ha).1 (by rw [same b hb',same a ha])
        simp only [AddChar.map_add_eq_mul] at hh
        exact mul_right_cancel₀ (by intro hz; have hh' := χ.norm_apply a; simp [hz] at hh') hh
      have hh := hf (χ a)
      have hh' := card_le_card hsubset
      omega
    exact small G B hb hs hlo hd hstab χ u hord hu hc hf hmass hlow hupp hrec hgen j hj hpairs ⟨htwo,hq⟩
  change 5*(S+S).card < 12*S.card at hupp
  have hnum : q*(S+S).card < 3*(q-1)*S.card := by
    have hmul := Nat.mul_lt_mul_of_pos_left hupp (show 0 < q by omega)
    have hprod := Nat.mul_le_mul_right S.card (show 12*q ≤ 15*(q-1) by omega)
    nlinarith only [hmul,hprod]
  obtain ⟨K,x,d,L,hL,hcover,hshort⟩ := inv G S j
    (fun a ha b hb c' hc' e he H => (hpairs a ha b hb c' hc' e he).2 (congrArg χ H))
    (by change 4 ≤ q; omega) hupp hnum
  change 17*B.card < 20*S.card at hmass
  change 3*S.card ≤ 2*(S+S).card at hlow
  have hr : (B+B).card < (S+S).card + S.card := by omega
  exact of_rectifiable_heavy_cover inv (S := S) (Finset.filter_subset _ _) (Finset.card_pos.mp (by omega))
    hs hlo hd hmass hr hgen K x d L hL hcover hshort

end DeshouillersFreiman

end

section

/- Transfer from the product-group inverse theorem to the cyclic problem. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

/-- The portion of Lev's cited theorem for ℤ × F needed here, restricted to
cyclic F, doubling below 2.4, and four or more occupied coordinates. -/
def ProductInverse : Prop :=
  ∀ (F : Type) [AddCommGroup F] [Fintype F] [IsAddCyclic F] [DecidableEq F]
    (T : Finset (ℤ × F)),
    let s := (T.image Prod.fst).card
    4 ≤ s → 5*(T+T).card < 12*T.card → s*(T+T).card < 3*(s-1)*T.card →
    ∃ (K : AddSubgroup F) (v w : ℤ × F) (L : ℕ), 3 ≤ L ∧
      (∀ p ∈ T, ∃ i < L, p.1 = v.1+i • w.1 ∧ p.2-(v.2+i • w.2) ∈ K) ∧
      (L-1)*Nat.card K + T.card ≤ (T+T).card

theorem rectifiable_inverse_of_product (h : ProductInverse) : RectifiableInverse := by
  classical
  intro G _ _ _ _ A j hrel
  dsimp only
  intro hfour hsmall hsize
  let f (a : G) := (j a,a)
  let T := A.image f
  have hT : T.card = A.card := card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)
  have hfst : T.image Prod.fst = A.image j := by rw [Finset.image_image]; rfl
  have himg : (T+T).image Prod.snd = A+A := by
    ext z
    constructor
    · intro hz
      obtain ⟨_,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨_,hm,_,hn,rfl⟩ := mem_add.mp hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      exact add_mem_add ha hb
    · intro hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      exact mem_image.mpr ⟨f a+f b,add_mem_add (mem_image_of_mem _ ha) (mem_image_of_mem _ hb),rfl⟩
  have hdouble : (T+T).card = (A+A).card := by
    rw [← himg]
    symm
    apply card_image_of_injOn
    intro p hp q hq he
    obtain ⟨_,hm,_,hn,rfl⟩ := mem_add.mp hp
    obtain ⟨_,hm',_,hn',rfl⟩ := mem_add.mp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn'
    exact Prod.ext (hrel a ha b hb c hc d hd he) he
  obtain ⟨K,v,w,L,hL,hcov,hbound⟩ := h G T (by rwa [hfst]) (by rwa [hT,hdouble]) (by rwa [hfst,hT,hdouble])
  refine ⟨K,v.2,w.2,L,hL,?_,by rwa [hT,hdouble] at hbound⟩
  intro a ha
  obtain ⟨i,hi,_,hc⟩ := hcov _ (mem_image_of_mem f ha)
  exact ⟨i,hi,hc⟩

/-- Exactly two structural inputs suffice for the original leaf. -/
theorem h1_of_product_and_small_projection
    (prod : ProductInverse) (small : SemicircleCoreAt (fun q => 2 ≤ q ∧ q ≤ 4)) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 :=
  h1_of_rectifiable_inverse_and_small_projection (rectifiable_inverse_of_product prod) small

end DeshouillersFreiman

end

section

/- A bounded number of character values can all be rotated into an open
semicircle by taking one bounded positive power of the character. -/

open scoped ComplexConjugate Pointwise
open Finset

namespace DeshouillersFreiman

private noncomputable def octant (z : ℂ) : Bool × Bool × Bool :=
  (decide (0 ≤ z.re), decide (0 ≤ z.im), decide (|z.im| ≤ |z.re|))

private theorem octant_pos {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : octant z = octant w) : 0 < (z * conj w).re := by
  simp only [octant, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨hr,hi,hm⟩ := h
  have prod_nonneg {x y : ℝ} (hxy : 0 ≤ x ↔ 0 ≤ y) : 0 ≤ x*y := by
    by_cases hx : 0 ≤ x
    · exact mul_nonneg hx (hxy.mp hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge (fun h => hx (hxy.mpr h)))
  have hr' := prod_nonneg hr
  have hi' := prod_nonneg hi
  have hz' := Complex.sq_norm_sub_sq_re z
  have hw' := Complex.sq_norm_sub_sq_re w
  rw [hz] at hz'
  rw [hw] at hw'
  change 0 < z.re*w.re-z.im*(-w.im)
  suffices z.re*w.re ≠ 0 ∨ z.im*w.im ≠ 0 by
    rcases this with h|h
    · nlinarith only [lt_of_le_of_ne hr' h.symm, hi']
    · nlinarith only [lt_of_le_of_ne hi' h.symm, hr']

  by_cases hd : |z.im| ≤ |z.re|
  · left
    apply mul_ne_zero
    · intro he
      simp [he] at hd
      nlinarith [hd]
    · intro he
      have hh := hm.mp hd
      simp [he] at hh
      nlinarith [hh]
  · right
    apply mul_ne_zero
    · intro he
      simp [he] at hd
    · intro he
      apply hd
      apply hm.mpr
      simp [he]

theorem rectify_bounded_image {G : Type*} [AddCommGroup G] [Finite G] (B : Finset G)
    (χ : AddChar G ℂ) (m : ℕ) (hm : (B.image χ).card ≤ m)
    (hord : 36 * 8^m < addOrderOf χ) :
    ∃ ψ : AddChar G ℂ, 36 < addOrderOf ψ ∧ ∀ b ∈ B, 0 < (ψ b).re := by
  classical
  let V := B.image χ
  let M := 8^m
  let sig (i : Fin (M+1)) (v : V) := octant (v.val^i.val)
  have hbound : Fintype.card (V → Bool × Bool × Bool) ≤ M := by
    simpa [M,V] using (Nat.pow_le_pow_right (by decide : 0 < 8) hm)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt sig
    (show Fintype.card (V → Bool × Bool × Bool) < Fintype.card (Fin (M+1)) by
      rw [Fintype.card_fin]; omega)
  wlog hlt : i.val < j.val generalizing i j
  · apply this j i hne.symm he.symm
    have hd : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  let k := j.val - i.val
  have hk : 0 < k := by dsimp [k]; omega
  have hk' : k ≤ M := by dsimp [k]; have := j.isLt; omega
  refine ⟨k • χ, ?_, ?_⟩
  · by_contra! hh
    have heq : (addOrderOf (k • χ)*k) • χ = 0 := by rw [Nat.mul_comm,mul_nsmul,addOrderOf_nsmul_eq_zero]
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr heq
    have hle := Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos _) hk) hdvd
    have hmax := Nat.mul_le_mul hh hk'
    omega
  · intro b hb
    let v : V := ⟨χ b,mem_image_of_mem χ hb⟩
    have hh := congrFun he v
    have hv : ∀ n : ℕ, ‖χ b ^ n‖ = 1 := by intro n; simp [χ.norm_apply]
    have hp := octant_pos (hv _) (hv _) hh.symm
    have he' : j.val = k+i.val := by dsimp [k]; omega
    change 0 < ((χ b)^j.val * conj ((χ b)^i.val)).re at hp
    rw [he',pow_add,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv] at hp
    simpa using hp

end DeshouillersFreiman

end

section

/- Reduction of the bounded-coordinate case to three occupied cosets for
the entire set, after passing to a suitable power of the character. -/

open Finset
open scoped BigOperators Pointwise

namespace DeshouillersFreiman

/-- In generating position a character of order at least 37 partitions the
ambient cyclic group into at least 37 cosets of its kernel. Here at most
three of those cosets meet the entire input set. -/
def FewCosetInverse : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (B : Finset G), 4 ≤ B.card → 1000000000*(B+B).card ≤ Nat.card G →
    3*B.card ≤ 2*(B+B).card → 25*(B+B).card ≤ 51*B.card →
    AddAction.stabilizer G (↑(B+B) : Set G) = ⊥ →
    (∀ H : AddSubgroup G, H ≠ ⊤ → ¬ ∃ x, ∀ b ∈ B, b-x ∈ H) →
    ∀ (ψ : AddChar G ℂ) (k : G → ℤ), 36 < addOrderOf ψ →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      k a+k b=k c+k d ↔ ψ (a+b)=ψ (c+d)) → (B.image k).card ≤ 3 → Conclusion B

private theorem card_values_le {G : Type*} [AddCommGroup G] (S : Finset G)
    (j : G → ℤ) (χ : AddChar G ℂ) (hne : S.Nonempty)
    (hpairs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      j a+j b=j c+j d ↔ χ (a+b)=χ (c+d)) :
    (S.image χ).card ≤ (S.image j).card := by
  classical
  let g (z : ℤ) := if h : ∃ a ∈ S, j a = z then χ h.choose else 0
  have hg (a : G) (ha : a ∈ S) : g (j a) = χ a := by
    have hex : ∃ x ∈ S, j x=j a := ⟨a,ha,rfl⟩
    rw [show g (j a) = χ hex.choose by simp [g,hex]]
    obtain ⟨t,ht⟩ := hne
    have he := (hpairs _ hex.choose_spec.1 _ ht _ ha _ ht).1 (by rw [hex.choose_spec.2])
    simp only [AddChar.map_add_eq_mul] at he
    exact mul_right_cancel₀ (χ.val_isUnit t).ne_zero he
  have hsub : S.image χ ⊆ (S.image j).image g := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨j a,mem_image_of_mem _ ha,hg a ha⟩
  exact (card_le_card hsub).trans card_image_le

theorem h1_of_product_and_few_cosets (prod : ProductInverse) (few : FewCosetInverse) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 := by
  classical
  apply h1_of_product_and_small_projection prod
  intro G _ _ _ _ B hb hs hlo hd hstab χ u hord hu hc hf
  dsimp only
  intro hmass hlow hupp hrec hgen j hj hpairs hsmall
  let S := B.filter fun b => 0 < (u*χ b).re
  have hspos : 0 < S.card := by change 17*B.card < 20*S.card at hmass; omega
  let V := S.image χ
  have hV : V.card ≤ 4 := (card_values_le S j χ (card_pos.mp hspos) hpairs).trans hsmall.2
  have hcover : B.image χ ⊆ ((V ×ˢ V) ×ˢ V).image (fun p => p.1.1*p.1.2/p.2) := by
    intro z hz
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hz
    obtain ⟨_,hw,t,ht,rfl⟩ := mem_sub.mp (hrec hb')
    obtain ⟨a,ha,c,hc',rfl⟩ := mem_add.mp hw
    refine mem_image.mpr ⟨((χ a,χ c),χ t), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem χ ha,mem_image_of_mem χ hc'⟩,
        mem_image_of_mem χ ht⟩
    · rw [AddChar.map_sub_eq_div,AddChar.map_add_eq_mul]
  have hcard : (B.image χ).card ≤ 64 := by
    have hh := (card_le_card hcover).trans card_image_le
    rw [card_product,card_product] at hh
    exact hh.trans (Nat.mul_le_mul (Nat.mul_le_mul hV hV) hV)
  obtain ⟨ψ,hψ,hpos⟩ := rectify_bounded_image B χ 64 hcard hord
  obtain ⟨k,_,hpair⟩ := integer_semicircle_coordinates ψ 1 (by simp) B
    (fun a ha => by simpa using hpos a ha)
  let t := (B.image k).card
  by_cases ht : t ≤ 3
  · refine few G B hb hs hlo hd hstab ?_ ψ k hψ hpair ht
    intro H hH
    rintro ⟨x,hx⟩
    exact hgen H hH ⟨x,fun s h => hx s (mem_filter.mp h).1⟩
  have hfour : 4 ≤ t := by omega
  have hnum : t*(B+B).card < 3*(t-1)*B.card := by
    have hmul := Nat.mul_le_mul_left t hd
    have hprod := Nat.mul_le_mul_right B.card hfour
    have heq := congrArg (· * B.card) (show t-1+1=t by omega)
    nlinarith
  obtain ⟨K,x,d,L,hL,hcov,hbound⟩ := rectifiable_inverse_of_product prod G B k
    (fun a ha b hb c he d hd H => (hpair a ha b hb c he d hd).2 (congrArg ψ H)) hfour (by omega) hnum
  have hk : Nat.card K ≤ (L-1)*Nat.card K := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Nat.card K) (show 1 ≤ L-1 by omega)
  have hK : K ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hbound hk; omega
  exact ⟨K,hK,Or.inl ⟨x,d,L,by omega,hcov,hbound⟩⟩

end DeshouillersFreiman

end

section

/- The three-fiber case in which the six pair sums lie in different cosets. -/

open Finset
open scoped BigOperators Pointwise

namespace DeshouillersFreiman

private theorem small_double_coset {G : Type} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hx : X.Nonempty) (hd : 2*(X+X).card < 3*X.card) :
    ∃ (K : AddSubgroup G) (a : G), 2*Nat.card K < 3*X.card ∧ ∀ x ∈ X, x-a ∈ K := by
  classical
  let B : Finset (Multiplicative G) := X
  have hB : ((B * B).card : ℚ) < 3 / 2 * B.card := by
    have h' : (2 : ℚ) * ((X+X).card : ℚ) < 3 * X.card := by exact_mod_cast hd
    change ((X+X).card : ℚ) < 3 / 2 * X.card
    linarith
  obtain ⟨H, fH, hc, hsub⟩ := Finset.doubling_lt_three_halves hB
  let K : AddSubgroup G := H.toAddSubgroup
  obtain ⟨a,ha⟩ := hx
  refine ⟨K,a,?_,?_⟩
  · rw [show Nat.card K = @Fintype.card H fH from @Nat.card_eq_fintype_card H fH]
    change ((@Fintype.card H fH : ℕ) : ℚ) < 3 / 2 * X.card at hc
    exact_mod_cast (show (2 : ℚ)*(@Fintype.card H fH) < 3*X.card by linarith)
  · intro s hs
    obtain ⟨v,hv,he⟩ := Set.mem_smul_set.mp ((hsub (Multiplicative.ofAdd a) ha).1 hs)
    change a + v.toAdd = s at he
    rwa [show s-a=v.toAdd by rw [← he]; abel]

theorem one_coset_of_small_mixed {G : Type} [AddCommGroup G] [DecidableEq G]
    {X Y : Finset G} (K : AddSubgroup G) (a : G) (hx : ∀ x ∈ X, x-a ∈ K)
    (hy : Y.Nonempty) (hm : (X+Y).card < 2*X.card) : ∃ b, ∀ y ∈ Y, y-b ∈ K := by
  classical
  obtain ⟨b,hb⟩ := hy
  refine ⟨b,?_⟩
  intro y hy'
  by_contra h
  let T (u : G) := X.image (· + u)
  have hT (u : G) (hu : u ∈ Y) : T u ⊆ X+Y := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    exact add_mem_add hx' hu
  have dis : Disjoint (T b) (T y) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
    obtain ⟨w,hw,he⟩ := mem_image.mp hz'
    apply h
    have he' : y-b = (x-a)-(w-a) := calc
      _ = (w+y)-w-b := by abel
      _ = _ := by rw [he]; abel
    rw [he']
    exact K.sub_mem (hx x hx') (hx w hw)
  have H := card_le_card (union_subset (hT b hb) (hT y hy'))
  have hcard (u : G) : (T u).card = X.card := card_image_of_injective _ (add_left_injective u)
  rw [card_union_of_disjoint dis,hcard,hcard] at H
  omega

/-- Three occupied rows whose six pair sums are disjoint force the target's
three-coset conclusion at doubling at most 2.04. -/
theorem of_three_disjoint_sum_rows {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B X Y Z : Finset G} (hcover : B ⊆ X ∪ Y ∪ Z) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hz : Z.Nonempty) (hB : B.card = X.card + Y.card + Z.card)
    (hmaxY : Y.card ≤ X.card) (hmaxZ : Z.card ≤ X.card)
    (hd : 25*(B+B).card ≤ 51*B.card) (hs : 1000000000*(B+B).card ≤ Nat.card G)
    (hsum : (X+X).card+(Y+Y).card+(Z+Z).card+(X+Y).card+(X+Z).card+(Y+Z).card ≤ (B+B).card) :
    Conclusion B := by
  classical
  have hx' := card_le_card_add_right (s := X) hx
  have hy' := card_le_card_add_right (s := Y) hy
  have hz' := card_le_card_add_right (s := Z) hz
  have hxy := card_le_card_add_right (s := X) hy
  have hxz := card_le_card_add_right (s := X) hz
  have hyz := card_le_card_add_right (s := Y) hz
  have hzy := card_le_card_add_left (t := Z) hy
  have hpos := hx.card_pos
  obtain ⟨K,a,hK,hXa⟩ := small_double_coset X hx (by omega)
  obtain ⟨b,hYb⟩ := one_coset_of_small_mixed K a hXa hy (by omega)
  obtain ⟨c,hZc⟩ := one_coset_of_small_mixed K a hXa hz (by omega)
  have hproper : K ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hK; omega
  refine ⟨K,hproper,Or.inr (Or.inl ⟨a,b,c,?_,by omega⟩)⟩
  intro x hx'
  rcases mem_union.mp (hcover hx') with h|h
  · exact (mem_union.mp h).imp (hXa _) (fun h => Or.inl (hYb _ h))
  · exact Or.inr (Or.inr (hZc x h))

end DeshouillersFreiman

end

section

/- The complete two-row case. A small mixed sum forces very small doubling
on at least one row, which supplies a subgroup for the three-coset cover. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

theorem mixed_square {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (hy : Y.Nonempty) : (X+X).card * Y.card ≤ (X+Y).card ^ 2 := by
  have hh := Finset.pluennecke_ruzsa_inequality_nsmul_add hy X 2
  rw [two_nsmul,add_comm Y X] at hh
  have hp : (Y.card : ℚ≥0) ≠ 0 := by exact_mod_cast hy.card_pos.ne'
  rw [div_pow, sq (Y.card : ℚ≥0), ← div_div, div_mul_cancel₀ _ hp] at hh
  exact_mod_cast (le_div_iff₀ (pos_iff_ne_zero.mpr hp)).mp hh

private theorem chosen_row {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : 25*((X+X).card+(Y+Y).card+(X+Y).card) ≤ 51*(X.card+Y.card)) :
    (2*(X+X).card < 3*X.card ∧ (X+Y).card < 3*X.card) ∨
    (2*(Y+Y).card < 3*Y.card ∧ (X+Y).card < 3*Y.card) := by
  have hx' := card_le_card_add_right (s := X) hx
  have hy' := card_le_card_add_right (s := Y) hy
  have hxM := card_le_card_add_right (s := X) hy
  have hyM := card_le_card_add_left (t := Y) hx
  have hxpos := hx.card_pos
  have hypos := hy.card_pos
  by_cases xx : 2*(X+X).card < 3*X.card
  · by_cases xm : (X+Y).card < 3*X.card
    · exact Or.inl ⟨xx,xm⟩
    · exact Or.inr ⟨by omega,by omega⟩
  by_cases yy : 2*(Y+Y).card < 3*Y.card
  · exact Or.inr ⟨yy,by omega⟩
  have hm₁ : 5*(X+Y).card ≤ 6*X.card := by omega
  have hm₂ : 5*(X+Y).card ≤ 6*Y.card := by omega
  have hmul := Nat.mul_le_mul hm₁ hm₂
  have hd := Nat.mul_le_mul_right Y.card (le_of_not_gt xx)
  have hpl := mixed_square X Y hy
  exfalso
  nlinarith [Nat.mul_pos (show 0 < (X+Y).card by omega) (show 0 < (X+Y).card by omega)]

theorem full_row {G : Type} [AddCommGroup G] [DecidableEq G] (X : Finset G)
    (hx : X.Nonempty) (h : 2*(X+X).card < 3*X.card) :
    ∃ (K : AddSubgroup G) (a : G), Nat.card K = (X+X).card ∧ ∀ x ∈ X, x-a ∈ K := by
  classical
  let A : Finset (Multiplicative G) := X
  have hA : ((A*A).card : ℚ) < 3/2*A.card := by
    change ((X+X).card : ℚ) < 3/2*X.card
    have : (2 : ℚ)*(X+X).card < 3*X.card := by exact_mod_cast h
    linarith
  let H := Finset.invMulSubgroup A hA
  let K : AddSubgroup G := H.toAddSubgroup
  have hset : (H : Set (Multiplicative G)) = (↑(A⁻¹ * A) : Set (Multiplicative G)) := by
    simpa only [Finset.coe_mul, Finset.coe_inv] using Finset.invMulSubgroup_eq_inv_mul A hA
  obtain ⟨a,ha⟩ := hx
  refine ⟨K,a,?_,?_⟩
  · have he : Nat.card K = (A⁻¹*A).card := by
      change Nat.card ↥(H : Set (Multiplicative G)) = _
      rw [hset]
      exact Nat.card_eq_finsetCard _
    exact he.trans (Finset.card_inv_mul_of_doubling_lt_three_halves hA)
  · intro s hs
    change Multiplicative.ofAdd (s-a) ∈ (H : Set (Multiplicative G))
    rw [hset]
    change Multiplicative.ofAdd (s-a) ∈ A⁻¹*A
    rw [show Multiplicative.ofAdd (s-a) = (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd s by
      change s-a= -a+s; abel]
    exact Finset.mul_mem_mul (Finset.inv_mem_inv ha) hs

private theorem mixed_fiber_count {G Q : Type} [AddCommGroup G] [AddCommGroup Q]
    [DecidableEq G] [DecidableEq Q] (X Y : Finset G) (f : G →+ Q)
    (a : G) (hf : ∀ x ∈ X, f x=f a) :
    X.card*(Y.image f).card ≤ (X+Y).card := by
  classical
  let R := Y.image f
  have hex (q : R) : ∃ y ∈ Y, f y=q.val := mem_image.mp q.property
  let r (q : R) := (hex q).choose
  have hr (q : R) := (hex q).choose_spec
  let g (p : X × R) : ↥(X+Y) := ⟨p.1.val+r p.2,add_mem_add p.1.property (hr p.2).1⟩
  have hinj : Function.Injective g := by
    intro p p' he
    have h := congrArg Subtype.val he
    change p.1.val + r p.2 = p'.1.val + r p'.2 at h
    have hq := congrArg f h
    rw [map_add,map_add,hf _ p.1.property,hf _ p'.1.property,(hr p.2).2,(hr p'.2).2] at hq
    have hpp : p.2=p'.2 := Subtype.ext (add_left_cancel hq)
    rw [hpp] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) hpp
  simpa [R] using Fintype.card_le_of_injective g hinj

private theorem of_two_rows_oriented {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B X Y : Finset G} (hx : X.Nonempty) (hy : Y.Nonempty) (hc : B ⊆ X ∪ Y)
    (hn : B.card = X.card+Y.card)
    (hs : 1000000000*(B+B).card ≤ Nat.card G)
    (hsum : (X+X).card+(Y+Y).card+(X+Y).card ≤ (B+B).card)
    (hsm : 2*(X+X).card < 3*X.card) (hm : (X+Y).card < 3*X.card) : Conclusion B := by
  classical
  obtain ⟨K,a,hK,hxK⟩ := full_row X hx hsm
  let f := QuotientAddGroup.mk' K
  have hq (v w : G) : f v=f w ↔ v-w ∈ K := QuotientAddGroup.eq_iff_sub_mem
  have hcount := mixed_fiber_count X Y f a (fun v h => (hq _ _).2 (hxK v h))
  have ht : (Y.image f).card ≤ 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left X.card (show 3 ≤ (Y.image f).card by omega)
    omega
  have hne := (hy.image f).card_pos
  have hrep : ∃ p q : G ⧸ K, ∀ y ∈ Y, f y=p ∨ f y=q := by
    by_cases he : (Y.image f).card = 1
    · obtain ⟨p,hp⟩ := card_eq_one.mp he
      exact ⟨p,p,fun y hy' => Or.inl (by have h := mem_image_of_mem f hy'; rwa [hp,mem_singleton] at h)⟩
    · obtain ⟨p,q,_,hp⟩ := card_eq_two.mp (show (Y.image f).card = 2 by omega)
      exact ⟨p,q,fun y hy' => by have h := mem_image_of_mem f hy'; simpa [hp] using h⟩
  obtain ⟨p,q,hr⟩ := hrep
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective K p
  obtain ⟨c,hc'⟩ := QuotientAddGroup.mk'_surjective K q
  have hsize := card_le_card_add_right (s := X) hy
  have hsize' := card_le_card_add_right (s := Y) hy
  have hp := hx.card_pos
  have hproper : K ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hK; omega
  refine ⟨K,hproper,Or.inr (Or.inl ⟨a,b,c,?_,by omega⟩)⟩
  intro v hv
  rcases mem_union.mp (hc hv) with h|h
  · exact Or.inl (hxK v h)
  · exact Or.inr ((hr _ h).imp (fun hv' => (hq _ _).1 (hv'.trans hb.symm))
      (fun hv' => (hq _ _).1 (hv'.trans hc'.symm)))

theorem of_two_sum_rows {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B X Y : Finset G} (hx : X.Nonempty) (hy : Y.Nonempty) (hc : B ⊆ X ∪ Y)
    (hn : B.card = X.card+Y.card)
    (hs : 1000000000*(B+B).card ≤ Nat.card G) (hd : 25*(B+B).card ≤ 51*B.card)
    (hsum : (X+X).card+(Y+Y).card+(X+Y).card ≤ (B+B).card) : Conclusion B := by
  have h := (Nat.mul_le_mul_left 25 hsum).trans hd
  rw [hn] at h
  rcases chosen_row X Y hx hy h with ⟨hsx,hm⟩|⟨hsy,hm⟩
  · exact of_two_rows_oriented hx hy hc hn hs hsum hsx hm
  · rw [union_comm] at hc
    rw [Nat.add_comm] at hn
    rw [add_comm X Y] at hm hsum
    rw [Nat.add_comm (X+X).card] at hsum
    exact of_two_rows_oriented hy hx hc hn hs hsum hsy hm

/-- Two distinct integer coordinates force three disjoint sum rows. -/
theorem of_two_coordinates {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (B : Finset G) (j : G → ℤ)
    (hpair : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      a+b=c+d → j a+j b=j c+j d)
    (hs : 1000000000*(B+B).card ≤ Nat.card G) (hd : 25*(B+B).card ≤ 51*B.card)
    (h : (B.image j).card = 2) : Conclusion B := by
  classical
  obtain ⟨r,t,hrt,he⟩ := card_eq_two.mp h
  let F (k : ℤ) := B.filter (fun b => j b=k)
  have hn (k : ℤ) (hk : k ∈ B.image j) : (F k).Nonempty := by
    obtain ⟨a,ha,hj⟩ := mem_image.mp hk
    exact ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩
  have hB : B = F r ∪ F t := by
    ext b
    have hv (hb : b ∈ B) : j b = r ∨ j b=t := by
      have hh := mem_image_of_mem j hb
      simpa [he] using hh
    simp only [F,mem_union,mem_filter]
    tauto
  have hdis : Disjoint (F r) (F t) := by
    apply Finset.disjoint_left.mpr
    intro b hr ht
    exact hrt (((mem_filter.mp hr).2).symm.trans (mem_filter.mp ht).2)
  apply of_two_sum_rows (hn r (by simp [he])) (hn t (by simp [he])) hB.le
    (hB ▸ card_union_of_disjoint hdis) hs hd
  let P := F r+F r
  let Q := F t+F t
  let R := F r+F t
  have ds {a b c d : ℤ} (hh : a+b ≠ c+d) : Disjoint (F a+F b) (F c+F d) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨v,hv,w,hw,hvw⟩ := mem_add.mp hz
    obtain ⟨v',hv',w',hw',hvw'⟩ := mem_add.mp hz'
    apply hh
    have H := hpair v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
      v' (mem_filter.mp hv').1 w' (mem_filter.mp hw').1 (hvw.trans hvw'.symm)
    simpa only [(mem_filter.mp hv).2,(mem_filter.mp hw).2,(mem_filter.mp hv').2,
      (mem_filter.mp hw').2] using H
  have hpq : Disjoint P Q := ds (by omega)
  have hpr : Disjoint P R := ds (by omega)
  have hqr : Disjoint Q R := ds (by omega)
  have hsub (a b : ℤ) : F a+F b ⊆ B+B := Finset.add_subset_add (filter_subset _ _) (filter_subset _ _)
  have hh := card_le_card (union_subset (union_subset (hsub r r) (hsub t t)) (hsub r t))
  change (P ∪ Q ∪ R).card ≤ (B+B).card at hh
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpr,hqr⟩),
    card_union_of_disjoint hpq] at hh

end DeshouillersFreiman

end

section

/- The sole cyclic structural case left by the product theorem is a projection
of the entire set onto at most three terms of an arithmetic progression. -/

open Finset
open scoped BigOperators Pointwise

namespace DeshouillersFreiman

def ThreeTermInverse : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    (B : Finset G), 4 ≤ B.card → 1000000000*(B+B).card ≤ Nat.card G →
    3*B.card ≤ 2*(B+B).card → 25*(B+B).card ≤ 51*B.card →
    AddAction.stabilizer G (↑(B+B) : Set G) = ⊥ →
    (∀ H : AddSubgroup G, H ≠ ⊤ → ¬ ∃ x, ∀ b ∈ B, b-x ∈ H) →
    ∀ (ψ : AddChar G ℂ) (k : G → ℤ), 36 < addOrderOf ψ →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      k a+k b=k c+k d ↔ ψ (a+b)=ψ (c+d)) →
    (B.image k).card = 3 → ∀ x d : ℤ, (∀ b ∈ B, k b=x ∨ k b=x+d ∨ k b=x+2*d) → Conclusion B

theorem few_coset_inverse_of_three_term (hard : ThreeTermInverse) : FewCosetInverse := by
  classical
  intro G _ _ _ _ B hb hs hlo hd hstab hgen ψ k hψ hp hthree
  let U := B.image k
  let F (i : ℤ) := B.filter (fun b => k b=i)
  have hB : B.Nonempty := card_pos.mp (by omega)
  have hU := hB.image k
  have hmem (b : G) (h : b ∈ B) : k b ∈ U := mem_image_of_mem _ h
  have hpos := hU.card_pos
  change 0 < U.card at hpos
  change U.card ≤ 3 at hthree
  have hh : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by omega
  rcases hh with hh|hh|hh
  · obtain ⟨x,hx⟩ := card_eq_one.mp hh
    obtain ⟨a,ha⟩ := hB
    have hval (b : G) (hb' : b ∈ B) : k b=x := by simpa [hx] using hmem b hb'
    let f := (AddChar.circleEquivComplex.symm ψ).toAddMonoidHom
    have fe (b c : G) : f b=f c ↔ ψ b=ψ c := by
      change (⟨ψ b, _⟩ : Circle) = ⟨ψ c, _⟩ ↔ _
      exact Subtype.ext_iff
    have fn : f.ker ≠ ⊤ := by
      intro he
      have hz : ψ = 0 := by
        ext b
        have hh' : b ∈ f.ker := he ▸ AddSubgroup.mem_top b
        exact ((fe b 0).1 (by simpa using (show f b=0 from hh'))).trans ψ.map_zero_eq_one
      simp [hz] at hψ
    refine ⟨f.ker,fn,Or.inr (Or.inr ⟨a,?_⟩)⟩
    intro b hb'
    change f (b-a) = 0
    rw [map_sub,sub_eq_zero]
    apply (fe _ _).2
    have he := (hp b hb' a ha a ha a ha).1 (by rw [hval b hb',hval a ha])
    simp only [AddChar.map_add_eq_mul] at he
    exact mul_right_cancel₀ (ψ.val_isUnit a).ne_zero he
  · exact of_two_coordinates B k
      (fun a ha b hb' c hc d hd' H => (hp a ha b hb' c hc d hd').2 (congrArg ψ H)) hs hd hh
  have tr (i j l : ℤ) (h : ∀ a ∈ U, a=i ∨ a=j ∨ a=l) (he : i+l=2*j) : Conclusion B := by
    apply hard G B hb hs hlo hd hstab hgen ψ k hψ hp hh i (j-i)
    intro b hb'
    rcases h _ (hmem b hb') with hh|hh|hh <;> omega
  obtain ⟨x,hx,hmax⟩ := U.exists_max_image (fun i => (F i).card) hU
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp
    (show (U.erase x).card = 2 by rw [card_erase_of_mem hx,hh])
  have heq : U = {x,y,z} := by rw [← insert_erase hx,he]
  have hy : y ∈ U.erase x := by simp [he]
  have hz : z ∈ U.erase x := by simp [he]
  have hyx := (mem_erase.mp hy).1
  have hzx := (mem_erase.mp hz).1
  have hv (a : ℤ) (ha : a ∈ U) : a=x ∨ a=y ∨ a=z := by simpa [heq] using ha
  by_cases h₁ : x+z=2*y
  · exact tr x y z hv h₁
  by_cases h₂ : x+y=2*z
  · exact tr x z y (fun a ha => by rcases hv a ha with h|h|h <;> tauto) h₂
  by_cases h₃ : y+z=2*x
  · exact tr y x z (fun a ha => by rcases hv a ha with h|h|h <;> tauto) h₃
  have hcover : B ⊆ F x ∪ F y ∪ F z := by
    intro b hb'
    rcases hv _ (hmem b hb') with h|h|h <;> simp [F,h,hb']
  have hpart : B.card = (F x).card + (F y).card + (F z).card := by
    have hback : F x ∪ F y ∪ F z ⊆ B :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have hdij {a b : ℤ} (hne : a ≠ b) : Disjoint (F a) (F b) := by
      intro s ha hb' v hv'
      exact (hne (((mem_filter.mp (ha hv')).2).symm.trans (mem_filter.mp (hb' hv')).2)).elim
    rw [show B = F x ∪ F y ∪ F z from Subset.antisymm hcover hback,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdij hzx.symm,hdij hyz⟩),
      card_union_of_disjoint (hdij hyx.symm)]
  have hne {a : ℤ} (ha : a ∈ U) : (F a).Nonempty := by
    obtain ⟨b,hb',he'⟩ := mem_image.mp ha
    exact ⟨b,mem_filter.mpr ⟨hb',he'⟩⟩
  apply of_three_disjoint_sum_rows hcover (hne hx) (hne (mem_erase.mp hy).2)
    (hne (mem_erase.mp hz).2) hpart (hmax y (mem_erase.mp hy).2) (hmax z (mem_erase.mp hz).2) hd hs
  let left : Fin 6 → ℤ := ![x,y,z,x,x,y]
  let right : Fin 6 → ℤ := ![x,y,z,y,z,z]
  let D (i : Fin 6) := F (left i)+F (right i)
  have hinj : Function.Injective (fun i => left i+right i) := by
    intro i j he'
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [left,right] at he'; omega)
  have hdis : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint D := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro g hgi hgj
    obtain ⟨a,ha,b,hb',hab⟩ := mem_add.mp hgi
    obtain ⟨c,hc,d,hd',hcd⟩ := mem_add.mp hgj
    apply hij
    apply hinj
    have he' := (hp a (mem_filter.mp ha).1 b (mem_filter.mp hb').1 c (mem_filter.mp hc).1
      d (mem_filter.mp hd').1).2 (congrArg ψ (hab.trans hcd.symm))
    simpa only [(mem_filter.mp ha).2,(mem_filter.mp hb').2,(mem_filter.mp hc).2,
      (mem_filter.mp hd').2] using he'
  have hsub : univ.biUnion D ⊆ B+B := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact Finset.add_subset_add (filter_subset _ _) (filter_subset _ _) hi
  have htot := card_le_card hsub
  rw [card_biUnion hdis] at htot
  simpa [Fin.sum_univ_succ,D,left,right,Nat.add_assoc] using htot

theorem h1_of_product_and_three_term (product : ProductInverse) (three : ThreeTermInverse) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 :=
  h1_of_product_and_few_cosets product (few_coset_inverse_of_three_term three)

end DeshouillersFreiman

end

section

/- Growth inequalities for a set on three consecutive quotient rows. -/

namespace DeshouillersFreiman

/-- The mixed Plünnecke bound has a linear consequence, strict except
when the mixed sum has the same size as one of its two summands. -/
theorem linear_mixed_growth {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : 3*a*b ≤ 2*m^2) :
    3*(a+b) ≤ 5*m ∧ (3*(a+b) = 5*m → a=m ∨ b=m) := by
  zify at *
  constructor
  · by_contra! hn
    have hm : 0 < (m : ℤ) := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_lt_mul_of_pos_right hn hm,h]
  · intro he
    by_contra! hn
    have ha' : (a : ℤ) < m := by omega
    have hb' : (b : ℤ) < m := by omega
    nlinarith only [mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb'),congrArg (· * (m : ℤ)) he,h]

set_option maxHeartbeats 1200000 in
/-- One row has doubling below 3/2 and cannot meet two translates of
either other row in distinct cosets of its associated subgroup. -/
theorem three_row_choice (a b c aa bb cc ab ac bc m : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haa : a ≤ aa) (hbb : b ≤ bb) (hcc : c ≤ cc)
    (hab : a ≤ ab ∧ b ≤ ab) (hac : a ≤ ac ∧ c ≤ ac) (hbc : b ≤ bc ∧ c ≤ bc)
    (hl : bb ≤ m ∧ ac ≤ m)
    (hs : 25*(aa+ab+m+bc+cc) ≤ 51*(a+b+c))
    (pab : 3*a ≤ 2*aa ∨ 3*b ≤ 2*bb → 3*a*b ≤ 2*ab^2)
    (pac : 3*a ≤ 2*aa ∨ 3*c ≤ 2*cc → 3*a*c ≤ 2*ac^2)
    (pbc : 3*b ≤ 2*bb ∨ 3*c ≤ 2*cc → 3*b*c ≤ 2*bc^2) :
    (2*aa < 3*a ∧ ab < 2*a ∧ ac < 2*a) ∨
    (2*bb < 3*b ∧ ab < 2*b ∧ bc < 2*b) ∨
    (2*cc < 3*c ∧ ac < 2*c ∧ bc < 2*c) := by
  have h₁ := fun h => linear_mixed_growth hab.1 hab.2 (pab h)
  have h₂ := fun h => linear_mixed_growth hac.1 hac.2 (pac h)
  have h₃ := fun h => linear_mixed_growth hbc.1 hbc.2 (pbc h)
  clear pab pac pbc
  by_cases A : 3*a ≤ 2*aa <;> by_cases B : 3*b ≤ 2*bb <;> by_cases C : 3*c ≤ 2*cc
  · obtain ⟨hab', eab⟩ := h₁ (Or.inl A)
    obtain ⟨hac', eac⟩ := h₂ (Or.inl A)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inl B)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hab', eab⟩ := h₁ (Or.inl A)
    obtain ⟨hac', eac⟩ := h₂ (Or.inl A)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inl B)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hab', eab⟩ := h₁ (Or.inl A)
    obtain ⟨hac', eac⟩ := h₂ (Or.inl A)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inr C)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hab', eab⟩ := h₁ (Or.inl A)
    obtain ⟨hac', eac⟩ := h₂ (Or.inl A)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hab', eab⟩ := h₁ (Or.inr B)
    obtain ⟨hac', eac⟩ := h₂ (Or.inr C)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inl B)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hab', eab⟩ := h₁ (Or.inr B)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inl B)
    clear h₁ h₂ h₃
    omega
  · obtain ⟨hac', eac⟩ := h₂ (Or.inr C)
    obtain ⟨hbc', ebc⟩ := h₃ (Or.inr C)
    clear h₁ h₂ h₃
    omega
  · clear h₁ h₂ h₃
    omega

end DeshouillersFreiman

end

section

/- The exact three-term case of the cyclic inverse problem at doubling 2.04. -/

open Finset
open scoped Pointwise BigOperators

namespace DeshouillersFreiman

private theorem mixed_growth_of_row {G : Type} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : 3*X.card ≤ 2*(X+X).card ∨ 3*Y.card ≤ 2*(Y+Y).card) :
    3*X.card*Y.card ≤ 2*(X+Y).card^2 := by
  rcases h with h|h
  · have hp := mixed_square X Y hy
    nlinarith only [Nat.mul_le_mul_right Y.card h,hp]
  · have hp := mixed_square Y X hx
    rw [add_comm Y X] at hp
    nlinarith only [Nat.mul_le_mul_right X.card h,hp]

private theorem finish_three_rows {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B X Y Z : Finset G} (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (hc : B ⊆ X ∪ Y ∪ Z) (h : 2*(X+X).card < 3*X.card)
    (hy' : (X+Y).card < 2*X.card) (hz' : (X+Z).card < 2*X.card)
    (hk : (X+X).card + B.card ≤ (B+B).card)
    (hs : 1000000000*(B+B).card ≤ Nat.card G) : Conclusion B := by
  obtain ⟨K,a,hK,hxa⟩ := full_row X hx h
  obtain ⟨b,hyb⟩ := one_coset_of_small_mixed K a hxa hy hy'
  obtain ⟨c,hzc⟩ := one_coset_of_small_mixed K a hxa hz hz'
  have hn := hx.card_pos
  have hc' := card_le_card_add_right (s := X) hx
  have hproper : K ≠ ⊤ := by intro he; rw [he,AddSubgroup.card_top] at hK; omega
  refine ⟨K,hproper,Or.inr (Or.inl ⟨a,b,c,?_,by omega⟩)⟩
  intro z hz
  rcases mem_union.mp (hc hz) with h|h
  · exact (mem_union.mp h).imp (hxa _) (fun h => Or.inl (hyb _ h))
  · exact Or.inr (Or.inr (hzc _ h))

theorem three_term_inverse : ThreeTermInverse := by
  classical
  intro G _ _ _ _ B hb hs hlo hd hstab hgen ψ k hψ hp hthree x d hcover
  let F (r : ℤ) := B.filter (fun b => k b=r)
  let X := F x
  let Y := F (x+d)
  let Z := F (x+2*d)
  have hv : B.image k = {x,x+d,x+2*d} := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hr
      simpa only [mem_insert,mem_singleton] using hcover b hb'
    · rw [hthree]; exact card_le_three
  have hd₀ : d ≠ 0 := by intro he; simp [hv,he] at hthree
  have hn (r : ℤ) (hr : r ∈ B.image k) : (F r).Nonempty := by
    obtain ⟨a,ha,hj⟩ := mem_image.mp hr
    exact ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩
  have hx : X.Nonempty := hn _ (by simp [hv])
  have hy : Y.Nonempty := hn _ (by simp [hv])
  have hz : Z.Nonempty := hn _ (by simp [hv])
  have hpart : B ⊆ X ∪ Y ∪ Z := by
    intro b hb'
    rcases hcover b hb' with h|h|h <;> simp [X,Y,Z,F,h,hb']
  have hsize : B.card = X.card+Y.card+Z.card := by
    have hback : X ∪ Y ∪ Z ⊆ B :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have hdij {a b : ℤ} (hne : a ≠ b) : Disjoint (F a) (F b) := by
      apply Finset.disjoint_left.mpr
      intro v ha hb'
      exact hne (((mem_filter.mp ha).2).symm.trans (mem_filter.mp hb').2)
    have xy : Disjoint X Y := hdij (by omega)
    have xz : Disjoint X Z := hdij (by omega)
    have yz : Disjoint Y Z := hdij (by omega)
    rw [show B = X ∪ Y ∪ Z from Subset.antisymm hpart hback,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),card_union_of_disjoint xy]
  let D (i : Fin 5) := (B+B).filter fun t => ∃ a ∈ B, ∃ b ∈ B,
    a+b=t ∧ k a+k b=2*x+(i.val : ℤ)*d
  have hij : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint D := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha,b,hb',he,hk⟩ := (mem_filter.mp hi).2
    obtain ⟨c,hc,e,he',hce,hk'⟩ := (mem_filter.mp hj).2
    have hh := (hp a ha b hb' c hc e he').2 (congrArg ψ (he.trans hce.symm))
    rw [hk,hk'] at hh
    have hh' := add_left_cancel hh
    apply hne
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hd₀ hh')
  have sum_le : ∑ i : Fin 5, (D i).card ≤ (B+B).card := by
    rw [← card_biUnion hij]
    exact card_le_card (biUnion_subset.mpr (fun i _ => filter_subset _ _))
  have bound (a b : ℤ) (i : Fin 5) (hab : a+b=2*x+(i.val : ℤ)*d) :
      (F a+F b).card ≤ (D i).card := by
    apply card_le_card
    intro t ht
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp ht
    exact mem_filter.mpr ⟨add_mem_add (mem_filter.mp hv).1 (mem_filter.mp hw).1,
      v,(mem_filter.mp hv).1,w,(mem_filter.mp hw).1,rfl,by rw [(mem_filter.mp hv).2,(mem_filter.mp hw).2,hab]⟩
  have h₀ : (X+X).card ≤ (D 0).card := bound _ _ 0 (by norm_num; ring)
  have h₁ : (X+Y).card ≤ (D 1).card := bound _ _ 1 (by norm_num; ring)
  have h₂ : (Y+Y).card ≤ (D 2).card := bound _ _ 2 (by norm_num; ring)
  have h₂' : (X+Z).card ≤ (D 2).card := bound _ _ 2 (by norm_num; ring)
  have h₃ : (Y+Z).card ≤ (D 3).card := bound _ _ 3 (by norm_num; ring)
  have h₄ : (Z+Z).card ≤ (D 4).card := bound _ _ 4 (by norm_num; ring)
  have htot : (X+X).card+(X+Y).card+(D 2).card+(Y+Z).card+(Z+Z).card ≤ (B+B).card := by
    have hh : (D 0).card + ((D 1).card + ((D 2).card + ((D 3).card + (D 4).card))) ≤
        (B+B).card := by simpa [Fin.sum_univ_succ] using sum_le
    omega
  have ha := card_le_card_add_right (s := X) hx
  have hb' := card_le_card_add_right (s := Y) hy
  have hc := card_le_card_add_right (s := Z) hz
  have hab := And.intro (card_le_card_add_right (s := X) hy) (card_le_card_add_left (t := Y) hx)
  have hac := And.intro (card_le_card_add_right (s := X) hz) (card_le_card_add_left (t := Z) hx)
  have hbc := And.intro (card_le_card_add_right (s := Y) hz) (card_le_card_add_left (t := Z) hy)
  have H := three_row_choice X.card Y.card Z.card _ _ _ _ _ _ _ hx.card_pos hy.card_pos hz.card_pos
    ha hb' hc hab hac hbc ⟨h₂,h₂'⟩ (by omega)
    (mixed_growth_of_row X Y hx hy) (mixed_growth_of_row X Z hx hz) (mixed_growth_of_row Y Z hy hz)
  rcases H with ⟨hdX,hm,hm'⟩|⟨hdY,hm,hm'⟩|⟨hdZ,hm,hm'⟩
  · exact finish_three_rows hx hy hz hpart hdX hm hm' (by omega) hs
  · exact finish_three_rows hy hx hz (by simpa only [union_comm Y X] using hpart) hdY
      (by rwa [add_comm]) hm' (by omega) hs
  · exact finish_three_rows hz hx hy (by simpa [Finset.union_assoc,Finset.union_comm,
      Finset.union_left_comm] using hpart) hdZ (by rwa [add_comm]) (by rwa [add_comm]) (by omega) hs

/-- The Erdős leaf follows from the independent product-group inverse theorem alone. -/
theorem h1_of_product_inverse (product : ProductInverse) :
    _root_.OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 :=
  h1_of_product_and_three_term product three_term_inverse

end DeshouillersFreiman

end

section

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described at the end of this file.
Authors: Mantas Bakšys, Yaël Dillies
Adapted from YaelDillies/misc-yd at f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba.
This version uses the multiplicative statements and expands the quotient notation.
-/


/-
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/

section

open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}


section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}


instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/

def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩


lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _


lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]


lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]


lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]


lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]


lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

 protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab


lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]


lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab


lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]


lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]


lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2


lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]


lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}


lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha


lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]


lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset


lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]


lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]


lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]


lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) (s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in

lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' (Set.image ((↑) : α → α ⧸ (stabilizer α (s : Set α))) (s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]


lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h


lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb


lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _


lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s


lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/

private abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩


lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #(Finset.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) (s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) (s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp


lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #(Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) ((s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t)))
  have image_coe_mul :
    (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) ((↑(s * t) : Set α))) =
      (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t)))) =
      ((s * t).mulStab ×
        ↥((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t)) =
    ↑((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t))) := by simp
  have h3 :
    Fintype.card ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) * (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t))) =
      Fintype.card ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s)) *
        (Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]


lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #(Finset.image ((↑) : α → α ⧸ (s)) (t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]


lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : (Finset.image ((↑) : α → α ⧸ (s)) (t.mulStab)) = (Finset.image ((↑) : α → α ⧸ (s)) (t)).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end Finset

end

end

section

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described at the end of this file.
Authors: Mantas Bakšys, Yaël Dillies
Adapted from YaelDillies/misc-yd at f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba.
This version uses the multiplicative statements and expands the quotient notation.
-/


/-
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/

section

open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/- ### Auxiliary results -/


lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst


lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)


lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]


lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst


lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd


private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/- ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/

theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

end Finset

end

end

section

/- The finite-torsion induction from Section 6.1 of Lev's product theorem. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

/-- Quotient only the finite coordinate of an integer-by-finite group. -/
def verticalProjection {F : Type} [AddCommGroup F] (K : AddSubgroup F) :
    ℤ × F →+ ℤ × (F ⧸ K) :=
  (AddMonoidHom.fst ℤ F).prod ((QuotientAddGroup.mk' K).comp (AddMonoidHom.snd ℤ F))

def ProductCover {F : Type} [AddCommGroup F] [DecidableEq F] (T : Finset (ℤ × F)) : Prop :=
  ∃ (K : AddSubgroup F) (v w : ℤ × F) (L : ℕ), 3 ≤ L ∧
    (∀ p ∈ T, ∃ i < L, p.1 = v.1+i • w.1 ∧ p.2-(v.2+i • w.2) ∈ K) ∧
    (L-1)*Nat.card K + T.card ≤ (T+T).card

theorem vertical_capacity {F : Type} [AddCommGroup F] [Fintype F] (K : AddSubgroup F)
    [DecidableEq (F ⧸ K)] (T : Finset (ℤ × F)) :
    T.card ≤ Nat.card K * (T.image (verticalProjection K)).card := by
  classical
  let U := T.image (verticalProjection K)
  let r (q : F ⧸ K) := (QuotientAddGroup.mk'_surjective K q).choose
  have hr (q : F ⧸ K) : QuotientAddGroup.mk' K (r q)=q :=
    (QuotientAddGroup.mk'_surjective K q).choose_spec
  let f (t : T) : ↥K × U :=
    (⟨t.val.2-r (QuotientAddGroup.mk' K t.val.2),QuotientAddGroup.eq_iff_sub_mem.mp
      (hr (QuotientAddGroup.mk' K t.val.2)).symm⟩,
      ⟨verticalProjection K t.val,mem_image_of_mem _ t.property⟩)
  have hinj : Function.Injective f := by
    intro a b he
    have h₁ := congrArg (fun v : ↥K × U => v.2.val.1) he
    have h₂ := congrArg (fun v : ↥K × U => v.2.val.2) he
    have h₃ := congrArg (fun v : ↥K × U => v.1.val) he
    change QuotientAddGroup.mk' K a.val.2 = QuotientAddGroup.mk' K b.val.2 at h₂
    change a.val.2-r (QuotientAddGroup.mk' K a.val.2) =
      b.val.2-r (QuotientAddGroup.mk' K b.val.2) at h₃
    rw [h₂] at h₃
    exact Subtype.ext (Prod.ext h₁ (sub_left_inj.mp h₃))
  simpa [U,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj

theorem lift_product_cover {F : Type} [AddCommGroup F] [DecidableEq F] [Fintype F]
    (K : AddSubgroup F) [DecidableEq (F ⧸ K)] (T : Finset (ℤ × F))
    (hdef : Nat.card K*((T.image (verticalProjection K))+(T.image (verticalProjection K))).card
      + T.card ≤ Nat.card K*(T.image (verticalProjection K)).card + (T+T).card)
    (hcov : ProductCover (T.image (verticalProjection K))) : ProductCover T := by
  classical
  let φ := QuotientAddGroup.mk' K
  obtain ⟨H,v,w,L,hL,hcover,hsize⟩ := hcov
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective K v.2
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective K w.2
  have hcard : Nat.card (H.comap φ) = Nat.card K * Nat.card H :=
    (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet K (H : Set (F ⧸ K)))).trans
      (Nat.card_prod _ _)
  refine ⟨H.comap φ,(v.1,a),(w.1,b),L,hL,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,hr,hm⟩ := hcover _ (mem_image_of_mem _ hp)
    refine ⟨i,hi,hr,?_⟩
    change φ (p.2-(a+i • b)) ∈ H
    rw [map_sub,map_add,map_nsmul]
    simpa only [φ,ha,hb] using (show QuotientAddGroup.mk' K p.2-
      (QuotientAddGroup.mk' K a+i • QuotientAddGroup.mk' K b) ∈ H by rw [ha,hb]; exact hm)
  · rw [hcard]
    have hh := Nat.mul_le_mul_left (Nat.card K) hsize
    nlinarith only [hdef,hh]

private theorem projected_ratio {a b x y k d r : ℕ} (hcap : a ≤ k*x)
    (hdef : k*y+a ≤ k*x+b) (hr : d ≤ r) (h : d*b < r*a) :
    d*y < r*x := by
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  zify at *
  nlinarith only [mul_le_mul_of_nonneg_left hdef (Int.natCast_nonneg d),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hcap),h]

open scoped Classical in
/-- The case where no proper decrease in the order of the finite factor
preserves or improves the difference between the doubled and original sizes. -/
def IrreducibleProductInverse : Prop :=
  ∀ (F : Type) [AddCommGroup F] [Fintype F] [IsAddCyclic F] [DecidableEq F]
    (T : Finset (ℤ × F)),
    let s := (T.image Prod.fst).card
    4 ≤ s → 5*(T+T).card < 12*T.card → s*(T+T).card < 3*(s-1)*T.card →
    (∀ K : AddSubgroup F, K ≠ ⊥ →
      let U := T.image (verticalProjection K)
      Nat.card K * U.card + (T+T).card < Nat.card K * (U+U).card + T.card) →
    ProductCover T

theorem product_inverse_of_irreducible (core : IrreducibleProductInverse) : ProductInverse := by
  classical
  have main (n : ℕ) : ∀ (F : Type) [AddCommGroup F] [Fintype F] [IsAddCyclic F] [DecidableEq F],
      Nat.card F = n → ∀ T : Finset (ℤ × F),
      let s := (T.image Prod.fst).card
      4 ≤ s → 5*(T+T).card < 12*T.card → s*(T+T).card < 3*(s-1)*T.card → ProductCover T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F _ _ _ _ hn T
      dsimp only
      intro hfour hs hr
      by_cases H : ∃ K : AddSubgroup F, K ≠ ⊥ ∧
          let U := T.image (verticalProjection K)
          Nat.card K*(U+U).card + T.card ≤ Nat.card K*U.card + (T+T).card
      · obtain ⟨K,hK,hdef⟩ := H
        let U := T.image (verticalProjection K)
        let : Fintype (F ⧸ K) := Fintype.ofFinite _
        let : IsAddCyclic (F ⧸ K) := isAddCyclic_of_surjective (QuotientAddGroup.mk' K)
          (QuotientAddGroup.mk'_surjective K)
        have hlt : Nat.card (F ⧸ K) < n := by
          rw [← hn,K.card_eq_card_quotient_mul_card_addSubgroup]
          have hl : 2 ≤ Nat.card K := K.one_lt_card_iff_ne_bot.mpr hK
          have hq : 0 < Nat.card (F ⧸ K) := Nat.card_pos
          nlinarith only [Nat.mul_le_mul_left (Nat.card (F ⧸ K)) hl,hq]
        have he : U.image Prod.fst = T.image Prod.fst := by simp only [U,Finset.image_image]; rfl
        apply lift_product_cover K T hdef
        apply ih _ hlt (F ⧸ K) rfl U
        · rwa [he]
        · exact projected_ratio (vertical_capacity K T) hdef (by decide : 5 ≤ 12) hs
        · rw [he]
          exact projected_ratio (vertical_capacity K T) hdef (by omega) hr
      · apply core F T hfour hs hr
        intro K hK
        exact lt_of_not_ge fun hh => H ⟨K,hK,hh⟩
  intro F _ _ _ _ T
  exact main _ F rfl T

end DeshouillersFreiman

end

section

/- Sharp row-counting estimates in an integer-by-finite group. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

variable {F : Type} [AddCommGroup F] [DecidableEq F]

/-- Add each row to an extreme row of the second set. At the chosen row,
all translates by the occupied coordinates of the second set fit between
the two extremes. -/
theorem product_row_expansion (A B : Finset (ℤ × F)) (hB : B.Nonempty) (z : ℤ) :
    A.card + ((B.image Prod.fst).card - 1) * (A.filter (fun p => p.1 = z)).card ≤
      (A+B).card := by
  classical
  let V := B.image Prod.fst
  have hv : V.Nonempty := hB.image _
  let lo := V.min' hv
  let hi := V.max' hv
  have hlo : lo ∈ V := V.min'_mem _
  have hhi : hi ∈ V := V.max'_mem _
  have rep (x : ℤ) (hx : x ∈ V) : ∃ p ∈ B, p.1 = x := mem_image.mp hx
  let r (x : ℤ) : ℤ × F := if hx : x ∈ V then (rep x hx).choose else 0
  have hr (x : ℤ) (hx : x ∈ V) : r x ∈ B ∧ (r x).1 = x := by
    simpa only [r,dif_pos hx] using (rep x hx).choose_spec
  have hlh : lo ≤ hi := V.min'_le _ hhi
  let f (p : ℤ × F) := if p.1 ≤ z then p + r lo else p + r hi
  have ff : Function.Injective f := by
    intro p q h
    dsimp only [f] at h
    split_ifs at h with hp hq hq
    · exact add_right_cancel h
    · have e := congrArg Prod.fst h
      simp only [Prod.fst_add,(hr lo hlo).2,(hr hi hhi).2] at e
      omega
    · have e := congrArg Prod.fst h
      simp only [Prod.fst_add,(hr lo hlo).2,(hr hi hhi).2] at e
      omega
    · exact add_right_cancel h
  let E := (V.erase lo) ×ˢ (A.filter fun p => p.1 = z)
  let g (u : ℤ × (ℤ × F)) := u.2 + r u.1
  have spec {u : ℤ × (ℤ × F)} (hu : u ∈ E) :
      u.1 ≠ lo ∧ u.1 ∈ V ∧ u.2 ∈ A ∧ u.2.1 = z := by
    obtain ⟨hx,hp⟩ := mem_product.mp hu
    exact ⟨(mem_erase.mp hx).1,(mem_erase.mp hx).2,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have gg : Set.InjOn g E := by
    intro u hu v hv' eq
    have eu := spec hu
    have ev := spec hv'
    have e := congrArg Prod.fst eq
    simp only [g,Prod.fst_add,eu.2.2.2,ev.2.2.2,(hr _ eu.2.1).2,(hr _ ev.2.1).2] at e
    have ex := add_left_cancel e
    change u.2 + r u.1 = v.2 + r v.1 at eq
    rw [ex] at eq
    exact Prod.ext ex (add_right_cancel eq)
  have dis : Disjoint (A.image f) (E.image g) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,e⟩ := mem_image.mp ht'
    have eu := spec hu
    have low := V.min'_le _ eu.2.1
    have high := V.le_max' _ eu.2.1
    have hc := congrArg Prod.fst e
    dsimp only [f] at hc
    split_ifs at hc with hp <;>
      simp only [g,Prod.fst_add,eu.2.2.2,(hr _ eu.2.1).2,(hr _ hlo).2,(hr _ hhi).2] at hc <;>
      dsimp only [lo,hi] at * <;> omega
  have sub : A.image f ∪ E.image g ⊆ A+B := by
    apply union_subset
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      dsimp only [f]
      split <;> exact add_mem_add hp (hr _ (by assumption)).1
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      exact add_mem_add (spec hu).2.2.1 (hr _ (spec hu).2.1).1
  have hc := card_le_card sub
  rwa [card_union_of_disjoint dis,card_image_of_injective _ ff,card_image_of_injOn gg,
    show E.card = _ from card_product _ _,card_erase_of_mem hlo] at hc

theorem product_mixed_growth (A B : Finset (ℤ × F)) (ha : A.Nonempty) (hb : B.Nonempty) :
    ((A.image Prod.fst).card + (B.image Prod.fst).card - 1)*A.card ≤
      (A.image Prod.fst).card*(A+B).card := by
  classical
  let U := A.image Prod.fst
  let count (z : ℤ) := (A.filter fun p => p.1 = z).card
  obtain ⟨z,_,hz⟩ := U.exists_max_image count (ha.image _)
  have hsum : A.card = ∑ x ∈ U, count x :=
    card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem _)
  have hav : A.card ≤ U.card * count z := calc
    _ = _ := hsum
    _ ≤ ∑ _x ∈ U, count z := sum_le_sum (fun _ hx => hz _ hx)
    _ = _ := by simp
  have h₁ := product_row_expansion A B hb z
  change A.card + (_ - 1) * count z ≤ _ at h₁
  have hn := (hb.image Prod.fst).card_pos
  have he : (A.image Prod.fst).card + (B.image Prod.fst).card - 1 =
      U.card + ((B.image Prod.fst).card - 1) := by dsimp [U]; omega
  rw [he]
  change _ ≤ U.card * _
  nlinarith only [Nat.mul_le_mul_left U.card h₁,
    Nat.mul_le_mul_left ((B.image Prod.fst).card-1) hav]

private theorem three_growth_arithmetic {n m a b u v w : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hu : (n+n-1)*a ≤ n*u) (hw : (m+m-1)*b ≤ m*w)
    (hv₁ : (n+m-1)*a ≤ n*v) (hv₂ : (n+m-1)*b ≤ m*v) :
    3*(n+m-1)*(a+b) ≤ (n+m)*(u+v+w) := by
  have hs : 1 ≤ n+m := by omega
  have hnn : 1 ≤ n+n := by omega
  have hmm : 1 ≤ m+m := by omega
  zify [Nat.cast_sub,hs,hnn,hmm] at *
  have hp : 0 ≤ (n:ℤ)+m-1 := by omega
  have c₁ : 0 ≤ (n:ℤ)*(n+m) + m-2*n := by
    nlinarith only [hn, mul_nonneg (show 0 ≤ (n:ℤ)-1 by omega) (show 0 ≤ (n:ℤ)-1 by omega),
      mul_nonneg (show 0 ≤ (n:ℤ)-1 by omega) (show 0 ≤ (m:ℤ)-1 by omega),hm]
  have c₂ : 0 ≤ (m:ℤ)*(n+m) + n-2*m := by
    nlinarith only [mul_nonneg (show 0 ≤ (m:ℤ)-1 by omega) (show 0 ≤ (m:ℤ)-1 by omega),
      mul_nonneg (show 0 ≤ (n:ℤ)-1 by omega) (show 0 ≤ (m:ℤ)-1 by omega),hn,hm]
  have pos : 0 < (n:ℤ)*m*(n+m-1) := by
    apply mul_pos (mul_pos hn hm); omega
  apply le_of_mul_le_mul_left (a := (n:ℤ)*m*(n+m-1)) _ pos
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (m:ℤ)*(n+m-1)*(n+m) by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℤ)*(n+m-1)*(n+m) by positivity),
    mul_le_mul_of_nonneg_left hv₁ (mul_nonneg (le_of_lt hm) c₁),
    mul_le_mul_of_nonneg_left hv₂ (mul_nonneg (le_of_lt hn) c₂)]

/-- Lev's two-coset estimate (Proposition 1), after clearing the denominator. -/
theorem product_two_coset_growth (A B : Finset (ℤ × F)) (ha : A.Nonempty) (hb : B.Nonempty) :
    let s := (A.image Prod.fst).card + (B.image Prod.fst).card
    3*(s-1)*(A.card+B.card) ≤ s*((A+A).card+(A+B).card+(B+B).card) := by
  apply three_growth_arithmetic (ha.image _).card_pos (hb.image _).card_pos
    (product_mixed_growth A A ha ha) (product_mixed_growth B B hb hb)
    (product_mixed_growth A B ha hb)
  simpa only [add_comm] using product_mixed_growth B A hb ha

end DeshouillersFreiman

end

section

/- Excluding the two-coset branch of the quotient by a period. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

theorem product_not_two_cosets {F Q : Type} [AddCommGroup F] [DecidableEq F]
    [AddCommGroup Q] [DecidableEq Q] (T : Finset (ℤ × F)) (f : ℤ × F →+ Q)
    (h : (T.image Prod.fst).card*(T+T).card < 3*((T.image Prod.fst).card-1)*T.card)
    (h₂ : (T.image f).card = 2) : ((T+T).image f).card < 3 := by
  classical
  obtain ⟨u,v,huv,hpair⟩ := card_eq_two.mp h₂
  let A := T.filter fun p => f p = u
  let B := T.filter fun p => f p = v
  have memT (p) (hp : p ∈ T) : f p = u ∨ f p = v := by
    have := mem_image_of_mem f hp
    simpa only [hpair,mem_insert,mem_singleton] using this
  have part : A ∪ B = T := by ext p; simp [A,B]; grind
  have dj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact huv ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have non (x) (hx : x ∈ T.image f) : (T.filter fun p => f p = x).Nonempty := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  have ha : A.Nonempty := non u (by simp [hpair])
  have hb : B.Nonempty := non v (by simp [hpair])
  have row := product_two_coset_growth A B ha hb
  let s := (T.image Prod.fst).card
  let n := (A.image Prod.fst).card+(B.image Prod.fst).card
  have hsn : s ≤ n := by
    calc
      s = ((A ∪ B).image Prod.fst).card := by rw [part]
      _ = (A.image Prod.fst ∪ B.image Prod.fst).card := by rw [image_union]
      _ ≤ n := card_union_le _ _
  have hsp : 0 < s := (ha.mono (filter_subset _ _)).image Prod.fst |>.card_pos
  have hnp : 0 < n := lt_of_lt_of_le hsp hsn
  have sizes : A.card + B.card = T.card := by rw [← card_union_of_disjoint dj, part]
  have color {X Y : Finset (ℤ × F)} {x y : Q} (hx : ∀ p ∈ X, f p = x)
      (hy : ∀ p ∈ Y, f p = y) : ∀ p ∈ X+Y, f p = x+y := by
    intro p hp
    obtain ⟨a,ha',b,hb',rfl⟩ := mem_add.mp hp
    rw [map_add,hx _ ha',hy _ hb']
  have ca : ∀ p ∈ A, f p = u := fun _ hp => (mem_filter.mp hp).2
  have cb : ∀ p ∈ B, f p = v := fun _ hp => (mem_filter.mp hp).2
  have nonoverlap {X Y : Finset (ℤ × F)} {x y : Q} (hx : ∀ p ∈ X, f p = x)
      (hy : ∀ p ∈ Y, f p = y) (hne : x ≠ y) : Disjoint X Y :=
    Finset.disjoint_left.mpr (fun p hp hq => hne ((hx p hp).symm.trans (hy p hq)))
  by_contra! H
  have hd : u+u ≠ v+v := by
    intro he
    have sub : (T+T).image f ⊆ {u+v,v+v} := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨a,ha',b,hb',rfl⟩ := mem_add.mp hp
      rw [map_add]
      rcases memT a ha' with h₁|h₁ <;> rcases memT b hb' with h₂|h₂ <;> simp [h₁,h₂,he,add_comm v u]
    have le := card_le_card sub
    have := card_insert_le (u+v) ({v+v} : Finset Q)
    simp only [card_singleton] at this
    omega
  have d₁ := nonoverlap (color ca ca) (color ca cb) (by simpa using huv)
  have d₂ := nonoverlap (color ca cb) (color cb cb) (by simpa using huv)
  have d₃ := nonoverlap (color ca ca) (color cb cb) hd
  have U : ((A+A) ∪ (A+B)) ∪ (B+B) ⊆ T+T :=
    union_subset (union_subset (add_subset_add (filter_subset _ _) (filter_subset _ _))
      (add_subset_add (filter_subset _ _) (filter_subset _ _)))
      (add_subset_add (filter_subset _ _) (filter_subset _ _))
  have sumle := card_le_card U
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d₃,d₂⟩),
    card_union_of_disjoint d₁] at sumle
  change 3*(n-1)*(A.card+B.card) ≤ n*_ at row
  rw [sizes] at row
  have hn := row.trans (Nat.mul_le_mul_left n sumle)
  change s*(T+T).card < 3*(s-1)*T.card at h
  zify [Nat.cast_sub, show 1 ≤ n by omega, show 1 ≤ s by omega] at h hn hsn hnp hsp
  nlinarith only [mul_le_mul_of_nonneg_left hn hsp.le, mul_lt_mul_of_pos_left h hnp,
    mul_le_mul_of_nonneg_right hsn (Int.natCast_nonneg T.card)]

end DeshouillersFreiman

end

section

/- Kneser's bound in terms of the occupied cosets of the additive period. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

open scoped Classical in
theorem product_period {G : Type} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ H : AddSubgroup G, 0 < Nat.card H ∧
      (A+B).card = Nat.card H * ((A+B).image (QuotientAddGroup.mk' H)).card ∧
      A.card ≤ Nat.card H * (A.image (QuotientAddGroup.mk' H)).card ∧
      Nat.card H * ((A.image (QuotientAddGroup.mk' H)).card +
        (B.image (QuotientAddGroup.mk' H)).card) ≤ (A+B).card + Nat.card H := by
  classical
  let X : Finset (Multiplicative G) := A
  let Y : Finset (Multiplicative G) := B
  let M := (X*Y).mulStab
  let H : AddSubgroup G := (MulAction.stabilizer (Multiplicative G) (↑(X*Y) : Set (Multiplicative G))).toAddSubgroup
  let P : Finset G := M
  have hab : (X*Y).Nonempty := ha.add hb
  have hP : (P : Set G) = H := @coe_mulStab (Multiplicative G) _ _ (X*Y) hab
  have hc : P.card = Nat.card H := by
    rw [← Nat.card_eq_finsetCard,← SetLike.coe_sort_coe H,← hP]
    rfl
  have sizes (T : Finset G) : (T+P).card = Nat.card H * (T.image (QuotientAddGroup.mk' H)).card := by
    have := H.card_add_eq_card_addSubgroup_add_card_quotient (↑T : Set G)
    rw [← hP,← Finset.coe_add,← Finset.coe_image] at this
    simpa only [Nat.card_eq_finsetCard,Finset.coe_sort_coe] using! this
  have hper : (A+B)+P = A+B := mul_mulStab (X*Y)
  have kn := mul_kneser X Y
  change (A+P).card+(B+P).card ≤ (A+B).card+P.card at kn
  rw [sizes,sizes,hc,← Nat.mul_add] at kn
  refine ⟨H,hc ▸ (show 0 < P.card from (hab.mulStab).card_pos),?_,?_,kn⟩
  · simpa only [hper] using sizes (A+B)
  · rw [← sizes]
    exact card_le_card_add_right (hab.mulStab : P.Nonempty)

end DeshouillersFreiman

end

section

/- Under the two doubling bounds the period of a small wrapped image
contains all its differences. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

open scoped Classical in
theorem product_wrapped_period {F Q : Type} [AddCommGroup F] [DecidableEq F]
    [AddCommGroup Q] [DecidableEq Q] (T : Finset (ℤ × F)) (ht : T.Nonempty)
    (f : ℤ × F →+ Q)
    (hr : (T.image Prod.fst).card*(T+T).card < 3*((T.image Prod.fst).card-1)*T.card)
    (hw : 3*(T.image f+T.image f).card < 5*(T.image f).card) :
    ∃ H : AddSubgroup Q, (T.image ((QuotientAddGroup.mk' H).comp f)).card = 1 ∧
      (T.image f).card ≤ Nat.card H ∧ Nat.card H ≤ (T.image f+T.image f).card := by
  classical
  let B := T.image f
  have hb : B.Nonempty := ht.image _
  obtain ⟨H,hp,hy,hcap,hk⟩ := product_period B B hb hb
  let g := QuotientAddGroup.mk' H
  let q := (B.image g).card
  let c := ((B+B).image g).card
  change (B+B).card = Nat.card H * c at hy
  change B.card ≤ Nat.card H * q at hcap
  change Nat.card H*(q+q) ≤ (B+B).card+Nat.card H at hk
  have hqpos : 0 < q := (hb.image _).card_pos
  have hcp : 0 < c := ((hb.add hb).image _).card_pos
  change 3*(B+B).card < 5*B.card at hw
  have qsmall : q ≤ 2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_left (Nat.card H) (show 3 ≤ q by omega)
    nlinarith only [hh,hk,hcap,hw]
  have eh : T.image (g.comp f) = B.image g := by simp [B,image_image,Function.comp_def]
  have ec : (T+T).image (g.comp f) = (B+B).image g := by rw [image_add,image_add,eh]
  have qone : q = 1 := by
    by_contra h
    have h₂ : q = 2 := by omega
    have small := product_not_two_cosets T (g.comp f) hr (by rwa [eh])
    rw [ec] at small
    change c < 3 at small
    rw [h₂,hy] at hk
    nlinarith only [Nat.mul_le_mul_left (Nat.card H) (show c ≤ 2 by omega),hk,hp]
  refine ⟨H,by rwa [eh],by simpa [qone] using hcap,?_⟩
  rw [hy]
  exact Nat.le_mul_of_pos_right _ hcp

end DeshouillersFreiman

end

section

/- Counting distinct sums after identifying the two ends of the set. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

/-- A subset whose elements can move upwards inside the same fiber costs at least
its size in the difference between the size of a set and the size of its image. -/
theorem image_card_add_movable {G Q : Type} [DecidableEq G] [DecidableEq Q]
    (S M : Finset G) (f : G → Q) (level : G → ℤ) (sub : M ⊆ S)
    (step : ∀ p ∈ M, ∃ t ∈ S, f t = f p ∧ level p < level t) :
    (S.image f).card + M.card ≤ S.card := by
  classical
  have cover : S.image f ⊆ (S \ M).image f := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    let V := S.filter fun t => f t = f p
    have hv : p ∈ V := mem_filter.mpr ⟨hp,rfl⟩
    obtain ⟨t,ht,hmax⟩ := V.exists_max_image level ⟨_,hv⟩
    have et := (mem_filter.mp ht).2
    apply mem_image.mpr
    refine ⟨t,mem_sdiff.mpr ⟨(mem_filter.mp ht).1,?_⟩,et⟩
    intro hm
    obtain ⟨b,hb,eb,hs⟩ := step _ hm
    exact (hmax b (mem_filter.mpr ⟨hb,eb.trans et⟩)).not_gt hs
  have hc := (card_le_card cover).trans card_image_le
  rw [card_sdiff_of_subset sub] at hc
  have := card_le_card sub
  omega

theorem wrap_product_sum {F Q : Type} [AddCommGroup F] [DecidableEq F]
    [AddCommGroup Q] [DecidableEq Q] (A S : Finset (ℤ × F)) (δ : ℤ × F)
    (f : ℤ × F →+ Q) (hδ : 0 < δ.1) (hf : f δ = 0)
    (hS : S ⊆ A) (hmove : ∀ x ∈ S, x + δ ∈ A) :
    (A.image f+A.image f).card + (A+S).card ≤ (A+A).card := by
  rw [← image_add]
  apply image_card_add_movable _ _ f Prod.fst (add_subset_add Subset.rfl hS)
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hp
  refine ⟨a+(b+δ),add_mem_add ha (hmove b hb),by simp [hf],?_⟩
  simp only [Prod.fst_add]
  omega

end DeshouillersFreiman

end

section

/- The wrapped set at the two extreme rows. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

variable {F : Type} [AddCommGroup F] [DecidableEq F]

open scoped Classical in
theorem product_endpoint_count (A : Finset (ℤ × F)) (δ : ℤ × F) (hd : 0 < δ.1)
    (span : ∀ p ∈ A, ∀ q ∈ A, q.1-p.1 ≤ δ.1) :
    let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples δ)
    let S := A.filter fun a => a+δ ∈ A
    (A.image f).card + S.card = A.card := by
  classical
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples δ)
  let S := A.filter fun a => a+δ ∈ A
  have sub : S ⊆ A := filter_subset _ _
  have fδ : f δ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples δ)
  have le : (A.image f).card+S.card ≤ A.card := by
    apply image_card_add_movable A S f Prod.fst sub
    intro p hp
    exact ⟨p+δ,(mem_filter.mp hp).2,by simp [fδ],by simp [hd]⟩
  have inj : Set.InjOn f (↑(A \ S) : Set _) := by
    intro a ha b hb eq
    obtain ⟨ha,na⟩ := mem_sdiff.mp ha
    obtain ⟨hb,nb⟩ := mem_sdiff.mp hb
    obtain ⟨m,em⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
    have ec := congrArg Prod.fst em
    change m • δ.1 = a.1-b.1 at ec
    rw [zsmul_eq_mul] at ec
    simp only [Int.cast_id] at ec
    have l := span a ha b hb
    have r := span b hb a ha
    have h : -1 ≤ m ∧ m ≤ 1 := by
      constructor
      · apply le_of_mul_le_mul_right (a := δ.1) _ hd
        rw [ec]; omega
      · apply le_of_mul_le_mul_right (a := δ.1) _ hd
        rw [ec]; omega
    obtain ⟨ml,mu⟩ := h
    interval_cases m
    · have e : a+δ = b := by simp at em; abel_nf at em ⊢; grind
      exact False.elim (na (mem_filter.mpr ⟨ha,e ▸ hb⟩))
    · exact sub_eq_zero.mp (by simpa using em.symm)
    · have e : b+δ = a := by simp at em; abel_nf at em ⊢; grind
      exact False.elim (nb (mem_filter.mpr ⟨hb,e ▸ ha⟩))
  change (A.image f).card+S.card = A.card
  apply le_antisymm le
  have e := card_image_of_injOn inj
  have h := card_le_card (image_subset_image (sdiff_subset : A \ S ⊆ A) (f := f))
  rw [e,card_sdiff_of_subset sub] at h
  omega

theorem endpoint_arithmetic {k d r y n mixed : ℕ} (hn : 4 ≤ n)
    (small : 5*d < 12*k) (ratio : n*d < 3*(n-1)*k)
    (nr : n ≤ k) (wrap : y + mixed ≤ d) (grow : k+r ≤ mixed+1)
    (rows : n*r ≤ mixed) (hr : 0 < r) :
    3*y < 5*(k-r) := by
  have rn : r ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right r hn
    omega
  rw [Nat.mul_sub]
  by_cases h : n=4
  · subst n
    omega
  · have hh := Nat.mul_le_mul_right r (show 5 ≤ n by omega)
    by_cases hk : k ≤ 15
    · interval_cases k <;> omega
    · omega

end DeshouillersFreiman

end

section

/- Lifting a single coset after wrapping the extreme rows. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

theorem product_cylinder {F : Type} [AddCommGroup F] [DecidableEq F] [Fintype F]
    (T : Finset (ℤ × F)) (a δ : ℤ × F) (hδ : 0 < δ.1)
    (bounds : ∀ p ∈ T, 0 ≤ p.1-a.1 ∧ p.1-a.1 ≤ δ.1)
    (s : 4 ≤ (T.image Prod.fst).card)
    (H : AddSubgroup ((ℤ × F) ⧸ AddSubgroup.zmultiples δ)) (hp : 0 < Nat.card H)
    (coset : ∀ p ∈ T, QuotientAddGroup.mk' _ (p-a) ∈ H)
    (budget : Nat.card H + T.card ≤ (T+T).card) : ProductCover T := by
  classical
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples δ)
  let M := H.comap f
  let D := M.map (AddMonoidHom.fst ℤ F)
  obtain ⟨g,hg⟩ := D.isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D)
  let d : ℤ := g.natAbs
  have gen : AddSubgroup.zmultiples d = D := (Int.zmultiples_natAbs _).trans hg
  have dw : d ∈ D := gen ▸ AddSubgroup.mem_zmultiples _
  obtain ⟨w,hw,ew⟩ := dw
  change w.1 = d at ew
  have δm : δ ∈ M := by
    change f δ ∈ H
    rw [show f δ = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)]
    exact H.zero_mem
  have divides (p : ℤ × F) (hm : p ∈ M) : d ∣ p.1 :=
    Int.mem_zmultiples_iff.mp (gen.symm ▸ (show p.1 ∈ D from ⟨p,hm,rfl⟩))
  obtain ⟨b,eb⟩ := divides δ δm
  have dn : 0 ≤ d := Int.natCast_nonneg _
  have dp : 0 < d := by
    by_contra! h; have : d=0 := by omega
    simp [this] at eb; omega
  have bp : 0 < b := pos_of_mul_pos_right (eb ▸ hδ) dn
  let K := M.comap (AddMonoidHom.inr ℤ F)
  have cover (p) (hm : p ∈ T) : ∃ i < b.toNat+1,
      p.1 = a.1+i • w.1 ∧ p.2-(a.2+i • w.2) ∈ K := by
    have pm : p-a ∈ M := coset p hm
    obtain ⟨j,ej⟩ := divides _ pm
    change p.1-a.1 = d*j at ej
    have bh := bounds p hm
    have jn := nonneg_of_mul_nonneg_right (ej ▸ bh.1) dp
    have jb : j ≤ b := le_of_mul_le_mul_left (ej ▸ eb ▸ bh.2) dp
    have ev : (j.toNat:ℤ) = j := Int.toNat_of_nonneg jn
    refine ⟨j.toNat,by omega,?_,?_⟩
    · simp only [nsmul_eq_mul,ev,ew]; linarith only [ej,mul_comm j d]
    · change (0,p.2-(a.2+j.toNat • w.2)) ∈ M
      have e : (0,p.2-(a.2+j.toNat • w.2)) = (p-a)-j.toNat • w := by
        apply Prod.ext
        · change 0 = p.1-a.1-j.toNat • w.1
          simp only [ej,nsmul_eq_mul,ew,ev,mul_comm j d,sub_self]
        · exact (sub_add_eq_sub_sub ..)
      rw [e]; exact M.sub_mem pm (M.nsmul_mem hw _)
  have sl : (T.image Prod.fst).card ≤ b.toNat+1 := by
    have sub : T.image Prod.fst ⊆ (range (b.toNat+1)).image (fun i : ℕ => a.1+i • w.1) := by
      intro t ht
      obtain ⟨p,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨i,hi,et,_⟩ := cover _ hm
      exact mem_image.mpr ⟨i,mem_range.mpr hi,et.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))
  let lift (x : Fin b.toNat × K) : ℤ × F := x.1.val • w + (0,x.2.val)
  let e (x : Fin b.toNat × K) : H := ⟨f (lift x),M.add_mem (M.nsmul_mem hw _) x.2.property⟩
  have inj : Function.Injective e := by
    intro x y h
    have eq := congrArg Subtype.val h
    obtain ⟨z,ez⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
    have fst := congrArg Prod.fst ez
    change z • δ.1 = (x.1.val • w.1 + 0) - (y.1.val • w.1 + 0) at fst
    simp only [zsmul_eq_mul,nsmul_eq_mul,add_zero,ew,eb] at fst
    have ee : (z*b)*d = ((x.1.val:ℤ)-y.1.val)*d := by
      simp only [Int.cast_id] at fst
      nlinarith only [fst]
    have diff := mul_right_cancel₀ dp.ne' ee
    have xb := x.1.isLt
    have yb := y.1.isLt
    have zz : z=0 := by
      rcases lt_trichotomy z 0 with hz|hz|hz
      · have := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) bp.le; omega
      · exact hz
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) bp.le; omega
    rw [zz,zero_mul] at diff
    have ix : x.1=y.1 := Fin.ext (by omega)
    have ep : lift x=lift y := sub_eq_zero.mp (by simpa [zz] using ez.symm)
    change x.1.val • w + (0,x.2.val) = y.1.val • w + (0,y.2.val) at ep
    rw [ix] at ep
    exact Prod.ext ix (Subtype.ext (congrArg Prod.snd (add_left_cancel ep)))
  let : Finite H := Nat.finite_of_card_ne_zero hp.ne'
  have cap := Nat.card_le_card_of_injective e inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin] at cap
  refine ⟨K,a,w,b.toNat+1,by omega,cover,?_⟩
  simp only [Nat.add_sub_cancel]; omega

end DeshouillersFreiman

end

section

/- Filling fewer than a subgroup's worth of holes does not increase total
deficiency upon doubling (Lev, Section 6.1). -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

open scoped Classical in
theorem small_coset_deficiency {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) [Fintype H]
    (small : Nat.card H * (A.image (QuotientAddGroup.mk' H)).card < A.card + Nat.card H) :
    Nat.card H * ((A+A).image (QuotientAddGroup.mk' H)).card + A.card ≤
      Nat.card H * (A.image (QuotientAddGroup.mk' H)).card + (A+A).card := by
  classical
  let P := (H : Set G).toFinset
  let f := QuotientAddGroup.mk' H
  have memP (a : G) : a ∈ P ↔ a ∈ H := Set.mem_toFinset
  have size (S : Finset G) : (S+P).card = Nat.card H * (S.image f).card := by
    have := H.card_add_eq_card_addSubgroup_add_card_quotient (S : Set G)
    have he : (P : Set G) = H := Set.coe_toFinset _
    rw [← he,← coe_add,← coe_image] at this
    simpa only [Nat.card_eq_finsetCard,coe_sort_coe] using! this
  have inc (S : Finset G) : S ⊆ S+P := fun x hx => by
    simpa using add_mem_add hx ((memP 0).mpr H.zero_mem)
  let D := (A+P) \ A
  let E := ((A+A)+P) \ (A+A)
  have dc : D.card+A.card = (A+P).card := card_sdiff_add_card_eq_card (inc A)
  have ec : E.card+(A+A).card = ((A+A)+P).card := card_sdiff_add_card_eq_card (inc _)
  rw [← size] at small
  have dk : D.card < Nat.card H := by omega
  let C (q : G ⧸ H) := D.filter fun x => f x = q
  have dis {q q' : G ⧸ H} (h : q ≠ q') : Disjoint (C q) (C q') := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have separate {q q' : G ⧸ H} (hne : q ≠ q') : (C q).card + (C q').card < Nat.card H := by
    rw [← card_union_of_disjoint (dis hne)]
    exact lt_of_le_of_lt (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) dk
  have inW {x a : G} (ha : a ∈ A) (e : f x = f a) : x ∈ A+P := by
    exact mem_add.mpr ⟨a,ha,x-a,(memP _).mpr (QuotientAddGroup.eq_iff_sub_mem.mp e),by abel⟩
  have thin (x : G) (hx : x ∈ E) : ∃ a ∈ A, f x = f a+f a ∧ Nat.card H ≤ 2*(C (f a)).card := by
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    let x := a+b+t
    have e : f x = f a+f b := by
      have et : f t=0 := (QuotientAddGroup.eq_zero_iff _).mpr ((memP t).mp ht)
      simp [x,map_add,et]
    let U := P.image (a+·)
    have hU : U.card = Nat.card H := by
      rw [card_image_of_injective _ (add_right_injective a)]
      simp [P,Nat.card_eq_fintype_card]
    have lower : Nat.card H ≤ (C (f a)).card + (C (f b)).card := by
      let V := (C (f b)).image (x-·)
      have sub : U ⊆ C (f a) ∪ V := by
        intro u hu
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
        have fk : f k = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ((memP _).mp hk)
        have fu : f (a+k) = f a := by simp [fk]
        have fv : f (x-(a+k)) = f b := by rw [map_sub,e,fu]; abel
        by_cases huA : a+k ∈ A
        · apply mem_union_right
          apply mem_image.mpr
          refine ⟨x-(a+k),mem_filter.mpr ⟨mem_sdiff.mpr ⟨inW hb fv,?_⟩,fv⟩,by abel⟩
          intro hv
          exact hn (mem_add.mpr ⟨a+k,huA,x-(a+k),hv,by dsimp [x]; abel⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inW ha fu,huA⟩,fu⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      have vc : V.card ≤ (C (f b)).card := card_image_le
      omega
    have ab : f a=f b := by
      by_contra ne
      exact (separate ne).not_ge lower
    exact ⟨a,ha,by rwa [← ab] at e,by rw [← ab] at lower; omega⟩
  have le : E.card ≤ D.card := by
    obtain emp|⟨x,hx⟩ := E.eq_empty_or_nonempty
    · simp [emp]
    obtain ⟨a,ha,_,thinA⟩ := thin x hx
    have sub : E.image (·-a) ⊆ D := by
      intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      obtain ⟨b,hb,ey,thinB⟩ := thin y hy
      have same : f a=f b := by by_contra ne; have := separate ne; omega
      apply mem_sdiff.mpr
      refine ⟨inW ha (by rw [map_sub,ey,← same]; abel),?_⟩
      intro h
      exact (mem_sdiff.mp hy).2 (mem_add.mpr ⟨y-a,h,a,ha,by abel⟩)
    have := card_le_card sub
    rwa [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at this
  rw [← size,← size]
  omega

end DeshouillersFreiman

end

section

/- The nondecreasing-deficiency condition forces ordinary sumset growth
against every nonempty summand. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

open scoped Classical in
theorem product_irreducible_growth {F : Type} [AddCommGroup F] [DecidableEq F] [Fintype F]
    (T S : Finset (ℤ × F)) (ht : T.Nonempty) (hs : S.Nonempty)
    (irreducible : ∀ K : AddSubgroup F, K ≠ ⊥ →
      let U := T.image (verticalProjection K)
      Nat.card K * U.card + (T+T).card < Nat.card K * (U+U).card + T.card) :
    T.card+S.card ≤ (T+S).card+1 := by
  classical
  by_contra! fail
  obtain ⟨H,hp,_,cap,kn⟩ := product_period S T hs ht
  let : Finite H := Nat.finite_of_card_ne_zero hp.ne'
  let : Fintype H := Fintype.ofFinite _
  have vert (p : H) : p.val.1=0 := by
    have ez := congrArg (fun x : H => x.val.1) (addOrderOf_nsmul_eq_zero p)
    change (addOrderOf p) • p.val.1 = (0:ℤ) at ez
    rw [nsmul_eq_mul,mul_eq_zero] at ez
    exact ez.resolve_left (by exact_mod_cast (addOrderOf_pos p).ne')
  let K := H.comap (AddMonoidHom.inr ℤ F)
  let emb (p : K) : H := ⟨(0,p.val),p.property⟩
  have hc : Nat.card K = Nat.card H := Nat.card_congr (Equiv.ofBijective emb ⟨
    fun _ _ h => Subtype.ext (congrArg (fun x : H => x.val.2) h),by
      intro p
      have e : ((0,p.val.2) : ℤ × F)=p.val := Prod.ext (vert p).symm rfl
      exact ⟨⟨p.val.2,show (0,p.val.2) ∈ H from e ▸ p.property⟩,Subtype.ext e⟩⟩)
  let v := verticalProjection K
  have ker : v.ker=H := by
    ext p
    change (p.1,QuotientAddGroup.mk' K p.2) = (0 : ℤ × (F ⧸ K)) ↔ p ∈ H
    constructor
    · intro h
      have e := congrArg Prod.fst h
      have k : p.2 ∈ K := (QuotientAddGroup.eq_zero_iff _).mp (congrArg Prod.snd h)
      have q : ((0,p.2) : ℤ × F)=p := Prod.ext e.symm rfl
      exact q ▸ (show (0,p.2) ∈ H from k)
    · intro hm
      have e := vert ⟨p,hm⟩
      refine Prod.ext e ((QuotientAddGroup.eq_zero_iff _).mpr ?_)
      change (0,p.2) ∈ H
      exact (show ((0,p.2) : ℤ × F)=p from Prod.ext e.symm rfl) ▸ hm
  have img (B : Finset (ℤ × F)) : (B.image (QuotientAddGroup.mk' H)).card = (B.image v).card := by
    conv_lhs => rw [← ker]
    let ψ := QuotientAddGroup.kerLift v
    have e : (B.image (QuotientAddGroup.mk' v.ker)).image ψ = B.image v := by rw [image_image]; rfl
    rw [← e,card_image_of_injective _ (QuotientAddGroup.kerLift_injective v)]
    exact congrArg Finset.card (Finset.ext fun x => by simp)
  have htcap := vertical_capacity K T
  rw [← img, hc] at htcap
  rw [add_comm S T,Nat.mul_add] at kn
  have small : Nat.card H * (T.image (QuotientAddGroup.mk' H)).card < T.card+Nat.card H := by omega
  have hK : K ≠ ⊥ := K.one_lt_card_iff_ne_bot.mp (by rw [hc]; omega)
  have defic := small_coset_deficiency T H small
  rw [img,img,← hc,image_add] at defic
  exact (irreducible K hK).not_ge defic

end DeshouillersFreiman

end

section

/- The product inverse theorem at doubling strictly below 12/5.

Take the quotient by the difference between two points in the extreme rows.
The points that collide in this quotient form pairs. Their lower endpoints
form a set S. Irreducibility gives |T+S| ≥ |T|+|S|−1, while the row estimate
gives |T+S| ≥ s|S|. Together these show that the wrapped image has doubling
strictly below 5/3. Kneser then leaves at most two occupied period cosets.
The two-coset growth estimate excludes two, and a single coset lifts to the
required progression. This argument also applies when F is trivial. -/

open Finset
open scoped Pointwise

namespace DeshouillersFreiman

theorem product_inverse_proved : ProductInverse := by
  apply product_inverse_of_irreducible
  classical
  intro F _ _ _ _ T
  dsimp only
  intro four small ratio irr
  let V := T.image Prod.fst
  have hv : V.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) four)
  obtain ⟨a,ha,ea⟩ := mem_image.mp (V.min'_mem hv)
  obtain ⟨b,hb,eb⟩ := mem_image.mp (V.max'_mem hv)
  have bounds (p) (hp : p ∈ T) : a.1 ≤ p.1 ∧ p.1 ≤ b.1 := by
    have hm : p.1 ∈ V := mem_image_of_mem _ hp
    exact ⟨ea ▸ V.min'_le p.1 hm,eb ▸ V.le_max' p.1 hm⟩
  have hlt : a.1 < b.1 := by
    by_contra! h
    have sub : V ⊆ {a.1} := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      have := bounds _ hp; simp only [mem_singleton]; omega
    have hh := card_le_card sub
    change 4 ≤ V.card at four
    simp only [card_singleton] at hh; omega
  let δ := b-a
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples δ)
  let S := T.filter fun p => p+δ ∈ T
  let B := T.image f
  have sub : S ⊆ T := filter_subset _ _
  have move (p) (hp : p ∈ S) : p+δ ∈ T := (mem_filter.mp hp).2
  have aS : a ∈ S := mem_filter.mpr ⟨ha,by simpa [δ] using hb⟩
  have ht : T.Nonempty := ⟨a,ha⟩
  have hs : S.Nonempty := ⟨a,aS⟩
  have dp : 0 < δ.1 := sub_pos.mpr hlt
  have fδ : f δ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
  have hk : B.card + S.card = T.card := by
    apply product_endpoint_count T δ dp
    intro p hp q hq
    have := bounds p hp; have := bounds q hq
    change _ ≤ b.1-a.1; omega
  have wraps := wrap_product_sum T S δ f dp fδ sub move
  have linear := product_irreducible_growth T S ht hs irr
  have rows : V.card*S.card ≤ (T+S).card := by
    have e : S.filter (fun p => p.1=a.1) = S := by
      apply filter_true_of_mem
      intro p hp
      have hb' := (bounds _ (move _ hp)).2
      have ha' := (bounds _ (sub hp)).1
      change p.1+(b.1-a.1) ≤ b.1 at hb'
      omega
    have hh := product_row_expansion S T ht a.1
    rw [e,add_comm S T] at hh
    change S.card + (V.card-1)*S.card ≤ _ at hh
    have he : V.card=V.card-1+1 := by have := hv.card_pos; omega
    calc
      _ = (V.card-1+1)*S.card := congrArg (·*S.card) he
      _ ≤ _ := by nlinarith only [hh]
  have growth := endpoint_arithmetic four small ratio card_image_le wraps linear rows hs.card_pos
  rw [← hk,Nat.add_sub_cancel] at growth
  obtain ⟨H,one,cap,period⟩ := product_wrapped_period T ht f ratio growth
  have bp : 0 < B.card := (ht.image f).card_pos
  have hp : 0 < Nat.card H := lt_of_lt_of_le bp cap
  apply product_cylinder T a δ dp _ four H hp _ _
  · intro p hm; have := bounds _ hm
    change 0 ≤ p.1-a.1 ∧ p.1-a.1 ≤ b.1-a.1; omega
  · obtain ⟨q,eq⟩ := card_eq_one.mp one
    intro p hm
    have ev (x) (hx : x ∈ T) : QuotientAddGroup.mk' H (f x) = q := by
      have hx' := mem_image_of_mem ((QuotientAddGroup.mk' H).comp f) hx
      rwa [eq,mem_singleton] at hx'
    rw [map_sub]
    exact QuotientAddGroup.eq_iff_sub_mem.mp ((ev p hm).trans (ev a ha).symm)
  · have le := card_le_card_add_right (s := T) hs
    omega

end DeshouillersFreiman

end

theorem OMA.solution : OMA.R_Erdos360_erdos_360_R1_H4_R1_H4_R1.H1 :=
  DeshouillersFreiman.h1_of_product_inverse DeshouillersFreiman.product_inverse_proved

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
