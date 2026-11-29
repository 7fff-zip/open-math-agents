import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of `Erdos1160.erdos_1160.variants.sum.R1.H2.R2.H2`

Reduces the small-rank (`¬ 5*m ≤ 6*d`) adjacent-order growth bound
`∀ᶠ m in atTop, 6 * S_m.ncard < g (2 ^ (m + 1))` to:
* `H1`: Higman's lower bound `∀ᶠ m in atTop, 2 ^ (2 * m^3) ≤ g (2^m)^27 * 2 ^ (13 * m^2)`
  (identical to solved step `Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H1`),
* `H2`, `H3`, `H4`: the three 2-group population bounds with quadratic saving `9 * b^2`
  (identical word-for-word to the solved hypotheses `H1`, `H2`, `H3` of
  `Erdos1160.erdos_1160.variants.sum.R3.H2.R2.H1.R1`).

Unconditionally proved here:
1. Finiteness of isomorphism classes of groups of order `n` and subset monotonicity
   `S_m.ncard ≤ g (2 ^ m)`.
2. Specializing the combined moment at `t = 0` (`Fin 0 → MulAut G` is a singleton) gives
   `∃ C, ∀ m, g (2 ^ m) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + C * (m + 1))`.
3. Comparing `(6 * g (2 ^ m)) ^ 27 ≤ 2 ^ 81 * g (2 ^ m) ^ 27` against Higman's lower bound at
   `m + 1` closes via the quadratic gap `2 * m ^ 2` for all `m ≥ C + 60`.
-/

open CategoryTheory Filter Erdos1160
open scoped commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m^3) ≤ g (2^m)^27 * 2 ^ (13 * m^2)

def H2 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H3 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H4 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  have h : Nonempty (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) ≅ G) :=
    Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨i⟩ := h
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n} with hS
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem card_le_three_subtypes {U : Type*} [Finite U] (A B D : U → Prop)
    (cover : ∀ u, A u ∨ B u ∨ D u) :
    Nat.card U ≤ Nat.card {u // A u} + Nat.card {u // B u} + Nat.card {u // D u} := by
  classical
  let label (u : U) : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} :=
    if ha : A u then .inl (.inl ⟨u, ha⟩) else if hb : B u then .inl (.inr ⟨u, hb⟩)
    else .inr ⟨u, (cover u).resolve_left ha |>.resolve_left hb⟩
  let forget : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} → U :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hf : Function.LeftInverse forget label := by
    intro u
    dsimp [label]
    split_ifs <;> rfl
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective label hf.injective

theorem zero_moment_upper (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ C : ℕ, ∀ b : ℕ, g (2 ^ b) ^ 27 * 2 ^ (9 * b ^ 2) ≤ 2 ^ (2 * b ^ 3 + C * (b + 1)) := by
  classical
  obtain ⟨C₁, h₁⟩ := h2 0
  obtain ⟨C₂, h₂⟩ := h3 0
  obtain ⟨C₃, h₃⟩ := h4 0
  let C := max (max C₁ C₂) C₃
  refine ⟨C + 54, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let G (x : X) : FiniteGrp.{0} := x.property.choose
  let U := (x : X) × (Fin 0 → MulAut (G x))
  let strip (u : U) := let d := Nat.log 2 (frattini (G u.1)).index
    1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
  let F (x : X) := Subgroup.closure (Set.range fun v : G x => v*v)
  let K (x : X) := Subgroup.closure (Set.range (fun v : F x => v.val*v.val) ∪
    Set.range (fun z : F x × G x => ⁅z.1.val,z.2⁆))
  let w (u : U) := 2^(192*((0+1)*1000)) * Nat.card (K u.1)
  let A (u : U) := strip u ∧ K u.1 = ⊥
  let B (u : U) := strip u ∧ K u.1 ≠ ⊥ ∧ w u ≤ Nat.card (F u.1)
  let D (u : U) := ¬strip u ∨ Nat.card (F u.1) < w u
  let W := 2^(2*b^3+6*0*b^2+C*(b+1))
  let I₁ := Nat.card {u : U // A u}
  let I₂ := Nat.card {u : U // B u}
  let I₃ := Nat.card {u : U // D u}
  let M := max (max I₁ I₂) I₃
  let _ : Finite X := (classes_finite (2^b)).to_subtype
  let _ (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  have cover : Nat.card U ≤ 4 * M := by
    have bound := card_le_three_subtypes A B D (by
      intro u
      dsimp only [A, B, D]
      by_cases hs : strip u
      · by_cases hk : K u.1 = ⊥
        · exact .inl ⟨hs, hk⟩
        · by_cases hw : w u ≤ Nat.card (F u.1)
          · exact .inr (.inl ⟨hs, hk, hw⟩)
          · exact .inr (.inr (.inr (Nat.lt_of_not_ge hw)))
      · exact .inr (.inr (.inl hs)))
    change Nat.card U ≤ I₁ + I₂ + I₃ at bound
    dsimp only [M]; omega
  have raise (L : ℕ) (hl : L ≤ C) : 2^(2*b^3+6*0*b^2+L*(b+1)) ≤ W :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have cap : M^27 * 2^(9*b^2) ≤ W := by
    have ha : I₁^27 * 2^(9*b^2) ≤ W := (h₁ b).trans (raise _ ((le_max_left ..).trans (le_max_left ..)))
    have hb : I₂^27 * 2^(9*b^2) ≤ W := (h₂ b).trans (raise _ ((le_max_right ..).trans (le_max_left ..)))
    have hd : I₃^27 * 2^(9*b^2) ≤ W := (h₃ b).trans (raise _ (le_max_right ..))
    have hf : M = I₁ ∨ M = I₂ ∨ M = I₃ := by dsimp only [M]; omega
    rcases hf with e | e | e <;> rw [e] <;> assumption
  have hU_eq_g : Nat.card U = g (2 ^ b) := by
    let eU : U ≃ X :=
      { toFun := Sigma.fst
        invFun := fun x => ⟨x, Fin.elim0⟩
        left_inv := fun ⟨_, f⟩ => Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eU, Nat.card_coe_set_eq]
    rfl
  rw [← hU_eq_g]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cover 27)).trans
  rw [mul_pow, show (4:ℕ)^27 = 2^54 by decide, Nat.mul_assoc]
  apply (Nat.mul_le_mul_left (2^54) cap).trans
  dsimp only [W]
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])

lemma rearrange_four_factors (p q r s : ℕ) :
    (p * q) * r * s = (q * s) * (p * r) := by ring

lemma exponent_gap_six (C m : ℕ) (hm : C + 60 ≤ m) :
    2 * m ^ 3 + C * (m + 1) + 81 + 13 * (m + 1) ^ 2 < 2 * (m + 1) ^ 3 + 9 * m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith

lemma compare_six_bounds (a b C m : ℕ) (hm : C + 60 ≤ m)
    (hup : a ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + C * (m + 1)))
    (hlo : 2 ^ (2 * (m + 1) ^ 3) ≤ b ^ 27 * 2 ^ (13 * (m + 1) ^ 2)) :
    6 * a < b := by
  apply lt_of_not_ge
  intro bad
  have hsix : (6 : ℕ) ^ 27 ≤ 2 ^ 81 := calc
    (6 : ℕ) ^ 27 ≤ (2 ^ 3) ^ 27 := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ 81 := (Nat.pow_mul 2 3 27).symm
  have bound : 2 ^ (2 * (m + 1) ^ 3 + 9 * m ^ 2) ≤
      2 ^ (2 * m ^ 3 + C * (m + 1) + 81 + 13 * (m + 1) ^ 2) := calc
    2 ^ (2 * (m + 1) ^ 3 + 9 * m ^ 2)
        = 2 ^ (2 * (m + 1) ^ 3) * 2 ^ (9 * m ^ 2) := Nat.pow_add _ _ _
    _ ≤ (b ^ 27 * 2 ^ (13 * (m + 1) ^ 2)) * 2 ^ (9 * m ^ 2) :=
        Nat.mul_le_mul_right _ hlo
    _ ≤ ((6 * a) ^ 27 * 2 ^ (13 * (m + 1) ^ 2)) * 2 ^ (9 * m ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad _))
    _ = (a ^ 27 * 2 ^ (9 * m ^ 2)) * (6 ^ 27 * 2 ^ (13 * (m + 1) ^ 2)) := by
        rw [Nat.mul_pow]
        exact rearrange_four_factors _ _ _ _
    _ ≤ 2 ^ (2 * m ^ 3 + C * (m + 1)) * (2 ^ 81 * 2 ^ (13 * (m + 1) ^ 2)) :=
        Nat.mul_le_mul hup (Nat.mul_le_mul_right _ hsix)
    _ = (2 ^ (2 * m ^ 3 + C * (m + 1)) * 2 ^ 81) * 2 ^ (13 * (m + 1) ^ 2) :=
        (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ (2 * m ^ 3 + C * (m + 1) + 81 + 13 * (m + 1) ^ 2) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
  exact (Nat.not_le_of_gt (exponent_gap_six C m hm))
    ((Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp bound)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨C, hC⟩ := zero_moment_upper h2 h3 h4
  refine Filter.eventually_atTop.mpr ⟨max N (C + 60), ?_⟩
  intro m hm
  have hmC : C + 60 ≤ m := (le_max_right _ _).trans hm
  have hlo : 2 ^ (2 * (m + 1) ^ 3) ≤ g (2 ^ (m + 1)) ^ 27 * 2 ^ (13 * (m + 1) ^ 2) :=
    hN (m + 1) (by have := (le_max_left N (C + 60)).trans hm; omega)
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m ∧
    ¬ 5*m ≤ 6*Nat.log 2 (Subgroup.closure (Set.range (fun x : G => x*x))).index}
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  have hsub : S ⊆ X := Set.image_mono fun _ hG => hG.1
  have hSne : S.ncard ≤ g (2 ^ m) := Set.ncard_le_ncard hsub (classes_finite (2 ^ m))
  have hlt : 6 * g (2 ^ m) < g (2 ^ (m + 1)) :=
    compare_six_bounds (g (2 ^ m)) (g (2 ^ (m + 1))) C m hmC (hC m) hlo
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 hSne) hlt

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2_H2_R1
