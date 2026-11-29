import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R21.H3.R2.H2: Generalized von Neumann theorem on ZMod P for prime P >= k >= 2
-- Credit: @sn31122

open Finset
open scoped BigOperators

namespace OMA.Proof_Erdos142_GenVN

private def gowersCube {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ) : ℝ :=
  ∑ x : ZMod P, ∑ h : Fin s → ZMod P,
    ∏ ω : Fin s → Bool, f (x + ∑ j : Fin s, if ω j then h j else 0)

private lemma cs_bounded {α : Type*} [Fintype α] (w a : α → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (∑ i : α, w i * a i) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i : α, (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) w a
  have hw2 : ∑ i : α, (w i) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc
      ∑ i : α, (w i) ^ 2 ≤ ∑ _i : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hw i
        nlinarith [sq_abs (w i), abs_nonneg (w i)]
      _ = (Fintype.card α : ℝ) := by simp
  have ha2 : 0 ≤ ∑ i : α, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  exact hcs.trans (mul_le_mul_of_nonneg_right hw2 ha2)

private lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    _ = 1 := one_mul 1

private lemma pow_two_sum_le {α : Type*} [Fintype α] (s : ℕ) (a : α → ℝ) :
    (∑ i : α, a i) ^ (2 ^ s) ≤ (Fintype.card α : ℝ) ^ (2 ^ s - 1) * ∑ i : α, (a i) ^ (2 ^ s) := by
  induction s generalizing a with
  | zero => simp
  | succ s ih =>
    have h1 : (∑ i : α, a i) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i : α, (a i) ^ 2 := by
      simpa using cs_bounded (fun _ => (1 : ℝ)) a (fun _ => by norm_num)
    have h2 : (∑ i : α, (a i) ^ 2) ^ (2 ^ s) ≤
        (Fintype.card α : ℝ) ^ (2 ^ s - 1) * ∑ i : α, ((a i) ^ 2) ^ (2 ^ s) :=
      ih (fun i => (a i) ^ 2)
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hpow_eq : 2 ^ s + (2 ^ s - 1) = 2 ^ (s + 1) - 1 := by rw [pow_succ]; omega
    have h2s : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ]; ring
    calc
      (∑ i : α, a i) ^ (2 ^ (s + 1)) = ((∑ i : α, a i) ^ 2) ^ (2 ^ s) := by
        rw [← pow_mul, h2s]
      _ ≤ ((Fintype.card α : ℝ) * ∑ i : α, (a i) ^ 2) ^ (2 ^ s) :=
        pow_le_pow_left₀ (sq_nonneg _) h1 (2 ^ s)
      _ = (Fintype.card α : ℝ) ^ (2 ^ s) * (∑ i : α, (a i) ^ 2) ^ (2 ^ s) := mul_pow _ _ _
      _ ≤ (Fintype.card α : ℝ) ^ (2 ^ s) *
            ((Fintype.card α : ℝ) ^ (2 ^ s - 1) * ∑ i : α, ((a i) ^ 2) ^ (2 ^ s)) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (Fintype.card α : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : α, (a i) ^ (2 ^ (s + 1)) := by
        rw [← mul_assoc, ← pow_add, hpow_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul, h2s]

private lemma gowersCube_one {P : ℕ} [Fact P.Prime] (f : ZMod P → ℝ) :
    gowersCube 1 f = ∑ x : ZMod P, ∑ h : ZMod P, f x * f (x + h) := by
  unfold gowersCube
  refine Finset.sum_congr rfl fun x _ => ?_
  let eH : (Fin 1 → ZMod P) ≃ ZMod P :=
    { toFun := fun h => h 0
      invFun := fun a _ => a
      left_inv := fun h => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eH _ _ fun h => ?_
  let eW : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun ω => ω 0
      invFun := fun b _ => b
      left_inv := fun ω => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  calc
    ∏ ω : Fin 1 → Bool, f (x + ∑ j : Fin 1, if ω j then h j else 0)
        = ∏ b : Bool, f (x + if b then h 0 else 0) :=
          Fintype.prod_equiv eW _ _ fun ω => by simp [eW]
    _ = f (x + h 0) * f x := by rw [Fintype.prod_bool]; simp
    _ = f x * f (x + eH h) := by simp [eH, mul_comm]

private lemma gowersCube_succ {P : ℕ} [Fact P.Prime] (s : ℕ) (f : ZMod P → ℝ) :
    ∑ a : ZMod P, gowersCube s (fun z => f z * f (z + a)) = gowersCube (s + 1) f := by
  unfold gowersCube
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  let eH : (Fin s → ZMod P) × ZMod P ≃ (Fin (s + 1) → ZMod P) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun h => (Fin.init h, h (Fin.last s))
      left_inv := fun ⟨h, a⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun h => Fin.snoc_init_self h }
  let eW : (Fin s → Bool) × Bool ≃ (Fin (s + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ω => (Fin.init ω, ω (Fin.last s))
      left_inv := fun ⟨ω, b⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun ω => Fin.snoc_init_self ω }
  calc
    ∑ h : Fin s → ZMod P, ∑ a : ZMod P,
        ∏ ω : Fin s → Bool,
          (f (x + ∑ j : Fin s, if ω j then h j else 0) *
            f ((x + ∑ j : Fin s, if ω j then h j else 0) + a))
        = ∑ p : (Fin s → ZMod P) × ZMod P,
            ∏ ω : Fin s → Bool,
              (f (x + ∑ j : Fin s, if ω j then p.1 j else 0) *
                f ((x + ∑ j : Fin s, if ω j then p.1 j else 0) + p.2)) :=
          (Fintype.sum_prod_type (fun p : (Fin s → ZMod P) × ZMod P =>
            ∏ ω : Fin s → Bool,
              (f (x + ∑ j : Fin s, if ω j then p.1 j else 0) *
                f ((x + ∑ j : Fin s, if ω j then p.1 j else 0) + p.2)))).symm
    _ = ∑ h : Fin (s + 1) → ZMod P,
          ∏ ω : Fin (s + 1) → Bool, f (x + ∑ j : Fin (s + 1), if ω j then h j else 0) := by
          refine Fintype.sum_equiv eH _ _ fun ⟨h, a⟩ => ?_
          have hprod :
              ∏ ω : Fin s → Bool,
                (f (x + ∑ j : Fin s, if ω j then h j else 0) *
                  f ((x + ∑ j : Fin s, if ω j then h j else 0) + a)) =
              ∏ p : (Fin s → Bool) × Bool,
                f (x + ∑ j : Fin (s + 1), if eW p j then eH (h, a) j else 0) := by
            rw [Fintype.prod_prod_type]
            refine Finset.prod_congr rfl fun ω _ => ?_
            rw [Fintype.prod_bool]
            have hT : (∑ j : Fin (s + 1), if eW (ω, true) j then eH (h, a) j else 0) =
                (∑ j : Fin s, if ω j then h j else 0) + a := by
              rw [Fin.sum_univ_castSucc]
              simp [eW, eH]
            have hF : (∑ j : Fin (s + 1), if eW (ω, false) j then eH (h, a) j else 0) =
                ∑ j : Fin s, if ω j then h j else 0 := by
              rw [Fin.sum_univ_castSucc]
              simp [eW, eH]
            rw [hT, hF, mul_comm, add_assoc]
          rw [hprod]
          exact Fintype.prod_equiv eW _ _ fun _ => rfl

private lemma linear_form_base {P : ℕ} [Fact P.Prime] (f : ZMod P → ℝ) (c₀ c₁ : ZMod P)
    (g₁ : ZMod P → ℝ) (hne : c₁ ≠ c₀) (hg₁ : ∀ x, |g₁ x| ≤ 1) :
    (∑ x : ZMod P, ∑ d : ZMod P, f (x + c₀ * d) * g₁ (x + c₁ * d)) ^ 2 ≤
      (P : ℝ) ^ 2 * gowersCube 1 f := by
  set γ : ZMod P := c₀ - c₁
  have hγ : γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hrew :
      ∑ x : ZMod P, ∑ d : ZMod P, f (x + c₀ * d) * g₁ (x + c₁ * d) =
      ∑ u : ZMod P, g₁ u * ∑ d : ZMod P, f (u + γ * d) := by
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod P,
        ∑ x : ZMod P, f (x + c₀ * d) * g₁ (x + c₁ * d) =
        ∑ u : ZMod P, g₁ u * f (u + γ * d) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c₁ * d)) _ _ fun x => ?_
      change f (x + c₀ * d) * g₁ (x + c₁ * d) = g₁ (x + c₁ * d) * f (x + c₁ * d + γ * d)
      have e : x + c₁ * d + γ * d = x + c₀ * d := by dsimp only [γ]; ring
      rw [e, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hcs := cs_bounded g₁ (fun u => ∑ d : ZMod P, f (u + γ * d)) hg₁
  rw [ZMod.card P] at hcs
  refine hcs.trans_eq ?_
  rw [gowersCube_one]
  have hsq : ∀ u : ZMod P,
      (∑ d : ZMod P, f (u + γ * d)) ^ 2 =
      ∑ d : ZMod P, ∑ a : ZMod P, f (u + γ * d) * f (u + γ * d + γ * a) := by
    intro u
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun d' => ?_
    change f (u + γ * d) * f (u + γ * d') = f (u + γ * d) * f (u + γ * d + γ * (d' - d))
    have e : u + γ * d + γ * (d' - d) = u + γ * d' := by ring
    rw [e]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hshift : ∀ d : ZMod P,
      ∑ u : ZMod P, ∑ a : ZMod P, f (u + γ * d) * f (u + γ * d + γ * a) =
      ∑ x : ZMod P, ∑ h : ZMod P, f x * f (x + h) := by
    intro d
    refine Fintype.sum_equiv (Equiv.addRight (γ * d)) _ _ fun u => ?_
    exact Fintype.sum_equiv (Equiv.mulLeft₀ γ hγ) _ _ fun a => rfl
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card P, nsmul_eq_mul]
  ring

private lemma linear_form_bound {P : ℕ} [Fact P.Prime] :
    ∀ (s : ℕ), 1 ≤ s →
    ∀ (f : ZMod P → ℝ) (c₀ : ZMod P) (c : Fin s → ZMod P) (g : Fin s → ZMod P → ℝ),
      (∀ j, c j ≠ c₀) → Function.Injective c → (∀ j x, |g j x| ≤ 1) →
      (∑ x : ZMod P, ∑ d : ZMod P, f (x + c₀ * d) * ∏ j : Fin s, g j (x + c j * d)) ^ (2 ^ s) ≤
        (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * gowersCube s f := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro f c₀ c g hne hinj hg
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hprod : ∀ x d : ZMod P,
          (∏ j : Fin 1, g j (x + c j * d)) = g 0 (x + c 0 * d) := fun _ _ => by simp
      simp_rw [hprod]
      simpa using linear_form_base f c₀ (c 0) (g 0) (hne 0) (hg 0)
    · set cL : ZMod P := c (Fin.last s)
      set gL : ZMod P → ℝ := g (Fin.last s)
      set γ₀ : ZMod P := c₀ - cL
      set γ : Fin s → ZMod P := fun j => c (Fin.castSucc j) - cL
      have hγ₀ : γ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne (Fin.last s)))
      have hγ_ne : ∀ j : Fin s, γ j ≠ γ₀ := fun j h =>
        hne (Fin.castSucc j) (sub_left_inj.mp h)
      have hγ_inj : Function.Injective γ := fun i j hij =>
        Fin.castSucc_injective s (hinj (sub_left_inj.mp hij))
      have hrew :
          ∑ x : ZMod P, ∑ d : ZMod P, f (x + c₀ * d) * ∏ j : Fin (s + 1), g j (x + c j * d) =
          ∑ u : ZMod P, gL u *
            ∑ d : ZMod P, f (u + γ₀ * d) * ∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d) := by
        rw [Finset.sum_comm]
        have hinner : ∀ d : ZMod P,
            ∑ x : ZMod P, f (x + c₀ * d) * ∏ j : Fin (s + 1), g j (x + c j * d) =
            ∑ u : ZMod P, gL u * (f (u + γ₀ * d) * ∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d)) := by
          intro d
          refine Fintype.sum_equiv (Equiv.addRight (cL * d)) _ _ fun x => ?_
          rw [Fin.prod_univ_castSucc]
          change f (x + c₀ * d) * ((∏ j : Fin s, g (Fin.castSucc j) (x + c (Fin.castSucc j) * d)) *
              gL (x + cL * d)) =
            gL (x + cL * d) * (f (x + cL * d + γ₀ * d) *
              ∏ j : Fin s, g (Fin.castSucc j) (x + cL * d + γ j * d))
          have e0 : x + cL * d + γ₀ * d = x + c₀ * d := by dsimp only [γ₀]; ring
          have ep : ∏ j : Fin s, g (Fin.castSucc j) (x + cL * d + γ j * d) =
              ∏ j : Fin s, g (Fin.castSucc j) (x + c (Fin.castSucc j) * d) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            have ej : x + cL * d + γ j * d = x + c (Fin.castSucc j) * d := by dsimp only [γ]; ring
            rw [ej]
          rw [e0, ep]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      set L := ∑ x : ZMod P, ∑ d : ZMod P, f (x + c₀ * d) * ∏ j : Fin (s + 1), g j (x + c j * d)
      set F : ZMod P → ℝ := fun a =>
        ∑ u : ZMod P, ∑ d : ZMod P,
          (f (u + γ₀ * d) * f (u + γ₀ * d + γ₀ * a)) *
            ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) * g (Fin.castSucc j) (u + γ j * d + γ j * a))
      have hL2 : L ^ 2 ≤ (P : ℝ) * ∑ a : ZMod P, F a := by
        have hcs := cs_bounded gL
          (fun u => ∑ d : ZMod P, f (u + γ₀ * d) * ∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d))
          (hg (Fin.last s))
        rw [ZMod.card P, ← hrew] at hcs
        refine hcs.trans_eq ?_
        congr 1
        have hsq : ∀ u : ZMod P,
            (∑ d : ZMod P, f (u + γ₀ * d) * ∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d)) ^ 2 =
            ∑ d : ZMod P, ∑ a : ZMod P,
              (f (u + γ₀ * d) * f (u + γ₀ * d + γ₀ * a)) *
                ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) *
                  g (Fin.castSucc j) (u + γ j * d + γ j * a)) := by
          intro u
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun d' => ?_
          change f (u + γ₀ * d) * (∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d)) *
              (f (u + γ₀ * d') * ∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d')) =
            f (u + γ₀ * d) * f (u + γ₀ * d + γ₀ * (d' - d)) *
              ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) *
                g (Fin.castSucc j) (u + γ j * d + γ j * (d' - d)))
          have e0 : u + γ₀ * d + γ₀ * (d' - d) = u + γ₀ * d' := by ring
          have ep : ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) *
                g (Fin.castSucc j) (u + γ j * d + γ j * (d' - d))) =
              (∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d)) *
                (∏ j : Fin s, g (Fin.castSucc j) (u + γ j * d')) := by
            rw [Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            have ej : u + γ j * d + γ j * (d' - d) = u + γ j * d' := by ring
            rw [ej]
          rw [e0, ep]; ring
        simp_rw [hsq]
        rw [Finset.sum_comm]
        have hswap : ∀ d : ZMod P,
            ∑ u : ZMod P, ∑ a : ZMod P,
              (f (u + γ₀ * d) * f (u + γ₀ * d + γ₀ * a)) *
                ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) *
                  g (Fin.castSucc j) (u + γ j * d + γ j * a)) =
            ∑ a : ZMod P, ∑ u : ZMod P,
              (f (u + γ₀ * d) * f (u + γ₀ * d + γ₀ * a)) *
                ∏ j : Fin s, (g (Fin.castSucc j) (u + γ j * d) *
                  g (Fin.castSucc j) (u + γ j * d + γ j * a)) := fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      have hIH_a : ∀ a : ZMod P,
          (F a) ^ (2 ^ s) ≤ (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
            gowersCube s (fun z => f z * f (z + γ₀ * a)) := fun a =>
        ih hs_pos (fun z => f z * f (z + γ₀ * a)) γ₀ γ
          (fun j z => g (Fin.castSucc j) z * g (Fin.castSucc j) (z + γ j * a))
          hγ_ne hγ_inj (fun j z => abs_mul_le_one (hg (Fin.castSucc j) z) (hg (Fin.castSucc j) _))
      have hjen := pow_two_sum_le s F
      rw [ZMod.card P] at hjen
      have hsum_cube : ∑ a : ZMod P, gowersCube s (fun z => f z * f (z + γ₀ * a)) =
          gowersCube (s + 1) f := by
        rw [← gowersCube_succ s f]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ γ₀ hγ₀) _ _ fun _ => rfl
      have h2s : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [pow_succ]; ring
      have hexp : 2 ^ s + (2 ^ s - 1) + (2 * 2 ^ s - (s + 1)) = 2 * 2 ^ (s + 1) - (s + 1 + 1) := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have h2 : s + 1 ≤ 2 ^ s * 2 := by
          have : s < 2 ^ s := Nat.lt_two_pow_self
          omega
        rw [pow_succ]; omega
      calc
        L ^ (2 ^ (s + 1)) = (L ^ 2) ^ (2 ^ s) := by rw [← pow_mul, h2s]
        _ ≤ ((P : ℝ) * ∑ a : ZMod P, F a) ^ (2 ^ s) :=
            pow_le_pow_left₀ (sq_nonneg L) hL2 (2 ^ s)
        _ = (P : ℝ) ^ (2 ^ s) * (∑ a : ZMod P, F a) ^ (2 ^ s) := mul_pow _ _ _
        _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) * ∑ a : ZMod P, (F a) ^ (2 ^ s)) :=
            mul_le_mul_of_nonneg_left hjen (pow_nonneg (Nat.cast_nonneg P) _)
        _ ≤ (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) *
              ∑ a : ZMod P, (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
                gowersCube s (fun z => f z * f (z + γ₀ * a))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg P) _))
              (pow_nonneg (Nat.cast_nonneg P) _)
            exact Finset.sum_le_sum fun a _ => hIH_a a
        _ = (P : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 ^ s - 1) *
              ((P : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
                ∑ a : ZMod P, gowersCube s (fun z => f z * f (z + γ₀ * a)))) := by
            rw [← Finset.mul_sum]
        _ = (P : ℝ) ^ (2 ^ s + (2 ^ s - 1) + (2 * 2 ^ s - (s + 1))) * gowersCube (s + 1) f := by
            rw [hsum_cube, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        _ = (P : ℝ) ^ (2 * 2 ^ (s + 1) - (s + 1 + 1)) * gowersCube (s + 1) f := by
            rw [hexp]

private lemma telescope_fin {k : ℕ} (a b : Fin k → ℝ) :
    ∏ i : Fin k, a i - ∏ i : Fin k, b i =
      ∑ m : Fin k, ∏ j : Fin k, if j < m then b j else if j = m then a m - b m else a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast :
        (∏ j : Fin (k + 1), if j < Fin.last k then b j else if j = Fin.last k then a (Fin.last k) - b (Fin.last k) else a j) =
        (∏ j : Fin k, b (Fin.castSucc j)) * (a (Fin.last k) - b (Fin.last k)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.castSucc_lt_last, ↓reduceIte, lt_self_iff_false]
    have hinit : ∀ m : Fin k,
        (∏ j : Fin (k + 1), if j < Fin.castSucc m then b j else if j = Fin.castSucc m then a (Fin.castSucc m) - b (Fin.castSucc m) else a j) =
        (∏ j : Fin k, if j < m then b (Fin.castSucc j) else if j = m then a (Fin.castSucc m) - b (Fin.castSucc m) else a (Fin.castSucc j)) *
          a (Fin.last k) := by
      intro m
      rw [Fin.prod_univ_castSucc]
      have hnotlt : ¬ Fin.last k < Fin.castSucc m := not_lt.mpr (Fin.le_last _)
      have hne : Fin.last k ≠ Fin.castSucc m := (Fin.castSucc_lt_last m).ne'
      simp only [hnotlt, hne, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    rw [hlast]
    simp_rw [hinit, ← Finset.sum_mul, ← ih (fun i => a (Fin.castSucc i)) (fun i => b (Fin.castSucc i))]
    ring

end OMA.Proof_Erdos142_GenVN

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R2.H2 := by
  intro k P _ hk2 hkP A
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hp_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : P.Prime).pos
  let α : ℝ := (A.card : ℝ) / (P : ℝ)
  let e : ZMod P → ℝ := fun x => if x ∈ A then (1 : ℝ) else 0
  let f : ZMod P → ℝ := fun x => e x - α
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card P)
  have he_bd : ∀ x, |e x| ≤ 1 := fun x => by dsimp only [e]; split_ifs <;> norm_num
  have hα_bd : |α| ≤ 1 := by rw [abs_of_nonneg hα_nn]; exact hα_le1
  have hcount :
      ((Finset.univ.filter (fun p : ZMod P × ZMod P =>
        ∀ i < s + 1, p.1 + (i : ZMod P) * p.2 ∈ A)).card : ℝ) =
      ∑ x : ZMod P, ∑ d : ZMod P, ∏ i : Fin (s + 1), e (x + (i.val : ZMod P) * d) := by
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h : ∀ i < s + 1, x + (i : ZMod P) * d ∈ A
    · rw [if_pos h, Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      dsimp only [e]
      exact if_pos (h i.val i.isLt)
    · rw [if_neg h, Nat.cast_zero]
      push_neg at h
      obtain ⟨i, hi, hni⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : Fin (s + 1))) ?_
      dsimp only [e]
      exact if_neg hni
  have hα_sum :
      ((s + 1 : ℕ) : ℝ) * 0 + (P : ℝ) ^ 2 * α ^ (s + 1) =
      ∑ x : ZMod P, ∑ d : ZMod P, ∏ _i : Fin (s + 1), α := by
    simp only [mul_zero, zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, ZMod.card P, nsmul_eq_mul]
    ring
  let g_slot : Fin (s + 1) → Fin s → ZMod P → ℝ := fun m j z =>
    if m.succAbove j < m then α else e z
  have hg_bd : ∀ m j z, |g_slot m j z| ≤ 1 := fun m j z => by
    dsimp only [g_slot]; split_ifs
    · exact hα_bd
    · exact he_bd z
  let T : Fin (s + 1) → ℝ := fun m =>
    ∑ x : ZMod P, ∑ d : ZMod P,
      f (x + (m.val : ZMod P) * d) *
        ∏ j : Fin s, g_slot m j (x + ((m.succAbove j).val : ZMod P) * d)
  have htele :
      ((Finset.univ.filter (fun p : ZMod P × ZMod P =>
        ∀ i < s + 1, p.1 + (i : ZMod P) * p.2 ∈ A)).card : ℝ) - (P : ℝ) ^ 2 * α ^ (s + 1) =
      ∑ m : Fin (s + 1), T m := by
    rw [hcount]
    have hconst : (P : ℝ) ^ 2 * α ^ (s + 1) =
        ∑ x : ZMod P, ∑ d : ZMod P, ∏ _i : Fin (s + 1), α := by
      simpa using hα_sum
    rw [hconst, ← Finset.sum_sub_distrib]
    have hpt : ∀ x : ZMod P,
        (∑ d : ZMod P, ∏ i : Fin (s + 1), e (x + (i.val : ZMod P) * d)) -
          (∑ d : ZMod P, ∏ _i : Fin (s + 1), α) =
        ∑ m : Fin (s + 1), ∑ d : ZMod P,
          f (x + (m.val : ZMod P) * d) *
            ∏ j : Fin s, g_slot m j (x + ((m.succAbove j).val : ZMod P) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      have hxd : ∀ d : ZMod P,
          (∏ i : Fin (s + 1), e (x + (i.val : ZMod P) * d)) - (∏ _i : Fin (s + 1), α) =
          ∑ m : Fin (s + 1),
            f (x + (m.val : ZMod P) * d) *
              ∏ j : Fin s, g_slot m j (x + ((m.succAbove j).val : ZMod P) * d) := by
        intro d
        rw [OMA.Proof_Erdos142_GenVN.telescope_fin
          (fun i : Fin (s + 1) => e (x + (i.val : ZMod P) * d)) (fun _ => α)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fin.prod_univ_succAbove _ m]
        simp only [lt_self_iff_false, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : m.succAbove j ≠ m := Fin.succAbove_ne m j
        dsimp only [g_slot]
        simp only [hne, ↓reduceIte]
      simp_rw [hxd]
      exact Finset.sum_comm
    simp_rw [hpt]
    exact Finset.sum_comm
  have hT_bound : ∀ m : Fin (s + 1),
      (T m) ^ (2 ^ s) ≤ (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f := by
    intro m
    let c : Fin s → ZMod P := fun j => ((m.succAbove j).val : ZMod P)
    have hval_inj : ∀ i j : Fin (s + 1), (i.val : ZMod P) = (j.val : ZMod P) → i = j := by
      intro i j hij
      have h1 := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hkP),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hkP)] at h1
      exact Fin.ext h1
    have hne : ∀ j : Fin s, c j ≠ (m.val : ZMod P) := fun j h =>
      Fin.succAbove_ne m j (hval_inj (m.succAbove j) m h)
    have hinj : Function.Injective c := fun i j hij =>
      Fin.succAbove_right_injective (hval_inj _ _ hij)
    exact OMA.Proof_Erdos142_GenVN.linear_form_bound s hs1 f (m.val : ZMod P) c (g_slot m)
      hne hinj (hg_bd m)
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (s + 1)))
    (fun m => |T m|) ⟨0, Finset.mem_univ 0⟩
  have hsum_le : |∑ m : Fin (s + 1), T m| ≤ ((s + 1 : ℕ) : ℝ) * |T m₀| := by
    calc
      |∑ m : Fin (s + 1), T m| ≤ ∑ m : Fin (s + 1), |T m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (s + 1), |T m₀| := Finset.sum_le_sum fun m _ => hm₀ m (Finset.mem_univ m)
      _ = ((s + 1 : ℕ) : ℝ) * |T m₀| := by simp
  have heven : Even (2 ^ s) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    exact ⟨2 ^ r, by rw [pow_succ]; ring⟩
  have habs_pow : |T m₀| ^ (2 ^ s) = (T m₀) ^ (2 ^ s) := heven.pow_abs (T m₀)
  have hdiff_eq :
      (((Finset.univ.filter (fun p : ZMod P × ZMod P =>
        ∀ i < s + 1, p.1 + (i : ZMod P) * p.2 ∈ A)).card : ℝ) / (P : ℝ) ^ 2) - α ^ (s + 1) =
      (∑ m : Fin (s + 1), T m) / (P : ℝ) ^ 2 := by
    rw [← htele, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp_pos.ne')]
  have hsub_s : s + 1 - 1 = s := Nat.add_sub_cancel s 1
  rw [hsub_s]
  change |(((Finset.univ.filter (fun p : ZMod P × ZMod P =>
      ∀ i < s + 1, p.1 + (i : ZMod P) * p.2 ∈ A)).card : ℝ) / (P : ℝ) ^ 2) - α ^ (s + 1)| ^ (2 ^ s) ≤
    (((s + 1 : ℕ) : ℝ) ^ (2 ^ s) / (P : ℝ) ^ (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f
  rw [hdiff_eq, abs_div, abs_of_pos (pow_pos hp_pos 2), div_pow]
  have hpow_le : |∑ m : Fin (s + 1), T m| ^ (2 ^ s) ≤
      ((s + 1 : ℕ) : ℝ) ^ (2 ^ s) * ((P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f) := by
    calc
      |∑ m : Fin (s + 1), T m| ^ (2 ^ s) ≤ (((s + 1 : ℕ) : ℝ) * |T m₀|) ^ (2 ^ s) :=
        pow_le_pow_left₀ (abs_nonneg _) hsum_le (2 ^ s)
      _ = ((s + 1 : ℕ) : ℝ) ^ (2 ^ s) * |T m₀| ^ (2 ^ s) := mul_pow _ _ _
      _ = ((s + 1 : ℕ) : ℝ) ^ (2 ^ s) * (T m₀) ^ (2 ^ s) := by rw [habs_pow]
      _ ≤ ((s + 1 : ℕ) : ℝ) ^ (2 ^ s) *
            ((P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f) :=
        mul_le_mul_of_nonneg_left (hT_bound m₀) (pow_nonneg (Nat.cast_nonneg _) _)
  have hdenom_pos : (0 : ℝ) < ((P : ℝ) ^ 2) ^ (2 ^ s) := pow_pos (pow_pos hp_pos 2) _
  have hsplit_p : ((P : ℝ) ^ 2) ^ (2 ^ s) = (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * (P : ℝ) ^ (s + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hlt : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  calc
    |∑ m : Fin (s + 1), T m| ^ (2 ^ s) / ((P : ℝ) ^ 2) ^ (2 ^ s)
        ≤ (((s + 1 : ℕ) : ℝ) ^ (2 ^ s) *
            ((P : ℝ) ^ (2 * 2 ^ s - (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f)) /
          ((P : ℝ) ^ 2) ^ (2 ^ s) := div_le_div_of_nonneg_right hpow_le hdenom_pos.le
    _ = (((s + 1 : ℕ) : ℝ) ^ (2 ^ s) / (P : ℝ) ^ (s + 1)) * OMA.Proof_Erdos142_GenVN.gowersCube s f := by
        rw [hsplit_p]
        have hp1 : (P : ℝ) ^ (2 * 2 ^ s - (s + 1)) ≠ 0 := pow_ne_zero _ hp_pos.ne'
        have hp2 : (P : ℝ) ^ (s + 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
        field_simp [hp1, hp2]
