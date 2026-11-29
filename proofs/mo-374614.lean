import OMAStatements.S_mo_374614
import Mathlib

/-!
Disproof. Suppose f : T → GL(9,3) is an injective homomorphism whose image S is closed under
(A, B) ↦ A + B − I, and let V = {v | 1 + v ∈ S}. Then V is closed under addition (1 + u + v =
(1 + u) + (1 + v) − 1) and, since S is closed under products and 3 = 0, under multiplication.
Take t = (147)(258)(369)·(123), a 9-cycle in T, and a = f(t) − 1. As 3 = 0,
(1 + a)³ = 1 + a³, so a⁹ = 0 (t has order 9) and a³ ≠ 0 (t³ ≠ 1). The 27 matrices
i a + j a² + k a³ (i, j, k ∈ 𝔽₃) lie in V and are pairwise distinct (a is nilpotent with a³ ≠ 0),
so they give 27 distinct elements of T whose images commute with f(t); by injectivity these
commute with t. But a permutation commuting with a 9-cycle is determined by its value at 0,
so there are at most 9 of them.
-/

namespace OMA.Helpers_mo_374614

open Equiv OMA.S_mo_374614

/-- The 9-cycle (147)(258)(369)·(123), relabelled to points 0, …, 8. -/
def tt : Perm (Fin 9) := (c[0, 3, 6] * c[1, 4, 7] * c[2, 5, 8]) * c[0, 1, 2]

theorem tt_mem : tt ∈ T := by
  unfold tt T
  refine mul_mem (Subgroup.subset_closure ?_) (Subgroup.subset_closure ?_) <;> simp

theorem tt_pow9 : tt ^ 9 = 1 := by decide +kernel

theorem tt_pow3 : tt ^ 3 ≠ 1 := by decide +kernel

theorem tt_cover : ∀ x : Fin 9, ∃ k : Fin 9, (tt ^ (k : ℕ)) 0 = x := by decide +kernel

theorem perm_det (p q : Perm (Fin 9)) (hp : p * tt = tt * p) (hq : q * tt = tt * q)
    (h0 : p 0 = q 0) : p = q := by
  ext x
  obtain ⟨k, hk⟩ := tt_cover x
  have hpk : p * tt ^ (k : ℕ) = tt ^ (k : ℕ) * p := (Commute.pow_right hp (k : ℕ)).eq
  have hqk : q * tt ^ (k : ℕ) = tt ^ (k : ℕ) * q := (Commute.pow_right hq (k : ℕ)).eq
  rw [← hk]
  have e1 : p ((tt ^ (k : ℕ)) 0) = (tt ^ (k : ℕ)) (p 0) := by
    rw [← Perm.mul_apply, hpk, Perm.mul_apply]
  have e2 : q ((tt ^ (k : ℕ)) 0) = (tt ^ (k : ℕ)) (q 0) := by
    rw [← Perm.mul_apply, hqk, Perm.mul_apply]
  rw [e1, e2, h0]

theorem three_nsmul (a : Mat) : (3 : ℕ) • a = 0 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]

theorem cube (a : Mat) : (1 + a) ^ 3 = 1 + a ^ 3 := by
  have h : (1 + a) ^ 3 = 1 + a ^ 3 + (3 : ℕ) • (a + a ^ 2) := by noncomm_ring
  rw [h, three_nsmul, add_zero]

theorem pow_nine (a : Mat) : (1 + a) ^ 9 = 1 + a ^ 9 := by
  calc (1 + a) ^ 9 = ((1 + a) ^ 3) ^ 3 := by rw [← pow_mul]
    _ = (1 + a ^ 3) ^ 3 := by rw [cube]
    _ = 1 + (a ^ 3) ^ 3 := cube _
    _ = 1 + a ^ 9 := by rw [← pow_mul]

theorem indep (a : Mat) (h9 : a ^ 9 = 0) (h3 : a ^ 3 ≠ 0) (i j k : ZMod 3)
    (h : i • a + j • a ^ 2 + k • a ^ 3 = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  have hs : ∀ s : ℕ, i • a ^ (1 + s) + j • a ^ (2 + s) + k • a ^ (3 + s) = 0 := by
    intro s
    have := congrArg (· * a ^ s) h
    simp only [add_mul, smul_mul_assoc, zero_mul] at this
    rw [pow_add, pow_add, pow_add, pow_one]
    exact this
  have h10 : a ^ 10 = 0 := pow_eq_zero_of_le (by norm_num) h9
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      refine ⟨rfl, rfl, ?_⟩
      by_contra hk
      apply h3
      have h' : k • a ^ 3 = 0 := by simpa using h
      have := congrArg (k⁻¹ • ·) h'
      simpa [smul_smul, inv_mul_cancel₀ hk] using this
    · exfalso
      have key : ∀ s : ℕ, a ^ (3 + s) = 0 → a ^ (2 + s) = 0 := by
        intro s hz
        have e := hs s
        rw [hz, smul_zero, add_zero, zero_smul, zero_add] at e
        have := congrArg (j⁻¹ • ·) e
        simpa [smul_smul, inv_mul_cancel₀ hj] using this
      have e8 := key 6 h9
      have e7 := key 5 e8
      have e6 := key 4 e7
      have e5 := key 3 e6
      have e4 := key 2 e5
      have e3 := key 1 e4
      exact h3 e3
  · exfalso
    have key : ∀ s : ℕ, a ^ (2 + s) = 0 → a ^ (3 + s) = 0 → a ^ (1 + s) = 0 := by
      intro s hz2 hz3
      have e := hs s
      rw [hz2, hz3, smul_zero, smul_zero, add_zero, add_zero] at e
      have := congrArg (i⁻¹ • ·) e
      simpa [smul_smul, inv_mul_cancel₀ hi] using this
    have e8 := key 7 h9 h10
    have e7 := key 6 e8 h9
    have e6 := key 5 e7 e8
    have e5 := key 4 e6 e7
    have e4 := key 3 e5 e6
    have e3 := key 2 e4 e5
    exact h3 e3

/-- The combination `i a + j a² + k a³`. -/
def comb (a : Mat) (p : ZMod 3 × ZMod 3 × ZMod 3) : Mat :=
  p.1 • a + p.2.1 • a ^ 2 + p.2.2 • a ^ 3

theorem comb_sub (a : Mat) (p q : ZMod 3 × ZMod 3 × ZMod 3) :
    comb a p - comb a q = comb a (p - q) := by
  simp only [comb, Prod.fst_sub, Prod.snd_sub, sub_smul]
  abel

theorem comb_commute (a : Mat) (p : ZMod 3 × ZMod 3 × ZMod 3) : Commute (comb a p) a := by
  unfold comb
  refine ((((Commute.refl a).smul_left _).add_left
    (((Commute.refl a).pow_left 2).smul_left _)).add_left
    (((Commute.refl a).pow_left 3).smul_left _))

end OMA.Helpers_mo_374614

open Equiv OMA.Helpers_mo_374614 OMA.S_mo_374614 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374614.main) := by
  rintro ⟨f, hf, hcl⟩
  -- `V` membership: `1 + v` is the matrix of some `f g`.
  let InV : Mat → Prop := fun v => ∃ g : T, ((f g : GL (Fin 9) (ZMod 3)) : Mat) = 1 + v
  have h0 : InV 0 := ⟨1, by simp⟩
  have hadd : ∀ u v, InV u → InV v → InV (u + v) := by
    rintro u v ⟨g, hg⟩ ⟨h, hh⟩
    obtain ⟨C, ⟨k, rfl⟩, hC⟩ := hcl (f g) ⟨g, rfl⟩ (f h) ⟨h, rfl⟩
    refine ⟨k, ?_⟩
    rw [hC, hg, hh]
    abel
  have hnsmul : ∀ (n : ℕ) u, InV u → InV (n • u) := by
    intro n u hu
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul]; exact hadd _ _ ih hu
  have hsmul : ∀ (c : ZMod 3) u, InV u → InV (c • u) := by
    intro c u hu
    have : c • u = c.val • u := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
    rw [this]
    exact hnsmul _ _ hu
  have hmul : ∀ u v, InV u → InV v → InV (u * v) := by
    intro u v hu hv
    obtain ⟨g, hg⟩ := hu
    obtain ⟨h, hh⟩ := hv
    have h1 : InV (u + v + u * v) := ⟨g * h, by
      rw [map_mul, Units.val_mul, hg, hh]; noncomm_ring⟩
    have h2 : InV (u + v + u * v + (2 : ℕ) • u + (2 : ℕ) • v) :=
      hadd _ _ (hadd _ _ h1 (hnsmul 2 u ⟨g, hg⟩)) (hnsmul 2 v ⟨h, hh⟩)
    have e : u + v + u * v + (2 : ℕ) • u + (2 : ℕ) • v = u * v + (3 : ℕ) • u + (3 : ℕ) • v := by
      abel
    rw [e, three_nsmul, three_nsmul, add_zero, add_zero] at h2
    exact h2
  -- the element `t`
  set g0 : T := ⟨tt, tt_mem⟩ with hg0
  set a : Mat := ((f g0 : GL (Fin 9) (ZMod 3)) : Mat) - 1 with ha
  have hfa : ((f g0 : GL (Fin 9) (ZMod 3)) : Mat) = 1 + a := by rw [ha]; abel
  have haV : InV a := ⟨g0, hfa⟩
  have hpowf : ∀ n : ℕ, ((f (g0 ^ n) : GL (Fin 9) (ZMod 3)) : Mat) = (1 + a) ^ n := by
    intro n
    rw [map_pow, Units.val_pow_eq_pow_val, hfa]
  have h9 : a ^ 9 = 0 := by
    have e1 : g0 ^ 9 = 1 := Subtype.ext (by simpa using tt_pow9)
    have := hpowf 9
    rw [e1, map_one, Units.val_one, pow_nine] at this
    have := congrArg (· - 1) this
    simpa using this.symm
  have h3 : a ^ 3 ≠ 0 := by
    intro hz
    have := hpowf 3
    rw [cube, hz, add_zero] at this
    have e : f (g0 ^ 3) = f 1 := by
      apply Units.ext
      rw [this, map_one, Units.val_one]
    have e2 := congrArg Subtype.val (hf e)
    simp only [hg0, SubmonoidClass.coe_pow, OneMemClass.coe_one] at e2
    exact tt_pow3 e2
  have hcombV : ∀ p, InV (comb a p) := by
    intro p
    have ha2 : InV (a ^ 2) := by rw [pow_two]; exact hmul _ _ haV haV
    have ha3 : InV (a ^ 3) := by rw [pow_succ]; exact hmul _ _ ha2 haV
    exact hadd _ _ (hadd _ _ (hsmul _ _ haV) (hsmul _ _ ha2)) (hsmul _ _ ha3)
  choose G hG using hcombV
  have hcomm : ∀ p, (G p : Perm (Fin 9)) * tt = tt * (G p : Perm (Fin 9)) := by
    intro p
    have hc : ((f (G p * g0) : GL (Fin 9) (ZMod 3)) : Mat) =
        ((f (g0 * G p) : GL (Fin 9) (ZMod 3)) : Mat) := by
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hG, hfa]
      have h1 : Commute (1 : Mat) (1 + a) := Commute.one_left _
      have h2 : Commute (comb a p) (1 + a) := (Commute.one_right _).add_right (comb_commute a p)
      exact (h1.add_left h2).eq
    have e := congrArg Subtype.val (hf (Units.ext hc))
    simpa [hg0] using e
  let F : ZMod 3 × ZMod 3 × ZMod 3 → Fin 9 := fun p => (G p : Perm (Fin 9)) 0
  have hFinj : Function.Injective F := by
    intro p q hpq
    have hGeq : G p = G q := Subtype.ext (perm_det _ _ (hcomm p) (hcomm q) hpq)
    have hpq' : comb a p = comb a q := by
      have e1 := hG p
      rw [hGeq, hG q] at e1
      exact (add_left_cancel e1).symm
    have hz : comb a (p - q) = 0 := by rw [← comb_sub, hpq', sub_self]
    obtain ⟨e1, e2, e3⟩ := indep a h9 h3 _ _ _ hz
    rw [← sub_eq_zero]
    exact Prod.ext e1 (Prod.ext e2 e3)
  have hcard := Fintype.card_le_of_injective F hFinj
  simp at hcard
