import OMAStatements.S_oeis_a275527
import Mathlib

/-!
Burnside's lemma for the group `G = ℤ/n × ℤ/2` acting by `(k, c) · σ = rev^c ∘ σ ∘ (· + k)`. The classes
of the statement are the orbits (`equivalent_iff`, `card_classes`).

Fixed points (`fix_card`): a rotation `k ≠ 0` fixes nothing, the identity fixes all `n!` permutations,
and `rev ∘ σ ∘ (· + k) = σ` forces `σ (i + 2k) = σ i`, hence `2k = 0`. For `k = 0` it would make every
value a fixed point of `rev`, which is impossible for `n ≥ 2`. So complements fix something only when
`n = 2m` and `k = m`. Then the fixed permutations are those conjugating the rotation `A = (· + m)` to
`rev`. Both are fixed-point-free involutions, hence conjugate, and the fixed set is a coset of the
centralizer of `A`, which has `2^m m!` elements (`Equiv.Perm.nat_card_centralizer`). Burnside then gives
`2n · a(n) = n! + [n even] 2^m m!`, which is the stated formula.
-/

namespace OMA.P275527

open Equiv Finset

variable {n : ℕ} [NeZero n]

/-- The complement factor `rev^c`. -/
def cpl (c : ZMod 2) : Perm (Fin n) := if c = 1 then Fin.revPerm else 1

omit [NeZero n] in
lemma rev_mul_rev : (Fin.revPerm : Perm (Fin n)) * Fin.revPerm = 1 := by
  ext i; simp

omit [NeZero n] in
lemma cpl_add (c d : ZMod 2) : (cpl (c + d) : Perm (Fin n)) = cpl c * cpl d := by
  fin_cases c <;> fin_cases d <;> simp [cpl, rev_mul_rev] <;> rfl

instance act : AddAction (Fin n × ZMod 2) (Perm (Fin n)) where
  vadd g σ := cpl g.2 * σ * Equiv.addRight g.1
  zero_vadd σ := by
    show cpl 0 * σ * Equiv.addRight 0 = σ
    ext i; simp [cpl]
  add_vadd g h σ := by
    show cpl (g.2 + h.2) * σ * Equiv.addRight (g.1 + h.1) =
      cpl g.2 * (cpl h.2 * σ * Equiv.addRight h.1) * Equiv.addRight g.1
    rw [cpl_add]; ext i; simp [mul_assoc, add_comm g.1]

lemma act_apply (g : Fin n × ZMod 2) (σ : Perm (Fin n)) (i : Fin n) :
    (g +ᵥ σ) i = cpl g.2 (σ (i + g.1)) := rfl

lemma equivalent_iff (σ τ : Perm (Fin n)) :
    OMA.S_oeis_a275527.Equivalent σ τ ↔ τ ∈ AddAction.orbit (Fin n × ZMod 2) σ := by
  rw [AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, c, h⟩
    refine ⟨(k, if c then 1 else 0), ?_⟩
    ext i
    rw [act_apply, h i]
    cases c <;> simp [cpl]
  · rintro ⟨g, rfl⟩
    refine ⟨g.1, decide (g.2 = 1), fun i => ?_⟩
    rw [act_apply]
    by_cases h : g.2 = 1 <;> simp [cpl, h]

open Classical in
lemma card_classes : OMA.S_oeis_a275527.a n =
    Fintype.card (Quotient (AddAction.orbitRel (Fin n × ZMod 2) (Perm (Fin n)))) := by
  let f : Perm (Fin n) → Finset (Perm (Fin n)) :=
    fun σ => Finset.univ.filter (fun τ => OMA.S_oeis_a275527.Equivalent σ τ)
  have hmem : ∀ σ τ, τ ∈ f σ ↔ τ ∈ AddAction.orbit (Fin n × ZMod 2) σ := by
    intro σ τ; simp [f, equivalent_iff]
  have key : ∀ σ σ', f σ = f σ' ↔ (AddAction.orbitRel (Fin n × ZMod 2) (Perm (Fin n))) σ σ' := by
    intro σ σ'
    rw [AddAction.orbitRel_apply]
    constructor
    · intro h
      have h1 : σ' ∈ f σ' := (hmem σ' σ').mpr (AddAction.mem_orbit_self σ')
      rw [← h, hmem] at h1
      exact AddAction.mem_orbit_symm.mp h1
    · intro h
      ext τ
      rw [hmem, hmem, AddAction.orbit_eq_iff.mpr h]
  let L : Quotient (AddAction.orbitRel (Fin n × ZMod 2) (Perm (Fin n))) → Finset (Perm (Fin n)) :=
    Quotient.lift f (fun a b h => (key a b).mpr h)
  have hL : Function.Injective L := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound ((key a b).mp hxy)
  have himg : Finset.univ.image f = Finset.univ.image L := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩; exact ⟨⟦σ⟧, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | h a => exact ⟨a, rfl⟩
  show (Finset.univ.image f).card = _
  rw [himg, Finset.card_image_of_injective _ hL, Finset.card_univ]

lemma fix_rot_iff (k : Fin n) (σ : Perm (Fin n)) : ((k, (0 : ZMod 2)) +ᵥ σ = σ) ↔ k = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun τ : Perm (Fin n) => τ 0) h
    simp only [act_apply, cpl, zero_ne_one, if_false, Perm.one_apply, zero_add] at h0
    exact σ.injective h0
  · rintro rfl
    ext i; simp [act_apply, cpl]

lemma fix_rev_apply {k : Fin n} {σ : Perm (Fin n)} (h : (k, (1 : ZMod 2)) +ᵥ σ = σ) (i : Fin n) :
    Fin.rev (σ (i + k)) = σ i := by
  have := congrArg (fun τ : Perm (Fin n) => τ i) h
  simpa [act_apply, cpl] using this

lemma fix_rev_two {k : Fin n} {σ : Perm (Fin n)} (h : (k, (1 : ZMod 2)) +ᵥ σ = σ) : k + k = 0 := by
  have a := fix_rev_apply h (0 + k)
  have b := fix_rev_apply h 0
  have h2 : σ (0 + k + k) = σ 0 := by
    rw [← b, ← a, Fin.rev_rev]
  have := σ.injective h2
  rwa [zero_add] at this

lemma fix_rev_ne_zero (hn : 1 < n) {σ : Perm (Fin n)} (h : ((0 : Fin n), (1 : ZMod 2)) +ᵥ σ = σ) :
    False := by
  have hv : ∀ i, 2 * (σ i).val + 1 = n := by
    intro i
    have := fix_rev_apply h i
    rw [add_zero] at this
    have := congrArg Fin.val this
    rw [Fin.val_rev] at this
    have := (σ i).isLt
    omega
  have h01 : (σ ⟨0, by omega⟩).val = (σ ⟨1, hn⟩).val := by
    have := hv ⟨0, by omega⟩; have := hv ⟨1, hn⟩; omega
  have := σ.injective (Fin.ext h01)
  simp [Fin.ext_iff] at this

/-- A fixed-point-free involution of `Fin (2m)` has cycle type `2^m`. -/
lemma cycleType_fpf {m : ℕ} (hnm : n = 2 * m) (P : Perm (Fin n)) (h2 : P ^ 2 = 1)
    (hfix : ∀ i, P i ≠ i) : P.cycleType = Multiset.replicate m 2 := by
  have hP1 : P ≠ 1 := by
    intro h; exact hfix 0 (by rw [h]; rfl)
  have hord : orderOf P = 2 := orderOf_eq_prime h2 hP1
  obtain ⟨j, hj⟩ := Perm.cycleType_prime_order (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hj
  have hsupp : P.support = Finset.univ := by
    ext i; simp [Perm.mem_support, hfix i]
  have hsum := Perm.sum_cycleType P
  rw [hsupp, Finset.card_univ, Fintype.card_fin, hj, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [hj, show j + 1 = m by omega]

lemma card_centralizer_fpf {m : ℕ} (hm : 0 < m) (hnm : n = 2 * m) (P : Perm (Fin n))
    (h2 : P ^ 2 = 1) (hfix : ∀ i, P i ≠ i) :
    Nat.card (Subgroup.centralizer {P}) = 2 ^ m * m.factorial := by
  rw [Perm.nat_card_centralizer, cycleType_fpf hnm P h2 hfix, Multiset.sum_replicate,
    Multiset.prod_replicate, Fintype.card_fin, smul_eq_mul]
  have ht : (Multiset.replicate m 2).toFinset = {2} := by
    ext x; simp [hm.ne']
  rw [ht, Finset.prod_singleton, Multiset.count_replicate_self, hnm,
    show 2 * m - m * 2 = 0 by omega, Nat.factorial_zero, one_mul]

omit [NeZero n] in
open Classical in
lemma card_conj_set (A B : Perm (Fin n)) (hc : IsConj A B) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => σ * A * σ⁻¹ = B)).card =
      Nat.card (Subgroup.centralizer ({A} : Set (Perm (Fin n)))) := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hc
  have fwd : ∀ σ : Perm (Fin n), σ * A * σ⁻¹ = B → A * (τ⁻¹ * σ) = (τ⁻¹ * σ) * A := by
    intro σ h
    have e1 : τ⁻¹ * σ * A = τ⁻¹ * (σ * A * σ⁻¹) * σ := by group
    have e2 : A * (τ⁻¹ * σ) = τ⁻¹ * (τ * A * τ⁻¹) * σ := by group
    rw [e2, e1, h, hτ]
  have bwd : ∀ x : Perm (Fin n), A * x = x * A → (τ * x) * A * (τ * x)⁻¹ = B := by
    intro x hx
    have e1 : τ * x * A * (τ * x)⁻¹ = τ * (x * A) * x⁻¹ * τ⁻¹ := by group
    have e2 : τ * (A * x) * x⁻¹ * τ⁻¹ = τ * A * τ⁻¹ := by group
    rw [e1, ← hx, e2, hτ]
  have e : {σ : Perm (Fin n) // σ * A * σ⁻¹ = B} ≃
      Subgroup.centralizer ({A} : Set (Perm (Fin n))) :=
    { toFun := fun σ => ⟨τ⁻¹ * σ.1, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have := fwd σ.1 σ.2
        first | exact this | exact this.symm⟩
      invFun := fun x => ⟨τ * x.1, by
        apply bwd
        have := Subgroup.mem_centralizer_singleton_iff.mp x.2
        first | exact this | exact this.symm⟩
      left_inv := fun σ => by ext1; simp
      right_inv := fun x => by ext1; simp }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma rot_sq {m : ℕ} (hnm : n = 2 * m) (k : Fin n) (hk : k.val = m) :
    (Equiv.addRight k : Perm (Fin n)) ^ 2 = 1 := by
  have hkk : k + k = 0 := by
    apply Fin.ext; rw [Fin.val_add, hk, Fin.val_zero, hnm, ← two_mul, Nat.mod_self]
  ext i; simp [pow_two, add_assoc, hkk]

lemma rot_fpf {m : ℕ} (hm : 0 < m) (k : Fin n) (hk : k.val = m) (i : Fin n) :
    (Equiv.addRight k : Perm (Fin n)) i ≠ i := by
  intro h
  rw [Equiv.coe_addRight, add_eq_left] at h
  rw [h, Fin.val_zero] at hk; omega

omit [NeZero n] in
lemma rev_sq : (Fin.revPerm : Perm (Fin n)) ^ 2 = 1 := by
  rw [pow_two, rev_mul_rev]

omit [NeZero n] in
lemma rev_fpf {m : ℕ} (hnm : n = 2 * m) (i : Fin n) : (Fin.revPerm : Perm (Fin n)) i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.revPerm_apply, Fin.val_rev] at this
  have := i.isLt
  omega

lemma fix_rev_iff (k : Fin n) (σ : Perm (Fin n)) :
    ((k, (1 : ZMod 2)) +ᵥ σ = σ) ↔ σ * Equiv.addRight k * σ⁻¹ = Fin.revPerm := by
  show cpl 1 * σ * Equiv.addRight k = σ ↔ _
  rw [show (cpl 1 : Perm (Fin n)) = Fin.revPerm from if_pos rfl]
  constructor
  · intro h
    calc σ * Equiv.addRight k * σ⁻¹
        = Fin.revPerm * (Fin.revPerm * σ * Equiv.addRight k) * σ⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, rev_mul_rev, one_mul]
      _ = Fin.revPerm := by rw [h, mul_inv_cancel_right]
  · intro h
    calc Fin.revPerm * σ * Equiv.addRight k
        = Fin.revPerm * (σ * Equiv.addRight k * σ⁻¹) * σ := by
          simp [mul_assoc]
      _ = σ := by rw [h, rev_mul_rev, one_mul]

open Classical in
lemma fix_rev_card (hn : 1 < n) (k : Fin n) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => (k, (1 : ZMod 2)) +ᵥ σ = σ)).card =
      if 2 * k.val = n then 2 ^ (n / 2) * (n / 2).factorial else 0 := by
  split_ifs with hk
  · obtain ⟨m, hnm⟩ : ∃ m, n = 2 * m := ⟨k.val, hk.symm⟩
    have hkm : k.val = m := by omega
    have hm : 0 < m := by omega
    have hconj : IsConj (Equiv.addRight k : Perm (Fin n)) Fin.revPerm := by
      rw [Perm.isConj_iff_cycleType_eq,
        cycleType_fpf hnm _ (rot_sq hnm k hkm) (rot_fpf hm k hkm),
        cycleType_fpf hnm _ rev_sq (rev_fpf hnm)]
    have := card_conj_set _ _ hconj
    rw [card_centralizer_fpf hm hnm _ (rot_sq hnm k hkm) (rot_fpf hm k hkm)] at this
    rw [show n / 2 = m by omega, ← this]
    congr 1; ext σ; simp [fix_rev_iff]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    have hkk := fix_rev_two hσ
    have hv := congrArg Fin.val hkk
    rw [Fin.val_add, Fin.val_zero] at hv
    have hlt := k.isLt
    have hk0 : k.val = 0 := by
      rcases Nat.lt_or_ge (k.val + k.val) n with h | h
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · have : (k.val + k.val) % n = k.val + k.val - n := by
          rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
        omega
    have : k = 0 := Fin.ext (by rw [hk0, Fin.val_zero])
    subst this
    exact fix_rev_ne_zero hn hσ

open Classical in
lemma fix_rot_card (k : Fin n) :
    (Finset.univ.filter (fun σ : Perm (Fin n) => (k, (0 : ZMod 2)) +ᵥ σ = σ)).card =
      if k = 0 then n.factorial else 0 := by
  split_ifs with hk
  · rw [Finset.filter_true_of_mem (fun σ _ => (fix_rot_iff k σ).mpr hk), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h; exact hk ((fix_rot_iff k σ).mp h)

open Classical in
lemma burnside_count (hn : 1 < n) :
    Fintype.card (Quotient (AddAction.orbitRel (Fin n × ZMod 2) (Perm (Fin n)))) * (n * 2) =
      n.factorial + (if Even n then 2 ^ (n / 2) * (n / 2).factorial else 0) := by
  have hb := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin n × ZMod 2)
    (Perm (Fin n))
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hb
  rw [← hb]
  have hfix : ∀ g : Fin n × ZMod 2, Fintype.card (AddAction.fixedBy (Perm (Fin n)) g) =
      (Finset.univ.filter fun σ : Perm (Fin n) => g +ᵥ σ = σ).card := by
    intro g
    rw [← Set.toFinset_card]
    congr 1; ext σ; simp [AddAction.mem_fixedBy]
  simp only [hfix]
  rw [Fintype.sum_prod_type]
  have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  simp only [h01, Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide), fix_rot_card,
    fix_rev_card hn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have hk : ∀ k : Fin n, (2 * k.val = n) ↔ k = ⟨m, by omega⟩ := by
      intro k; rw [Fin.ext_iff]; simp only; omega
    simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro h; exact he ⟨k.val, by omega⟩

end OMA.P275527

open OMA.P275527 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a275527.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hb := burnside_count (n := n) hn
  rw [← card_classes] at hb
  constructor
  · intro ho
    rw [if_neg (Nat.not_even_iff_odd.mpr ho), add_zero] at hb
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.factorial_succ] at hb
    rw [Nat.add_sub_cancel]
    have h2 : OMA.S_oeis_a275527.a (j + 1) * 2 = j.factorial := by
      have e : OMA.S_oeis_a275527.a (j + 1) * ((j + 1) * 2) =
          (j + 1) * (OMA.S_oeis_a275527.a (j + 1) * 2) := by ring
      rw [e] at hb
      exact Nat.eq_of_mul_eq_mul_left (by omega) hb
    rw [← h2, Nat.mul_div_cancel _ (by norm_num)]
  · intro he
    rw [if_pos he] at hb
    obtain ⟨m, hm⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hn2 : n - 2 = 2 * j := by omega
    have hn1 : n - 1 = 2 * j + 1 := by omega
    have hnd : n / 2 = j + 1 := by omega
    rw [hnd] at hb
    rw [hn2, hn1, Nat.doubleFactorial_two_mul]
    have hfac : n.factorial = 2 ^ (j + 1) * (j + 1).factorial * (2 * j + 1)‼ := by
      rw [show n = 2 * j + 1 + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Nat.doubleFactorial_two_mul]
    rw [hfac] at hb
    have key : OMA.S_oeis_a275527.a n * 2 = 2 ^ j * j.factorial * (1 + (2 * j + 1)‼) := by
      have e : OMA.S_oeis_a275527.a n * (n * 2) = n * (OMA.S_oeis_a275527.a n * 2) := by ring
      have e2 : 2 ^ (j + 1) * (j + 1).factorial * (2 * j + 1)‼ + 2 ^ (j + 1) * (j + 1).factorial =
          n * (2 ^ j * j.factorial * (1 + (2 * j + 1)‼)) := by
        rw [show n = 2 * (j + 1) by omega, Nat.factorial_succ, pow_succ]; ring
      rw [e, e2] at hb
      exact Nat.eq_of_mul_eq_mul_left (by omega) hb
    rw [← key, Nat.mul_div_cancel _ (by norm_num)]
