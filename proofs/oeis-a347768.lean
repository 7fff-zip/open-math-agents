import OMAStatements.S_oeis_a347768

-- Problem: A347768 2 per(|j-k+1|) = 1 mod p: circulant signs, p-group fixed points and Fermat
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a347768.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A347768

def weight {p : ℕ} (d : ZMod p) : ZMod p :=
  (-1) ^ d.val * (d + 1)

theorem signed_entry {p : ℕ} [NeZero p] (ho : Odd p) (j k : ZMod p) :
    weight (j-k) = (-1 : ZMod p)^j.val * (-1)^k.val *
      ((|(j.val : ℤ) - k.val + 1| : ℤ) : ZMod p) := by
  rw [weight, ← pow_add]
  by_cases h : k.val ≤ j.val
  · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ j.val - (k.val : ℤ) + 1),
        ZMod.val_sub h]
    rw [show j.val + k.val = (j.val - k.val) + 2*k.val by omega,
      pow_add, pow_mul]
    simp
  · have hk := k.val_lt
    have hj := j.val_lt
    have ht : k.val ≤ p + j.val := by omega
    have he : ((p + j.val - k.val : ℕ) : ZMod p) = j-k := by
      simp [Nat.cast_sub ht]
    have hv : (j-k).val = p+j.val-k.val := by
      rw [← he, ZMod.val_natCast_of_lt (by omega)]
    have hs : (-1 : ZMod p)^(p+j.val-k.val) = -((-1)^(j.val+k.val)) := by
      calc
        _ = (-1 : ZMod p)^((p+j.val-k.val)+2*k.val) := by
          rw [pow_add, pow_mul]
          simp
        _ = (-1 : ZMod p)^p * (-1)^(j.val+k.val) := by
          rw [← pow_add]
          congr 1
          omega
        _ = _ := by rw [ho.neg_one_pow]; ring
    rw [hv, hs, abs_of_nonpos (by omega : (j.val : ℤ) - k.val + 1 ≤ 0)]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring

theorem perm_product {p : ℕ} [NeZero p] (ho : Odd p) (s : Equiv.Perm (ZMod p)) :
    (∏ i : ZMod p, ((|((s i).val : ℤ) - i.val + 1| : ℤ) : ZMod p)) =
    ∏ i : ZMod p, weight (s i - i) := by
  classical
  simp_rw [signed_entry ho]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp s (fun i : ZMod p => (-1 : ZMod p)^i.val), ← Finset.prod_mul_distrib]
  simp_rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem permanent_weight {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) :
    (OMA.S_oeis_a347768.a p : ZMod p) =
      ∑ s : Equiv.Perm (ZMod p), ∏ i : ZMod p, weight (s i-i) := by
  classical
  cases p with
  | zero => exact (Nat.not_prime_zero hp).elim
  | succ n =>
    unfold OMA.S_oeis_a347768.a Matrix.permanent
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    exact perm_product ho s

theorem alternating (m : ℕ) :
    (∑ k ∈ Finset.range (2*m+1), (-1 : ℤ)^k * (k+1)) = (m : ℤ)+1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp [pow_add, pow_mul]
    ring

theorem sum_weight {p : ℕ} [NeZero p] (ho : Odd p) :
    2 * (∑ d : ZMod p, weight d) = (1 : ZMod p) := by
  obtain ⟨m, rfl⟩ := ho
  have h := congrArg (fun z : ℤ => (z : ZMod (2*m+1))) (alternating m)
  push_cast at h
  change 2 * (∑ d : Fin (2*m+1), weight (p := 2*m+1) d) = _
  have hw (d : Fin (2*m+1)) : weight (p := 2*m+1) d =
      (-1 : ZMod (2*m+1))^d.val * ((d.val : ZMod (2*m+1))+1) := by
    exact congrArg (fun t : ZMod (2*m+1) => (-1)^d.val * (t+1))
      (ZMod.natCast_zmod_val (n := 2*m+1) d).symm
  simp_rw [hw]
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [h]
  have hz := ZMod.natCast_self (2*m+1)
  push_cast at hz
  linear_combination hz

def shiftedPerm {p : ℕ} (h : ZMod p) (s : Equiv.Perm (ZMod p)) :
    Equiv.Perm (ZMod p) :=
  ((Equiv.subRight h).trans s).trans (Equiv.addRight h)

def permWeight {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (s : Equiv.Perm (ZMod p)) : ZMod p :=
  ∏ i, f (s i - i)

theorem shifted_weight {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (h : ZMod p) (s : Equiv.Perm (ZMod p)) :
    permWeight f (shiftedPerm h s) = permWeight f s := by
  unfold permWeight
  rw [← (Equiv.subRight h).prod_comp (fun i => f (s i - i))]
  apply Finset.prod_congr rfl
  intro i _
  change f (s (i - h) + h - i) = f (s (i - h) - (i - h))
  congr 1
  abel

theorem translation_weight {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (d : ZMod p) : permWeight f (Equiv.addRight d) = f d := by
  simp [permWeight, ZMod.card]

theorem weight_fiber_card {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (v : ZMod p) :
    Nat.card {s // permWeight f s = v} ≡ Nat.card {d // f d = v} [MOD p] := by
  classical
  let G := Multiplicative (ZMod p)
  let X := {s // permWeight f s = v}
  let : MulAction G X := {
    smul := fun h s => ⟨shiftedPerm h.toAdd s.1, (shifted_weight f h.toAdd s.1).trans s.2⟩
    one_smul := by
      intro s
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change s.1 (i - 0) + 0 = s.1 i
      simp
    mul_smul := by
      intro h k s
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change s.1 (i - (h.toAdd + k.toAdd)) + (h.toAdd + k.toAdd) =
        s.1 (i - h.toAdd - k.toAdd) + k.toAdd + h.toAdd
      rw [sub_add_eq_sub_sub]
      abel }
  have shift_eq (s : MulAction.fixedPoints G X) :
      Equiv.addRight (s.1.1 0) = s.1.1 := by
    apply Equiv.ext
    intro i
    have he := congrArg (fun t : X => t.1 i) (s.2 (Multiplicative.ofAdd i))
    change s.1.1 (i - i) + i = s.1.1 i at he
    simpa [add_comm] using he
  let e : MulAction.fixedPoints G X ≃ {d // f d = v} := {
    toFun := fun s => ⟨s.1.1 0, by
      rw [← translation_weight f (s.1.1 0), shift_eq s]
      exact s.1.2⟩
    invFun := fun d => ⟨⟨Equiv.addRight d.1, (translation_weight f d.1).trans d.2⟩, by
      intro h
      apply Subtype.ext
      apply Equiv.ext
      intro i
      change i - h.toAdd + d.1 + h.toAdd = i + d.1
      abel⟩
    left_inv := fun s => Subtype.ext (Subtype.ext (shift_eq s))
    right_inv := fun d => Subtype.ext (zero_add d.1) }
  have hg : IsPGroup p G := IsPGroup.of_card (n := 1) (by
    simp [G, Nat.card_eq_fintype_card, ZMod.card])
  rw [← Nat.card_congr e]
  exact hg.card_modEq_card_fixedPoints X

theorem orbit_sum {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    (∑ s : Equiv.Perm (ZMod p), ∏ i : ZMod p, f (s i - i)) = ∑ d : ZMod p, f d := by
  classical
  change (∑ s, (fun x : ZMod p => x) (permWeight f s)) = ∑ d, (fun x : ZMod p => x) (f d)
  rw [← Fintype.sum_fiberwise' (permWeight f) (fun x => x),
    ← Fintype.sum_fiberwise' f (fun x => x)]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (weight_fiber_card f v)]

end A347768

theorem OMA.solution : type_of% @OMA.S_oeis_a347768.main := by
  intro p hp htwo
  let _ : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two htwo
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  push_cast
  rw [A347768.permanent_weight hp ho, A347768.orbit_sum, A347768.sum_weight ho]
