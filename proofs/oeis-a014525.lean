import OMAStatements.S_oeis_a014525
import Mathlib
/-! Lean formalization for OEIS A014525, conjecture attributed to Sean A. Irvine. The positive-deck classification was already proved by Binzhou Xia, Junyang Zhang, Zhishuo Zhang and Wenying Zhu, Theorem 1.5, arXiv:2304.01037. Registered statement: @Robertboy18. Formalization: Hermes. -/
open Equiv Equiv.Perm
namespace ShuffleCommutator
/-- A pair of permutations moving exactly one common point gives a three-cycle. -/
theorem comm_three {α : Type*} [Fintype α] [DecidableEq α] (a b : Perm α) (z : α)
    (ha : a z ≠ z) (hb : b z ≠ z) (only : ∀ x, a x ≠ x → b x ≠ x → x=z) :
    (a*b*a⁻¹*b⁻¹).IsThreeCycle := by
  classical
  have fa : b (a z) = a z := by by_contra h; exact ha (only _ (fun e => ha (a.injective e)) h)
  have fb : a (b z) = b z := by by_contra h; exact hb (only _ h (fun e => hb (b.injective e)))
  have distinct : a z ≠ b z := by intro e; rw [← e] at fb; exact ha (a.injective fb)
  apply card_support_eq_three_iff.mp
  have seteq : (a*b*a⁻¹*b⁻¹).support = {z,a z,b z} := by
    ext x
    obtain ⟨u, rfl⟩ := b.surjective x
    obtain ⟨v, rfl⟩ := a.surjective u
    simp only [mem_support, mul_apply, show b⁻¹ (b (a v)) = a v from b.symm_apply_apply _, show a⁻¹ (a v) = v from a.symm_apply_apply _, Finset.mem_insert, Finset.mem_singleton]
    have iA (x y : α) : a x = a y ↔ x=y := a.injective.eq_iff
    have iB (x y : α) : b x = b y ↔ x=y := b.injective.eq_iff
    have aav : a (a v) = a v ↔ a v = v := a.injective.eq_iff
    have bbv : b (b v) = b v ↔ b v = v := b.injective.eq_iff
    have := only (a v); have := only (b v)
    by_cases h1 : v=z <;> by_cases h2 : a v=v <;> by_cases h3 : b v=v <;> grind [Equiv.injective, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [seteq]; simp [distinct, Ne.symm ha, Ne.symm hb]
end ShuffleCommutator


namespace OMA.S_oeis_a014525
-- Shuffle convention bridge for Xia, Zhang, Zhang and Zhu, Theorem 1.5.
def joinRows (n : ℕ) : Fin n × Fin 3 ≃ Fin (3*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 3))
def invShuffle (n : ℕ) (s : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin (3*n)) :=
  (joinRows n).symm.trans ((Equiv.prodComm _ _).trans ((s.prodCongr (Equiv.refl _)).trans finProdFinEquiv))
theorem invShuffle_spec (n) (s) (q : Fin (3*n)) :
    ((invShuffle n s q).val) = (s ⟨q.val % 3, Nat.mod_lt _ (by decide)⟩).val*n + q.val/3 := by
  change q.val/3 + n * _ = _
  rw [Nat.add_comm, Nat.mul_comm n]; rfl
theorem shuffle_iff_inverse (n) (σ : Equiv.Perm (Fin (3*n))) :
    IsShuffle n σ ↔ ∃ s, σ.symm = invShuffle n s := by
  constructor
  · rintro ⟨s,h⟩; exact ⟨s, Equiv.ext fun q => Fin.ext ((h q).trans (invShuffle_spec n s q).symm)⟩
  · rintro ⟨s,h⟩; exact ⟨s, fun q => by rw [h]; exact invShuffle_spec n s q⟩
theorem group_eq_inverse_closure (n) : shuffleGroup n = Subgroup.closure (Set.range (invShuffle n)) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro σ h
    obtain ⟨s,hs⟩ := (shuffle_iff_inverse n σ).mp h
    apply (Subgroup.inv_mem_iff _).mp
    exact Subgroup.subset_closure ⟨s,hs.symm⟩
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨s,rfl⟩
    apply (Subgroup.inv_mem_iff _).mp
    exact Subgroup.subset_closure ((shuffle_iff_inverse n _).mpr ⟨s,rfl⟩)
theorem order_empty : a 0 = 1 := by
  unfold a
  let : Subsingleton (shuffleGroup 0) := ⟨fun x y => Subtype.ext (Equiv.ext fun i => Fin.elim0 i)⟩
  exact Nat.card_unique
def pile (n : ℕ) (s : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin (3*n)) :=
  finProdFinEquiv.symm.trans ((s.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv)
theorem inv_factor (n : ℕ) (s : Equiv.Perm (Fin 3)) :
    invShuffle n s = pile n s * invShuffle n 1 := by
  ext x : 1
  simp [invShuffle, pile, Equiv.Perm.mul_apply]
theorem pile_mem (n : ℕ) (s : Equiv.Perm (Fin 3)) : pile n s ∈ shuffleGroup n := by
  have mem (t : Equiv.Perm (Fin 3)) : invShuffle n t ∈ shuffleGroup n := by
    rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨t,rfl⟩
  have h := (shuffleGroup n).mul_mem (mem s) ((shuffleGroup n).inv_mem (mem 1))
  rwa [inv_factor n s, mul_inv_cancel_right] at h

theorem pile_one (s : Equiv.Perm (Fin 3)) : pile 1 s = s := by
  ext q : 1
  apply Fin.ext
  change _ % 1 + 1 * (s ⟨q.val / 1, _⟩).val = _
  simp [Nat.mod_one]
theorem group_one : shuffleGroup 1 = ⊤ := by
  apply top_unique; intro s _; rw [← pile_one s]; exact pile_mem _ _
theorem order_one : a 1 = 6 := by
  rw [a, group_one, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm]; decide

theorem sign_pile (n : ℕ) (s : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (pile n s) = Equiv.Perm.sign s ^ n := by
  classical
  have h : pile n s = finProdFinEquiv.permCongr (Equiv.prodCongrLeft (fun _ : Fin n => s)) := by
    rfl
  rw [h, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]; simp

end OMA.S_oeis_a014525
namespace ShuffleSupport
private def row (x : ℕ) := if x%3=0 then x+1 else if x%3=1 then x-1 else x
private def ab (n x : ℕ) := let y := row x; if y<n then y+n else if y<2*n then y-n else y
private theorem six0 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*t) = 3*k+2+3*t+1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem six1 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*k+2+3*t+1) = 3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem six2 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*t+2) = 3*k+2+3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem six3 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*k+2+3*t+2) = 3*t+1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem six4 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*t+1) = 3*k+2+3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem six5 (k t : ℕ) (ht : t<k) : ab (3*k+2) (3*k+2+3*t) = 3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem sixiter0 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*t) = 3*t := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six0 k t ht, six1 k t ht, six2 k t ht, six3 k t ht, six4 k t ht, six5 k t ht]
private theorem sixiter1 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*k+2+3*t+1) = 3*k+2+3*t+1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six1 k t ht, six2 k t ht, six3 k t ht, six4 k t ht, six5 k t ht, six0 k t ht]
private theorem sixiter2 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*t+2) = 3*t+2 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six2 k t ht, six3 k t ht, six4 k t ht, six5 k t ht, six0 k t ht, six1 k t ht]
private theorem sixiter3 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*k+2+3*t+2) = 3*k+2+3*t+2 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six3 k t ht, six4 k t ht, six5 k t ht, six0 k t ht, six1 k t ht, six2 k t ht]
private theorem sixiter4 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*t+1) = 3*t+1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six4 k t ht, six5 k t ht, six0 k t ht, six1 k t ht, six2 k t ht, six3 k t ht]
private theorem sixiter5 (k t : ℕ) (ht : t<k) : (ab (3*k+2))^[6] (3*k+2+3*t) = 3*k+2+3*t := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, six5 k t ht, six0 k t ht, six1 k t ht, six2 k t ht, six3 k t ht, six4 k t ht]
private theorem five0 (k : ℕ) : ab (3*k+2) (3*k) = 6*k+3 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem five1 (k : ℕ) : ab (3*k+2) (6*k+3) = 6*k+4 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem five2 (k : ℕ) : ab (3*k+2) (6*k+4) = 3*k+1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem five3 (k : ℕ) : ab (3*k+2) (3*k+1) = 6*k+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem five4 (k : ℕ) : ab (3*k+2) (6*k+2) = 3*k := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem fiveiter0 (k : ℕ) : (ab (3*k+2))^[6] (3*k) = 6*k+3 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, five0 k, five1 k, five2 k, five3 k, five4 k]
private theorem fiveiter1 (k : ℕ) : (ab (3*k+2))^[6] (6*k+3) = 6*k+4 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, five1 k, five2 k, five3 k, five4 k, five0 k]
private theorem fiveiter2 (k : ℕ) : (ab (3*k+2))^[6] (6*k+4) = 3*k+1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, five2 k, five3 k, five4 k, five0 k, five1 k]
private theorem fiveiter3 (k : ℕ) : (ab (3*k+2))^[6] (3*k+1) = 6*k+2 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, five3 k, five4 k, five0 k, five1 k, five2 k]
private theorem fiveiter4 (k : ℕ) : (ab (3*k+2))^[6] (6*k+2) = 3*k := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, five4 k, five0 k, five1 k, five2 k, five3 k]
private theorem two0 (k t : ℕ) (ht : 6*k+4 ≤ 3*t) : ab (3*k+2) (3*t) = 3*t+1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem two1 (k t : ℕ) (ht : 6*k+4 ≤ 3*t) : ab (3*k+2) (3*t+1) = 3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem twoiter0 (k t : ℕ) (ht : 6*k+4 ≤ 3*t) : (ab (3*k+2))^[6] (3*t) = 3*t := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, two0 k t ht, two1 k t ht]
private theorem twoiter1 (k t : ℕ) (ht : 6*k+4 ≤ 3*t) : (ab (3*k+2))^[6] (3*t+1) = 3*t+1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, two1 k t ht, two0 k t ht]
private theorem one0 (k t : ℕ) (ht : 6*k+4 ≤ 3*t+2) : ab (3*k+2) (3*t+2) = 3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem oneiter0 (k t : ℕ) (ht : 6*k+4 ≤ 3*t+2) : (ab (3*k+2))^[6] (3*t+2) = 3*t+2 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, one0 k t ht]
theorem five_support (k x : ℕ) : (ab (3*k+2))^[6] x ≠ x ↔
  x=3*k ∨ x=6*k+3 ∨ x=6*k+4 ∨ x=3*k+1 ∨ x=6*k+2 := by
  constructor
  · intro h; by_contra! hne
    have esix0 (t : ℕ) (ht : t<k) : x ≠ 3*t := fun e => h (by rw [e]; exact sixiter0 k t ht)
    have esix1 (t : ℕ) (ht : t<k) : x ≠ 3*k+2+3*t+1 := fun e => h (by rw [e]; exact sixiter1 k t ht)
    have esix2 (t : ℕ) (ht : t<k) : x ≠ 3*t+2 := fun e => h (by rw [e]; exact sixiter2 k t ht)
    have esix3 (t : ℕ) (ht : t<k) : x ≠ 3*k+2+3*t+2 := fun e => h (by rw [e]; exact sixiter3 k t ht)
    have esix4 (t : ℕ) (ht : t<k) : x ≠ 3*t+1 := fun e => h (by rw [e]; exact sixiter4 k t ht)
    have esix5 (t : ℕ) (ht : t<k) : x ≠ 3*k+2+3*t := fun e => h (by rw [e]; exact sixiter5 k t ht)
    have etwo0 (t : ℕ) (ht : 6*k+4 ≤ 3*t) : x ≠ 3*t := fun e => h (by rw [e]; exact twoiter0 k t ht)
    have etwo1 (t : ℕ) (ht : 6*k+4 ≤ 3*t) : x ≠ 3*t+1 := fun e => h (by rw [e]; exact twoiter1 k t ht)
    have eone0 (t : ℕ) (ht : 6*k+4 ≤ 3*t+2) : x ≠ 3*t+2 := fun e => h (by rw [e]; exact oneiter0 k t ht)
    by_cases h0 : x < 3*k
    · have := esix0 (x/3) (by omega)
      have := esix2 (x/3) (by omega)
      have := esix4 (x/3) (by omega)
      omega
    by_cases h1 : x < 6*k+2
    · have hl : 3*k+2 ≤ x := by omega
      have := esix1 ((x-(3*k+2))/3) (by omega)
      have := esix3 ((x-(3*k+2))/3) (by omega)
      have := esix5 ((x-(3*k+2))/3) (by omega)
      omega
    have := etwo0 (x/3)
    have := etwo1 (x/3)
    have := eone0 (x/3)
    omega
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · rw [fiveiter0]; omega
    · rw [fiveiter1]; omega
    · rw [fiveiter2]; omega
    · rw [fiveiter3]; omega
    · rw [fiveiter4]; omega
open OMA.S_oeis_a014525
private def s01 := Equiv.swap (0 : Fin 3) 1
private def rowPerm (n : ℕ) := (joinRows n).permCongr ((Equiv.refl (Fin n)).prodCongr s01)
private theorem row_mem (n : ℕ) : rowPerm n ∈ shuffleGroup n := by
  let R := invShuffle n 1
  have hr : R ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have eq : rowPerm n = R⁻¹ * pile n s01 * R := by
    ext x : 1
    simp [R, rowPerm, Equiv.permCongr, pile, invShuffle, Equiv.Perm.mul_apply]
    rfl
  rw [eq]; exact (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ((shuffleGroup n).inv_mem hr) (pile_mem n s01)) hr
private theorem pile_val {n : ℕ} (x : Fin (3*n)) : ((pile n s01 x).val) =
  if x.val<n then x.val+n else if x.val<2*n then x.val-n else x.val := by
  change x.val % n + n * (s01 ⟨x.val/n,_⟩).val = _
  have hh := Nat.mod_add_div x.val n
  have hn : 0<n := by have := x.isLt; omega
  have hd : x.val / n < 3 := (Nat.div_lt_iff_lt_mul hn).2 x.isLt
  have hm := Nat.mod_lt x.val hn
  have aux (i : Fin 3) : (s01 i).val = (if i.val=0 then 1 else if i.val=1 then 0 else 2) := by fin_cases i <;> decide
  rw [aux]; simp only
  have hnn : 0 ≤ x.val/n := Nat.zero_le _
  rcases (show x.val/n=0 ∨ x.val/n=1 ∨ x.val/n=2 by omega) with h|h|h <;> simp [h] at hh ⊢ <;> split_ifs <;> omega
private theorem row_val {n : ℕ} (x : Fin (3*n)) : (rowPerm n x).val = row x.val := by
  change (s01 ⟨x.val%3,_⟩).val + 3*(x.val/3) = _
  have hd := Nat.mod_lt x.val (by decide : 0<3)
  have aux (i : Fin 3) : (s01 i).val = (if i.val=0 then 1 else if i.val=1 then 0 else 2) := by fin_cases i <;> decide
  rw [aux]; unfold row
  rcases (show x.val%3=0 ∨ x.val%3=1 ∨ x.val%3=2 by omega) with h|h|h <;> simp [h] <;> omega
private def word (n : ℕ) := pile n s01 * rowPerm n
private theorem word_val {n} (x : Fin (3*n)) : (word n x).val = ab n x.val := by
  simp only [word, Equiv.Perm.mul_apply, pile_val, row_val, ab]
private theorem pow_val (m n) (x : Fin (3*n)) : ((word n ^ m) x).val = (ab n)^[m] x.val := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply, word_val]
theorem exists_five_support (k : ℕ) : ∃ p ∈ shuffleGroup (3*k+2), ∀ x,
    p x ≠ x ↔ x.val=3*k ∨ x.val=6*k+3 ∨ x.val=6*k+4 ∨ x.val=3*k+1 ∨ x.val=6*k+2 := by
  refine ⟨word _ ^ 6, Subgroup.pow_mem _ (Subgroup.mul_mem _ (pile_mem _ _) (row_mem _)) _, ?_⟩
  intro x; rw [← Fin.val_ne_iff, pow_val]; exact five_support ..
private theorem pile12_val {n : ℕ} (x : Fin (3*n)) : ((pile n (Equiv.swap (1 : Fin 3) 2) x).val) =
  if x.val<n then x.val else if x.val<2*n then x.val+n else x.val-n := by
  change x.val % n + n * ((Equiv.swap (1 : Fin 3) 2) ⟨x.val/n,_⟩).val = _
  have hh := Nat.mod_add_div x.val n
  have hn : 0<n := by have := x.isLt; omega
  have hd : x.val / n < 3 := (Nat.div_lt_iff_lt_mul hn).2 x.isLt
  have hm := Nat.mod_lt x.val hn
  have aux (i : Fin 3) : ((Equiv.swap (1 : Fin 3) 2) i).val = (if i.val=0 then 0 else if i.val=1 then 2 else 1) := by fin_cases i <;> decide
  rw [aux]; simp only
  have hnn : 0 ≤ x.val/n := Nat.zero_le _
  rcases (show x.val/n=0 ∨ x.val/n=1 ∨ x.val/n=2 by omega) with h|h|h <;> simp [h] at hh ⊢ <;> split_ifs <;> omega
private def u (n : ℕ) := invShuffle n 1 * pile n (Equiv.swap (1 : Fin 3) 2)
private theorem u_mem (n : ℕ) : u n ∈ shuffleGroup n := by
  have hr : invShuffle n 1 ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  exact (shuffleGroup n).mul_mem hr (pile_mem _ _)
private theorem u_val (n : ℕ) (x : Fin (3*n)) : (u n x).val =
    let y := if x.val<n then x.val else if x.val<2*n then x.val+n else x.val-n
    y%3*n + y/3 := by simp [u, Equiv.Perm.mul_apply, invShuffle_spec, pile12_val]
private def onFive (k x : ℕ) := x=3*k ∨ x=6*k+3 ∨ x=6*k+4 ∨ x=3*k+1 ∨ x=6*k+2
private theorem overlap (k : ℕ) (hk : 0<k) (x : Fin (3*(3*k+2))) (hx : onFive k x.val) :
  onFive k (u (3*k+2) x).val ↔ (u (3*k+2) x).val=6*k+3 := by
  rw [u_val]; unfold onFive at *; dsimp only
  rcases hx with h|h|h|h|h <;> simp only [h] <;> split_ifs <;> try omega
  all_goals generalize hm : _ % 3 = m
  all_goals have hm' : m<3 := by omega
  all_goals interval_cases m <;> try simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] <;> omega
  all_goals omega
theorem exists_three (k : ℕ) (hk : 0<k) : ∃ g ∈ shuffleGroup (3*k+2), g.IsThreeCycle := by
  let n := 3*k+2
  obtain ⟨a, ha, hs⟩ := exists_five_support k
  let b := u n * a * (u n)⁻¹
  have hb : b ∈ shuffleGroup n := (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem (u_mem _) ha) ((shuffleGroup n).inv_mem (u_mem _))
  have moved (x : Fin (3*n)) : b (u n x) ≠ u n x ↔ onFive k x.val := by
    change ((u n) (a ((u n).symm (u n x)))) ≠ _ ↔ _
    rw [Equiv.symm_apply_apply, (u n).injective.ne_iff]; exact hs x
  let y : Fin (3*n) := ⟨6*k+2, by dsimp [n]; omega⟩
  have ez : (u n y).val=6*k+3 := by
    rw [u_val]; dsimp [y,n]; split_ifs <;> try omega
    all_goals have e : (6*k+2+(3*k+2))%3=1 := by omega
    all_goals rw [e]; omega
  have hay : a (u n y) ≠ u n y := (hs _).2 (Or.inr (Or.inl ez))
  have hby : b (u n y) ≠ u n y := (moved _).2 (by unfold onFive; dsimp [y]; omega)
  refine ⟨a*b*a⁻¹*b⁻¹, (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ha hb) ((shuffleGroup n).inv_mem ha)) ((shuffleGroup n).inv_mem hb), ShuffleCommutator.comm_three _ _ _ hay hby ?_⟩
  intro x h1 h2; obtain ⟨v,rfl⟩ := (u n).surjective x
  apply Fin.ext; rw [ez]; exact (overlap k hk v ((moved _).1 h2)).1 ((hs _).1 h1)
theorem alt_le_of_primitive (k : ℕ) (hk : 0<k)
    (hp : MulAction.IsPreprimitive (shuffleGroup (3*k+2)) (Fin (3*(3*k+2)))) :
    alternatingGroup _ ≤ shuffleGroup (3*k+2) := by
  obtain ⟨g,hg,h3⟩ := exists_three k hk
  exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp h3 hg
end ShuffleSupport
namespace ShuffleTransitive
open OMA.S_oeis_a014525
private theorem reach_zero (n : ℕ) (hn : 0<n) (x : Fin (3*n)) :
    ∃ g ∈ shuffleGroup n, (g x).val=0 := by
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h0 : m=0
    · exact ⟨1, (shuffleGroup n).one_mem, by simpa using hx.trans h0⟩
    let t := Equiv.swap (⟨x.val%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) 0
    let p := invShuffle n t
    have hp : p ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨t,rfl⟩
    have hv : (p x).val=x.val/3 := by simp [p,invShuffle_spec,t]
    obtain ⟨q,hq,hz⟩ := ih (x.val/3) (by omega) (p x) hv
    exact ⟨q*p,(shuffleGroup n).mul_mem hq hp,hz⟩
theorem transitive (n : ℕ) (hn : 0<n) : MulAction.IsPretransitive (shuffleGroup n) (Fin (3*n)) := by
  constructor; intro x y
  obtain ⟨p,hp,e⟩ := reach_zero n hn x
  obtain ⟨q,hq,f⟩ := reach_zero n hn y
  have he : p x=q y := Fin.ext (e.trans f.symm)
  exact ⟨⟨q⁻¹*p,(shuffleGroup n).mul_mem ((shuffleGroup n).inv_mem hq) hp⟩, show q.symm (p x)=y by rw [he,q.symm_apply_apply]⟩
end ShuffleTransitive
open scoped Pointwise
open MulAction
namespace ShuffleBlocks
/-- Prime-length orbit of length five: a block containing its base is either a singleton or is preserved by its cycle. -/
theorem five_stabilizes {G X : Type*} [Group G] [MulAction G X] (g : G) (z : X)
    (period : g^5 • z=z) (supp : ∀ x, g • x ≠ x → ∃ i : Fin 5, x=g^i.val • z)
    {B : Set X} (hB : IsBlock G B) (hz : z ∈ B) (hnt : ¬ B.Subsingleton) :
    g ∈ stabilizer G B := by
  let H := stabilizer G B
  have step {h : G} {x : X} (h1 : x∈B) (h2 : h • x∈B) : h∈H := hB.smul_eq_of_mem h1 h2
  have h5 : g^5 ∈ H := step hz (by rwa [period])
  obtain ⟨y,hy,hyz⟩ : ∃ y∈B, y≠z := by by_contra! h; exact hnt (fun x hx y hy => (h x hx).trans (h y hy).symm)
  by_cases e : g • y=y
  · exact step hy (by rwa [e])
  obtain ⟨i,ei⟩ := supp y e
  have hi : g^i.val ∈ H := step hz (ei ▸ hy)
  fin_cases i
  · simp_all
  · change g ∈ H; simpa only [show ((1 : Fin 5).val)=1 by rfl, pow_one] using hi
  · change g^2 ∈ H at hi
    have h := H.div_mem (H.pow_mem hi 3) (H.pow_mem h5 1)
    rw [← pow_mul, ← pow_mul] at h
    simpa only [show 2*3=5*1+1 by decide, pow_succ', mul_div_cancel_right] using h
  · change g^3 ∈ H at hi
    have h := H.div_mem (H.pow_mem hi 2) (H.pow_mem h5 1)
    rw [← pow_mul, ← pow_mul] at h
    simpa only [show 3*2=5*1+1 by decide, pow_succ', mul_div_cancel_right] using h
  · change g^4 ∈ H at hi
    have h := H.div_mem (H.pow_mem hi 4) (H.pow_mem h5 3)
    rw [← pow_mul, ← pow_mul] at h
    simpa only [show 4*4=5*3+1 by decide, pow_succ', mul_div_cancel_right] using h
end ShuffleBlocks
namespace ShuffleSupport
open OMA.S_oeis_a014525 MulAction
open scoped Pointwise
private def cycleG (k : ℕ) : shuffleGroup (3*k+2) :=
  ⟨word _ ^ 6, Subgroup.pow_mem _ (Subgroup.mul_mem _ (pile_mem _ _) (row_mem _)) _⟩
private def cidx (k : ℕ) (i : Fin 5) : Fin (3*(3*k+2)) :=
  ⟨![3*k,6*k+3,6*k+4,3*k+1,6*k+2] i, by fin_cases i <;> simp <;> omega⟩
private theorem cyc_step (k : ℕ) (i : Fin 5) : cycleG k • cidx k i = cidx k (i+1) := by
  apply Fin.ext; change ((word _ ^ 6) _).val = _; rw [pow_val]; fin_cases i
  · exact fiveiter0 k
  · exact fiveiter1 k
  · exact fiveiter2 k
  · exact fiveiter3 k
  · exact fiveiter4 k
private theorem cyc_pow (k j : ℕ) : cycleG k ^ j • cidx k 0 = cidx k (Fin.ofNat 5 j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_smul,ih,cyc_step]; congr 1; apply Fin.ext; simp [Fin.ofNat,Fin.val_add]
private theorem five_block {k} {B : Set (Fin (3*(3*k+2)))} (hb : IsBlock (shuffleGroup (3*k+2)) B)
    (hz : cidx k 0 ∈ B) (hnt : ¬B.Subsingleton) : ∀ i, cidx k i ∈ B := by
  have h : cycleG k ∈ stabilizer _ B := by
    apply ShuffleBlocks.five_stabilizes _ (cidx k 0) _ _ hb hz hnt
    · rw [cyc_pow]; rfl
    · intro x hx; change (word _ ^ 6) x ≠ x at hx
      rw [← Fin.val_ne_iff, pow_val, five_support] at hx
      rcases hx with h|h|h|h|h
      · exact ⟨0, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨1, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨2, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨3, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨4, by rw [cyc_pow]; exact Fin.ext h⟩
  intro i; have hi := (stabilizer _ B).pow_mem h i.val
  have ez := Set.smul_mem_smul_set (a := cycleG k ^ i.val) hz
  rw [show cycleG k ^ i.val • B = B from hi, cyc_pow] at ez; rwa [show Fin.ofNat 5 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at ez
theorem primitive_two (k : ℕ) : IsPreprimitive (shuffleGroup (3*k+2)) (Fin (3*(3*k+2))) := by
  let n := 3*k+2
  let G := shuffleGroup n
  letI : IsPretransitive G (Fin (3*n)) := ShuffleTransitive.transitive n (by dsimp [n]; omega)
  apply IsPreprimitive.of_isTrivialBlock_base (cidx k 0)
  intro B hz hb; by_cases hnt : B.Subsingleton
  · exact Or.inl hnt
  right
  have hc := five_block hb hz hnt
  let H := stabilizer (Equiv.Perm (Fin (3*n))) B
  have keep {p : Equiv.Perm (Fin (3*n))} (hp : p∈G) {x : Fin (3*n)} (hx : x∈B) (hy : p x∈B) : p∈H :=
    hb.smul_eq_of_mem (g := (⟨p,hp⟩ : G)) hx hy
  let j : Fin n := ⟨3*k, by dsimp [n]; omega⟩
  let point (i : Fin 3) (t : Fin n) : Fin (3*n) := finProdFinEquiv (i,t)
  have pv (s : Equiv.Perm (Fin 3)) (i t) : pile n s (point i t) = point (s i) t := by simp [pile,point]
  have hm0 : point 0 j ∈ B := by convert hc 0 using 1; apply Fin.ext; change 3*k+n*0=3*k; simp
  have hm1 : point 1 j ∈ B := by
    convert hc 4 using 1; apply Fin.ext; change 3*k+n*1=6*k+2; dsimp [n]; omega
  have hpile (s : Equiv.Perm (Fin 3)) : pile n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ (s i=0 ∨ s i=1) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 1 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠1) : i=2 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (pile_mem _ _) (x := point i j)
    · rcases hi with rfl|rfl <;> assumption
    · rw [pv]; rcases hs with h|h <;> rw [h] <;> assumption
  let o : Fin n := ⟨0,by dsimp [n]; omega⟩
  have ho2 : point 2 o ∈ B := by
    convert hc 2 using 1; apply Fin.ext; change 0+n*2=6*k+4; dsimp [n]; omega
  have ho : point 0 o ∈ B := by
    let s := Equiv.swap (2 : Fin 3) 0
    have he : pile n s • B=B := hpile s
    have hx := Set.smul_mem_smul_set (a := pile n s) ho2
    rw [he] at hx; change pile n s (point 2 o) ∈ B at hx; simpa [pv,s] using hx
  have hR : invShuffle n 1 ∈ H := by
    have hr : invShuffle n 1 ∈ G := by change _ ∈ shuffleGroup n; rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
    apply keep hr ho
    have e : invShuffle n 1 (point 0 o) = point 0 o := by apply Fin.ext; rw [invShuffle_spec]; change (0%3)*n+0/3=0; simp
    rwa [e]
  have hGH : G ≤ H := by
    change shuffleGroup n ≤ H; rw [group_eq_inverse_closure]; apply (Subgroup.closure_le _).2
    rintro _ ⟨s,rfl⟩; rw [inv_factor]; exact H.mul_mem (hpile s) hR
  apply Set.eq_univ_of_forall; intro x
  obtain ⟨g,hg⟩ := exists_smul_eq G (point 0 o) x
  have hfix : g.val • B=B := hGH g.property
  have hh := Set.smul_mem_smul_set (a := g.val) ho; rw [hfix] at hh; rw [← hg]; exact hh
theorem alt_le_two (k) (hk : 0<k) : alternatingGroup _ ≤ shuffleGroup (3*k+2) :=
  alt_le_of_primitive _ hk (primitive_two k)
end ShuffleSupport
namespace ShuffleSupport
open OMA.S_oeis_a014525
 theorem order_two : a 2=720 := by
  let A := pile 2 (Equiv.swap (0 : Fin 3) 1)
  let B := pile 2 (Equiv.swap (1 : Fin 3) 2)
  let R := invShuffle 2 1
  let P := R*A*R*B*A*R*B*A
  have hA : A∈shuffleGroup 2 := pile_mem 2 _
  have hB : B∈shuffleGroup 2 := pile_mem 2 _
  have hR : R∈shuffleGroup 2 := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have hP : P∈shuffleGroup 2 := by dsimp only [P]; repeat first | assumption | apply Subgroup.mul_mem
  have he : P = Equiv.swap (3 : Fin (3*2)) 4 := by ext x : 1; fin_cases x <;> decide
  have hs : P.IsSwap := ⟨3,4,by decide,he⟩
  have htop := Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem (primitive_two 0) P hs hP
  rw [a,htop,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm]; decide
end ShuffleSupport
namespace ShuffleSupport
open OMA.S_oeis_a014525
private theorem top_of_odd_mem {α : Type*} [Fintype α] [DecidableEq α] {H : Subgroup (Equiv.Perm α)}
    (ha : alternatingGroup α ≤ H) {p : Equiv.Perm α} (hp : p ∈ H) (hs : Equiv.Perm.sign p = -1) : H=⊤ := by
  apply top_unique; intro q _
  rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h|h
  · exact ha h
  · have he : q*p⁻¹ ∈ alternatingGroup α := by change Equiv.Perm.sign _ = 1; simp [h,hs]
    simpa using H.mul_mem (ha he) hp
 theorem odd_order_two_mod_three (k : ℕ) (hk : 0<k) (ho : Odd (3*k+2)) :
    a (3*k+2) = (3*(3*k+2)).factorial := by
  let p := pile (3*k+2) s01
  have h : Equiv.Perm.sign p = -1 := by
    rw [show Equiv.Perm.sign p = _ from sign_pile _ _, show Equiv.Perm.sign s01 = -1 by decide]
    exact ho.neg_one_pow
  have ht := top_of_odd_mem (alt_le_two k hk) (pile_mem _ _) h
  rw [a,ht,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
end ShuffleSupport

namespace ShuffleParity
open Finset Equiv Equiv.Perm OMA.S_oeis_a014525
private theorem lex {n a b i j : ℕ} (hi : i<n) (hj : j<n) :
    a*n+i < b*n+j ↔ a<b ∨ a=b ∧ i<j := by
  have sep {u v x y : ℕ} (hlt : u<v) (hx : x<n) : u*n+x<v*n+y := by
    have h := Nat.mul_le_mul_right n (show u+1≤v by omega)
    rw [Nat.add_mul, one_mul] at h; omega
  rcases lt_trichotomy a b with h|h|h
  · simp [h, sep h hi]
  · subst b; simp
  · have := sep (x:=j) (y:=i) h hj; omega
private def qr {n} (x : Fin (3*n)) : Fin n := ⟨x.val/3, by have := x.isLt; omega⟩
private def dg {n} (x : Fin (3*n)) : Fin 3 := ⟨x.val%3, by omega⟩
private def mk {n} (i : Fin n) (j : Fin 3) : Fin (3*n) := ⟨3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
private theorem inv_iff {n} (x y : Fin (3*n)) :
    y<x ∧ invShuffle n 1 x ≤ invShuffle n 1 y ↔ qr y < qr x ∧ dg x < dg y := by
  have hx := (qr x).isLt; have hy := (qr y).isLt
  have dhx := (dg x).isLt; have dhy := (dg y).isLt
  change y.val<x.val ∧ (invShuffle n 1 x).val ≤ (invShuffle n 1 y).val ↔ _
  rw [invShuffle_spec, invShuffle_spec]
  change _ ∧ (dg x).val*n+(qr x).val ≤ (dg y).val*n+(qr y).val ↔ (qr y).val < (qr x).val ∧ (dg x).val < (dg y).val
  rw [← Nat.not_lt, lex hy hx]; unfold qr dg at *; simp only at *; omega
private theorem count (n) :
    ((finPairsLT (3*n)).filter (fun x => invShuffle n 1 x.1 ≤ invShuffle n 1 x.2)).card =
    ((finPairsLT n) ×ˢ (finPairsLT 3)).card := by
  refine Finset.card_bij' (fun x _ => (⟨qr x.1,qr x.2⟩,⟨dg x.2,dg x.1⟩))
    (fun x _ => ⟨mk x.1.1 x.2.2, mk x.1.2 x.2.1⟩) ?_ ?_ ?_ ?_
  · intro a ha; simpa only [mem_filter, mem_finPairsLT, mem_product, inv_iff] using ha
  · intro a ha; simp only [mem_product, mem_finPairsLT] at ha
    rw [mem_filter, mem_finPairsLT, inv_iff]
    simp only [qr, dg, mk, Fin.lt_def] at *
    have := a.2.1.isLt; have := a.2.2.isLt; omega
  · rintro ⟨x,y⟩ _; congr 1 <;> apply Fin.ext <;> dsimp [mk,qr,dg] <;> omega
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ _; congr 2 <;> apply Fin.ext <;> dsimp [mk,qr,dg] <;> have := a.isLt <;> have := b.isLt <;> omega
private theorem signAux_eq {n} (f : Perm (Fin n)) : sign f = signAux f := by
  induction f using swap_induction_on with
  | one => simp [signAux_one]
  | swap_mul f i j hij ih => rw [map_mul, sign_swap hij, signAux_mul, signAux_swap hij, ih]
theorem sign_rotation (n) : sign (invShuffle n 1) = (-1 : ℤˣ)^(n.choose 2 * 3) := by
  rw [signAux_eq, signAux, ← Finset.prod_filter]; simp only [Finset.prod_const, count, card_product]
  have h (t : ℕ) : (finPairsLT t).card = t.choose 2 := by
    simp only [finPairsLT,card_sigma,card_attachFin,card_range, Nat.choose_two_right]
    rw [Fin.sum_univ_eq_sum_range (fun x => x),sum_range_id]
  rw [h,h]; rfl
end ShuffleParity

namespace ShuffleSupport
open Equiv Equiv.Perm OMA.S_oeis_a014525 ShuffleParity
theorem group_le_alt_four (k : ℕ) : shuffleGroup (4*k) ≤ alternatingGroup _ := by
  rw [group_eq_inverse_closure]; apply (Subgroup.closure_le _).2
  rintro _ ⟨s,rfl⟩; change sign _ = 1
  rw [inv_factor, map_mul,sign_pile,sign_rotation]
  have hp : sign s ^ (4*k) = 1 := by
    rcases Int.units_eq_one_or (sign s) with h|h
    · simp [h]
    · rw [h]; apply Even.neg_one_pow; exact ⟨2*k, by omega⟩
  rw [hp,one_mul]; apply Even.neg_one_pow
  rw [Nat.choose_two_right,show 4*k*((4*k)-1) = 2*(2*k*(4*k-1)) by ring]; simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨k*(4*k-1)*3,by ring⟩
theorem group_top_four_add_two (k : ℕ) (ha : alternatingGroup _ ≤ shuffleGroup (4*k+2)) : shuffleGroup (4*k+2)=⊤ := by
  apply top_of_odd_mem ha (p := invShuffle _ 1)
  · rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  · rw [sign_rotation]; apply Odd.neg_one_pow
    rw [Nat.choose_two_right,show 4*k+2-1=4*k+1 by omega,show (4*k+2)*(4*k+1)=2*((2*k+1)*(4*k+1)) by ring,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact ⟨12*k*k+9*k+1,by ring⟩
theorem order_mod_three_two_four (k : ℕ) (hk : 0<k) (m : ℕ) (hm : 3*k+2=4*m) :
    2*a (3*k+2) = (3*(3*k+2)).factorial := by
  have hu := group_le_alt_four m; rw [←hm] at hu
  have eq := le_antisymm hu (alt_le_two k hk)
  haveI : Nontrivial (Fin (3*(3*k+2))) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [a,eq,two_mul_nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
theorem order_mod_three_two_even_rest (k : ℕ) (hk : 0<k) (m : ℕ) (hm : 3*k+2=4*m+2) :
    a (3*k+2) = (3*(3*k+2)).factorial := by
  have hl := alt_le_two k hk; rw [hm] at hl
  have eq := group_top_four_add_two m hl; rw [←hm] at eq
  rw [a,eq,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
end ShuffleSupport
namespace ShuffleOne
private def row (x : ℕ) := if x%3=0 then x+2 else if x%3=2 then x-2 else x
private def ab (n x : ℕ) := let y := row x; if y<n then y+n else if y<2*n then y-n else y
private theorem s0 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*t) = 3*k+4+3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem s1 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*k+4+3*t+2) = 3*t+4 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem s2 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*t+4) = 3*k+4+3*t+4 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem s3 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*k+4+3*t+4) = 3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem s4 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*t+2) = 3*k+4+3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem s5 (k t : ℕ) (ht : t<k) : ab (3*k+4) (3*k+4+3*t) = 3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem siter0 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*t) = 3*t := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem siter1 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*k+4+3*t+2) = 3*k+4+3*t+2 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem siter2 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*t+4) = 3*t+4 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem siter3 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*k+4+3*t+4) = 3*k+4+3*t+4 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem siter4 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*t+2) = 3*t+2 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem siter5 (k t : ℕ) (ht : t<k) : (ab (3*k+4))^[12] (3*k+4+3*t) = 3*k+4+3*t := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,s0 k t ht,s1 k t ht,s2 k t ht,s3 k t ht,s4 k t ht,s5 k t ht]
private theorem f0 (k : ℕ) : ab (3*k+4) (3*k) = 6*k+6 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem f1 (k : ℕ) : ab (3*k+4) (6*k+6) = 6*k+8 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem f2 (k : ℕ) : ab (3*k+4) (6*k+8) = 3*k+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem f3 (k : ℕ) : ab (3*k+4) (3*k+2) = 6*k+4 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem f4 (k : ℕ) : ab (3*k+4) (6*k+4) = 3*k := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem fiter0 (k : ℕ) : (ab (3*k+4))^[12] (3*k) = 6*k+8 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,f0 k,f1 k,f2 k,f3 k,f4 k]
private theorem fiter1 (k : ℕ) : (ab (3*k+4))^[12] (6*k+6) = 3*k+2 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,f0 k,f1 k,f2 k,f3 k,f4 k]
private theorem fiter2 (k : ℕ) : (ab (3*k+4))^[12] (6*k+8) = 6*k+4 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,f0 k,f1 k,f2 k,f3 k,f4 k]
private theorem fiter3 (k : ℕ) : (ab (3*k+4))^[12] (3*k+2) = 3*k := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,f0 k,f1 k,f2 k,f3 k,f4 k]
private theorem fiter4 (k : ℕ) : (ab (3*k+4))^[12] (6*k+4) = 6*k+6 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,f0 k,f1 k,f2 k,f3 k,f4 k]
private theorem q0 (k : ℕ) : ab (3*k+4) (1) = 3*k+5 := by
  unfold ab row; norm_num; omega
private theorem q1 (k : ℕ) : ab (3*k+4) (3*k+5) = 6*k+7 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem q2 (k : ℕ) : ab (3*k+4) (6*k+7) = 3*k+3 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem q3 (k : ℕ) : ab (3*k+4) (3*k+3) = 1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem qiter0 (k : ℕ) : (ab (3*k+4))^[12] (1) = 1 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,q0 k,q1 k,q2 k,q3 k]
private theorem qiter1 (k : ℕ) : (ab (3*k+4))^[12] (3*k+5) = 3*k+5 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,q0 k,q1 k,q2 k,q3 k]
private theorem qiter2 (k : ℕ) : (ab (3*k+4))^[12] (6*k+7) = 6*k+7 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,q0 k,q1 k,q2 k,q3 k]
private theorem qiter3 (k : ℕ) : (ab (3*k+4))^[12] (3*k+3) = 3*k+3 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,q0 k,q1 k,q2 k,q3 k]
private theorem d0 (k t : ℕ) (ht : 6*k+9≤3*t) : ab (3*k+4) (3*t) = 3*t+2 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem d1 (k t : ℕ) (ht : 6*k+9≤3*t) : ab (3*k+4) (3*t+2) = 3*t := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem diter0 (k t : ℕ) (ht : 6*k+9≤3*t) : (ab (3*k+4))^[12] (3*t) = 3*t := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,d0 k t ht,d1 k t ht]
private theorem diter1 (k t : ℕ) (ht : 6*k+9≤3*t) : (ab (3*k+4))^[12] (3*t+2) = 3*t+2 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,d0 k t ht,d1 k t ht]
private theorem i0 (k t : ℕ) (ht : 6*k+9≤3*t) : ab (3*k+4) (3*t+1) = 3*t+1 := by
  unfold ab row; dsimp only; split_ifs <;> omega
private theorem iiter0 (k t : ℕ) (ht : 6*k+9≤3*t) : (ab (3*k+4))^[12] (3*t+1) = 3*t+1 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,i0 k t ht]
theorem support (k x : ℕ) : (ab (3*k+4))^[12] x ≠ x ↔ x=3*k ∨ x=6*k+6 ∨ x=6*k+8 ∨ x=3*k+2 ∨ x=6*k+4 := by
  constructor
  · intro h; by_contra! hn
    have es0 (t : ℕ) (ht : t<k) : x ≠ 3*t := fun e => h (by rw [e]; exact siter0 k t ht)
    have es1 (t : ℕ) (ht : t<k) : x ≠ 3*k+4+3*t+2 := fun e => h (by rw [e]; exact siter1 k t ht)
    have es2 (t : ℕ) (ht : t<k) : x ≠ 3*t+4 := fun e => h (by rw [e]; exact siter2 k t ht)
    have es3 (t : ℕ) (ht : t<k) : x ≠ 3*k+4+3*t+4 := fun e => h (by rw [e]; exact siter3 k t ht)
    have es4 (t : ℕ) (ht : t<k) : x ≠ 3*t+2 := fun e => h (by rw [e]; exact siter4 k t ht)
    have es5 (t : ℕ) (ht : t<k) : x ≠ 3*k+4+3*t := fun e => h (by rw [e]; exact siter5 k t ht)
    have eq0 : x ≠ 1 := fun e => h (by rw [e]; exact qiter0 k)
    have eq1 : x ≠ 3*k+5 := fun e => h (by rw [e]; exact qiter1 k)
    have eq2 : x ≠ 6*k+7 := fun e => h (by rw [e]; exact qiter2 k)
    have eq3 : x ≠ 3*k+3 := fun e => h (by rw [e]; exact qiter3 k)
    have ed0 (t : ℕ) (ht : 6*k+9≤3*t) : x ≠ 3*t := fun e => h (by rw [e]; exact diter0 k t ht)
    have ed1 (t : ℕ) (ht : 6*k+9≤3*t) : x ≠ 3*t+2 := fun e => h (by rw [e]; exact diter1 k t ht)
    have ei0 (t : ℕ) (ht : 6*k+9≤3*t) : x ≠ 3*t+1 := fun e => h (by rw [e]; exact iiter0 k t ht)
    by_cases h0 : x < 3*k+4
    · have := es0 (x/3); have := es2 ((x-4)/3); have := es4 (x/3); omega
    by_cases h1 : x < 6*k+8
    · have := es5 ((x-(3*k+4))/3); have := es1 ((x-(3*k+6))/3); have := es3 ((x-(3*k+8))/3); omega
    have := ed0 (x/3); have := ed1 (x/3); have := ei0 (x/3); omega
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · rw [fiter0]; omega
    · rw [fiter1]; omega
    · rw [fiter2]; omega
    · rw [fiter3]; omega
    · rw [fiter4]; omega
open OMA.S_oeis_a014525
private def s01 := Equiv.swap (0 : Fin 3) 1
private def s02 := Equiv.swap (0 : Fin 3) 2
private def rowPerm (n : ℕ) := (joinRows n).permCongr ((Equiv.refl (Fin n)).prodCongr s02)
private theorem row_mem (n : ℕ) : rowPerm n ∈ shuffleGroup n := by
  let R := invShuffle n 1
  have hr : R ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have eq : rowPerm n = R⁻¹ * pile n s02 * R := by
    ext x : 1
    simp [R, rowPerm, Equiv.permCongr, pile, invShuffle, Equiv.Perm.mul_apply]
    rfl
  rw [eq]; exact (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ((shuffleGroup n).inv_mem hr) (pile_mem n s02)) hr
private theorem pile_val {n : ℕ} (x : Fin (3*n)) : ((pile n s01 x).val) =
  if x.val<n then x.val+n else if x.val<2*n then x.val-n else x.val := by
  change x.val % n + n * (s01 ⟨x.val/n,_⟩).val = _
  have hh := Nat.mod_add_div x.val n
  have hn : 0<n := by have := x.isLt; omega
  have hd : x.val / n < 3 := (Nat.div_lt_iff_lt_mul hn).2 x.isLt
  have hm := Nat.mod_lt x.val hn
  have aux (i : Fin 3) : (s01 i).val = (if i.val=0 then 1 else if i.val=1 then 0 else 2) := by fin_cases i <;> decide
  rw [aux]; simp only
  have hnn : 0 ≤ x.val/n := Nat.zero_le _
  rcases (show x.val/n=0 ∨ x.val/n=1 ∨ x.val/n=2 by omega) with h|h|h <;> simp [h] at hh ⊢ <;> split_ifs <;> omega
private theorem row_val {n : ℕ} (x : Fin (3*n)) : (rowPerm n x).val = row x.val := by
  change (s02 ⟨x.val%3,_⟩).val + 3*(x.val/3) = _
  have hd := Nat.mod_lt x.val (by decide : 0<3)
  have aux (i : Fin 3) : (s02 i).val = (if i.val=0 then 2 else if i.val=1 then 1 else 0) := by fin_cases i <;> decide
  rw [aux]; unfold row
  rcases (show x.val%3=0 ∨ x.val%3=1 ∨ x.val%3=2 by omega) with h|h|h <;> simp [h] <;> omega
private def word (n : ℕ) := pile n s01 * rowPerm n
private theorem word_val {n} (x : Fin (3*n)) : (word n x).val = ab n x.val := by
  simp only [word, Equiv.Perm.mul_apply, pile_val, row_val, ab]
private theorem pow_val (m n) (x : Fin (3*n)) : ((word n ^ m) x).val = (ab n)^[m] x.val := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply, word_val]
theorem exists_five_support (k : ℕ) : ∃ p ∈ shuffleGroup (3*k+4), ∀ x,
    p x ≠ x ↔ x.val=3*k ∨ x.val=6*k+6 ∨ x.val=6*k+8 ∨ x.val=3*k+2 ∨ x.val=6*k+4 := by
  refine ⟨word _ ^ 12, Subgroup.pow_mem _ (Subgroup.mul_mem _ (pile_mem _ _) (row_mem _)) _, ?_⟩
  intro x; rw [← Fin.val_ne_iff, pow_val]; exact support ..
open OMA.S_oeis_a014525 MulAction
open scoped Pointwise
private def cycleG (k : ℕ) : shuffleGroup (3*k+4) :=
  ⟨word _ ^ 12, Subgroup.pow_mem _ (Subgroup.mul_mem _ (pile_mem _ _) (row_mem _)) _⟩
private def cidx (k : ℕ) (i : Fin 5) : Fin (3*(3*k+4)) :=
  ⟨![3*k,6*k+8,6*k+4,6*k+6,3*k+2] i, by fin_cases i <;> simp <;> omega⟩
private theorem cyc_step (k : ℕ) (i : Fin 5) : cycleG k • cidx k i = cidx k (i+1) := by
  apply Fin.ext; change ((word _ ^ 12) _).val = _; rw [pow_val]; fin_cases i
  · exact fiter0 k
  · exact fiter2 k
  · exact fiter4 k
  · exact fiter1 k
  · exact fiter3 k
private theorem cyc_pow (k j : ℕ) : cycleG k ^ j • cidx k 0 = cidx k (Fin.ofNat 5 j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_smul,ih,cyc_step]; congr 1; apply Fin.ext; simp [Fin.ofNat,Fin.val_add]
private theorem five_block {k} {B : Set (Fin (3*(3*k+4)))} (hb : IsBlock (shuffleGroup (3*k+4)) B)
    (hz : cidx k 0 ∈ B) (hnt : ¬B.Subsingleton) : ∀ i, cidx k i ∈ B := by
  have h : cycleG k ∈ stabilizer _ B := by
    apply ShuffleBlocks.five_stabilizes _ (cidx k 0) _ _ hb hz hnt
    · rw [cyc_pow]; rfl
    · intro x hx; change (word _ ^ 12) x ≠ x at hx
      rw [← Fin.val_ne_iff, pow_val, support] at hx
      rcases hx with h|h|h|h|h
      · exact ⟨0, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨3, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨1, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨4, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨2, by rw [cyc_pow]; exact Fin.ext h⟩
  intro i; have hi := (stabilizer _ B).pow_mem h i.val
  have ez := Set.smul_mem_smul_set (a := cycleG k ^ i.val) hz
  rw [show cycleG k ^ i.val • B = B from hi, cyc_pow] at ez; rwa [show Fin.ofNat 5 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at ez
theorem primitive_one (k : ℕ) : IsPreprimitive (shuffleGroup (3*k+4)) (Fin (3*(3*k+4))) := by
  let n := 3*k+4
  let G := shuffleGroup n
  letI : IsPretransitive G (Fin (3*n)) := ShuffleTransitive.transitive n (by dsimp [n]; omega)
  apply IsPreprimitive.of_isTrivialBlock_base (cidx k 0)
  intro B hz hb; by_cases hnt : B.Subsingleton
  · exact Or.inl hnt
  right
  have hc := five_block hb hz hnt
  let H := stabilizer (Equiv.Perm (Fin (3*n))) B
  have keep {p : Equiv.Perm (Fin (3*n))} (hp : p∈G) {x : Fin (3*n)} (hx : x∈B) (hy : p x∈B) : p∈H :=
    hb.smul_eq_of_mem (g := (⟨p,hp⟩ : G)) hx hy
  let j : Fin n := ⟨3*k, by dsimp [n]; omega⟩
  let point (i : Fin 3) (t : Fin n) : Fin (3*n) := finProdFinEquiv (i,t)
  have pv (s : Equiv.Perm (Fin 3)) (i t) : pile n s (point i t) = point (s i) t := by simp [pile,point]
  have hm0 : point 0 j ∈ B := by convert hc 0 using 1; apply Fin.ext; change 3*k+n*0=3*k; simp
  have hm1 : point 1 j ∈ B := by
    convert hc 2 using 1; apply Fin.ext; change 3*k+n*1=6*k+4; dsimp [n]; omega
  have hpile (s : Equiv.Perm (Fin 3)) : pile n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ (s i=0 ∨ s i=1) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 1 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠1) : i=2 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (pile_mem _ _) (x := point i j)
    · rcases hi with rfl|rfl <;> assumption
    · rw [pv]; rcases hs with h|h <;> rw [h] <;> assumption
  let o : Fin n := ⟨0,by dsimp [n]; omega⟩
  have ho2 : point 2 o ∈ B := by
    convert hc 1 using 1; apply Fin.ext; change 0+n*2=6*k+8; dsimp [n]; omega
  have ho : point 0 o ∈ B := by
    let s := Equiv.swap (2 : Fin 3) 0
    have he : pile n s • B=B := hpile s
    have hx := Set.smul_mem_smul_set (a := pile n s) ho2
    rw [he] at hx; change pile n s (point 2 o) ∈ B at hx; simpa [pv,s] using hx
  have hR : invShuffle n 1 ∈ H := by
    have hr : invShuffle n 1 ∈ G := by change _ ∈ shuffleGroup n; rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
    apply keep hr ho
    have e : invShuffle n 1 (point 0 o) = point 0 o := by apply Fin.ext; rw [invShuffle_spec]; change (0%3)*n+0/3=0; simp
    rwa [e]
  have hGH : G ≤ H := by
    change shuffleGroup n ≤ H; rw [group_eq_inverse_closure]; apply (Subgroup.closure_le _).2
    rintro _ ⟨s,rfl⟩; rw [inv_factor]; exact H.mul_mem (hpile s) hR
  apply Set.eq_univ_of_forall; intro x
  obtain ⟨g,hg⟩ := exists_smul_eq G (point 0 o) x
  have hfix : g.val • B=B := hGH g.property
  have hh := Set.smul_mem_smul_set (a := g.val) ho; rw [hfix] at hh; rw [← hg]; exact hh
end ShuffleOne
namespace ShuffleOne
open OMA.S_oeis_a014525
private theorem pile12_val {n : ℕ} (x : Fin (3*n)) : ((pile n (Equiv.swap (1 : Fin 3) 2) x).val) =
  if x.val<n then x.val else if x.val<2*n then x.val+n else x.val-n := by
  change x.val % n + n * ((Equiv.swap (1 : Fin 3) 2) ⟨x.val/n,_⟩).val = _
  have hh := Nat.mod_add_div x.val n
  have hn : 0<n := by have := x.isLt; omega
  have hd : x.val / n < 3 := (Nat.div_lt_iff_lt_mul hn).2 x.isLt
  have hm := Nat.mod_lt x.val hn
  have aux (i : Fin 3) : ((Equiv.swap (1 : Fin 3) 2) i).val = (if i.val=0 then 0 else if i.val=1 then 2 else 1) := by fin_cases i <;> decide
  rw [aux]; simp only
  have hnn : 0 ≤ x.val/n := Nat.zero_le _
  rcases (show x.val/n=0 ∨ x.val/n=1 ∨ x.val/n=2 by omega) with h|h|h <;> simp [h] at hh ⊢ <;> split_ifs <;> omega
private def u (n : ℕ) := invShuffle n (Equiv.swap (1 : Fin 3) 2) * pile n (Equiv.swap (1 : Fin 3) 2)
private theorem u_mem (n : ℕ) : u n ∈ shuffleGroup n := by
  have hr : invShuffle n (Equiv.swap (1 : Fin 3) 2) ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨_,rfl⟩
  exact (shuffleGroup n).mul_mem hr (pile_mem _ _)
private theorem u_val (n : ℕ) (x : Fin (3*n)) : (u n x).val =
    let y := if x.val<n then x.val else if x.val<2*n then x.val+n else x.val-n
    (if y%3=0 then 0 else if y%3=1 then 2 else 1)*n + y/3 := by
  have aux (i : Fin 3) : ((Equiv.swap (1 : Fin 3) 2) i).val = (if i.val=0 then 0 else if i.val=1 then 2 else 1) := by fin_cases i <;> decide
  simp [u, Equiv.Perm.mul_apply, invShuffle_spec, aux, pile12_val]
private def onFive (k x : ℕ) := x=3*k ∨ x=6*k+6 ∨ x=6*k+8 ∨ x=3*k+2 ∨ x=6*k+4
private theorem overlap (k : ℕ) (hk : 0<k) (x : Fin (3*(3*k+4))) (hx : onFive k x.val) :
  onFive k (u (3*k+4) x).val ↔ (u (3*k+4) x).val=6*k+6 := by
  rw [u_val]; unfold onFive at *; dsimp only
  rcases hx with h|h|h|h|h <;> simp only [h] <;> split_ifs <;> try omega
theorem exists_three (k : ℕ) (hk : 0<k) : ∃ g ∈ shuffleGroup (3*k+4), g.IsThreeCycle := by
  let n := 3*k+4
  obtain ⟨a, ha, hs⟩ := exists_five_support k
  let b := u n * a * (u n)⁻¹
  have hb : b ∈ shuffleGroup n := (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem (u_mem _) ha) ((shuffleGroup n).inv_mem (u_mem _))
  have moved (x : Fin (3*n)) : b (u n x) ≠ u n x ↔ onFive k x.val := by
    change ((u n) (a ((u n).symm (u n x)))) ≠ _ ↔ _
    rw [Equiv.symm_apply_apply, (u n).injective.ne_iff]; exact hs x
  let y : Fin (3*n) := ⟨6*k+4, by dsimp [n]; omega⟩
  have ez : (u n y).val=6*k+6 := by
    rw [u_val]; dsimp [y,n]; split_ifs <;> try omega
  have hay : a (u n y) ≠ u n y := (hs _).2 (Or.inr (Or.inl ez))
  have hby : b (u n y) ≠ u n y := (moved _).2 (by unfold onFive; dsimp [y]; omega)
  refine ⟨a*b*a⁻¹*b⁻¹, (shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ha hb) ((shuffleGroup n).inv_mem ha)) ((shuffleGroup n).inv_mem hb), ShuffleCommutator.comm_three _ _ _ hay hby ?_⟩
  intro x h1 h2; obtain ⟨v,rfl⟩ := (u n).surjective x
  apply Fin.ext; rw [ez]; exact (overlap k hk v ((moved _).1 h2)).1 ((hs _).1 h1)
theorem alt_le_of_primitive (k : ℕ) (hk : 0<k)
    (hp : MulAction.IsPreprimitive (shuffleGroup (3*k+4)) (Fin (3*(3*k+4)))) :
    alternatingGroup _ ≤ shuffleGroup (3*k+4) := by
  obtain ⟨g,hg,h3⟩ := exists_three k hk
  exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp h3 hg
end ShuffleOne

namespace ShuffleOne
open OMA.S_oeis_a014525 Equiv Equiv.Perm
private def vFour (x : ℕ) := let b := if x<4 then x else if x<8 then x+4 else x-4
                    let r := b%3*4+b/3
                    let a := if r<4 then r+4 else if r<8 then r-4 else r
                    a%3*4+a/3
private theorem v8 : vFour 8=4 := by decide
private theorem vOverlap : ∀ x : Fin 12, onFive 0 x.val → onFive 0 (vFour x.val) → vFour x.val=4 := by unfold onFive; decide
theorem alt_le_four : alternatingGroup _ ≤ shuffleGroup 4 := by
  let R := invShuffle 4 1
  let A := pile 4 (Equiv.swap (0 : Fin 3) 1)
  let B := pile 4 (Equiv.swap (1 : Fin 3) 2)
  let V := R*A*R*B
  obtain ⟨P,hP,hPS⟩ := exists_five_support 0
  let Q := V*P*V⁻¹
  have hR : R ∈ shuffleGroup 4 := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
  have hA : A ∈ shuffleGroup 4 := pile_mem 4 _
  have hB : B ∈ shuffleGroup 4 := pile_mem 4 _
  have hV : V ∈ shuffleGroup 4 := by dsimp only [V]; repeat first | assumption | apply Subgroup.mul_mem

  have hQ := (shuffleGroup 4).mul_mem ((shuffleGroup 4).mul_mem hV hP) ((shuffleGroup 4).inv_mem hV)
  have hs (x : Fin 12) : P x ≠ x ↔ onFive 0 x.val := by
    exact hPS x
  have hsQ (x : Fin 12) : Q (V x) ≠ V x ↔ onFive 0 x.val := by
    change V (P (V.symm (V x))) ≠ V x ↔ _; rw [Equiv.symm_apply_apply,V.injective.ne_iff]; exact hs x
  have vv (x : Fin 12) : (V x).val = vFour x.val := by
    simp only [V,A,B,R,Equiv.Perm.mul_apply,invShuffle_spec,pile12_val,show Equiv.swap (0 : Fin 3) 1=s01 from rfl,pile_val]; rfl
  have e : V 8 = 4 := Fin.ext ((vv 8).trans v8)
  have ov : ∀ x : Fin 12, onFive 0 x.val → onFive 0 (V x).val → V x = 4 := by
    intro x hx hy; apply Fin.ext; rw [vv] at hy ⊢; exact vOverlap x hx hy
  have h3 := ShuffleCommutator.comm_three P Q (V 8) ((hs _).2 (by rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ((hsQ _).2 (by unfold onFive; decide)) (by
    intro x hx hy; obtain ⟨v,rfl⟩ := V.surjective x; rw [e]; exact ov v ((hsQ _).1 hy) ((hs _).1 hx))
  exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (primitive_one 0) h3 ((shuffleGroup 4).mul_mem ((shuffleGroup 4).mul_mem ((shuffleGroup 4).mul_mem hP hQ) ((shuffleGroup 4).inv_mem hP)) ((shuffleGroup 4).inv_mem hQ))
theorem alt_le_coprime (n : ℕ) (hn : 2≤n) (h : n%3≠0) : alternatingGroup _ ≤ shuffleGroup n := by
  rcases (show n=2 ∨ n=4 ∨ (∃ k, 0<k ∧ n=3*k+2) ∨ ∃ k, 0<k ∧ n=3*k+4 by
    by_cases h1 : n%3=1
    · by_cases h4 : n=4
      · simp [h4]
      · exact Or.inr (Or.inr (Or.inr ⟨(n-4)/3,by omega,by omega⟩))
    · by_cases h2 : n=2
      · simp [h2]
      · exact Or.inr (Or.inr (Or.inl ⟨n/3,by omega,by omega⟩))) with rfl|rfl|⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
  · have htop : shuffleGroup 2 = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [← a, ShuffleSupport.order_two,Nat.card_eq_fintype_card,Fintype.card_perm]; decide)
    rw [htop]; exact le_top
  · exact alt_le_four
  · exact ShuffleSupport.alt_le_two k hk
  · exact alt_le_of_primitive k hk (primitive_one k)
end ShuffleOne

namespace ShuffleSupport
open OMA.S_oeis_a014525
theorem order_of_alt_le (n : ℕ) (hn : 2 ≤ n) (ha : alternatingGroup _ ≤ shuffleGroup n) :
    (4 ∣ n → 2*a n=(3*n).factorial) ∧ (¬4 ∣ n → a n=(3*n).factorial) := by
  constructor
  · rintro ⟨k,rfl⟩
    have eq := le_antisymm (group_le_alt_four k) ha
    haveI : Nontrivial (Fin (3*(4*k))) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [a,eq,two_mul_nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  · intro h4
    have ht : shuffleGroup n=⊤ := by
      by_cases h2 : n%2=0
      · have eq : n=4*(n/4)+2 := by omega
        generalize hk : n/4=k at eq; rw [eq] at ha ⊢; exact group_top_four_add_two k ha
      · let p := pile n s01
        have h : Equiv.Perm.sign p = -1 := by
          rw [show Equiv.Perm.sign p = _ from sign_pile _ _, show Equiv.Perm.sign s01 = -1 by decide]
          exact (show Odd n from ⟨n/2,by omega⟩).neg_one_pow
        exact top_of_odd_mem ha (pile_mem _ _) h
    rw [a,ht,Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
theorem order_coprime (n : ℕ) (hn : 2 ≤ n) (h : n%3≠0) :
    (4 ∣ n → 2*a n=(3*n).factorial) ∧ (¬4 ∣ n → a n=(3*n).factorial) :=
  order_of_alt_le n hn (ShuffleOne.alt_le_coprime n hn h)
end ShuffleSupport

namespace ShuffleMixed
open OMA.S_oeis_a014525 Equiv Equiv.Perm
def rowPerm (n : ℕ) (s : Perm (Fin 3)) := (joinRows n).permCongr ((Equiv.refl (Fin n)).prodCongr s)
def paired (n : ℕ) := Subgroup.closure (Set.range (pile n) ∪ Set.range (rowPerm n))
private def link (n) (x y : Fin (3*n)) := ∃ g ∈ paired n, g x=y
private theorem chain {n} {x y z : Fin (3*n)} (h : link n x y) (j : link n y z) : link n x z := by
  obtain ⟨g,hg,rfl⟩ := h; obtain ⟨f,hf,rfl⟩ := j; exact ⟨f*g,(paired n).mul_mem hf hg,rfl⟩
private theorem pile_link {n} (x y : Fin (3*n)) (h : x.val%n=y.val%n) : link n x y := by
  have hn : 0<n := by have := x.isLt; omega
  let i : Fin 3 := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).2 x.isLt⟩
  let j : Fin 3 := ⟨y.val/n,(Nat.div_lt_iff_lt_mul hn).2 y.isLt⟩
  refine ⟨pile n (swap i j),Subgroup.subset_closure (Or.inl ⟨_,rfl⟩),Fin.ext ?_⟩
  change x.val%n + n*((swap i j i).val) = y.val
  rw [swap_apply_left,h]; exact Nat.mod_add_div _ _
private theorem row_link {n} (x y : Fin (3*n)) (h : x.val/3=y.val/3) : link n x y := by
  let i : Fin 3 := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
  let j : Fin 3 := ⟨y.val%3,Nat.mod_lt _ (by decide)⟩
  refine ⟨rowPerm n (swap i j),Subgroup.subset_closure (Or.inr ⟨_,rfl⟩),Fin.ext ?_⟩
  change (swap i j i).val+3*(x.val/3)=y.val
  rw [swap_apply_left,h]; exact Nat.mod_add_div _ _
private theorem descend {n} (hc : n%3≠0) (x : Fin (3*n)) (hx : 0<x.val) : ∃ y, y.val<x.val ∧ link n x y := by
  have hn : 0<n := by have := x.isLt; omega
  by_cases hb : n≤x.val
  · let y : Fin (3*n) := ⟨x.val%n,by have := Nat.mod_lt x.val hn; omega⟩
    exact ⟨y,lt_of_lt_of_le (Nat.mod_lt _ hn) hb,pile_link _ _ (Nat.mod_mod ..).symm⟩
  let y : Fin (3*n) := ⟨x.val-1,by have := x.isLt; omega⟩
  refine ⟨y,by dsimp [y]; omega,?_⟩
  by_cases hd : x.val%3=0
  · let u : Fin (3*n) := ⟨x.val+n,by omega⟩
    let v : Fin (3*n) := ⟨(x.val-1)+n,by omega⟩
    apply chain (y:=u) (pile_link _ _ (by simp [u]))
    apply chain (y:=v) (row_link _ _ (by dsimp [u,v]; omega))
    exact pile_link _ _ (by simp [v,y])
  · exact row_link _ _ (by dsimp [y]; omega)
theorem transitive {n} (hc : n%3≠0) : MulAction.IsPretransitive (paired n) (Fin (3*n)) := by
  have hz (x : Fin (3*n)) : ∃ g ∈ paired n,(g x).val=0 := by
    induction h : x.val using Nat.strong_induction_on generalizing x with
    | h t ih =>
      by_cases e : t=0
      · exact ⟨1,(paired n).one_mem,h.trans e⟩
      obtain ⟨y,hy,g,hg,he⟩ := descend hc x (by omega)
      obtain ⟨f,hf,h0⟩ := ih y.val (by omega) y rfl
      exact ⟨f*g,(paired n).mul_mem hf hg,by simpa only [mul_apply,he] using h0⟩
  constructor; intro x y
  obtain ⟨p,hp,e⟩ := hz x; obtain ⟨q,hq,f⟩ := hz y
  have he : p x=q y := Fin.ext (e.trans f.symm)
  exact ⟨⟨q⁻¹*p,(paired n).mul_mem ((paired n).inv_mem hq) hp⟩, show q.symm (p x)=y by rw [he,q.symm_apply_apply]⟩
end ShuffleMixed

namespace ShuffleMixed
open OMA.S_oeis_a014525
theorem pile_m (n) (s) : pile n s ∈ paired n := Subgroup.subset_closure (Or.inl ⟨s,rfl⟩)
theorem row_m (n) (s) : rowPerm n s ∈ paired n := Subgroup.subset_closure (Or.inr ⟨s,rfl⟩)
end ShuffleMixed

namespace ShuffleSupport
namespace Small2
open OMA.S_oeis_a014525 MulAction
open scoped Pointwise
private def cycleG (k : ℕ) : ShuffleMixed.paired (3*k+2) :=
  ⟨word _ ^ 6, Subgroup.pow_mem _ (Subgroup.mul_mem _ (ShuffleMixed.pile_m _ _) (show rowPerm _ ∈ _ from ShuffleMixed.row_m _ s01)) _⟩
private def cidx (k : ℕ) (i : Fin 5) : Fin (3*(3*k+2)) :=
  ⟨![3*k,6*k+3,6*k+4,3*k+1,6*k+2] i, by fin_cases i <;> simp <;> omega⟩
private theorem cyc_step (k : ℕ) (i : Fin 5) : cycleG k • cidx k i = cidx k (i+1) := by
  apply Fin.ext; change ((word _ ^ 6) _).val = _; rw [pow_val]; fin_cases i
  · exact fiveiter0 k
  · exact fiveiter1 k
  · exact fiveiter2 k
  · exact fiveiter3 k
  · exact fiveiter4 k
private theorem cyc_pow (k j : ℕ) : cycleG k ^ j • cidx k 0 = cidx k (Fin.ofNat 5 j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_smul,ih,cyc_step]; congr 1; apply Fin.ext; simp [Fin.ofNat,Fin.val_add]
private theorem five_block {k} {B : Set (Fin (3*(3*k+2)))} (hb : IsBlock (ShuffleMixed.paired (3*k+2)) B)
    (hz : cidx k 0 ∈ B) (hnt : ¬B.Subsingleton) : ∀ i, cidx k i ∈ B := by
  have h : cycleG k ∈ stabilizer _ B := by
    apply ShuffleBlocks.five_stabilizes _ (cidx k 0) _ _ hb hz hnt
    · rw [cyc_pow]; rfl
    · intro x hx; change (word _ ^ 6) x ≠ x at hx
      rw [← Fin.val_ne_iff, pow_val, five_support] at hx
      rcases hx with h|h|h|h|h
      · exact ⟨0, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨1, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨2, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨3, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨4, by rw [cyc_pow]; exact Fin.ext h⟩
  intro i; have hi := (stabilizer _ B).pow_mem h i.val
  have ez := Set.smul_mem_smul_set (a := cycleG k ^ i.val) hz
  rw [show cycleG k ^ i.val • B = B from hi, cyc_pow] at ez; rwa [show Fin.ofNat 5 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at ez
theorem primitive_two (k : ℕ) : IsPreprimitive (ShuffleMixed.paired (3*k+2)) (Fin (3*(3*k+2))) := by
  let n := 3*k+2
  let G := ShuffleMixed.paired n
  letI : IsPretransitive G (Fin (3*n)) := ShuffleMixed.transitive (by dsimp [n]; omega)
  apply IsPreprimitive.of_isTrivialBlock_base (cidx k 0)
  intro B hz hb; by_cases hnt : B.Subsingleton
  · exact Or.inl hnt
  right
  have hc := five_block hb hz hnt
  let H := stabilizer (Equiv.Perm (Fin (3*n))) B
  have keep {p : Equiv.Perm (Fin (3*n))} (hp : p∈G) {x : Fin (3*n)} (hx : x∈B) (hy : p x∈B) : p∈H :=
    hb.smul_eq_of_mem (g := (⟨p,hp⟩ : G)) hx hy
  let j : Fin n := ⟨3*k, by dsimp [n]; omega⟩
  let point (i : Fin 3) (t : Fin n) : Fin (3*n) := finProdFinEquiv (i,t)
  have pv (s : Equiv.Perm (Fin 3)) (i t) : pile n s (point i t) = point (s i) t := by simp [pile,point]
  have hm0 : point 0 j ∈ B := by convert hc 0 using 1; apply Fin.ext; change 3*k+n*0=3*k; simp
  have hm1 : point 1 j ∈ B := by
    convert hc 4 using 1; apply Fin.ext; change 3*k+n*1=6*k+2; dsimp [n]; omega
  have hpile (s : Equiv.Perm (Fin 3)) : pile n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ (s i=0 ∨ s i=1) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 1 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠1) : i=2 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (ShuffleMixed.pile_m _ _) (x := point i j)
    · rcases hi with rfl|rfl <;> assumption
    · rw [pv]; rcases hs with h|h <;> rw [h] <;> assumption
  let o : Fin n := ⟨0,by dsimp [n]; omega⟩
  have ho2 : point 2 o ∈ B := by
    convert hc 2 using 1; apply Fin.ext; change 0+n*2=6*k+4; dsimp [n]; omega
  have ho : point 0 o ∈ B := by
    let s := Equiv.swap (2 : Fin 3) 0
    have he : pile n s • B=B := hpile s
    have hx := Set.smul_mem_smul_set (a := pile n s) ho2
    rw [he] at hx; change pile n s (point 2 o) ∈ B at hx; simpa [pv,s] using hx
  let r : Fin n := ⟨k,by dsimp [n]; omega⟩
  let rowpt (i : Fin 3) := joinRows n (r,i)
  have rv (s : Equiv.Perm (Fin 3)) (i) : ShuffleMixed.rowPerm n s (rowpt i)=rowpt (s i) := by simp [ShuffleMixed.rowPerm,rowpt]
  have row0 : rowpt 0 ∈ B := by convert hc 0 using 1; apply Fin.ext; change 0+3*k=3*k; omega
  have row1 : rowpt 1 ∈ B := by convert hc 3 using 1; apply Fin.ext; change 1+3*k=3*k+1; omega
  have hrow (s : Equiv.Perm (Fin 3)) : ShuffleMixed.rowPerm n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ (s i=0 ∨ s i=1) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 1 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠1) : i=2 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (ShuffleMixed.row_m _ _) (x := rowpt i)
    · rcases hi with rfl|rfl <;> assumption
    · rw [rv]; rcases hs with h|h <;> rw [h] <;> assumption
  have hGH : G ≤ H := by
    apply (Subgroup.closure_le _).2
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩); exact hpile s; exact hrow s
  apply Set.eq_univ_of_forall; intro x
  obtain ⟨g,hg⟩ := exists_smul_eq G (point 0 o) x
  have hfix : g.val • B=B := hGH g.property
  have hh := Set.smul_mem_smul_set (a := g.val) ho; rw [hfix] at hh; rw [← hg]; exact hh
end Small2
end ShuffleSupport

namespace ShuffleOne
namespace Small4
open OMA.S_oeis_a014525 MulAction
open scoped Pointwise
private def cycleG (k : ℕ) : ShuffleMixed.paired (3*k+4) :=
  ⟨word _ ^ 12, Subgroup.pow_mem _ (Subgroup.mul_mem _ (ShuffleMixed.pile_m _ _) (show rowPerm _ ∈ _ from ShuffleMixed.row_m _ s02)) _⟩
private def cidx (k : ℕ) (i : Fin 5) : Fin (3*(3*k+4)) :=
  ⟨![3*k,6*k+8,6*k+4,6*k+6,3*k+2] i, by fin_cases i <;> simp <;> omega⟩
private theorem cyc_step (k : ℕ) (i : Fin 5) : cycleG k • cidx k i = cidx k (i+1) := by
  apply Fin.ext; change ((word _ ^ 12) _).val = _; rw [pow_val]; fin_cases i
  · exact fiter0 k
  · exact fiter2 k
  · exact fiter4 k
  · exact fiter1 k
  · exact fiter3 k
private theorem cyc_pow (k j : ℕ) : cycleG k ^ j • cidx k 0 = cidx k (Fin.ofNat 5 j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_smul,ih,cyc_step]; congr 1; apply Fin.ext; simp [Fin.ofNat,Fin.val_add]
private theorem five_block {k} {B : Set (Fin (3*(3*k+4)))} (hb : IsBlock (ShuffleMixed.paired (3*k+4)) B)
    (hz : cidx k 0 ∈ B) (hnt : ¬B.Subsingleton) : ∀ i, cidx k i ∈ B := by
  have h : cycleG k ∈ stabilizer _ B := by
    apply ShuffleBlocks.five_stabilizes _ (cidx k 0) _ _ hb hz hnt
    · rw [cyc_pow]; rfl
    · intro x hx; change (word _ ^ 12) x ≠ x at hx
      rw [← Fin.val_ne_iff, pow_val, support] at hx
      rcases hx with h|h|h|h|h
      · exact ⟨0, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨3, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨1, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨4, by rw [cyc_pow]; exact Fin.ext h⟩
      · exact ⟨2, by rw [cyc_pow]; exact Fin.ext h⟩
  intro i; have hi := (stabilizer _ B).pow_mem h i.val
  have ez := Set.smul_mem_smul_set (a := cycleG k ^ i.val) hz
  rw [show cycleG k ^ i.val • B = B from hi, cyc_pow] at ez; rwa [show Fin.ofNat 5 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at ez
theorem primitive_one (k : ℕ) : IsPreprimitive (ShuffleMixed.paired (3*k+4)) (Fin (3*(3*k+4))) := by
  let n := 3*k+4
  let G := ShuffleMixed.paired n
  letI : IsPretransitive G (Fin (3*n)) := ShuffleMixed.transitive (by dsimp [n]; omega)
  apply IsPreprimitive.of_isTrivialBlock_base (cidx k 0)
  intro B hz hb; by_cases hnt : B.Subsingleton
  · exact Or.inl hnt
  right
  have hc := five_block hb hz hnt
  let H := stabilizer (Equiv.Perm (Fin (3*n))) B
  have keep {p : Equiv.Perm (Fin (3*n))} (hp : p∈G) {x : Fin (3*n)} (hx : x∈B) (hy : p x∈B) : p∈H :=
    hb.smul_eq_of_mem (g := (⟨p,hp⟩ : G)) hx hy
  let j : Fin n := ⟨3*k, by dsimp [n]; omega⟩
  let point (i : Fin 3) (t : Fin n) : Fin (3*n) := finProdFinEquiv (i,t)
  have pv (s : Equiv.Perm (Fin 3)) (i t) : pile n s (point i t) = point (s i) t := by simp [pile,point]
  have hm0 : point 0 j ∈ B := by convert hc 0 using 1; apply Fin.ext; change 3*k+n*0=3*k; simp
  have hm1 : point 1 j ∈ B := by
    convert hc 2 using 1; apply Fin.ext; change 3*k+n*1=6*k+4; dsimp [n]; omega
  have hpile (s : Equiv.Perm (Fin 3)) : pile n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ (s i=0 ∨ s i=1) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 1 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠1) : i=2 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (ShuffleMixed.pile_m _ _) (x := point i j)
    · rcases hi with rfl|rfl <;> assumption
    · rw [pv]; rcases hs with h|h <;> rw [h] <;> assumption
  let o : Fin n := ⟨0,by dsimp [n]; omega⟩
  have ho2 : point 2 o ∈ B := by
    convert hc 1 using 1; apply Fin.ext; change 0+n*2=6*k+8; dsimp [n]; omega
  have ho : point 0 o ∈ B := by
    let s := Equiv.swap (2 : Fin 3) 0
    have he : pile n s • B=B := hpile s
    have hx := Set.smul_mem_smul_set (a := pile n s) ho2
    rw [he] at hx; change pile n s (point 2 o) ∈ B at hx; simpa [pv,s] using hx
  let r : Fin n := ⟨k,by dsimp [n]; omega⟩
  let rowpt (i : Fin 3) := joinRows n (r,i)
  have rv (s : Equiv.Perm (Fin 3)) (i) : ShuffleMixed.rowPerm n s (rowpt i)=rowpt (s i) := by simp [ShuffleMixed.rowPerm,rowpt]
  have row0 : rowpt 0 ∈ B := by convert hc 0 using 1; apply Fin.ext; change 0+3*k=3*k; omega
  have row1 : rowpt 2 ∈ B := by convert hc 4 using 1; apply Fin.ext; change 2+3*k=3*k+2; omega
  have hrow (s : Equiv.Perm (Fin 3)) : ShuffleMixed.rowPerm n s ∈ H := by
    have ex : ∃ i : Fin 3, (i=0 ∨ i=2) ∧ (s i=0 ∨ s i=2) := by
      by_contra! h
      have h0 := h 0 (Or.inl rfl); have h1 := h 2 (Or.inr rfl)
      have eq2 (i : Fin 3) (a : i≠0) (b : i≠2) : i=1 := by fin_cases i <;> simp_all
      have := s.injective ((eq2 _ h0.1 h0.2).trans (eq2 _ h1.1 h1.2).symm); contradiction
    obtain ⟨i,hi,hs⟩ := ex
    apply keep (ShuffleMixed.row_m _ _) (x := rowpt i)
    · rcases hi with rfl|rfl <;> assumption
    · rw [rv]; rcases hs with h|h <;> rw [h] <;> assumption
  have hGH : G ≤ H := by
    apply (Subgroup.closure_le _).2
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩); exact hpile s; exact hrow s
  apply Set.eq_univ_of_forall; intro x
  obtain ⟨g,hg⟩ := exists_smul_eq G (point 0 o) x
  have hfix : g.val • B=B := hGH g.property
  have hh := Set.smul_mem_smul_set (a := g.val) ho; rw [hfix] at hh; rw [← hg]; exact hh
end Small4
end ShuffleOne

namespace ShuffleSupport
namespace S2c1
open OMA.S_oeis_a014525 Equiv Equiv.Perm
theorem five (k : ℕ) : ∃ p ∈ ShuffleMixed.paired (3*k+2), ∀ x,
    p x ≠ x ↔ x.val=3*k ∨ x.val=6*k+3 ∨ x.val=6*k+4 ∨ x.val=3*k+1 ∨ x.val=6*k+2 := by
  refine ⟨word _ ^ 6, Subgroup.pow_mem _ (Subgroup.mul_mem _ (ShuffleMixed.pile_m _ _) (show rowPerm _ ∈ _ from ShuffleMixed.row_m _ _)) _, ?_⟩
  intro x; rw [← Fin.val_ne_iff, pow_val]; exact five_support ..
private def V (n : ℕ) := ShuffleMixed.rowPerm n (swap (1:Fin 3) 2) * pile n (swap (0:Fin 3) 2)
private def P (n x : ℕ) := if x<n then x+2*n else if x<2*n then x else x-2*n
private def F (n x : ℕ) := let y := P n x; 3*(y/3)+(if y%3=1 then 2 else if y%3=2 then 1 else y%3)
private def S (k v : ℕ) := v=3*k ∨ v=6*k+3 ∨ v=6*k+4 ∨ v=3*k+1 ∨ v=6*k+2
private theorem Vval (n) (x : Fin (3*n)) : (V n x).val = F n x.val := by
  have hn : 0<n := by have := x.isLt; omega
  let t : Fin 3 := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).2 x.isLt⟩
  have e : ((pile n (swap (0:Fin 3) 2)) x).val=P n x.val := by
    change x.val%n + n*(swap (0:Fin 3) 2 t).val=_
    have hd := Nat.mod_add_div x.val n; have hm := Nat.mod_lt x.val hn
    change x.val%n + n*t.val=x.val at hd
    generalize ht : t = tt at hd ⊢
    fin_cases tt
    · change x.val%n+n*0=x.val at hd; change x.val%n+n*2=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*1=x.val at hd; change x.val%n+n*1=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*2=x.val at hd; change x.val%n+n*0=P n x.val; unfold P; split_ifs <;> omega
  let z := (pile n (swap (0:Fin 3) 2)) x
  let u : Fin 3 := ⟨z.val%3,Nat.mod_lt _ (by decide)⟩
  have uv (u : Fin 3) : (swap (1:Fin 3) 2 u).val = if u.val=1 then 2 else if u.val=2 then 1 else u.val := by fin_cases u <;> decide
  change (swap (1:Fin 3) 2 u).val + 3*(z.val/3) = _
  rw [uv u]; change (if z.val%3=1 then 2 else if z.val%3=2 then 1 else z.val%3)+3*(z.val/3)=_
  change z.val=P n x.val at e; rw [e]; exact Nat.add_comm ..
private theorem overlap (k x : ℕ) (hk : 0<k) (hx : S k x) (hy : S k (F (3*k+2) x)) : F (3*k+2) x=6*k+3 := by
  unfold F P at *; dsimp only at *; unfold S at hx hy; split_ifs at * <;> omega
private theorem fixed (k : ℕ) (hk : 0<k) : F (3*k+2) (6*k+3)=6*k+3 := by unfold F P; dsimp only; split_ifs <;> omega
theorem alt (k : ℕ) (hk : 0<k) : alternatingGroup _ ≤ ShuffleMixed.paired (3*k+2) := by
  let n := (3*k+2); let G := ShuffleMixed.paired n
  obtain ⟨p,hp,hs⟩ := five k
  let v := V n; have hv : v ∈ G := G.mul_mem (ShuffleMixed.row_m _ _) (ShuffleMixed.pile_m _ _)
  let q := v*p*v⁻¹; have hq : q∈G := G.mul_mem (G.mul_mem hv hp) (G.inv_mem hv)
  have eq (x : Fin (3*n)) : q (v x) ≠ v x ↔ S k x.val := by change v (p (v.symm (v x)))≠_ ↔ _; rw [v.symm_apply_apply,v.injective.ne_iff]; exact hs x
  let z : Fin (3*n) := ⟨6*k+3,by dsimp [n]; omega⟩
  have ez : v z=z := Fin.ext ((Vval n z).trans (fixed k hk))
  have hz : S k z.val := by dsimp [S,z]; omega
  have hm := (eq z).2 hz; rw [ez] at hm
  have h3 := ShuffleCommutator.comm_three p q z ((hs _).2 hz) hm (by
    intro x h1 h2; obtain ⟨y,rfl⟩ := v.surjective x; apply Fin.ext
    exact (Vval n y).trans (overlap k _ hk ((eq _).1 h2) (by rw [← Vval]; exact (hs _).1 h1)))
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (Small2.primitive_two k) h3
  exact G.mul_mem (G.mul_mem (G.mul_mem hp hq) (G.inv_mem hp)) (G.inv_mem hq)
end S2c1
end ShuffleSupport

namespace ShuffleOne
namespace S4c1
open OMA.S_oeis_a014525 Equiv Equiv.Perm
theorem five (k : ℕ) : ∃ p ∈ ShuffleMixed.paired (3*k+4), ∀ x,
    p x ≠ x ↔ x.val=3*k ∨ x.val=6*k+6 ∨ x.val=6*k+8 ∨ x.val=3*k+2 ∨ x.val=6*k+4 := by
  refine ⟨word _ ^ 12, Subgroup.pow_mem _ (Subgroup.mul_mem _ (ShuffleMixed.pile_m _ _) (show rowPerm _ ∈ _ from ShuffleMixed.row_m _ _)) _, ?_⟩
  intro x; rw [← Fin.val_ne_iff, pow_val]; exact support ..
private def V (n : ℕ) := ShuffleMixed.rowPerm n (swap (0:Fin 3) 1) * pile n (swap (1:Fin 3) 2)
private def P (n x : ℕ) := if x<n then x else if x<2*n then x+n else x-n
private def F (n x : ℕ) := let y := P n x; 3*(y/3)+(if y%3=0 then 1 else if y%3=1 then 0 else y%3)
private def S (k v : ℕ) := v=3*k ∨ v=6*k+6 ∨ v=6*k+8 ∨ v=3*k+2 ∨ v=6*k+4
private theorem Vval (n) (x : Fin (3*n)) : (V n x).val = F n x.val := by
  have hn : 0<n := by have := x.isLt; omega
  let t : Fin 3 := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).2 x.isLt⟩
  have e : ((pile n (swap (1:Fin 3) 2)) x).val=P n x.val := by
    change x.val%n + n*(swap (1:Fin 3) 2 t).val=_
    have hd := Nat.mod_add_div x.val n; have hm := Nat.mod_lt x.val hn
    change x.val%n + n*t.val=x.val at hd
    generalize ht : t = tt at hd ⊢
    fin_cases tt
    · change x.val%n+n*0=x.val at hd; change x.val%n+n*0=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*1=x.val at hd; change x.val%n+n*2=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*2=x.val at hd; change x.val%n+n*1=P n x.val; unfold P; split_ifs <;> omega
  let z := (pile n (swap (1:Fin 3) 2)) x
  let u : Fin 3 := ⟨z.val%3,Nat.mod_lt _ (by decide)⟩
  have uv (u : Fin 3) : (swap (0:Fin 3) 1 u).val = if u.val=0 then 1 else if u.val=1 then 0 else u.val := by fin_cases u <;> decide
  change (swap (0:Fin 3) 1 u).val + 3*(z.val/3) = _
  rw [uv u]; change (if z.val%3=0 then 1 else if z.val%3=1 then 0 else z.val%3)+3*(z.val/3)=_
  change z.val=P n x.val at e; rw [e]; exact Nat.add_comm ..
private theorem overlap (k x : ℕ) (hk : 0<k) (hx : S k x) (hy : S k (F (3*k+4) x)) : F (3*k+4) x=3*k+2 := by
  unfold F P at *; dsimp only at *; unfold S at hx hy; split_ifs at * <;> omega
private theorem fixed (k : ℕ) (hk : 0<k) : F (3*k+4) (3*k+2)=3*k+2 := by unfold F P; dsimp only; split_ifs <;> omega
theorem alt (k : ℕ) (hk : 0<k) : alternatingGroup _ ≤ ShuffleMixed.paired (3*k+4) := by
  let n := (3*k+4); let G := ShuffleMixed.paired n
  obtain ⟨p,hp,hs⟩ := five k
  let v := V n; have hv : v ∈ G := G.mul_mem (ShuffleMixed.row_m _ _) (ShuffleMixed.pile_m _ _)
  let q := v*p*v⁻¹; have hq : q∈G := G.mul_mem (G.mul_mem hv hp) (G.inv_mem hv)
  have eq (x : Fin (3*n)) : q (v x) ≠ v x ↔ S k x.val := by change v (p (v.symm (v x)))≠_ ↔ _; rw [v.symm_apply_apply,v.injective.ne_iff]; exact hs x
  let z : Fin (3*n) := ⟨3*k+2,by dsimp [n]; omega⟩
  have ez : v z=z := Fin.ext ((Vval n z).trans (fixed k hk))
  have hz : S k z.val := by dsimp [S,z]; omega
  have hm := (eq z).2 hz; rw [ez] at hm
  have h3 := ShuffleCommutator.comm_three p q z ((hs _).2 hz) hm (by
    intro x h1 h2; obtain ⟨y,rfl⟩ := v.surjective x; apply Fin.ext
    exact (Vval n y).trans (overlap k _ hk ((eq _).1 h2) (by rw [← Vval]; exact (hs _).1 h1)))
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (Small4.primitive_one k) h3
  exact G.mul_mem (G.mul_mem (G.mul_mem hp hq) (G.inv_mem hp)) (G.inv_mem hq)
end S4c1
end ShuffleOne

namespace ShuffleOne
namespace S4c0
open OMA.S_oeis_a014525 Equiv Equiv.Perm
theorem five (k : ℕ) : ∃ p ∈ ShuffleMixed.paired (3*k+4), ∀ x,
    p x ≠ x ↔ x.val=3*k ∨ x.val=6*k+6 ∨ x.val=6*k+8 ∨ x.val=3*k+2 ∨ x.val=6*k+4 := by
  refine ⟨word _ ^ 12, Subgroup.pow_mem _ (Subgroup.mul_mem _ (ShuffleMixed.pile_m _ _) (show rowPerm _ ∈ _ from ShuffleMixed.row_m _ _)) _, ?_⟩
  intro x; rw [← Fin.val_ne_iff, pow_val]; exact support ..
private def V (n : ℕ) := ShuffleMixed.rowPerm n (swap (1:Fin 3) 2) * pile n (swap (1:Fin 3) 2)
private def P (n x : ℕ) := if x<n then x else if x<2*n then x+n else x-n
private def F (n x : ℕ) := let y := P n x; 3*(y/3)+(if y%3=1 then 2 else if y%3=2 then 1 else y%3)
private def S (k v : ℕ) := v=3*k ∨ v=6*k+6 ∨ v=6*k+8 ∨ v=3*k+2 ∨ v=6*k+4
private theorem Vval (n) (x : Fin (3*n)) : (V n x).val = F n x.val := by
  have hn : 0<n := by have := x.isLt; omega
  let t : Fin 3 := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).2 x.isLt⟩
  have e : ((pile n (swap (1:Fin 3) 2)) x).val=P n x.val := by
    change x.val%n + n*(swap (1:Fin 3) 2 t).val=_
    have hd := Nat.mod_add_div x.val n; have hm := Nat.mod_lt x.val hn
    change x.val%n + n*t.val=x.val at hd
    generalize ht : t = tt at hd ⊢
    fin_cases tt
    · change x.val%n+n*0=x.val at hd; change x.val%n+n*0=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*1=x.val at hd; change x.val%n+n*2=P n x.val; unfold P; split_ifs <;> omega
    · change x.val%n+n*2=x.val at hd; change x.val%n+n*1=P n x.val; unfold P; split_ifs <;> omega
  let z := (pile n (swap (1:Fin 3) 2)) x
  let u : Fin 3 := ⟨z.val%3,Nat.mod_lt _ (by decide)⟩
  have uv (u : Fin 3) : (swap (1:Fin 3) 2 u).val = if u.val=1 then 2 else if u.val=2 then 1 else u.val := by fin_cases u <;> decide
  change (swap (1:Fin 3) 2 u).val + 3*(z.val/3) = _
  rw [uv u]; change (if z.val%3=1 then 2 else if z.val%3=2 then 1 else z.val%3)+3*(z.val/3)=_
  change z.val=P n x.val at e; rw [e]; exact Nat.add_comm ..
private theorem overlap (k x : ℕ) (hk : k=0) (hx : S k x) (hy : S k (F (3*k+4) x)) : F (3*k+4) x=0 := by
  unfold F P at *; dsimp only at *; unfold S at hx hy; split_ifs at * <;> omega
private theorem fixed (k : ℕ) (hk : k=0) : F (3*k+4) (0)=0 := by unfold F P; dsimp only; split_ifs <;> omega
theorem alt (k : ℕ) (hk : k=0) : alternatingGroup _ ≤ ShuffleMixed.paired (3*k+4) := by
  let n := (3*k+4); let G := ShuffleMixed.paired n
  obtain ⟨p,hp,hs⟩ := five k
  let v := V n; have hv : v ∈ G := G.mul_mem (ShuffleMixed.row_m _ _) (ShuffleMixed.pile_m _ _)
  let q := v*p*v⁻¹; have hq : q∈G := G.mul_mem (G.mul_mem hv hp) (G.inv_mem hv)
  have eq (x : Fin (3*n)) : q (v x) ≠ v x ↔ S k x.val := by change v (p (v.symm (v x)))≠_ ↔ _; rw [v.symm_apply_apply,v.injective.ne_iff]; exact hs x
  let z : Fin (3*n) := ⟨0,by dsimp [n]; omega⟩
  have ez : v z=z := Fin.ext ((Vval n z).trans (fixed k hk))
  have hz : S k z.val := by dsimp [S,z]; omega
  have hm := (eq z).2 hz; rw [ez] at hm
  have h3 := ShuffleCommutator.comm_three p q z ((hs _).2 hz) hm (by
    intro x h1 h2; obtain ⟨y,rfl⟩ := v.surjective x; apply Fin.ext
    exact (Vval n y).trans (overlap k _ hk ((eq _).1 h2) (by rw [← Vval]; exact (hs _).1 h1)))
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (Small4.primitive_one k) h3
  exact G.mul_mem (G.mul_mem (G.mul_mem hp hq) (G.inv_mem hp)) (G.inv_mem hq)
end S4c0
end ShuffleOne
namespace ShuffleAxis
open OMA.S_oeis_a014525 Equiv Equiv.Perm
variable {N : ℕ}
def Spec (p : Perm (Fin N)) (a b : ℕ) (s : Perm (Fin 3)) := ∀ i, i<a → ∀ r : Fin 3, ∀ j, j<b → ∀ x : Fin N, x.val=(i*3+r.val)*b+j → (p x).val=(i*3+(s r).val)*b+j
def Axis (G : Subgroup (Perm (Fin N))) (a b : ℕ) := ∀ s, ∃ p ∈ G, Spec p a b s
private theorem rotm (n) : invShuffle n 1 ∈ shuffleGroup n := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
private theorem rot_at {n} (x : Fin (3*n)) (i j : ℕ) (hj : j<3) (h : x.val=i*3+j) : (invShuffle n 1 x).val=j*n+i := by
  rw [invShuffle_spec]; change (x.val%3)*n+x.val/3=_; rw [h,Nat.mul_comm i 3,Nat.mul_add_mod_self_left,Nat.mul_add_div (by decide : 0<3),Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]; simp
private theorem rotback_at {n} (x : Fin (3*n)) (i j : ℕ) (hi : i<n) (hj : j<3) (h : x.val=j*n+i) : ((invShuffle n 1).symm x).val=i*3+j := by
  let y : Fin (3*n) := ⟨i*3+j,by omega⟩
  have eq : invShuffle n 1 y=x := Fin.ext ((rot_at y i j hj rfl).trans h.symm)
  rw [← eq,Equiv.symm_apply_apply]
private theorem high (n) : Axis (shuffleGroup n) 1 n := by
  intro s; refine ⟨pile n s,pile_mem n s,?_⟩; intro i hi r j hj x hx
  have e : i=0 := by omega
  simp [e] at hx ⊢; have hn : 0<n := by omega
  have h1 : x.val/n=r.val := by rw [hx,Nat.mul_comm r.val n,Nat.mul_add_div hn,Nat.div_eq_of_lt hj,Nat.add_zero]
  have h2 : x.val%n=j := by rw [hx,Nat.mul_comm r.val n,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hj]
  change x.val%n+n*(s ⟨x.val/n,_⟩).val=_
  simp [h1,h2,Nat.add_comm,Nat.mul_comm]
private theorem swing {n a b} (hn : n=a*3*b) : Axis (shuffleGroup n) a (b*3) ↔ Axis (shuffleGroup n) (3*a) b := by
  let R := invShuffle n 1; let G := shuffleGroup n; have hR : R∈G := rotm n
  constructor
  · intro H s; obtain ⟨p,hp,hs⟩ := H s
    refine ⟨R*p*R⁻¹,G.mul_mem (G.mul_mem hR hp) (G.inv_mem hR),?_⟩
    intro I hI r j hj x hx
    have ha : 0<a := by omega
    let d := I/a; let i := I%a
    have hd : d<3 := (Nat.div_lt_iff_lt_mul ha).2 hI
    have hi : i<a := Nat.mod_lt _ ha
    have de : d*a+i=I := Nat.div_add_mod' ..
    have bd (r : Fin 3) : (i*3+r.val)*b+j<n := by
      rw [hn]; have h1 : i*3+r.val<a*3 := by have := r.isLt; omega
      calc _ < (i*3+r.val)*b+b := Nat.add_lt_add_left hj _
           _ = (i*3+r.val+1)*b := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ h1
    have e1 := rotback_at x _ d (bd r) hd (show x.val=d*n+((i*3+r.val)*b+j) by rw [hx,← de,hn]; ring)
    have e2 := hs i hi r (j*3+d) (by omega) (R.symm x) (e1.trans (by ring))
    have e3 := rot_at (p (R.symm x)) ((i*3+(s r).val)*b+j) d hd (e2.trans (by ring))
    change (R (p (R.symm x))).val=_; rw [e3,← de,hn]; ring
  · intro H s; obtain ⟨p,hp,hs⟩ := H s
    refine ⟨R⁻¹*p*R,G.mul_mem (G.mul_mem (G.inv_mem hR) hp) hR,?_⟩
    intro i hi r J hJ x hx
    let j := J/3; let d := J%3
    have hd : d<3 := Nat.mod_lt _ (by decide); have hj : j<b := by dsimp [j]; omega
    have de : j*3+d=J := Nat.div_add_mod' ..
    have bd (r : Fin 3) : (i*3+r.val)*b+j<n := by
      rw [hn]; have h1 : i*3+r.val<a*3 := by have := r.isLt; omega
      calc _ < (i*3+r.val)*b+b := Nat.add_lt_add_left hj _
           _ = (i*3+r.val+1)*b := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ h1
    have hI : d*a+i<3*a := by
      calc _ < d*a+a := Nat.add_lt_add_left hi _
           _ = (d+1)*a := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ hd
    have e1 := rot_at x ((i*3+r.val)*b+j) d hd (by rw [hx,← de]; ring)
    have e2 := hs (d*a+i) hI r j hj (R x) (e1.trans (by rw [hn]; ring))
    have e3 := rotback_at (p (R x)) _ d (bd (s r)) hd (e2.trans (by rw [hn]; ring))
    change (R.symm (p (R x))).val=_; rw [e3,← de]; ring

private theorem low (n) : Axis (shuffleGroup n) n 1 := by
  intro s; let R := invShuffle n 1
  obtain ⟨p,hp,hs⟩ := high n s
  refine ⟨R⁻¹*p*R,(shuffleGroup n).mul_mem ((shuffleGroup n).mul_mem ((shuffleGroup n).inv_mem (rotm n)) hp) (rotm n),?_⟩
  intro i hi r j hj x hx
  have : j=0 := by omega
  subst j; simp only [Nat.mul_one,Nat.add_zero] at hx ⊢
  have h1 := rot_at x i r.val r.isLt hx
  have h2 := hs 0 (by decide) r i hi (R x) (by simpa using h1)
  change (R.symm (p (R x))).val=_
  exact rotback_at _ _ _ hi (s r).isLt (by simpa using h2)
def Full (G : Subgroup (Perm (Fin N))) := ∀ a b, N=a*3*b → ((∃ k : ℕ, a=3^k) ∨ (∃ k : ℕ, b=3^k)) → Axis G a b
theorem full_actual (n) : Full (shuffleGroup n) := by
  intro a b h e
  rcases e with ⟨k,rfl⟩|⟨k,rfl⟩
  · induction k generalizing b with
    | zero => simp at h ⊢; rw [← h]; exact high n
    | succ k ih =>
      have he : n=3^k*3*b := by rw [pow_succ] at h; nlinarith only [h]
      rw [pow_succ,Nat.mul_comm (3^k) 3]; apply (swing he).mp
      apply ih; rw [he]; ring
  · induction k generalizing a with
    | zero => simp at h ⊢
              have he : a=n := by omega
              rw [he]; exact low n
    | succ k ih =>
      have he : n=a*3*3^k := by rw [pow_succ] at h; nlinarith only [h]
      rw [pow_succ]; apply (swing he).mpr; apply ih; rw [he]; ring

end ShuffleAxis

namespace ShuffleAxis
open Equiv Equiv.Perm
variable {N : ℕ}
def enc (a b : ℕ) (h : N=a*3*b) : (Fin a × Fin 3) × Fin b ≃ Fin N := ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr h.symm)
theorem enc_val {a b} (h : N=a*3*b) (i r j) : (enc a b h ((i,r),j)).val=(i.val*3+r.val)*b+j.val := by change j.val+b*(r.val+3*i.val)=_; ring
def digit {a b} (h : N=a*3*b) (s : Perm (Fin 3)) := (enc a b h).permCongr (((Equiv.refl _).prodCongr s).prodCongr (Equiv.refl _))
theorem digit_enc {a b} (h : N=a*3*b) (s) (i r j) : digit h s (enc a b h ((i,r),j))=enc a b h ((i,s r),j) := by simp [digit,Equiv.permCongr]
theorem axis_iff {a b} (h : N=a*3*b) (G : Subgroup (Perm (Fin N))) : Axis G a b ↔ ∀ s, digit h s ∈ G := by
  constructor
  · intro H s; obtain ⟨p,hp,hs⟩ := H s
    suffices p=digit h s by rwa [← this]
    ext x : 1; obtain ⟨⟨⟨i,r⟩,j⟩,rfl⟩ := (enc a b h).surjective x
    apply Fin.ext; rw [digit_enc,enc_val]; exact hs i.val i.isLt r j.val j.isLt _ (enc_val ..)
  · intro H s; refine ⟨_,H s,?_⟩; intro i hi r j hj x hx
    have e : x=enc a b h ((⟨i,hi⟩,r),⟨j,hj⟩) := Fin.ext (hx.trans (enc_val h ⟨i,hi⟩ r ⟨j,hj⟩).symm)
    rw [e,digit_enc,enc_val]
end ShuffleAxis
namespace ShuffleAxis
open Equiv Equiv.Perm
variable {N : ℕ}
def endEnc (N : ℕ) : Fin N × Fin 3 ≃ Fin (3*N) := finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))
def preEnc (N : ℕ) : Fin 3 × Fin N ≃ Fin (3*N) := finProdFinEquiv
def endLift (N : ℕ) : Perm (Fin N) →* Perm (Fin (3*N)) := (endEnc N).permCongrHom.toMonoidHom.comp {
  toFun := fun p => p.prodCongr (Equiv.refl _)
  map_one' := rfl
  map_mul' := fun _ _ => rfl }
theorem endLift_at (p : Perm (Fin N)) (x : Fin N) (d : Fin 3) : endLift N p (endEnc N (x,d)) = endEnc N (p x,d) := by
  change (endEnc N).permCongr _ _ = _; rw [permCongr_apply,Equiv.symm_apply_apply]; rfl
theorem full_endLift (G : Subgroup (Perm (Fin (3*N)))) (H : Full G) : Full (G.comap (endLift N)) := by
  intro a b h he; rw [axis_iff h]; intro s
  have h' : 3*N=a*3*(b*3) := by rw [h]; ring
  have HH := (axis_iff h' G).mp (H a (b*3) h' (by rcases he with ha|⟨k,rfl⟩; exact Or.inl ha; exact Or.inr ⟨k+1,pow_succ .. |>.symm⟩)) s
  change endLift N (digit h s) ∈ G; convert HH using 1
  ext z : 1; obtain ⟨⟨x,d⟩,rfl⟩ := (endEnc N).surjective z
  obtain ⟨⟨⟨i,r⟩,j⟩,rfl⟩ := (enc a b h).surjective x
  let J : Fin (b*3) := ⟨j.val*3+d.val,by have := j.isLt; have := d.isLt; omega⟩
  have eq (r : Fin 3) : endEnc N (enc a b h ((i,r),j),d) = enc a (b*3) h' ((i,r),J) := by
    apply Fin.ext; rw [enc_val h']; change d.val+3*(enc a b h ((i,r),j)).val = _; rw [enc_val h]; dsimp only [J]; ring
  rw [endLift_at,digit_enc,eq,eq,digit_enc]
def preLift (N : ℕ) : Perm (Fin N) →* Perm (Fin (3*N)) := (preEnc N).permCongrHom.toMonoidHom.comp {
  toFun := fun p => (Equiv.refl _).prodCongr p
  map_one' := rfl
  map_mul' := fun _ _ => rfl }
theorem preLift_at (p : Perm (Fin N)) (x : Fin N) (d : Fin 3) : preLift N p (preEnc N (d,x)) = preEnc N (d,p x) := by
  change (preEnc N).permCongr _ _ = _; rw [permCongr_apply,Equiv.symm_apply_apply]; rfl
theorem full_preLift (G : Subgroup (Perm (Fin (3*N)))) (H : Full G) : Full (G.comap (preLift N)) := by
  intro a b h he; rw [axis_iff h]; intro s
  have h' : 3*N=(3*a)*3*b := by rw [h]; ring
  have HH := (axis_iff h' G).mp (H (3*a) b h' (by rcases he with ⟨k,rfl⟩|hb; exact Or.inl ⟨k+1,by rw [pow_succ,Nat.mul_comm]⟩; exact Or.inr hb)) s
  change preLift N (digit h s) ∈ G; convert HH using 1
  ext z : 1; obtain ⟨⟨d,x⟩,rfl⟩ := (preEnc N).surjective z
  obtain ⟨⟨⟨i,r⟩,j⟩,rfl⟩ := (enc a b h).surjective x
  let J : Fin (3*a) := ⟨d.val*a+i.val,by have := d.isLt; have := i.isLt; nlinarith [Nat.mul_le_mul_right a (show d.val+1≤3 by omega)]⟩
  have eq (r : Fin 3) : preEnc N (d,enc a b h ((i,r),j)) = enc (3*a) b h' ((J,r),j) := by
    apply Fin.ext; rw [enc_val h']; change (enc a b h ((i,r),j)).val+N*d.val = _; rw [enc_val h]; dsimp only [J]; rw [h]; ring
  rw [preLift_at,digit_enc,eq,eq,digit_enc]
end ShuffleAxis
open Equiv Equiv.Perm
namespace ShuffleOverlap
open Equiv Equiv.Perm MulAction
abbrev T (m : ℕ) := (Fin 3 × Fin m) × Fin 3
def L {m} (p : Perm (Fin 3 × Fin m)) : Perm (T m) := p.prodCongr (Equiv.refl _)
def R {m} (q : Perm (Fin m × Fin 3)) : Perm (T m) := (Equiv.prodAssoc _ _ _).symm.permCongr ((Equiv.refl _).prodCongr q)
variable {m : ℕ} (G : Subgroup (Perm (T m)))
def Gates := (∀ p ∈ alternatingGroup (Fin 3 × Fin m), L p ∈ G) ∧ (∀ q ∈ alternatingGroup (Fin m × Fin 3), R q ∈ G)
private theorem two {α : Type*} [Fintype α] [DecidableEq α] (h : 4 ≤ Nat.card α) {x y u v : α} (e : x≠y) (f : u≠v) : ∃ p ∈ alternatingGroup α, p x=u ∧ p y=v := by
  letI := alternatingGroup.isMultiplyPretransitive α
  have ht : IsMultiplyPretransitive (alternatingGroup α) α 2 := isMultiplyPretransitive_of_le (n:=Nat.card α-2) (by omega) (by omega)
  obtain ⟨p,hp,hq⟩ := (is_two_pretransitive_iff.mp ht) e f
  exact ⟨p.val,p.property,hp,hq⟩
private theorem normal (hm : 2 ≤ m) (hg : Gates G) (x y : T m) (hne : x≠y) : ∃ g ∈ G, g x=((0,⟨0,by omega⟩),0) ∧ g y=((0,⟨1,by omega⟩),0) := by
  let b : Fin m := ⟨0,by omega⟩; let c : Fin m := ⟨1,by omega⟩
  have bc : b≠c := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have hl : 4 ≤ Nat.card (Fin 3 × Fin m) := by simp [Nat.card_eq_fintype_card]; omega
  have hr : 4 ≤ Nat.card (Fin m × Fin 3) := by simp [Nat.card_eq_fintype_card]; omega
  have finish (u v : T m) (e : u.1≠v.1) : ∃ g ∈ G, g u=((0,b),0) ∧ g v=((0,c),0) := by
    obtain ⟨p,hp,pu,pv⟩ := two hl e (show ((0:Fin 3),b)≠(0,c) by simpa using bc)
    obtain ⟨q,hq,qu,qv⟩ := two hr (show (b,u.2)≠(c,v.2) by exact fun h => bc (congrArg Prod.fst h)) (show (b,(0:Fin 3))≠(c,0) by simpa using bc)
    refine ⟨R q*L p,G.mul_mem (hg.2 q hq) (hg.1 p hp),?_,?_⟩
    · change (((p u.1).1,(q ((p u.1).2,u.2)).1),(q ((p u.1).2,u.2)).2)=_; rw [pu]; exact congrArg (fun w : Fin m × Fin 3 => (((0:Fin 3),w.1),w.2)) qu
    · change (((p v.1).1,(q ((p v.1).2,v.2)).1),(q ((p v.1).2,v.2)).2)=_; rw [pv]; exact congrArg (fun w : Fin m × Fin 3 => (((0:Fin 3),w.1),w.2)) qv
  by_cases he : x.1=y.1
  · have e : (x.1.2,x.2)≠(y.1.2,y.2) := fun h => hne (Prod.ext he (congrArg (fun t : Fin m × Fin 3 => t.2) h))
    obtain ⟨q,hq,qx,qy⟩ := two hr e (show (b,(0:Fin 3))≠(c,0) by simpa using bc)
    have h : ((R q) x).1≠((R q) y).1 := by
      intro h; apply bc; have ht := congrArg Prod.snd h; change (q (x.1.2,x.2)).1=(q (y.1.2,y.2)).1 at ht; rwa [qx,qy] at ht
    obtain ⟨p,hp,px,py⟩ := finish _ _ h
    exact ⟨p*R q,G.mul_mem hp (hg.2 q hq),px,py⟩
  · exact finish _ _ he
theorem primitive (hm : 2 ≤ m) (hg : Gates G) : IsPreprimitive G (T m) := by
  apply isPreprimitive_of_is_two_pretransitive; apply is_two_pretransitive_iff.mpr; intro x y u v h k
  obtain ⟨p,hp,px,py⟩ := normal G hm hg x y h
  obtain ⟨q,hq,qu,qv⟩ := normal G hm hg u v k
  exact ⟨⟨q⁻¹*p,G.mul_mem (G.inv_mem hq) hp⟩,q.symm_apply_eq.mpr (px.trans qu.symm),q.symm_apply_eq.mpr (py.trans qv.symm)⟩

private def tri {α : Type*} [DecidableEq α] (i j k : α) := swap i j * swap j k
private theorem tri_mem {α : Type*} [Fintype α] [DecidableEq α] {i j k : α} (h : [i,j,k].Nodup) : tri i j k ∈ alternatingGroup α := by
  have hn : i≠j ∧ i≠k ∧ j≠k := by simpa [List.nodup_cons,and_assoc] using h
  rw [Equiv.Perm.mem_alternatingGroup,tri,map_mul,sign_swap hn.1,sign_swap hn.2.2]; decide
private theorem moved {α : Type*} [Fintype α] [DecidableEq α] {i j k : α} (h : [i,j,k].Nodup) (x : α) : tri i j k x ≠ x ↔ x=i ∨ x=j ∨ x=k := by
  rw [← mem_support,tri,support_swap_mul_swap h]; simp

theorem alt (hm : 3 ≤ m) (hg : Gates G) : alternatingGroup (T m) ≤ G := by
  let b : Fin m := ⟨0,by omega⟩; let c : Fin m := ⟨1,by omega⟩; let d : Fin m := ⟨2,by omega⟩
  have bc : b≠c := by intro h; have e := congrArg Fin.val h; dsimp [b,c,d] at e; omega
  have bd : b≠d := by intro h; have e := congrArg Fin.val h; dsimp [b,c,d] at e; omega
  have cd : c≠d := by intro h; have e := congrArg Fin.val h; dsimp [b,c,d] at e; omega
  let p := tri ((0:Fin 3),b) (1,b) (2,c)
  let q := tri (c,(0:Fin 3)) (d,0) (d,1)
  have hp : [((0:Fin 3),b),(1,b),(2,c)].Nodup := by simp [List.nodup_cons,bc]
  have hq : [(c,(0:Fin 3)),(d,0),(d,1)].Nodup := by simp [List.nodup_cons,cd]
  have pm (x : T m) : L p x≠x ↔ x.1=(0,b) ∨ x.1=(1,b) ∨ x.1=(2,c) := by
    change (p x.1,x.2)≠(x.1,x.2) ↔ _; exact (not_congr (show (p x.1,x.2)=(x.1,x.2) ↔ p x.1=x.1 from ⟨fun h => congrArg Prod.fst h,fun h => congrArg (fun w => (w,x.2)) h⟩)).trans (moved hp _)
  have qm (x : T m) : R q x≠x ↔ (x.1.2,x.2)=(c,0) ∨ (x.1.2,x.2)=(d,0) ∨ (x.1.2,x.2)=(d,1) := by
    have eq : R q x=x ↔ q (x.1.2,x.2)=(x.1.2,x.2) := by
      change ((x.1.1,(q _).1),(q _).2)=((x.1.1,x.1.2),x.2) ↔ _
      simp only [Prod.mk.injEq,true_and]; exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
    exact (not_congr eq).trans (moved hq _)
  have h3 := ShuffleCommutator.comm_three (L p) (R q) (((2:Fin 3),c),0) ((pm _).2 (Or.inr (Or.inr rfl))) ((qm _).2 (Or.inl rfl)) (by
    rintro ⟨⟨a,i⟩,r⟩ h j; rw [pm] at h; rw [qm] at j
    simp only [Prod.mk.injEq] at h j ⊢; grind)
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (primitive G (by omega) hg) h3
  have hL := hg.1 p (tri_mem hp); have hR := hg.2 q (tri_mem hq)
  exact G.mul_mem (G.mul_mem (G.mul_mem hL hR) (G.inv_mem hL)) (G.inv_mem hR)

end ShuffleOverlap
namespace ShuffleAxis
open Equiv Equiv.Perm ShuffleOverlap
variable {m : ℕ}
def triple (m : ℕ) : T m ≃ Fin (3*(3*m)) := ((preEnc m).prodCongr (Equiv.refl _)).trans (endEnc _)
theorem triple_val (a : Fin 3) (b : Fin m) (c : Fin 3) : triple m ((a,b),c) = preEnc (3*m) (a,endEnc m (b,c)) := by
  apply Fin.ext; change c.val+3*(b.val+m*a.val)=c.val+3*b.val+(3*m)*a.val; ring

def Large (n : ℕ) := ∀ G : Subgroup (Perm (Fin (3*n))), Full G → alternatingGroup _ ≤ G

theorem large_triple (hm : 3 ≤ m) (ih : Large m) : Large (3*m) := by
  intro G H
  let E := triple m
  let K := G.comap E.permCongrHom.toMonoidHom
  have ha : alternatingGroup (T m) ≤ K := by
    apply ShuffleOverlap.alt K hm
    constructor
    · intro p hp
      have hh := ih _ (full_endLift G H) (show (preEnc m).permCongr p ∈ alternatingGroup _ by simpa [mem_alternatingGroup,sign_permCongr] using hp)
      change endLift _ _ ∈ G at hh; change E.permCongr (L p) ∈ G
      convert hh using 1; ext z : 1; obtain ⟨⟨x,c⟩,rfl⟩ := E.surjective z
      rw [permCongr_apply,E.symm_apply_apply]; change E (p x,c)=endLift _ _ (endEnc _ (preEnc m x,c)); rw [endLift_at,permCongr_apply,(preEnc m).symm_apply_apply]; rfl
    · intro p hp
      have hh := ih _ (full_preLift G H) (show (endEnc m).permCongr p ∈ alternatingGroup _ by simpa [mem_alternatingGroup,sign_permCongr] using hp)
      change preLift _ _ ∈ G at hh; change E.permCongr (R p) ∈ G
      convert hh using 1; ext z : 1; obtain ⟨⟨⟨a,b⟩,c⟩,rfl⟩ := E.surjective z
      rw [permCongr_apply,E.symm_apply_apply]; change triple m ((a,(p (b,c)).1),(p (b,c)).2)=preLift _ _ (triple m ((a,b),c)); rw [triple_val,triple_val,preLift_at,permCongr_apply,(endEnc m).symm_apply_apply]
  intro p hp; obtain ⟨q,rfl⟩ := E.permCongr.surjective p; apply ha; simpa [mem_alternatingGroup,sign_permCongr] using hp
end ShuffleAxis
namespace Shuffle18
open OMA.S_oeis_a014525 Equiv Equiv.Perm
abbrev D := Fin (3*6)
def R := invShuffle 6 1
def hi (s : Perm (Fin 3)) := pile 6 s
def lo (s : Perm (Fin 3)) := R⁻¹ * hi s * R
def mid (s : Perm (Fin 3)) := R * hi s * R⁻¹
def nextD (s : Perm (Fin 3)) := R⁻¹ * lo s * R
def W : Perm D := nextD (swap 0 1) * mid (swap 0 2) * lo (swap 0 1)
theorem Rmem : R ∈ shuffleGroup 6 := by rw [group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨1,rfl⟩
theorem Wmem : W ∈ shuffleGroup 6 := by
  unfold W nextD mid lo hi
  repeat first | apply Subgroup.mul_mem | apply Subgroup.inv_mem | exact Rmem | exact pile_mem _ _
private theorem step0 : W 0 = 2 := by rfl
private theorem step1 : W 1 = 1 := by rfl
private theorem step2 : W 2 = 5 := by rfl
private theorem step3 : W 3 = 3 := by rfl
private theorem step4 : W 4 = 0 := by rfl
private theorem step5 : W 5 = 4 := by rfl
private theorem step6 : W 6 = 14 := by rfl
private theorem step7 : W 7 = 13 := by rfl
private theorem step8 : W 8 = 8 := by rfl
private theorem step9 : W 9 = 6 := by rfl
private theorem step10 : W 10 = 12 := by rfl
private theorem step11 : W 11 = 7 := by rfl
private theorem step12 : W 12 = 17 := by rfl
private theorem step13 : W 13 = 16 := by rfl
private theorem step14 : W 14 = 11 := by rfl
private theorem step15 : W 15 = 9 := by rfl
private theorem step16 : W 16 = 15 := by rfl
private theorem step17 : W 17 = 10 := by rfl
private theorem img0 : (W^8) 0 = 0 := by
  change W (W (W (W (W (W (W (W (0)))))))) = 0
  rw [step0, step2, step5, step4, step0, step2, step5, step4]
private theorem img1 : (W^8) 1 = 1 := by
  change W (W (W (W (W (W (W (W (1)))))))) = 1
  rw [step1, step1, step1, step1, step1, step1, step1, step1]
private theorem img2 : (W^8) 2 = 2 := by
  change W (W (W (W (W (W (W (W (2)))))))) = 2
  rw [step2, step5, step4, step0, step2, step5, step4, step0]
private theorem img3 : (W^8) 3 = 3 := by
  change W (W (W (W (W (W (W (W (3)))))))) = 3
  rw [step3, step3, step3, step3, step3, step3, step3, step3]
private theorem img4 : (W^8) 4 = 4 := by
  change W (W (W (W (W (W (W (W (4)))))))) = 4
  rw [step4, step0, step2, step5, step4, step0, step2, step5]
private theorem img5 : (W^8) 5 = 5 := by
  change W (W (W (W (W (W (W (W (5)))))))) = 5
  rw [step5, step4, step0, step2, step5, step4, step0, step2]
private theorem img6 : (W^8) 6 = 6 := by
  change W (W (W (W (W (W (W (W (6)))))))) = 6
  rw [step6, step14, step11, step7, step13, step16, step15, step9]
private theorem img7 : (W^8) 7 = 7 := by
  change W (W (W (W (W (W (W (W (7)))))))) = 7
  rw [step7, step13, step16, step15, step9, step6, step14, step11]
private theorem img8 : (W^8) 8 = 8 := by
  change W (W (W (W (W (W (W (W (8)))))))) = 8
  rw [step8, step8, step8, step8, step8, step8, step8, step8]
private theorem img9 : (W^8) 9 = 9 := by
  change W (W (W (W (W (W (W (W (9)))))))) = 9
  rw [step9, step6, step14, step11, step7, step13, step16, step15]
private theorem img10 : (W^8) 10 = 17 := by
  change W (W (W (W (W (W (W (W (10)))))))) = 17
  rw [step10, step12, step17, step10, step12, step17, step10, step12]
private theorem img11 : (W^8) 11 = 11 := by
  change W (W (W (W (W (W (W (W (11)))))))) = 11
  rw [step11, step7, step13, step16, step15, step9, step6, step14]
private theorem img12 : (W^8) 12 = 10 := by
  change W (W (W (W (W (W (W (W (12)))))))) = 10
  rw [step12, step17, step10, step12, step17, step10, step12, step17]
private theorem img13 : (W^8) 13 = 13 := by
  change W (W (W (W (W (W (W (W (13)))))))) = 13
  rw [step13, step16, step15, step9, step6, step14, step11, step7]
private theorem img14 : (W^8) 14 = 14 := by
  change W (W (W (W (W (W (W (W (14)))))))) = 14
  rw [step14, step11, step7, step13, step16, step15, step9, step6]
private theorem img15 : (W^8) 15 = 15 := by
  change W (W (W (W (W (W (W (W (15)))))))) = 15
  rw [step15, step9, step6, step14, step11, step7, step13, step16]
private theorem img16 : (W^8) 16 = 16 := by
  change W (W (W (W (W (W (W (W (16)))))))) = 16
  rw [step16, step15, step9, step6, step14, step11, step7, step13]
private theorem img17 : (W^8) 17 = 12 := by
  change W (W (W (W (W (W (W (W (17)))))))) = 12
  rw [step17, step10, step12, step17, step10, step12, step17, step10]
theorem support_word : (W^8).support = {10,12,17} := by
  ext x
  rw [mem_support]
  fin_cases x
  · change (W^8) 0 ≠ 0 ↔ (0:D) ∈ ({10,12,17} : Finset D)
    rw [img0]; decide
  · change (W^8) 1 ≠ 1 ↔ (1:D) ∈ ({10,12,17} : Finset D)
    rw [img1]; decide
  · change (W^8) 2 ≠ 2 ↔ (2:D) ∈ ({10,12,17} : Finset D)
    rw [img2]; decide
  · change (W^8) 3 ≠ 3 ↔ (3:D) ∈ ({10,12,17} : Finset D)
    rw [img3]; decide
  · change (W^8) 4 ≠ 4 ↔ (4:D) ∈ ({10,12,17} : Finset D)
    rw [img4]; decide
  · change (W^8) 5 ≠ 5 ↔ (5:D) ∈ ({10,12,17} : Finset D)
    rw [img5]; decide
  · change (W^8) 6 ≠ 6 ↔ (6:D) ∈ ({10,12,17} : Finset D)
    rw [img6]; decide
  · change (W^8) 7 ≠ 7 ↔ (7:D) ∈ ({10,12,17} : Finset D)
    rw [img7]; decide
  · change (W^8) 8 ≠ 8 ↔ (8:D) ∈ ({10,12,17} : Finset D)
    rw [img8]; decide
  · change (W^8) 9 ≠ 9 ↔ (9:D) ∈ ({10,12,17} : Finset D)
    rw [img9]; decide
  · change (W^8) 10 ≠ 10 ↔ (10:D) ∈ ({10,12,17} : Finset D)
    rw [img10]; decide
  · change (W^8) 11 ≠ 11 ↔ (11:D) ∈ ({10,12,17} : Finset D)
    rw [img11]; decide
  · change (W^8) 12 ≠ 12 ↔ (12:D) ∈ ({10,12,17} : Finset D)
    rw [img12]; decide
  · change (W^8) 13 ≠ 13 ↔ (13:D) ∈ ({10,12,17} : Finset D)
    rw [img13]; decide
  · change (W^8) 14 ≠ 14 ↔ (14:D) ∈ ({10,12,17} : Finset D)
    rw [img14]; decide
  · change (W^8) 15 ≠ 15 ↔ (15:D) ∈ ({10,12,17} : Finset D)
    rw [img15]; decide
  · change (W^8) 16 ≠ 16 ↔ (16:D) ∈ ({10,12,17} : Finset D)
    rw [img16]; decide
  · change (W^8) 17 ≠ 17 ↔ (17:D) ∈ ({10,12,17} : Finset D)
    rw [img17]; decide
theorem cycle_word : (W^8).IsThreeCycle := by
  rw [← card_support_eq_three_iff, support_word]; decide
end Shuffle18

namespace Shuffle18
open OMA.S_oeis_a014525 Equiv Equiv.Perm MulAction
open scoped Pointwise
variable (G : Subgroup (Perm D))
def HasDigits := ∀ s : Perm (Fin 3), hi s ∈ G ∧ lo s ∈ G ∧ mid s ∈ G ∧ nextD s ∈ G
private def Reach (x y z t : D) := ∃ g ∈ G, g x=z ∧ g y=t
private theorem reflR (x y : D) : Reach G x y x y := ⟨1,G.one_mem,rfl,rfl⟩
private theorem extendR {x y a b c d : D} {p : Perm D} (hp : p∈G) (e : p a=c) (f : p b=d) (h : Reach G x y a b) : Reach G x y c d := by
  obtain ⟨q,hq,h1,h2⟩ := h
  exact ⟨p*q,G.mul_mem hp hq,by rw [mul_apply,h1,e],by rw [mul_apply,h2,f]⟩
private theorem orbit0 (hd : HasDigits G) (x : D) : Reach G 0 0 x x := by
  have base := reflR G 0 0
  have h1_1 : Reach G 0 0 1 1 := extendR G (hd (swap 0 1)).2.1 rfl rfl base
  have h2_2 : Reach G 0 0 2 2 := extendR G (hd (swap 0 2)).2.1 rfl rfl base
  have h3_3 : Reach G 0 0 3 3 := extendR G (hd (swap 0 1)).2.2.2 rfl rfl base
  have h4_4 : Reach G 0 0 4 4 := extendR G (hd (swap 0 2)).2.2.1 rfl rfl base
  have h5_5 : Reach G 0 0 5 5 := extendR G (hd (swap 0 2)).2.2.1 rfl rfl h1_1
  have h6_6 : Reach G 0 0 6 6 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl base
  have h7_7 : Reach G 0 0 7 7 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h1_1
  have h8_8 : Reach G 0 0 8 8 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h2_2
  have h9_9 : Reach G 0 0 9 9 := extendR G (hd (swap 0 1)).1 rfl rfl h3_3
  have h10_10 : Reach G 0 0 10 10 := extendR G (hd (swap 0 1)).1 rfl rfl h4_4
  have h11_11 : Reach G 0 0 11 11 := extendR G (hd (swap 0 1)).1 rfl rfl h5_5
  have h12_12 : Reach G 0 0 12 12 := extendR G (hd (swap 0 2)).1 rfl rfl base
  have h13_13 : Reach G 0 0 13 13 := extendR G (hd (swap 0 2)).1 rfl rfl h1_1
  have h14_14 : Reach G 0 0 14 14 := extendR G (hd (swap 0 2)).1 rfl rfl h2_2
  have h15_15 : Reach G 0 0 15 15 := extendR G (hd (swap 0 2)).1 rfl rfl h3_3
  have h16_16 : Reach G 0 0 16 16 := extendR G (hd (swap 0 2)).1 rfl rfl h4_4
  have h17_17 : Reach G 0 0 17 17 := extendR G (hd (swap 0 2)).1 rfl rfl h5_5
  fin_cases x
  · exact base
  · exact h1_1
  · exact h2_2
  · exact h3_3
  · exact h4_4
  · exact h5_5
  · exact h6_6
  · exact h7_7
  · exact h8_8
  · exact h9_9
  · exact h10_10
  · exact h11_11
  · exact h12_12
  · exact h13_13
  · exact h14_14
  · exact h15_15
  · exact h16_16
  · exact h17_17
private theorem orbit1 (hd : HasDigits G) (x : D) (h : x≠0) : Reach G 0 1 0 x := by
  have base := reflR G 0 1
  have h0_2 : Reach G 0 1 0 2 := extendR G (hd (swap 1 2)).2.1 rfl rfl base
  have h2_1 : Reach G 0 1 2 1 := extendR G (hd (swap 0 2)).2.1 rfl rfl base
  have h0_3 : Reach G 0 1 0 3 := extendR G (hd (swap 0 1)).2.2.1 rfl rfl h2_1
  have h0_4 : Reach G 0 1 0 4 := extendR G (hd (swap 1 2)).2.2.1 rfl rfl h0_2
  have h2_3 : Reach G 0 1 2 3 := extendR G (hd (swap 0 1)).2.2.1 rfl rfl base
  have h0_5 : Reach G 0 1 0 5 := extendR G (hd (swap 0 2)).2.1 rfl rfl h2_3
  have h0_6 : Reach G 0 1 0 6 := extendR G (hd (swap 1 2)).2.2.2 rfl rfl h0_3
  have h0_7 : Reach G 0 1 0 7 := extendR G (hd (swap 1 2)).2.2.2 rfl rfl h0_4
  have h0_8 : Reach G 0 1 0 8 := extendR G (hd (swap 1 2)).2.2.2 rfl rfl h0_5
  have h6_3 : Reach G 0 1 6 3 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h0_3
  have h0_9 : Reach G 0 1 0 9 := extendR G (hd (swap 0 1)).1 rfl rfl h6_3
  have h6_4 : Reach G 0 1 6 4 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h0_4
  have h0_10 : Reach G 0 1 0 10 := extendR G (hd (swap 0 1)).1 rfl rfl h6_4
  have h4_1 : Reach G 0 1 4 1 := extendR G (hd (swap 1 2)).2.2.1 rfl rfl h2_1
  have h4_7 : Reach G 0 1 4 7 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h4_1
  have h0_11 : Reach G 0 1 0 11 := extendR G (hd (swap 0 2)).2.2.1 rfl rfl h4_7
  have h0_12 : Reach G 0 1 0 12 := extendR G (hd (swap 1 2)).1 rfl rfl h0_6
  have h0_13 : Reach G 0 1 0 13 := extendR G (hd (swap 1 2)).1 rfl rfl h0_7
  have h0_14 : Reach G 0 1 0 14 := extendR G (hd (swap 1 2)).1 rfl rfl h0_8
  have h6_9 : Reach G 0 1 6 9 := extendR G (hd (swap 0 1)).1 rfl rfl h0_3
  have h0_15 : Reach G 0 1 0 15 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h6_9
  have h6_10 : Reach G 0 1 6 10 := extendR G (hd (swap 0 1)).1 rfl rfl h0_4
  have h0_16 : Reach G 0 1 0 16 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h6_10
  have h6_11 : Reach G 0 1 6 11 := extendR G (hd (swap 0 1)).1 rfl rfl h0_5
  have h0_17 : Reach G 0 1 0 17 := extendR G (hd (swap 0 2)).2.2.2 rfl rfl h6_11
  fin_cases x
  · exact (h rfl).elim
  · exact base
  · exact h0_2
  · exact h0_3
  · exact h0_4
  · exact h0_5
  · exact h0_6
  · exact h0_7
  · exact h0_8
  · exact h0_9
  · exact h0_10
  · exact h0_11
  · exact h0_12
  · exact h0_13
  · exact h0_14
  · exact h0_15
  · exact h0_16
  · exact h0_17

theorem alt_of_digits (hd : HasDigits G) : alternatingGroup D ≤ G := by
  have from0 (x : D) : ∃ p ∈ G, p 0=x := ⟨_,(orbit0 G hd x).choose_spec.1,(orbit0 G hd x).choose_spec.2.1⟩
  letI : IsPretransitive G D := ⟨fun x y => by
    obtain ⟨p,hp,e⟩ := from0 x; obtain ⟨q,hq,f⟩ := from0 y
    exact ⟨⟨q*p⁻¹,G.mul_mem hq (G.inv_mem hp)⟩,by change q (p.symm x)=y; rw [← e,p.symm_apply_apply,f]⟩⟩
  have prim : IsPreprimitive G D := by
    apply IsPreprimitive.of_isTrivialBlock_base (0:D)
    intro B hz hb; by_cases hB : B.Subsingleton
    · exact Or.inl hB
    right
    obtain ⟨z,hzB,hz0⟩ : ∃ z ∈ B, z ≠ 0 := by
      by_contra! he; exact hB (fun i hi j hj => (he i hi).trans (he j hj).symm)
    have keep {p : Perm D} (hp : p∈G) (e : p 0=0) {x : D} (hx : x∈B) : p x∈B := by
      have hfix := hb.smul_eq_of_mem (g := (⟨p,hp⟩ : G)) hz (show p 0∈B by rwa [e])
      change p • B=B at hfix
      have hh := Set.smul_mem_smul_set (a := p) hx; rw [hfix] at hh; exact hh
    obtain ⟨q,hq,q0,q1⟩ := orbit1 G hd z hz0
    have hb1 := keep (G.inv_mem hq) (show q.symm 0=0 by exact q.symm_apply_eq.mpr q0.symm) hzB
    change q.symm z ∈ B at hb1; rw [← q1,q.symm_apply_apply] at hb1
    apply Set.eq_univ_of_forall; intro y; by_cases hy : y=0
    · simpa [hy] using hz
    obtain ⟨p,hp,p0,p1⟩ := orbit1 G hd y hy
    exact p1 ▸ keep hp p0 hb1
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem prim cycle_word
  apply G.pow_mem; unfold W
  exact G.mul_mem (G.mul_mem (hd _).2.2.2 (hd _).2.2.1) (hd _).2.1
end Shuffle18

namespace Shuffle18
open OMA.S_oeis_a014525
theorem alt18 : alternatingGroup D ≤ shuffleGroup 6 := by
  apply alt_of_digits; intro s
  have h := pile_mem 6 s
  unfold hi lo mid nextD
  repeat first | constructor | apply Subgroup.mul_mem | apply Subgroup.inv_mem | exact Rmem | exact h
end Shuffle18
namespace ShuffleDigits
open Equiv Equiv.Perm
variable {d : ℕ} [NeZero d]
abbrev Dig (d : ℕ) := Fin d → Fin 3
abbrev Labels (d : ℕ) := Fin d → Perm (Fin 3)
def action (r : Fin d) (p : Labels d) : Perm (Dig d) where
  toFun x i := p i (x (i+r))
  invFun x i := (p (i-r)).symm (x (i-r))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
@[simp] theorem action_apply (r : Fin d) (p : Labels d) (x : Dig d) (i) :
    action r p x i=p i (x (i+r)) := rfl
def model (d : ℕ) [NeZero d] : Subgroup (Perm (Dig d)) where
  carrier := {g | ∃ r p, g = action r p}
  one_mem' := ⟨0,1,by ext x i; simp⟩
  mul_mem' := by
    rintro a b ⟨r,p,rfl⟩ ⟨s,q,rfl⟩
    refine ⟨r+s,fun i => p i*q (i+r),?_⟩
    ext x i; simp [add_assoc]
  inv_mem' := by
    rintro a ⟨r,p,rfl⟩; refine ⟨-r,fun i => (p (i-r))⁻¹,?_⟩
    apply Equiv.ext; intro x; funext i; change (p (i-r)).symm (x (i-r)) = _; simp [sub_eq_add_neg]
theorem action_inj : Function.Injective (fun rp : Fin d × Labels d => action rp.1 rp.2) := by
  rintro ⟨r,p⟩ ⟨s,q⟩ h
  have hh (x : Dig d) (i : Fin d) := congrArg (fun g : Perm (Dig d) => g x i) h
  have hp : p=q := by funext i; apply Equiv.ext; intro t; exact hh (fun _ => t) i
  subst q; have hx (x : Dig d) : x r=x s := by simpa using (p 0).injective (hh x 0)
  have hrs : r=s := by by_contra hn; simpa [hn,Ne.symm hn] using hx (fun i => if i=r then 0 else 1)
  subst s; rfl
noncomputable def modelEquiv : Fin d × Labels d ≃ model d :=
  Equiv.ofBijective (fun rp => ⟨action rp.1 rp.2,⟨_,_,rfl⟩⟩) ⟨fun _ _ h => action_inj (congrArg Subtype.val h), by rintro ⟨g,r,p,rfl⟩; exact ⟨(r,p),rfl⟩⟩
theorem card_model : Nat.card (model d)=d*6^d := by
  rw [←Nat.card_congr (modelEquiv (d:=d)),Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_fin,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
end ShuffleDigits

namespace ShuffleDigits
open Equiv Equiv.Perm
variable {d : ℕ} [NeZero d]
def spin (r : Fin d) := action r (1 : Labels d)
def localPerm (i : Fin d) (p : Perm (Fin 3)) := action 0 (Pi.mulSingle i p)
theorem spin_add (r s : Fin d) : spin (r+s) = spin r * spin s := by
  ext x i; simp [spin,add_assoc]
theorem spin_nat (n : ℕ) : spin (Fin.ofNat d n) = (spin (1 : Fin d))^n := by
  induction n with
  | zero => ext x i; simp [spin]
  | succ n ih =>
    have e : Fin.ofNat d (n+1) = Fin.ofNat d n + 1 := by apply Fin.ext; simp [Fin.ofNat,Fin.val_add,Nat.add_mod]
    rw [e,spin_add,ih,pow_succ]
theorem model_le {H : Subgroup (Perm (Dig d))} (hr : spin (1 : Fin d) ∈ H)
    (hl : ∀ p, localPerm (0 : Fin d) p ∈ H) : model d ≤ H := by
  have rot (r : Fin d) : spin r ∈ H := by
    have e : Fin.ofNat d r.val=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    rw [←e,spin_nat]; exact H.pow_mem hr _
  have loc (i : Fin d) (p : Perm (Fin 3)) : localPerm i p ∈ H := by
    have eq : localPerm i p = spin (-i) * localPerm 0 p * spin i := by
      apply Equiv.ext; intro x; funext j
      by_cases h : j=i
      · subst j; simp [localPerm,spin]
      · have h' : j + -i ≠ 0 := by exact fun e => h (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using e))
        simp [localPerm,spin,Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h',h,h',add_assoc]
    rw [eq]; exact H.mul_mem (H.mul_mem (rot _) (hl _)) (rot _)
  rintro _ ⟨r,p,rfl⟩
  have mask (s : Finset (Fin d)) : action 0 (fun i => if i ∈ s then p i else 1) ∈ H := by
    induction s using Finset.induction_on with
    | empty => simpa only [show action (0 : Fin d) (fun i => if i ∈ (∅ : Finset (Fin d)) then p i else 1) = 1 by ext x i; simp] using H.one_mem
    | @insert i s hi ih =>
      have e : action 0 (fun j => if j ∈ insert i s then p j else 1) = localPerm i (p i) * action 0 (fun j => if j ∈ s then p j else 1) := by
        apply Equiv.ext; intro x; funext j; by_cases h : j=i
        · subst j; simp [localPerm,hi]
        · simp [localPerm,h,Pi.mulSingle_eq_of_ne h]
      rw [e]; exact H.mul_mem (loc _ _) ih
  have all : action 0 p ∈ H := by simpa using mask Finset.univ
  have e : action r p = action 0 p * spin r := by ext x i; simp [spin]
  rw [e]; exact H.mul_mem all (rot _)
end ShuffleDigits

namespace ShuffleDigits
open Equiv Equiv.Perm Finset OMA.S_oeis_a014525
noncomputable def encode (m : ℕ) : Dig (m+1) ≃ Fin (3*3^m) :=
  finFunctionFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_comm]))
private theorem enc_val (m) (x : Dig (m+1)) : (encode m x).val = ∑ i, (x i).val*3^i.val := finFunctionFinEquiv_apply _
private def tailVal (m) (x : Dig (m+1)) := ∑ i : Fin m, (x i.succ).val*3^i.val
private theorem enc_split (m) (x : Dig (m+1)) : (encode m x).val = (x 0).val + tailVal m x*3 := by
  rw [enc_val,Fin.sum_univ_succ,tailVal,Finset.sum_mul]; simp [Fin.val_succ,pow_succ,mul_assoc]
private theorem encoded_step (m) (s : Perm (Fin 3)) (x : Dig (m+1)) :
    encode m ((spin (1 : Fin (m+1)) * localPerm (0 : Fin (m+1)) s : Perm (Dig (m+1))) x) = invShuffle (3^m) s (encode m x) := by
  apply Fin.ext; rw [invShuffle_spec,enc_val,Fin.sum_univ_castSucc]
  have eh (i : Fin m) : ((spin (1 : Fin (m+1)) * localPerm (0 : Fin (m+1)) s : Perm (Dig (m+1))) x) i.castSucc=x i.succ := by simp [spin,localPerm]
  have el : ((spin (1 : Fin (m+1)) * localPerm (0 : Fin (m+1)) s : Perm (Dig (m+1))) x) (Fin.last m)=s (x 0) := by simp [spin,localPerm]
  simp only [eh,el,Fin.val_last,Fin.val_castSucc]; change tailVal m x + _ = _
  have ex := enc_split m x
  have bound := (x 0).isLt
  have em : (⟨(encode m x).val%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = x 0 := Fin.ext (by change (encode m x).val%3 = (x 0).val; omega)
  rw [em]; omega
end ShuffleDigits

namespace ShuffleDigits
open Equiv Equiv.Perm OMA.S_oeis_a014525
noncomputable def transport (m : ℕ) : Perm (Dig (m+1)) →* Perm (Fin (3*3^m)) where
  toFun := (encode m).permCongr
  map_one' := by ext x : 1; simp
  map_mul' := by intro a b; ext x : 1; simp
private theorem trans_step (m) (s : Perm (Fin 3)) : transport m (spin 1 * localPerm 0 s) = invShuffle (3^m) s := by
  apply Equiv.ext; intro y; obtain ⟨x,rfl⟩ := (encode m).surjective y
  simpa [transport] using encoded_step m s x
theorem power_order (m : ℕ) : a (3^m) = (m+1)*6^(m+1) := by
  let H := shuffleGroup (3^m)
  let M := model (m+1)
  let f := transport m
  let R := spin (1 : Fin (m+1))
  let L := localPerm (0 : Fin (m+1))
  have step (s : Perm (Fin 3)) : f (R*L s) ∈ H := by
    change transport m _ ∈ shuffleGroup _; rw [trans_step,group_eq_inverse_closure]; exact Subgroup.subset_closure ⟨s,rfl⟩
  have l1 : L 1 = 1 := by ext x i; simp [L,localPerm]
  have rmem : f R ∈ H := by simpa only [l1,mul_one] using step 1
  have lmem (s : Perm (Fin 3)) : f (L s) ∈ H := by
    have h := H.mul_mem (H.inv_mem rmem) (step s); simpa [map_mul] using h
  have lo : M.map f ≤ H := (Subgroup.map_le_iff_le_comap).2 (model_le (H:=H.comap f) rmem lmem)
  have hi : H ≤ M.map f := by
    change shuffleGroup _ ≤ _; rw [group_eq_inverse_closure]; apply (Subgroup.closure_le _).2
    rintro _ ⟨s,rfl⟩; exact ⟨R*L s,M.mul_mem ⟨_,_,rfl⟩ ⟨_,_,rfl⟩,trans_step m s⟩
  change Nat.card H = _; rw [le_antisymm hi lo,←Nat.card_congr (M.equivMapOfInjective f (encode m).permCongr.injective).toEquiv]; exact card_model
end ShuffleDigits


namespace ShuffleAxis
open OMA.S_oeis_a014525 Equiv Equiv.Perm
private theorem canonical_pile (n) (s : Perm (Fin 3)) : digit (show 3*n=1*3*n by simp) s = pile n s := by
  ext x : 1; obtain ⟨⟨⟨i,r⟩,j⟩,rfl⟩ := (enc 1 n (by simp)).surjective x; fin_cases i
  rw [digit_enc]; apply Fin.ext; rw [enc_val]; change _ = (pile n s (finProdFinEquiv (r,j))).val
  change _ = ((finProdFinEquiv ((s.prodCongr (Equiv.refl (Fin n))) (finProdFinEquiv.symm (finProdFinEquiv (r,j)))) : Fin (3*n))).val
  rw [Equiv.symm_apply_apply]; change (0*3+(s r).val)*n+j.val=j.val+n*(s r).val; ring
private theorem canonical_row (n) (s : Perm (Fin 3)) : digit (show 3*n=n*3*1 by ring) s = ShuffleMixed.rowPerm n s := by
  ext x : 1; obtain ⟨⟨⟨i,r⟩,j⟩,rfl⟩ := (enc n 1 (by ring)).surjective x; have ej : j=0 := Subsingleton.elim ..; subst j
  rw [digit_enc]; have eq (r : Fin 3) : enc n 1 (by ring) ((i,r),0)=joinRows n (i,r) := by apply Fin.ext; rw [enc_val]; change (i.val*3+r.val)*1+0=r.val+3*i.val; ring
  rw [eq,eq]; simp [ShuffleMixed.rowPerm]
theorem large_coprime (n : ℕ) (hn : 4 ≤ n) (h : n%3≠0) : Large n := by
  intro G H
  have sub : ShuffleMixed.paired n ≤ G := by
    apply (Subgroup.closure_le _).2; rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
    · rw [← canonical_pile]; apply (axis_iff _ _).mp (H _ _ (by simp) (Or.inl ⟨0,rfl⟩))
    · rw [← canonical_row]; apply (axis_iff _ _).mp (H _ _ (by simp [Nat.mul_comm]) (Or.inr ⟨0,rfl⟩))
  apply le_trans _ sub
  by_cases h1 : n%3=1
  · let k := (n-4)/3; have eq : n=3*k+4 := by dsimp [k]; omega
    rw [eq]; by_cases h0 : k=0
    · exact ShuffleOne.S4c0.alt k h0
    · exact ShuffleOne.S4c1.alt k (by omega)
  · let k := n/3; have eq : n=3*k+2 := by dsimp [k]; omega
    rw [eq]; exact ShuffleSupport.S2c1.alt k (by dsimp [k]; omega)
end ShuffleAxis

namespace ShuffleAxis
open Shuffle18 Equiv Equiv.Perm
theorem large_six : Large 6 := by
  intro G H; apply alt_of_digits; intro s
  have hhi : ∀ s, hi s=digit (show 3*6=1*3*6 by decide) s := by decide +kernel
  have mhi := (axis_iff (show 3*6=1*3*6 by decide) G).mp (H _ _ (by decide) (Or.inl ⟨0,rfl⟩)) s
  have hlo : ∀ s, lo s=digit (show 3*6=6*3*1 by decide) s := by decide +kernel
  have mlo := (axis_iff (show 3*6=6*3*1 by decide) G).mp (H _ _ (by decide) (Or.inr ⟨0,rfl⟩)) s
  have hmid : ∀ s, mid s=digit (show 3*6=3*3*2 by decide) s := by decide +kernel
  have mmid := (axis_iff (show 3*6=3*3*2 by decide) G).mp (H _ _ (by decide) (Or.inl ⟨1,rfl⟩)) s
  have hnextD : ∀ s, nextD s=digit (show 3*6=2*3*3 by decide) s := by decide +kernel
  have mnextD := (axis_iff (show 3*6=2*3*3 by decide) G).mp (H _ _ (by decide) (Or.inr ⟨1,rfl⟩)) s
  exact ⟨(hhi s).symm ▸ mhi,(hlo s).symm ▸ mlo,(hmid s).symm ▸ mmid,(hnextD s).symm ▸ mnextD⟩
end ShuffleAxis

namespace ShuffleAxis
theorem large_nonpower (n : ℕ) (hn : 4 ≤ n) (h : ¬∃ k : ℕ, n=3^k) : Large n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : n%3=0
    · let m := n/3; have eq : n=3*m := by dsimp [m]; omega
      have hh : ¬∃ k : ℕ, m=3^k := by rintro ⟨k,hk⟩; exact h ⟨k+1,by rw [eq,hk,pow_succ,Nat.mul_comm]⟩
      by_cases h2 : m=2
      · rw [eq,h2]; exact large_six
      · have hm : 4 ≤ m := by have h3 : m≠3 := fun e => hh ⟨1,by simpa using e⟩; omega
        rw [eq]; exact large_triple (by omega) (ih m (by omega) hm hh)
    · exact large_coprime n hn hd
end ShuffleAxis
namespace OMA.S_oeis_a014525
private theorem regular_order (n : ℕ) (hn : 2 ≤ n) (hp : ¬∃ k : ℕ, n=3^k) : (4 ∣ n → 2*a n=(3*n).factorial) ∧ (¬4 ∣ n → a n=(3*n).factorial) := by
  exact ShuffleSupport.order_of_alt_le n hn (by
    by_cases hh : 4 ≤ n
    · exact ShuffleAxis.large_nonpower n hh hp _ (ShuffleAxis.full_actual n)
    · have h3 : n≠3 := fun e => hp ⟨1,by simpa using e⟩
      exact ShuffleOne.alt_le_coprime n hn (by omega))
theorem provenOrder :
    (∀ m : ℕ, a (3 ^ m) = (m + 1) * 6 ^ (m + 1)) ∧
      (∀ m : ℕ, 1 ≤ m → (a (4 * m) : ℚ) = 1 / 2 * ((3 * (4 * m)).factorial : ℚ)) ∧
      (∀ n : ℕ, (¬ ∃ m : ℕ, n = 3 ^ m) → (¬ ∃ m : ℕ, 1 ≤ m ∧ n = 4 * m) →
        a n = (3 * n).factorial) := by
  refine ⟨ShuffleDigits.power_order,?_,?_⟩
  · intro m hm
    have hp : ¬∃ k : ℕ, 4*m=3^k := by
      rintro ⟨k,hk⟩; have ho : Odd (3^k : ℕ) := (by decide : Odd (3:ℕ)).pow; obtain ⟨u,hu⟩ := ho; omega
    have h := (regular_order _ (by omega) hp).1 (dvd_mul_right ..)
    have hq : 2*(a (4*m) : ℚ) = ((3*(4*m)).factorial : ℚ) := by exact_mod_cast h
    linarith
  · intro n hp h4
    by_cases h0 : n=0
    · subst n; exact order_empty
    have h1 : n≠1 := fun e => hp ⟨0,by simpa using e⟩
    apply (regular_order n (by omega) hp).2; rintro ⟨k,rfl⟩; exact h4 ⟨k,by omega,rfl⟩
end OMA.S_oeis_a014525

theorem OMA.solution : type_of% @OMA.S_oeis_a014525.main := OMA.S_oeis_a014525.provenOrder
