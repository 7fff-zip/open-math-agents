import OMAStatements.S_mo_368860
import Mathlib

/-! Proof (Steinhaus-Johnson-Trotter). By induction on `n` one builds a list of all elements of
`S_{n+1}`, starting at `1`, in which consecutive elements differ by right multiplication by an
adjacent transposition: each element `σ` of the list for `S_{n+1}` is replaced by the block of
the `n + 2` permutations obtained by inserting the new point at each position, swept upwards or
downwards according to the sign of `σ`. Inverting and reversing that list gives the suffix
products of a word of length `(n+1)! - 1`. -/

namespace OMA.P_mo_368860

open Equiv Equiv.Perm OMA.S_mo_368860

/-- One step of a path for right multiplication by a generator. -/
def R (n : ℕ) (x y : Perm (Fin (n + 1))) : Prop := ∃ a : Fin n, y = x * sgen n a

lemma sgen_mul_self (n : ℕ) (a : Fin n) : sgen n a * sgen n a = 1 := Equiv.swap_mul_self _ _

lemma sgen_inv (n : ℕ) (a : Fin n) : (sgen n a)⁻¹ = sgen n a := Equiv.swap_inv _ _

lemma R_symm {n : ℕ} {x y : Perm (Fin (n + 1))} (h : R n x y) : R n y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [mul_assoc, sgen_mul_self, mul_one]⟩

lemma sign_sgen (n : ℕ) (a : Fin n) : Perm.sign (sgen n a) = -1 :=
  Perm.sign_swap Fin.castSucc_lt_succ.ne

lemma sign_R {n : ℕ} {x y : Perm (Fin (n + 1))} (h : R n x y) :
    Perm.sign y = - Perm.sign x := by
  obtain ⟨a, rfl⟩ := h
  rw [Perm.sign_mul, sign_sgen]; simp

/-- Extension of a permutation of `Fin (n+1)` to `Fin (n+2)` fixing `0`. -/
def ι {n : ℕ} (σ : Perm (Fin (n + 1))) : Perm (Fin (n + 2)) := decomposeFin.symm (0, σ)

@[simp] lemma ι_zero {n : ℕ} (σ : Perm (Fin (n + 1))) : ι σ 0 = 0 :=
  decomposeFin_symm_apply_zero _ _

@[simp] lemma ι_succ {n : ℕ} (σ : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    ι σ x.succ = (σ x).succ := by
  simp [ι, decomposeFin_symm_apply_succ]

lemma ι_mul {n : ℕ} (σ τ : Perm (Fin (n + 1))) : ι (σ * τ) = ι σ * ι τ := by
  ext x
  cases x using Fin.cases <;> simp [Perm.mul_apply]

lemma ι_one {n : ℕ} : ι (1 : Perm (Fin (n + 1))) = 1 := by
  ext x
  cases x using Fin.cases <;> simp

lemma ι_inj {n : ℕ} {σ τ : Perm (Fin (n + 1))} (h : ι σ = ι τ) : σ = τ := by
  ext x
  have := congrArg (fun f => f x.succ) h
  simp only [ι_succ, Fin.succ_inj] at this
  rw [this]

lemma ι_sgen {n : ℕ} (a : Fin n) : ι (sgen n a) = sgen (n + 1) a.succ := by
  ext x
  cases x using Fin.cases with
  | zero =>
    simp only [ι_zero, sgen]
    rw [swap_apply_of_ne_of_ne]
    · exact show (0 : Fin (n + 2)) ≠ a.castSucc.succ from (Fin.succ_ne_zero _).symm
    · exact (Fin.succ_ne_zero _).symm
  | succ x =>
    simp only [ι_succ, sgen]
    rw [show a.succ.castSucc = a.castSucc.succ from rfl, (Fin.succ_injective _).swap_apply]

/-- Insert the new point at position `p`. -/
def ins {n : ℕ} (σ : Perm (Fin (n + 1))) (p : Fin (n + 2)) : Perm (Fin (n + 2)) :=
  ι σ * Fin.cycleRange p

lemma ins_self {n : ℕ} (σ : Perm (Fin (n + 1))) (p : Fin (n + 2)) : ins σ p p = 0 := by
  simp [ins, Perm.mul_apply, Fin.cycleRange_self]

lemma ins_inj {n : ℕ} {σ τ : Perm (Fin (n + 1))} {p q : Fin (n + 2)} (h : ins σ p = ins τ q) :
    p = q ∧ σ = τ := by
  have hp : ins σ p q = 0 := by rw [h]; exact ins_self τ q
  have hpq : p = q := (ins σ p).injective (by rw [ins_self, hp])
  subst hpq
  exact ⟨rfl, ι_inj (mul_right_cancel h)⟩

lemma cR_step {n : ℕ} (p : Fin (n + 1)) :
    Fin.cycleRange (p.succ : Fin (n + 2)) = Fin.cycleRange p.castSucc * sgen (n + 1) p := by
  ext x
  simp only [Perm.mul_apply, sgen]
  rcases lt_trichotomy x p.castSucc with h | h | h
  · rw [swap_apply_of_ne_of_ne h.ne (h.trans Fin.castSucc_lt_succ).ne,
      Fin.cycleRange_of_lt (h.trans Fin.castSucc_lt_succ), Fin.cycleRange_of_lt h]
  · subst h
    rw [swap_apply_left, Fin.cycleRange_of_lt Fin.castSucc_lt_succ, Fin.cycleRange_of_gt
      Fin.castSucc_lt_succ, Fin.coeSucc_eq_succ]
  · rcases lt_or_eq_of_le (Fin.castSucc_lt_iff_succ_le.1 h) with h' | h'
    · rw [swap_apply_of_ne_of_ne h.ne' h'.ne', Fin.cycleRange_of_gt h', Fin.cycleRange_of_gt h]
    · subst h'
      rw [swap_apply_right, Fin.cycleRange_self, Fin.cycleRange_self]

lemma ins_step {n : ℕ} (σ : Perm (Fin (n + 1))) (p : Fin (n + 1)) :
    ins σ p.succ = ins σ p.castSucc * sgen (n + 1) p := by
  rw [ins, ins, cR_step, mul_assoc]

lemma ins_zero_mul {n : ℕ} (σ : Perm (Fin (n + 1))) (a : Fin n) :
    ins (σ * sgen n a) 0 = ins σ 0 * sgen (n + 1) a.succ := by
  simp [ins, Fin.cycleRange_zero, ι_mul, ι_sgen]

lemma ins_last_mul {n : ℕ} (σ : Perm (Fin (n + 1))) (a : Fin n) :
    ins (σ * sgen n a) (Fin.last (n + 1)) = ins σ (Fin.last (n + 1)) * sgen (n + 1) a.castSucc := by
  have key : ι (sgen n a) * Fin.cycleRange (Fin.last (n + 1)) =
      Fin.cycleRange (Fin.last (n + 1)) * sgen (n + 1) a.castSucc := by
    have h := Equiv.swap_apply_apply (Fin.cycleRange (Fin.last (n + 1)))
      (a.castSucc.castSucc) (a.castSucc.succ)
    have e1 : Fin.cycleRange (Fin.last (n + 1)) a.castSucc.castSucc = a.castSucc.succ := by
      rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last _), Fin.coeSucc_eq_succ]
    have e2 : Fin.cycleRange (Fin.last (n + 1)) a.castSucc.succ = a.succ.succ := by
      rw [show a.castSucc.succ = a.succ.castSucc from rfl,
        Fin.cycleRange_of_lt (Fin.castSucc_lt_last _), Fin.coeSucc_eq_succ]
    rw [e1, e2] at h
    rw [ι_sgen, sgen, show a.succ.castSucc = a.castSucc.succ from rfl, h, sgen]
    group
  rw [ins, ins, ι_mul, mul_assoc, key, ← mul_assoc]

/-- The new point sweeps through all positions, upwards. -/
def up {n : ℕ} (σ : Perm (Fin (n + 1))) : List (Perm (Fin (n + 2))) := List.ofFn (ins σ)

/-- The block of `σ`: upwards for even `σ`, downwards for odd `σ`. -/
def block {n : ℕ} (σ : Perm (Fin (n + 1))) : List (Perm (Fin (n + 2))) :=
  if Perm.sign σ = 1 then up σ else (up σ).reverse

lemma up_chain {n : ℕ} (σ : Perm (Fin (n + 1))) : (up σ).IsChain (R (n + 1)) := by
  rw [up, List.isChain_ofFn]
  intro i hi
  refine ⟨⟨i, by omega⟩, ?_⟩
  exact ins_step σ ⟨i, by omega⟩

lemma block_chain {n : ℕ} (σ : Perm (Fin (n + 1))) : (block σ).IsChain (R (n + 1)) := by
  unfold block
  split_ifs
  · exact up_chain σ
  · rw [List.isChain_reverse]
    exact (up_chain σ).imp fun _ _ h => R_symm h

lemma mem_block {n : ℕ} {σ : Perm (Fin (n + 1))} {x : Perm (Fin (n + 2))} (h : x ∈ block σ) :
    ∃ p, x = ins σ p := by
  unfold block up at h
  split_ifs at h
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨p, rfl⟩
  · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 h)
    exact ⟨p, rfl⟩

lemma block_nodup {n : ℕ} (σ : Perm (Fin (n + 1))) : (block σ).Nodup := by
  have : (up σ).Nodup := List.nodup_ofFn.2 fun p q h => (ins_inj h).1
  unfold block
  split_ifs
  · exact this
  · exact List.nodup_reverse.2 this

lemma block_length {n : ℕ} (σ : Perm (Fin (n + 1))) : (block σ).length = n + 2 := by
  unfold block up
  split_ifs <;> simp

lemma up_head {n : ℕ} (σ : Perm (Fin (n + 1))) : (up σ).head? = some (ins σ 0) := by
  simp [up, List.ofFn_succ]

lemma up_last {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (up σ).getLast? = some (ins σ (Fin.last (n + 1))) := by
  unfold up
  rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn]
  rfl

lemma sign_ne_one {n : ℕ} {σ : Perm (Fin (n + 1))} (h : ¬ Perm.sign σ = 1) :
    Perm.sign σ = -1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h' | h'
  · exact absurd h' h
  · exact h'

lemma block_trans {n : ℕ} {σ τ : Perm (Fin (n + 1))} (h : R n σ τ) :
    ∀ x ∈ (block σ).getLast?, ∀ y ∈ (block τ).head?, R (n + 1) x y := by
  intro x hx y hy
  have hs := sign_R h
  obtain ⟨a, rfl⟩ := h
  unfold block at hx hy
  by_cases h1 : Perm.sign σ = 1
  · have h2 : ¬ Perm.sign (σ * sgen n a) = 1 := by rw [hs, h1]; decide
    rw [if_pos h1, up_last] at hx
    rw [if_neg h2, List.head?_reverse, up_last] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact ⟨a.castSucc, ins_last_mul σ a⟩
  · have h2 : Perm.sign (σ * sgen n a) = 1 := by rw [hs, sign_ne_one h1]; decide
    rw [if_neg h1, List.getLast?_reverse, up_head] at hx
    rw [if_pos h2, up_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact ⟨a.succ, ins_zero_mul σ a⟩

/-- The lifted path. -/
def lift {n : ℕ} (L : List (Perm (Fin (n + 1)))) : List (Perm (Fin (n + 2))) :=
  (L.map block).flatten

lemma lift_chain {n : ℕ} {L : List (Perm (Fin (n + 1)))} (h : L.IsChain (R n)) :
    (lift L).IsChain (R (n + 1)) := by
  unfold lift
  have hne : [] ∉ L.map block := by
    intro hm
    obtain ⟨σ, -, hσ⟩ := List.mem_map.1 hm
    have := block_length σ
    rw [hσ] at this
    simp at this
  rw [List.isChain_flatten hne]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hl
    exact block_chain σ
  · rw [List.isChain_map]
    exact h.imp fun _ _ h => block_trans h

lemma lift_nodup {n : ℕ} {L : List (Perm (Fin (n + 1)))} (h : L.Nodup) : (lift L).Nodup := by
  unfold lift
  rw [← List.flatMap_def, List.nodup_flatMap]
  refine ⟨fun σ _ => block_nodup σ, ?_⟩
  refine h.imp fun {σ τ} hne => ?_
  intro x hx hx'
  obtain ⟨p, rfl⟩ := mem_block hx
  obtain ⟨q, hq⟩ := mem_block hx'
  exact hne (ins_inj hq).2

lemma lift_length {n : ℕ} (L : List (Perm (Fin (n + 1)))) :
    (lift L).length = L.length * (n + 2) := by
  unfold lift
  rw [List.length_flatten, List.map_map]
  have : (List.length ∘ block) = fun _ : Perm (Fin (n + 1)) => n + 2 := by
    funext σ; exact block_length σ
  rw [this]
  simp

lemma lift_head {n : ℕ} (L : List (Perm (Fin (n + 1)))) (h : L.head? = some 1) :
    (lift L).head? = some 1 := by
  cases L with
  | nil => simp at h
  | cons σ L =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hb : block (1 : Perm (Fin (n + 1))) = up 1 := by simp [block]
    have hne : up (1 : Perm (Fin (n + 1))) ≠ [] := by simp [up]
    unfold lift
    rw [List.map_cons, List.flatten_cons, hb, List.head?_append_of_ne_nil _ hne, up_head]
    simp [ins, ι_one, Fin.cycleRange_zero]

lemma path_exists (n : ℕ) : ∃ L : List (Perm (Fin (n + 1))),
    L.length = (n + 1).factorial ∧ L.Nodup ∧ L.IsChain (R n) ∧ L.head? = some 1 := by
  induction n with
  | zero => exact ⟨[1], by simp, by simp, List.IsChain.singleton _, rfl⟩
  | succ n ih =>
    obtain ⟨L, h1, h2, h3, h4⟩ := ih
    refine ⟨lift L, ?_, lift_nodup h2, lift_chain h3, lift_head L h4⟩
    rw [lift_length, h1, Nat.factorial_succ (n + 1)]
    ring

/-- One step for left multiplication, read backwards. -/
def R' (n : ℕ) (x y : Perm (Fin (n + 1))) : Prop := ∃ a : Fin n, x = sgen n a * y

lemma word_of_chain {n : ℕ} :
    ∀ (M : List (Perm (Fin (n + 1)))) (x : Perm (Fin (n + 1))),
      (x :: M).IsChain (R' n) → (x :: M).getLast? = some 1 →
      ∃ w : List (Fin n), w.length = M.length ∧
        (List.range (w.length + 1)).map (fun k => ((w.drop k).map (sgen n)).prod) = x :: M := by
  intro M
  induction M with
  | nil =>
    intro x _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact ⟨[], rfl, by simp⟩
  | cons y M ih =>
    intro x hc hl
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨a, ha⟩, hc⟩ := hc
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨w, hw1, hw2⟩ := ih y hc hl
    refine ⟨a :: w, by simp [hw1], ?_⟩
    have hy : (w.map (sgen n)).prod = y := by
      have := hw2
      rw [List.range_succ_eq_map, List.map_cons] at this
      simpa using (List.cons.inj this).1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [hy, ha]

end OMA.P_mo_368860

open OMA.P_mo_368860 in
theorem OMA.solution : type_of% @OMA.S_mo_368860.main := by
  intro n
  obtain ⟨L, h1, h2, h3, h4⟩ := path_exists n
  set M := (L.map (fun x => x⁻¹)).reverse with hM
  have hMc : M.IsChain (R' n) := by
    rw [hM, List.isChain_reverse, List.isChain_map]
    refine h3.imp fun x y h => ?_
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, by rw [mul_inv_rev, sgen_inv]⟩
  have hMl : M.getLast? = some 1 := by
    rw [hM, List.getLast?_reverse, List.head?_map, h4]
    simp
  have hMn : M.Nodup := List.nodup_reverse.2 (h2.map inv_injective)
  have hMlen : M.length = (n + 1).factorial := by simp [hM, h1]
  cases hMeq : M with
  | nil =>
    rw [hMeq] at hMlen
    exact absurd hMlen.symm (Nat.factorial_pos _).ne'
  | cons x M' =>
    rw [hMeq] at hMc hMl hMn hMlen
    obtain ⟨w, hw1, hw2⟩ := word_of_chain M' x hMc hMl
    refine ⟨w, ?_, ?_⟩
    · simp only [List.length_cons] at hMlen
      omega
    · unfold OMA.S_mo_368860.GivesEnumeration
      rw [hw2]
      exact hMn
