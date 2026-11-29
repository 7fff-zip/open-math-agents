import OMAStatements.S_mo_227785
import Mathlib

-- Problem: mo-227785. Counterexample: the Boolean ring R = (ℕ → ZMod 2) modulo finitely supported
-- sequences (germs at the cofinite filter). It has no primitive idempotents: a nonzero class has
-- infinite support S, and splitting S into two infinite halves writes it as a sum of two nonzero
-- orthogonal idempotents. So the condition holds vacuously for a = 1 ≠ 0.

namespace MO227785

open Filter OMA.S_mo_227785

abbrev R := (cofinite : Filter ℕ).Germ (ZMod 2)

lemma zmod2_idem (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

lemma idem (x : R) : IsIdempotentElem x := by
  induction x using Filter.Germ.inductionOn with
  | h f =>
    show ((f : R) * f) = f
    rw [← Filter.Germ.coe_mul]
    congr 1
    funext n
    exact zmod2_idem (f n)

lemma ne_zero_iff (f : ℕ → ZMod 2) : (f : R) ≠ 0 ↔ {n | f n ≠ 0}.Infinite := by
  rw [Ne, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq, EventuallyEq, eventually_cofinite]
  simp

lemma no_primitive (e : R) : ¬ IsPrimitiveIdempotent e := by
  induction e using Filter.Germ.inductionOn with
  | h φ =>
  rintro ⟨-, hne, hsplit⟩
  rw [ne_zero_iff] at hne
  set p : ℕ → Prop := fun n => φ n ≠ 0
  have hp : (Set.ofPred p).Infinite := hne
  let T : Set ℕ := Set.range (fun k => Nat.nth p (2 * k))
  classical
  let f : ℕ → ZMod 2 := fun n => if n ∈ T then φ n else 0
  let g : ℕ → ZMod 2 := fun n => if n ∈ T then 0 else φ n
  have hinj : Function.Injective (Nat.nth p) := Nat.nth_injective hp
  have hmem : ∀ k, φ (Nat.nth p k) ≠ 0 := fun k => Nat.nth_mem_of_infinite hp k
  have hT : T.Infinite := Set.infinite_range_of_injective
    (hinj.comp (fun a b h => by simpa using h : Function.Injective (fun k : ℕ => 2 * k)))
  have hT' : (Set.range (fun k => Nat.nth p (2 * k + 1))).Infinite := Set.infinite_range_of_injective
    (hinj.comp (fun a b h => by simpa using h : Function.Injective (fun k : ℕ => 2 * k + 1)))
  have hfT : T ⊆ {n | f n ≠ 0} := by
    rintro _ ⟨k, rfl⟩
    have hk : Nat.nth p (2 * k) ∈ T := Set.mem_range_self k
    show (if Nat.nth p (2 * k) ∈ T then φ (Nat.nth p (2 * k)) else 0) ≠ 0
    rw [if_pos hk]
    exact hmem _
  have hgT : Set.range (fun k => Nat.nth p (2 * k + 1)) ⊆ {n | g n ≠ 0} := by
    rintro _ ⟨k, rfl⟩
    have : Nat.nth p (2 * k + 1) ∉ T := by
      rintro ⟨j, hj⟩
      have := hinj hj
      omega
    show (if Nat.nth p (2 * k + 1) ∈ T then 0 else φ (Nat.nth p (2 * k + 1))) ≠ 0
    rw [if_neg this]
    exact hmem _
  have hf0 : (f : R) ≠ 0 := (ne_zero_iff f).mpr (hT.mono hfT)
  have hg0 : (g : R) ≠ 0 := (ne_zero_iff g).mpr (hT'.mono hgT)
  have hfg : (f : R) * g = 0 := by
    rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero]
    congr 1
    funext n
    simp only [Pi.mul_apply, Pi.zero_apply, f, g]
    split_ifs <;> simp
  have hgf : (g : R) * f = 0 := by rw [mul_comm]; exact hfg
  have hsum : (φ : R) = f + g := by
    rw [← Filter.Germ.coe_add]
    congr 1
    funext n
    simp only [Pi.add_apply, f, g]
    split_ifs <;> simp
  rcases hsplit (f : R) (g : R) (idem _) (idem _) hfg hgf hsum with h | h
  · exact hf0 h
  · exact hg0 h

theorem sol : ¬ ∀ (R : Type) [CommRing R] (a : R),
    (∀ e : R, IsPrimitiveIdempotent e → e * a = 0) → a = 0 := by
  intro h
  have := h R 1 (fun e he => (no_primitive e he).elim)
  exact one_ne_zero this

end MO227785

theorem OMA.solution : type_of% @OMA.S_mo_227785.main := MO227785.sol
