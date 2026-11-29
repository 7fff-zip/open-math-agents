import OMAStatements.S_oeis_a256174
import Mathlib

/-!
# Short returns in the boomerang fractions problem

Source: https://oeis.org/A256174 (Chai Wah Wu's conjecture).

A reciprocal exchanges the two counters. Thus each addition belongs to one
of two classes according to the parity of the subsequent reciprocals.
H1 gives necessary conditions for a counterexample. In particular it settles
the conjecture whenever either of the consecutive factors is a prime power.
H2 asks whether a balanced word meeting those restrictions can bring the
integer numerator and denominator back to equality.
-/

namespace OMA.R_oeis_a256174_R1
open OMA.S_oeis_a256174

private lemma value_pair {n : ℕ} (hn : 0 < n) (w : List Bool) (P Q : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) :
    let v := w.foldl (fun (s : ℕ × ℕ) (op : Bool) =>
      if op then (n*s.1+s.2,n*s.2) else (s.2,s.1)) (P,Q)
    0 < v.1 ∧ 0 < v.2 ∧ w.foldl (fun (x : ℚ) (op : Bool) =>
      if op then x + 1/(n:ℚ) else x⁻¹) ((P:ℚ)/Q) = (v.1:ℚ)/v.2 := by
  induction w generalizing P Q with
  | nil => exact ⟨hP,hQ,rfl⟩
  | cons op w ih =>
    cases op
    · simpa [List.foldl, inv_div] using ih Q P hQ hP
    · have he : (P:ℚ)/Q + 1/n = ((n*P+Q:ℕ):ℚ)/(n*Q:ℕ) := by
        push_cast
        field_simp
        <;> ring
      simpa only [List.foldl_cons,if_true,he] using ih (n*P+Q) (n*Q) (by positivity) (by positivity)

private lemma perform_adds (t x : ℚ) (i : ℕ) :
    (List.replicate i true).foldl (fun z (op : Bool) => if op then z+t else z⁻¹) x =
    x + (i:ℚ)*t := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    simp only [List.replicate_succ,List.foldl_cons,if_true]
    rw [ih]; push_cast; ring

def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ w : List Bool, w.head? = some true → w.length < 2*(b+1) →
    run (b*(b+1)) w = 1 →
    let c := w.foldl (fun (s : ℕ × ℕ) (op : Bool) =>
      if op then (s.1+1,s.2) else (s.2,s.1)) (0,0)
    c.1 = c.2 ∧ 3 ≤ w.count false ∧ ∀ p e : ℕ, p.Prime → p^e ∣ b*(b+1) → p^e < b

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ w : List Bool, w.head? = some true → w.length < 2*(b+1) →
    (∀ p e : ℕ, p.Prime → p^e ∣ b*(b+1) → p^e < b) → 3 ≤ w.count false →
    let c := w.foldl (fun (s : ℕ × ℕ) (op : Bool) =>
      if op then (s.1+1,s.2) else (s.2,s.1)) (0,0)
    c.1 = c.2 →
    let n := b*(b+1)
    let v := w.foldl (fun (s : ℕ × ℕ) (op : Bool) =>
      if op then (n*s.1+s.2,n*s.2) else (s.2,s.1)) (1,1)
    v.1 ≠ v.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256174.main := by
  intro h1 h2 b hb
  let n := b*(b+1)
  have hn : 0 < n := by dsimp [n]; positivity
  let S : Set ℕ := {k | ∃ w : List Bool, w.length = k ∧ w.head? = some true ∧ run n w = 1}
  have hmem : 2*(b+1) ∈ S := by
    refine ⟨List.replicate (b+1) true ++ [false] ++ List.replicate b true, ?_, ?_, ?_⟩
    · simp; omega
    · simp [List.replicate_succ]
    · simp only [run,List.foldl_append,perform_adds,List.foldl_cons,List.foldl_nil,
        Bool.false_eq_true,if_false]
      dsimp [n]
      push_cast
      have h : 0 < (b:ℚ) := by positivity
      field_simp
      <;> ring
  change sInf S = _
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨w,hlen,head,hw⟩ := Nat.sInf_mem (s:=S) ⟨_,hmem⟩
  rw [← hlen]
  by_contra! hs
  obtain ⟨hbal,hflip,hpow⟩ := h1 b hb w head hs hw
  have hne := h2 b hb w head hs hpow hflip hbal
  obtain ⟨_,hden,he⟩ := value_pair hn w 1 1 (by decide) (by decide)
  simp only [Nat.cast_one,div_one] at he
  change run n w = _ at he
  rw [hw] at he
  apply hne
  exact_mod_cast (div_eq_one_iff_eq (by exact_mod_cast Nat.ne_of_gt hden)).mp he.symm

end OMA.R_oeis_a256174_R1
