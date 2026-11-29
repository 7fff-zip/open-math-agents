import OMAStatements.S_oeis_a277602
import Mathlib

/-!
Both parts are elementary.

1. The next square `n + A068527 n` alone is a subset of `{n, …, n + A068527 n}` whose product is a
   square, so `A092488 n ≤ A068527 n`.
2. Let `n = k^2 + m` with `1 ≤ m < 2k`, so `n` is strictly between `k^2` and `(k+1)^2` and is not a
   square. Then `A068527 n ≥ A068527 (n + 1) + 1`. Also, a witness subset for `n + 1` lies in
   `{n, …, n + 1 + A092488 (n + 1)}`, so `A092488 n ≤ A092488 (n + 1) + 1`. Hence `n + 1` in the
   sequence forces `n` in the sequence, which is the contrapositive of the claim.
-/

namespace OMA.P277602

open OMA.S_oeis_a277602

lemma sq_nonempty (n : ℕ) : {m : ℕ | IsSquare (n + m)}.Nonempty :=
  ⟨n * n - n, ⟨n, Nat.add_sub_cancel' (Nat.le_mul_self n)⟩⟩

lemma A068527_spec (n : ℕ) : IsSquare (n + A068527 n) := Nat.sInf_mem (sq_nonempty n)

lemma A068527_le (n d : ℕ) (h : IsSquare (n + d)) : A068527 n ≤ d := Nat.sInf_le h

lemma A092488_le (n k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc n (n + k)) (hne : S.Nonempty)
    (hsq : IsSquare (∏ i ∈ S, i)) : A092488 n ≤ k :=
  Nat.sInf_le ⟨S, hS, hne, hsq⟩

lemma part1 (n : ℕ) : A092488 n ≤ A068527 n :=
  A092488_le n _ {n + A068527 n} (by simp) (Finset.singleton_nonempty _)
    (by simpa using A068527_spec n)

lemma A092488_spec (n : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc n (n + A092488 n) ∧ S.Nonempty ∧
    IsSquare (∏ i ∈ S, i) :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc n (n + k) ∧ S.Nonempty ∧
    IsSquare (∏ i ∈ S, i)})
    ⟨A068527 n, {n + A068527 n}, by simp, Finset.singleton_nonempty _,
      by simpa using A068527_spec n⟩

lemma part2 (k m : ℕ) (_hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m + 1 < 2 * k + 1) :
    ¬ InSeq (k ^ 2 + m) → ¬ InSeq (k ^ 2 + m + 1) := by
  intro hnot hin
  apply hnot
  set n := k ^ 2 + m with hn
  have hnsq : ¬ IsSquare n := by
    rintro ⟨r, hr⟩
    exact Nat.not_exists_sq (m := k) (by rw [hn]; nlinarith) (by rw [hn]; nlinarith) ⟨r, hr.symm⟩
  -- the distance to the next square drops by one
  have hd : A068527 (n + 1) + 1 ≤ A068527 n := by
    have hs := A068527_spec n
    have h0 : A068527 n ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hs
      exact hnsq hs
    have : A068527 (n + 1) ≤ A068527 n - 1 :=
      A068527_le (n + 1) _ (by rw [show n + 1 + (A068527 n - 1) = n + A068527 n by omega]; exact hs)
    omega
  -- the square-product window grows by at most one
  have hw : A092488 n ≤ A092488 (n + 1) + 1 := by
    obtain ⟨S, hS, hne, hsq⟩ := A092488_spec (n + 1)
    refine A092488_le n _ S ?_ hne hsq
    intro x hx
    have := hS hx
    simp only [Finset.mem_Icc] at this ⊢
    omega
  obtain ⟨-, hlt⟩ := hin
  refine ⟨by rw [hn]; nlinarith, ?_⟩
  omega

end OMA.P277602

theorem OMA.solution : type_of% @OMA.S_oeis_a277602.main :=
  ⟨fun n _ => OMA.P277602.part1 n, fun k m hk hm hmk => OMA.P277602.part2 k m hk hm hmk⟩
