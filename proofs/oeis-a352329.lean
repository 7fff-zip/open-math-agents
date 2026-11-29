import OMAStatements.S_oeis_a352329
import Mathlib

private lemma ofDigits_lt_ten_pow (L : List ℕ) (hL : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    simp [Nat.ofDigits, Nat.pow_succ]
    have hd : d < 10 := hL d (by simp)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length := ih fun x hx => hL x (by simp [hx])
    omega

private lemma perm_lt_pow (n : ℕ) (hn : OMA.S_oeis_a352329.IsPermutationNumber n) :
    n < 10 ^ 9 := by
  rcases hn with ⟨k, _, hperm⟩
  have hk : k ≤ 9 := by
    by_contra hk9
    have h10 : 10 ∈ List.ofFn fun i : Fin k => i.val + 1 :=
      List.mem_ofFn.mpr ⟨⟨9, by omega⟩, rfl⟩
    have hd : 10 ∈ Nat.digits 10 n :=
      List.mem_reverse.mp (hperm.mem_iff.mpr h10)
    have hlt : 10 < 10 := Nat.digits_lt_base (by decide) hd
    omega
  have hlen : (Nat.digits 10 n).length = k := by
    have h := hperm.length_eq
    simpa [OMA.S_oeis_a352329.decimalDigits] using h
  have hlt_pow : n < 10 ^ (Nat.digits 10 n).length := by
    have h := ofDigits_lt_ten_pow (Nat.digits 10 n) fun d hd =>
      Nat.digits_lt_base (by decide) hd
    rwa [Nat.ofDigits_digits] at h
  have hpow : 10 ^ (Nat.digits 10 n).length ≤ 10 ^ 9 := by
    rw [hlen]
    exact Nat.pow_le_pow_right (by decide) hk
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352329.main) := by
  intro hInf
  apply hInf
  refine (Finset.range (10 ^ 9)).finite_toSet.subset ?_
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  exact perm_lt_pow n hn.1
