import Mathlib

/-!
# OEIS A309393: Two proposed record positions for iterated digit-sum preimages

Source: https://oeis.org/A309393

The transformation adds the input and its successive decimal digit sums,
including the first one-digit result. Records compare counts at positive
integers, as in the source's first record at 1.
-/

namespace OMA.S_oeis_a309393

def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

noncomputable def transformed (n : ℕ) : ℕ :=
  let last : ℕ := sInf {j : ℕ | (digitSum^[j]) n < 10}
  (Finset.range (last + 1)).sum (fun j => (digitSum^[j]) n)

noncomputable def preimages (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun m => transformed m = n)).card

def IsRecord (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → preimages m < preimages n

theorem main :
    Nat.nth IsRecord 7 = 20000000000000046 ∧
      Nat.nth IsRecord 8 = 8900000000000000000000127 := by
  sorry

end OMA.S_oeis_a309393
