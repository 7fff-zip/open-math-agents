import OMAStatements.S_oeis_a322921
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt

open OMA.S_oeis_a322921

namespace OMA.S_oeis_a322921.Proof

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
   229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

private theorem trial_spec : ∀ p : Fin 283, p.val.Prime ↔ p.val ∈ trialDivisors := by
  decide +kernel

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialDivisors.all (fun p => n == p || n % p != 0)

private theorem smallPrime_spec (n : ℕ) (h : n ≤ 80082) :
    smallPrime n = true ↔ n.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, hd⟩
    by_contra hnp
    have hm : Nat.minFac n < 283 := by
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hl : Nat.minFac n ≤ Nat.sqrt 80082 := Nat.le_sqrt'.mpr (hs.trans h)
      exact hl.trans_lt (Nat.sqrt_lt'.mpr (by decide : 80082 < 283 ^ 2))
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hf := (trial_spec ⟨Nat.minFac n, hm⟩).mp hp
    have hc := hd _ hf
    have he : n ≠ Nat.minFac n := by
      intro e
      exact hnp ((Nat.prime_def_minFac).2 ⟨hn, e.symm⟩)
    exact (hc.resolve_left he) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hpList
    have hPLt : p < 283 := by
      simp only [trialDivisors, List.mem_cons, List.not_mem_nil, or_false] at hpList
      omega
    have hPP := (trial_spec ⟨p, hPLt⟩).mpr hpList
    by_cases hEq : n = p
    · exact Or.inl hEq
    · exact Or.inr fun hMod =>
        hEq ((hp.dvd_iff_eq hPP.ne_one).mp (Nat.dvd_of_mod_eq_zero hMod))

private def indicator (n p : ℕ) : ℕ :=
  (smallPrime p && smallPrime (n - p)).toNat

private def block (n start len : ℕ) : ℕ := ∑ j ∈ Finset.range len, indicator n (start + j)

private theorem count_eq (n : ℕ) (hn : n ≤ 80082) :
    decompositions n = block n 0 (n / 2 + 1) := by
  simp only [decompositions, block, Nat.zero_add]
  have hcard : ((Finset.range (n / 2 + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)).card =
      ∑ p ∈ Finset.range (n / 2 + 1), if p.Prime ∧ (n - p).Prime then 1 else 0 := by
    exact (Finset.sum_boole (R := ℕ) _ _).symm
  rw [hcard]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_range.mp hp
  unfold indicator
  by_cases hPair : p.Prime ∧ (n - p).Prime
  · simp [hPair, (smallPrime_spec p (by omega)).mpr hPair.1,
      (smallPrime_spec (n - p) (by omega)).mpr hPair.2]
  · have hfalse : (smallPrime p && smallPrime (n - p)) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, smallPrime_spec p (by omega),
        smallPrime_spec (n - p) (by omega)]
      exact hPair
    simp [hPair, hfalse]

private theorem block_add (n start a b : ℕ) :
    block n start (a + b) = block n start a + block n (start + a) b := by
  simp only [block, Finset.sum_range_add, Nat.add_assoc]

private def countPow (n start : ℕ) : ℕ → ℕ
  | 0 => indicator n start
  | d + 1 => countPow n start d + countPow n (start + 2 ^ d) d

private theorem countPow_eq (n start d : ℕ) : countPow n start d = block n start (2 ^ d) := by
  induction d generalizing start with
  | zero => simp [countPow, block]
  | succ d ih =>
    rw [countPow, ih, ih, pow_succ, Nat.mul_two, block_add]

-- Keep each checked block small, then sum their lengths and counts.
private def Certified (n start : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (depth, count) :: rest =>
    countPow n start depth = count ∧ Certified n (start + 2 ^ depth) rest

private theorem certified_sum (n start : ℕ) (chunks : List (ℕ × ℕ))
    (h : Certified n start chunks) :
    block n start (chunks.map (fun c => 2 ^ c.1)).sum = (chunks.map Prod.snd).sum := by
  induction chunks generalizing start with
  | nil => simp [block]
  | cons c rest ih =>
    obtain ⟨hc, hr⟩ := h
    simp only [List.map_cons, List.sum_cons, block_add, ← countPow_eq n start, hc, ih _ hr]

private theorem count_80080_0 : countPow 80080 0 12 = 130 := by
  decide +kernel

private theorem count_80080_4096 : countPow 80080 4096 12 = 102 := by
  decide +kernel

private theorem count_80080_8192 : countPow 80080 8192 12 = 107 := by
  decide +kernel

private theorem count_80080_12288 : countPow 80080 12288 12 = 103 := by
  decide +kernel

private theorem count_80080_16384 : countPow 80080 16384 12 = 95 := by
  decide +kernel

private theorem count_80080_20480 : countPow 80080 20480 12 = 103 := by
  decide +kernel

private theorem count_80080_24576 : countPow 80080 24576 12 = 98 := by
  decide +kernel

private theorem count_80080_28672 : countPow 80080 28672 12 = 93 := by
  decide +kernel

private theorem count_80080_32768 : countPow 80080 32768 12 = 101 := by
  decide +kernel

private theorem count_80080_36864 : countPow 80080 36864 11 = 49 := by
  decide +kernel

private theorem count_80080_38912 : countPow 80080 38912 10 = 24 := by
  decide +kernel

private theorem count_80080_39936 : countPow 80080 39936 6 = 1 := by
  decide +kernel

private theorem count_80080_40000 : countPow 80080 40000 5 = 0 := by
  decide +kernel

private theorem count_80080_40032 : countPow 80080 40032 3 = 0 := by
  decide +kernel

private theorem count_80080_40040 : countPow 80080 40040 0 = 0 := by
  decide +kernel

private theorem pairs_80080 : decompositions 80080 = 1006 := by
  let chunks : List (ℕ × ℕ) :=
    [(12, 130), (12, 102), (12, 107), (12, 103), (12, 95), (12, 103), (12, 98),
     (12, 93), (12, 101), (11, 49), (10, 24), (6, 1), (5, 0), (3, 0),
     (0, 0)]
  have h : Certified 80080 0 chunks :=
    ⟨count_80080_0, count_80080_4096, count_80080_8192,
     count_80080_12288, count_80080_16384, count_80080_20480,
     count_80080_24576, count_80080_28672, count_80080_32768,
     count_80080_36864, count_80080_38912, count_80080_39936,
     count_80080_40000, count_80080_40032, count_80080_40040, trivial⟩
  rw [count_eq 80080 (by decide)]
  exact certified_sum 80080 0 chunks h

private theorem count_80082_0 : countPow 80082 0 12 = 128 := by
  decide +kernel

private theorem count_80082_4096 : countPow 80082 4096 12 = 101 := by
  decide +kernel

private theorem count_80082_8192 : countPow 80082 8192 12 = 104 := by
  decide +kernel

private theorem count_80082_12288 : countPow 80082 12288 12 = 103 := by
  decide +kernel

private theorem count_80082_16384 : countPow 80082 16384 12 = 101 := by
  decide +kernel

private theorem count_80082_20480 : countPow 80082 20480 12 = 100 := by
  decide +kernel

private theorem count_80082_24576 : countPow 80082 24576 12 = 95 := by
  decide +kernel

private theorem count_80082_28672 : countPow 80082 28672 12 = 98 := by
  decide +kernel

private theorem count_80082_32768 : countPow 80082 32768 12 = 89 := by
  decide +kernel

private theorem count_80082_36864 : countPow 80082 36864 11 = 58 := by
  decide +kernel

private theorem count_80082_38912 : countPow 80082 38912 10 = 24 := by
  decide +kernel

private theorem count_80082_39936 : countPow 80082 39936 6 = 4 := by
  decide +kernel

private theorem count_80082_40000 : countPow 80082 40000 5 = 0 := by
  decide +kernel

private theorem count_80082_40032 : countPow 80082 40032 3 = 0 := by
  decide +kernel

private theorem count_80082_40040 : countPow 80082 40040 1 = 0 := by
  decide +kernel

private theorem pairs_80082 : decompositions 80082 = 1005 := by
  let chunks : List (ℕ × ℕ) :=
    [(12, 128), (12, 101), (12, 104), (12, 103), (12, 101), (12, 100), (12, 95),
     (12, 98), (12, 89), (11, 58), (10, 24), (6, 4), (5, 0), (3, 0),
     (1, 0)]
  have h : Certified 80082 0 chunks :=
    ⟨count_80082_0, count_80082_4096, count_80082_8192,
     count_80082_12288, count_80082_16384, count_80082_20480,
     count_80082_24576, count_80082_28672, count_80082_32768,
     count_80082_36864, count_80082_38912, count_80082_39936,
     count_80082_40000, count_80082_40032, count_80082_40040, trivial⟩
  rw [count_eq 80082 (by decide)]
  exact certified_sum 80082 0 chunks h

end OMA.S_oeis_a322921.Proof

open OMA.S_oeis_a322921.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322921.main) := by
  intro h
  have hh := h 80078 (by decide) ⟨40039, rfl⟩ (2 : Fin 3) (1 : Fin 3) (by decide)
  change decompositions 80080 ≤ decompositions 80082 at hh
  rw [pairs_80080, pairs_80082] at hh
  omega
