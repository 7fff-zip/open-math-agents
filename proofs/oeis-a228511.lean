import OMAStatements.S_oeis_a228511
import Mathlib

/-!
Proof of Zhi-Wei Sun's Hankel determinant congruences for OEIS A228511.
-/

section Proof_oeis_a228511

open Finset

/-! ### Permutation sign of `Fin.revPerm` -/

private def revSwaps (n m : ℕ) : List (Equiv.Perm (Fin n)) :=
  (List.range m).map fun k =>
    if h : k < n - 1 - k then
      Equiv.swap ⟨k, by omega⟩ ⟨n - 1 - k, by omega⟩
    else
      1

private lemma revSwaps_isSwap {n m : ℕ} (hm : m ≤ n / 2)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ revSwaps n m) : g.IsSwap := by
  simp only [revSwaps, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨k, hk, rfl⟩
  have hlt : k < n - 1 - k := by omega
  rw [dif_pos hlt]
  refine ⟨⟨k, by omega⟩, ⟨n - 1 - k, by omega⟩, ?_, rfl⟩
  intro h
  simp only [Fin.mk.injEq] at h
  omega

private lemma revSwaps_prod_apply {n m : ℕ} (hm : m ≤ n / 2) (i : Fin n) :
    ((revSwaps n m).prod i).val =
      if i.val < m ∨ n - m ≤ i.val then n - 1 - i.val else i.val := by
  induction m generalizing i with
  | zero =>
    simp [revSwaps]
  | succ m ih =>
    have hm' : m ≤ n / 2 := Nat.le_of_succ_le hm
    have hlt : m < n - 1 - m := by omega
    have hsplit : revSwaps n (m + 1) =
        revSwaps n m ++ [Equiv.swap (⟨m, by omega⟩ : Fin n) ⟨n - 1 - m, by omega⟩] := by
      simp [revSwaps, List.range_succ, dif_pos hlt]
    rw [hsplit, List.prod_append, List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.mul_apply]
    by_cases hi1 : i.val = m
    · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext hi1
      rw [hi_eq, Equiv.swap_apply_left, ih hm' ⟨n - 1 - m, by omega⟩]
      have hcond : ¬ ((n - 1 - m) < m ∨ n - m ≤ n - 1 - m) := by omega
      simp only [hcond, ↓reduceIte]
      rw [if_pos (by omega)]
    · by_cases hi2 : i.val = n - 1 - m
      · have hi_eq : i = ⟨n - 1 - m, by omega⟩ := Fin.ext hi2
        rw [hi_eq, Equiv.swap_apply_right, ih hm' ⟨m, by omega⟩]
        have hcond : ¬ (m < m ∨ n - m ≤ m) := by omega
        simp only [hcond, ↓reduceIte]
        rw [if_pos (by omega)]
        omega
      · have hne1 : i ≠ ⟨m, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
        have hne2 : i ≠ ⟨n - 1 - m, by omega⟩ := fun h => hi2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ih hm' i]
        have hiff : (i.val < m ∨ n - m ≤ i.val) ↔ (i.val < m + 1 ∨ n - (m + 1) ≤ i.val) := by
          omega
        simp only [hiff]

private lemma sign_fin_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n / 2) := by
  have hprod : (revSwaps n (n / 2)).prod = Fin.revPerm := by
    ext i
    simp only [Fin.revPerm_apply, Fin.val_rev, revSwaps_prod_apply (le_rfl : n / 2 ≤ n / 2)]
    split_ifs <;> omega
  rw [← hprod, Equiv.Perm.sign_prod_list_swap (fun g hg => revSwaps_isSwap le_rfl hg)]
  simp [revSwaps]

/-! ### Skew-circulant Hankel determinant over `ZMod p` -/

private lemma hankelDet_eq_of_shift (f : ℕ → ℤ) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (c : ZMod p) (hf : ∀ r < p - 1, (f (p + r) : ZMod p) = c * (f r : ZMod p)) :
    (OMA.S_oeis_a228511.hankelDet f p : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) *
        ∑ m ∈ range p, (f m : ZMod p) * c ^ (p - 1 - m) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  let H : Matrix (Fin p) (Fin p) (ZMod p) :=
    Matrix.of fun i j => (f (i.val + j.val) : ZMod p)
  have hcast : (OMA.S_oeis_a228511.hankelDet f p : ZMod p) = H.det := by
    simp only [OMA.S_oeis_a228511.hankelDet, Int.cast_det]
    congr 1
  let R : Matrix (Fin p) (Fin p) (ZMod p) := H.submatrix Fin.revPerm id
  have hRdet : R.det = ((Equiv.Perm.sign (Fin.revPerm (n := p)) : ℤ) : ZMod p) * H.det := by
    simpa [R] using Matrix.det_permute (Fin.revPerm (n := p)) H
  have hH_from_R : H.det = (-1 : ZMod p) ^ ((p - 1) / 2) * R.det := by
    have hsign : (Equiv.Perm.sign (Fin.revPerm (n := p)) : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) := by
      rw [sign_fin_revPerm, hdiv]
      norm_cast
    have hsq : ((-1 : ZMod p) ^ ((p - 1) / 2)) * ((-1 : ZMod p) ^ ((p - 1) / 2)) = 1 := by
      rw [← mul_pow]
      ring_nf
    have h1 : R.det = (-1 : ZMod p) ^ ((p - 1) / 2) * H.det := by
      rw [hRdet, hsign]
      norm_cast
    calc
      H.det = ((-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) ^ ((p - 1) / 2)) * H.det := by
        rw [hsq, one_mul]
      _ = (-1 : ZMod p) ^ ((p - 1) / 2) * R.det := by rw [mul_assoc, h1]
  rw [hcast, hH_from_R]
  congr 1
  -- Define skew-shift matrix `Q` with `Q_{i+1, i} = 1`, `Q_{0, p-1} = c`.
  let Q : Matrix (Fin p) (Fin p) (ZMod p) := Matrix.of fun i j =>
    if i.val = j.val + 1 then 1
    else if i.val = 0 ∧ j.val + 1 = p then c
    else 0
  have hQpow : ∀ d < p, ∀ i j : Fin p,
      (Q ^ d) i j =
        if i.val = j.val + d then 1
        else if i.val + p = j.val + d then c
        else 0 := by
    intro d
    induction d with
    | zero =>
      intro _ i j
      simp only [pow_zero, Matrix.one_apply, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi_lt : i.val < p := i.isLt
        have hj_lt : j.val < p := j.isLt
        rw [if_neg hij, if_neg hne, if_neg (by omega)]
    | succ d ih =>
      intro hd i j
      have hd' : d < p := Nat.lt_of_succ_lt hd
      rw [pow_succ', Matrix.mul_apply]
      by_cases hi : i.val = 0
      · have hsum : (∑ k : Fin p, Q i k * (Q ^ d) k j) =
            Q i ⟨p - 1, by omega⟩ * (Q ^ d) ⟨p - 1, by omega⟩ j := by
          refine Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p) ?_
            (fun h => (h (mem_univ _)).elim)
          intro k _ hk
          have hkval : k.val ≠ p - 1 := fun h => hk (Fin.ext h)
          have hQ0 : Q i k = 0 := by
            simp only [Q, Matrix.of_apply, hi]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hQ0, zero_mul]
        rw [hsum]
        have hQval : Q i ⟨p - 1, by omega⟩ = c := by
          simp only [Q, Matrix.of_apply, hi]
          rw [if_neg (by omega), if_pos ⟨trivial, by omega⟩]
        rw [hQval, ih hd' ⟨p - 1, by omega⟩ j]
        have hj_lt : j.val < p := j.isLt
        simp only [hi, Nat.zero_add]
        by_cases hpj : p = j.val + (d + 1)
        · rw [if_pos (by omega), mul_one, if_neg (by omega), if_pos hpj]
        · rw [if_neg (by omega), if_neg (by omega), mul_zero, if_neg (by omega), if_neg hpj]
      · have hsum : (∑ k : Fin p, Q i k * (Q ^ d) k j) =
            Q i ⟨i.val - 1, by omega⟩ * (Q ^ d) ⟨i.val - 1, by omega⟩ j := by
          refine Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin p) ?_
            (fun h => (h (mem_univ _)).elim)
          intro k _ hk
          have hkval : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
          have hQ0 : Q i k = 0 := by
            simp only [Q, Matrix.of_apply]
            rw [if_neg (by omega), if_neg (fun h => hi h.1)]
          rw [hQ0, zero_mul]
        rw [hsum]
        have hQval : Q i ⟨i.val - 1, by omega⟩ = 1 := by
          simp only [Q, Matrix.of_apply]
          rw [if_pos (by omega)]
        rw [hQval, one_mul, ih hd' ⟨i.val - 1, by omega⟩ j]
        dsimp only
        have h1_iff : (i.val - 1 = j.val + d) ↔ (i.val = j.val + (d + 1)) := by omega
        have h2_iff : (i.val - 1 + p = j.val + d) ↔ (i.val + p = j.val + (d + 1)) := by omega
        simp only [h1_iff, h2_iff]
  have hQp_split : Q ^ p = Q * Q ^ (p - 1) := by
    conv_lhs =>
      rhs
      rw [← Nat.sub_add_cancel hp_pos]
    rw [pow_succ']
  have hQp : Q ^ p = c • (1 : Matrix (Fin p) (Fin p) (ZMod p)) := by
    ext i j
    rw [hQp_split, Matrix.mul_apply]
    have hsub : p - 1 < p := by omega
    by_cases hi : i.val = 0
    · have hsum : (∑ k : Fin p, Q i k * (Q ^ (p - 1)) k j) =
          Q i ⟨p - 1, by omega⟩ * (Q ^ (p - 1)) ⟨p - 1, by omega⟩ j := by
        refine Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p) ?_
          (fun h => (h (mem_univ _)).elim)
        intro k _ hk
        have hkval : k.val ≠ p - 1 := fun h => hk (Fin.ext h)
        have hQ0 : Q i k = 0 := by
          simp only [Q, Matrix.of_apply, hi]
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hQ0, zero_mul]
      rw [hsum]
      have hQval : Q i ⟨p - 1, by omega⟩ = c := by
        simp only [Q, Matrix.of_apply, hi]
        rw [if_neg (by omega), if_pos ⟨trivial, by omega⟩]
      rw [hQval, hQpow (p - 1) hsub ⟨p - 1, by omega⟩ j]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (by rw [hi, hj])
        rw [if_pos (by omega), mul_one, if_pos hij, mul_one]
      · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        have hj_lt : j.val < p := j.isLt
        rw [if_neg (by omega), if_neg (by omega), mul_zero, if_neg hij, mul_zero]
    · have hsum : (∑ k : Fin p, Q i k * (Q ^ (p - 1)) k j) =
          Q i ⟨i.val - 1, by omega⟩ * (Q ^ (p - 1)) ⟨i.val - 1, by omega⟩ j := by
        refine Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin p) ?_
          (fun h => (h (mem_univ _)).elim)
        intro k _ hk
        have hkval : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
        have hQ0 : Q i k = 0 := by
          simp only [Q, Matrix.of_apply]
          rw [if_neg (by omega), if_neg (fun h => hi h.1)]
        rw [hQ0, zero_mul]
      rw [hsum]
      have hQval : Q i ⟨i.val - 1, by omega⟩ = 1 := by
        simp only [Q, Matrix.of_apply]
        rw [if_pos (by omega)]
      rw [hQval, one_mul, hQpow (p - 1) hsub ⟨i.val - 1, by omega⟩ j]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hi_lt : i.val < p := i.isLt
      have hj_lt : j.val < p := j.isLt
      by_cases hij : i = j
      · subst hij
        rw [if_neg (by omega), if_pos (by omega), if_pos rfl, mul_one]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg (by omega), if_neg (by omega), if_neg hij, mul_zero]
  have hReq : R = ∑ m ∈ range p, (f m : ZMod p) • Q ^ (p - 1 - m) := by
    ext i j
    have hi_lt : i.val < p := i.isLt
    have hj_lt : j.val < p := j.isLt
    simp only [R, H, Matrix.submatrix_apply, Fin.revPerm_apply, Fin.val_rev, id_eq,
      Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : j.val ≤ i.val
    · have hm_lt : p - (i.val + 1) + j.val < p := by omega
      symm
      rw [Finset.sum_eq_single (p - (i.val + 1) + j.val)]
      · rw [hQpow (p - 1 - (p - (i.val + 1) + j.val)) (by omega) i j]
        rw [if_pos (by omega), mul_one]
      · intro m hm hne
        rw [mem_range] at hm
        rw [hQpow (p - 1 - m) (by omega) i j]
        rw [if_neg (by omega), if_neg (by omega), mul_zero]
      · intro h; exact (h (mem_range.mpr hm_lt)).elim
    · have hij_lt : i.val < j.val := Nat.lt_of_not_ge hij
      have hr_lt : j.val - i.val - 1 < p - 1 := by omega
      have hidx : p - (i.val + 1) + j.val = p + (j.val - i.val - 1) := by omega
      rw [hidx, hf (j.val - i.val - 1) hr_lt]
      symm
      rw [Finset.sum_eq_single (j.val - i.val - 1)]
      · rw [hQpow (p - 1 - (j.val - i.val - 1)) (by omega) i j]
        rw [if_neg (by omega), if_pos (by omega), mul_comm]
      · intro m hm hne
        rw [mem_range] at hm
        rw [hQpow (p - 1 - m) (by omega) i j]
        rw [if_neg (by omega), if_neg (by omega), mul_zero]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
  let N : Matrix (Fin p) (Fin p) (ZMod p) := Q - c • 1
  have hNp : N ^ p = 0 := by
    have hpoly : (Polynomial.X - Polynomial.C c) ^ p =
        Polynomial.X ^ p - Polynomial.C (c ^ p) := by
      have hpPrime : (p : ℕ).Prime := Fact.out
      have := sub_pow_char (Polynomial.X : Polynomial (ZMod p)) (Polynomial.C c)
      simpa [← Polynomial.C_pow] using this
    have heval := congrArg (Polynomial.aeval Q) hpoly
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ZMod.pow_card] at heval
    change N ^ p = Q ^ p - c • (1 : Matrix (Fin p) (Fin p) (ZMod p)) at heval
    rw [heval, hQp, sub_self]
  let U : Matrix (Fin p) (Fin p) (ZMod p) :=
    Matrix.of fun i k => (N ^ k.val) i ⟨0, hp_pos⟩
  have hU_tri : ∀ (k : ℕ) (hk : k < p),
      (∀ i : Fin p, k < i.val → (N ^ k) i ⟨0, hp_pos⟩ = 0) ∧
        (N ^ k) ⟨k, hk⟩ ⟨0, hp_pos⟩ = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i hi => ?_, ?_⟩
      · simp only [pow_zero, Matrix.one_apply]
        rw [if_neg (fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega)]
      · simp
    | succ k ih =>
      intro hk
      have hk' : k < p := Nat.lt_of_succ_lt hk
      obtain ⟨ih0, ih1⟩ := ih hk'
      have hstep : ∀ i : Fin p, (N ^ (k + 1)) i ⟨0, hp_pos⟩ =
          (Q * N ^ k) i ⟨0, hp_pos⟩ - c * (N ^ k) i ⟨0, hp_pos⟩ := by
        intro i
        rw [pow_succ', Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hQmul : ∀ i : Fin p, i.val ≠ 0 →
          (Q * N ^ k) i ⟨0, hp_pos⟩ = (N ^ k) ⟨i.val - 1, by omega⟩ ⟨0, hp_pos⟩ := by
        intro i hi0
        rw [Matrix.mul_apply]
        have hsum : (∑ r : Fin p, Q i r * (N ^ k) r ⟨0, hp_pos⟩) =
            Q i ⟨i.val - 1, by omega⟩ * (N ^ k) ⟨i.val - 1, by omega⟩ ⟨0, hp_pos⟩ := by
          refine Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin p) ?_ (fun h => (h (mem_univ _)).elim)
          intro r _ hr
          have hrval : r.val ≠ i.val - 1 := fun h => hr (Fin.ext h)
          have hQ0 : Q i r = 0 := by
            simp only [Q, Matrix.of_apply]
            rw [if_neg (by omega), if_neg (fun h => hi0 h.1)]
          rw [hQ0, zero_mul]
        rw [hsum]
        have hQ1 : Q i ⟨i.val - 1, by omega⟩ = 1 := by
          simp only [Q, Matrix.of_apply]
          rw [if_pos (by omega)]
        rw [hQ1, one_mul]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [hstep i, hQmul i (by omega), ih0 ⟨i.val - 1, by omega⟩ (by dsimp only; omega),
          ih0 i (by omega), mul_zero, sub_self]
      · rw [hstep ⟨k + 1, hk⟩, hQmul ⟨k + 1, hk⟩ (by dsimp only; omega)]
        have hklt : k < (⟨k + 1, hk⟩ : Fin p).val := by simp
        rw [show (⟨(⟨k + 1, hk⟩ : Fin p).val - 1, _⟩ : Fin p) = ⟨k, hk'⟩ from Fin.ext (by simp),
          ih1, ih0 ⟨k + 1, hk⟩ hklt, mul_zero, sub_zero]
  have hU_upper : U.IsUpperTriangular := by
    intro i k hki
    exact (hU_tri k.val k.isLt).1 i hki
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun k _ => ?_
    simpa [U] using (hU_tri k.val k.isLt).2
  let L0 : Matrix (Fin p) (Fin p) (ZMod p) := Matrix.of fun i j =>
    if i = j then c else if i.val = j.val + 1 then 1 else 0
  have hQU : Q * U = U * L0 := by
    ext i k
    have hNmul : Q * N ^ k.val = c • N ^ k.val + N ^ (k.val + 1) := by
      have : Q = c • (1 : Matrix (Fin p) (Fin p) (ZMod p)) + N := by
        simp [N]
      calc
        Q * N ^ k.val = (c • (1 : Matrix (Fin p) (Fin p) (ZMod p)) + N) * N ^ k.val := by
          rw [← this]
        _ = c • N ^ k.val + N ^ (k.val + 1) := by
          rw [add_mul, smul_mul_assoc, Matrix.one_mul, pow_succ']
    have hL : (Q * U) i k = (Q * N ^ k.val) i ⟨0, hp_pos⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => rfl
    rw [hL, hNmul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    by_cases hk : k.val + 1 < p
    · have hsum : (∑ r : Fin p, U i r * L0 r k) =
          U i k * L0 k k + U i ⟨k.val + 1, hk⟩ * L0 ⟨k.val + 1, hk⟩ k := by
        have hne : (⟨k.val + 1, hk⟩ : Fin p) ≠ k := fun h => by
          have hv : k.val + 1 = k.val := congrArg Fin.val h
          omega
        rw [← Finset.add_sum_erase univ (fun r => U i r * L0 r k) (mem_univ k)]
        rw [← Finset.add_sum_erase (univ.erase k) (fun r => U i r * L0 r k)
          (mem_erase.mpr ⟨hne, mem_univ _⟩)]
        have hrest : ∑ r ∈ (univ.erase k).erase ⟨k.val + 1, hk⟩, U i r * L0 r k = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [mem_erase, mem_erase] at hr
          have hr1 : r.val ≠ k.val := fun h => hr.2.1 (Fin.ext h)
          have hr2 : r.val ≠ k.val + 1 := fun h => hr.1 (Fin.ext h)
          have hL0 : L0 r k = 0 := by
            simp only [L0, Matrix.of_apply]
            rw [if_neg hr.2.1, if_neg hr2]
          rw [hL0, mul_zero]
        rw [hrest, add_zero]
      rw [hsum]
      have hLk : L0 k k = c := by simp [L0]
      have hLk1 : L0 ⟨k.val + 1, hk⟩ k = 1 := by
        simp only [L0, Matrix.of_apply]
        rw [if_neg (fun h => by have hv : k.val + 1 = k.val := congrArg Fin.val h; omega)]
        simp
      rw [hLk, hLk1, mul_one]
      simp only [U, Matrix.of_apply]
      ring
    · have hkp : k.val + 1 = p := by omega
      have hNp0 : (N ^ (k.val + 1)) i ⟨0, hp_pos⟩ = 0 := by
        rw [hkp, hNp, Matrix.zero_apply]
      rw [hNp0, add_zero]
      have hsum : (∑ r : Fin p, U i r * L0 r k) = U i k * L0 k k := by
        refine Finset.sum_eq_single k ?_ (fun h => (h (mem_univ _)).elim)
        intro r _ hr
        have hL0 : L0 r k = 0 := by
          simp only [L0, Matrix.of_apply]
          rw [if_neg hr, if_neg (by omega)]
        rw [hL0, mul_zero]
      rw [hsum]
      have hLk : L0 k k = c := by simp [L0]
      rw [hLk]
      simp [U, mul_comm]
  have hQpowU : ∀ d : ℕ, Q ^ d * U = U * L0 ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        Q ^ (d + 1) * U = Q ^ d * (Q * U) := by rw [pow_succ, mul_assoc]
        _ = Q ^ d * (U * L0) := by rw [hQU]
        _ = (Q ^ d * U) * L0 := by rw [← mul_assoc]
        _ = U * L0 ^ (d + 1) := by rw [ih, mul_assoc, ← pow_succ]
  let L : Matrix (Fin p) (Fin p) (ZMod p) :=
    ∑ m ∈ range p, (f m : ZMod p) • L0 ^ (p - 1 - m)
  have hRU : R * U = U * L := by
    rw [hReq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hQpowU]
  have hL0_lower : L0.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [L0, Matrix.of_apply]
    rw [if_neg (ne_of_lt hij'), if_neg (by have : i.val < j.val := hij'; omega)]
  have hL0_diag : ∀ d : ℕ, ∀ i : Fin p, (L0 ^ d) i i = c ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro i
      have hpow_lower : (L0 ^ d).IsLowerTriangular := hL0_lower.pow d
      rw [pow_succ, Matrix.mul_apply]
      have hsum : (∑ k : Fin p, (L0 ^ d) i k * L0 k i) = (L0 ^ d) i i * L0 i i := by
        refine Finset.sum_eq_single i ?_ (fun h => (h (mem_univ _)).elim)
        intro k _ hki
        rcases lt_or_gt_of_ne hki with h | h
        · rw [hL0_lower h, mul_zero]
        · rw [hpow_lower h, zero_mul]
      rw [hsum, ih i]
      have hL0ii : L0 i i = c := by simp [L0]
      rw [hL0ii, pow_succ]
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    simp only [L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [(hL0_lower.pow (p - 1 - m)) hij, mul_zero]
  have hL_diag : ∀ i : Fin p, L i i = ∑ m ∈ range p, (f m : ZMod p) * c ^ (p - 1 - m) := by
    intro i
    simp only [L, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hL0_diag]
  have hLdet : L.det = ∑ m ∈ range p, (f m : ZMod p) * c ^ (p - 1 - m) := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    simp_rw [hL_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.pow_card]
  have hmul_det : R.det * U.det = U.det * L.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hRU]
  rw [hU_det, mul_one, one_mul, hLdet] at hmul_det
  exact hmul_det

/-! ### Lucas-type binomial congruences mod `p` -/

private lemma choose_add_prime_lt (p : ℕ) [Fact p.Prime] {r k : ℕ} (hk : k < p) :
    (((p + r).choose k : ℕ) : ZMod p) = (r.choose k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p + r)) =
      (1 + Polynomial.X ^ p) * (1 + Polynomial.X) ^ r := by
    rw [pow_add, add_pow_char]
    simp
  have hcoeff := congrArg (fun q => Polynomial.coeff q k) hpoly
  simp only [Polynomial.coeff_one_add_X_pow, add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul'] at hcoeff
  rw [if_neg (not_le.mpr hk), add_zero] at hcoeff
  exact hcoeff

private lemma choose_add_prime_add (p : ℕ) [Fact p.Prime] {r j : ℕ} (hr : r < p) :
    (((p + r).choose (p + j) : ℕ) : ZMod p) = (r.choose j : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p + r)) =
      (1 + Polynomial.X ^ p) * (1 + Polynomial.X) ^ r := by
    rw [pow_add, add_pow_char]
    simp
  have hcoeff := congrArg (fun q => Polynomial.coeff q (p + j)) hpoly
  simp only [Polynomial.coeff_one_add_X_pow, add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right p j), Nat.add_sub_cancel_left] at hcoeff
  have hlt : r < p + j := by omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_add] at hcoeff
  exact hcoeff

private lemma choose_add_prime_eq_of_le (p : ℕ) [Fact p.Prime] {r j : ℕ}
    (hr : r < p) (_hj : j ≤ r) :
    (((p + r).choose (p + j) : ℕ) : ZMod p) = (r.choose j : ZMod p) :=
  choose_add_prime_add p hr

private lemma choose_double_add_prime (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) =
      2 * (((2 * j).choose j : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (2 * (p + j))) =
      (1 + Polynomial.C 2 * Polynomial.X ^ p + Polynomial.X ^ (2 * p)) *
        (1 + Polynomial.X) ^ (2 * j) := by
    rw [mul_add, pow_add, show 2 * p = p * 2 by ring, pow_mul, add_pow_char, one_pow]
    simp only [map_ofNat]
    ring
  have hcoeff := congrArg (fun q => Polynomial.coeff q (p + j)) hpoly
  have hc1 : Polynomial.coeff ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (2 * j)) (p + j) = 0 := by
    rw [Polynomial.coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hc2 : Polynomial.coeff (Polynomial.C (2 : ZMod p) * Polynomial.X ^ p *
      (1 + Polynomial.X) ^ (2 * j)) (p + j) = 2 * (((2 * j).choose j : ℕ) : ZMod p) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      if_pos (Nat.le_add_right p j), Nat.add_sub_cancel_left, Polynomial.coeff_one_add_X_pow]
  have hc3 : Polynomial.coeff (Polynomial.X ^ (2 * p) *
      (1 + Polynomial.X : Polynomial (ZMod p)) ^ (2 * j)) (p + j) = 0 := by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  rw [Polynomial.coeff_one_add_X_pow, add_mul, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_add, hc1, hc2, hc3, zero_add, add_zero] at hcoeff
  exact hcoeff

private lemma centralBinom_eq_zero_mod_prime (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk1 : (p - 1) / 2 < k) (hk2 : k < p) :
    (((2 * k).choose k : ℕ) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have h2k : p ≤ 2 * k := by omega
  have hmul : (2 * k).choose k * (k.factorial * k.factorial) = (2 * k).factorial := by
    simpa [two_mul, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hdvd : p ∣ (2 * k).choose k * (k.factorial * k.factorial) := by
    rw [hmul]
    exact hp.dvd_factorial.mpr h2k
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact (ZMod.natCast_eq_zero_iff _ p).mpr h
  · exfalso
    rcases hp.dvd_mul.mp h with h1 | h1 <;>
    · have := hp.dvd_factorial.mp h1
      omega

private lemma centralBinom_eq_neg_four_pow_choose (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (((2 * k).choose k : ℕ) : ZMod p) =
      (-4 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  let M := (p - 1) / 2
  have h2M : (2 * M : ZMod p) = -1 := by
    have : 2 * M + 1 = p := by omega
    have hz : ((2 * M + 1 : ℕ) : ZMod p) = 0 := by rw [this]; simp
    push_cast at hz
    linear_combination hz
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ M := Nat.le_of_succ_le hk
    have hk_lt_p : k + 1 < p := by omega
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp hz
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    have hcb : (k + 1) * (2 * (k + 1)).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
    have hch : (k + 1) * M.choose (k + 1) = (M - k) * M.choose k := by
      simpa [mul_comm] using Nat.choose_succ_right_eq M k
    have hcbZ : ((k : ZMod p) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) =
        (2 * (2 * (k : ZMod p) + 1)) * (((2 * k).choose k : ℕ) : ZMod p) := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) hcb
      push_cast at hcast
      exact hcast
    have hchZ : ((k : ZMod p) + 1) * ((M.choose (k + 1) : ℕ) : ZMod p) =
        ((M : ZMod p) - k) * ((M.choose k : ℕ) : ZMod p) := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) hch
      push_cast [hk_le] at hcast
      exact hcast
    have hne' : ((k : ZMod p) + 1) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using hne
    apply mul_left_cancel₀ hne'
    calc
      ((k : ZMod p) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p) =
          (2 * (2 * (k : ZMod p) + 1)) * (((2 * k).choose k : ℕ) : ZMod p) := hcbZ
      _ = (2 * (2 * (k : ZMod p) + 1)) * ((-4 : ZMod p) ^ k * (M.choose k : ZMod p)) := by
        rw [ih hk_le]
      _ = (-4 : ZMod p) ^ k * (M.choose k : ZMod p) * (4 * (k : ZMod p) - 2 * (2 * (M : ZMod p))) := by
        rw [h2M]
        ring
      _ = (-4 : ZMod p) ^ k * (-4 : ZMod p) * (((M : ZMod p) - k) * (M.choose k : ZMod p)) := by
        ring
      _ = (-4 : ZMod p) ^ (k + 1) * (((k : ZMod p) + 1) * ((M.choose (k + 1) : ℕ) : ZMod p)) := by
        rw [← hchZ, pow_succ]
      _ = ((k : ZMod p) + 1) * ((-4 : ZMod p) ^ (k + 1) * ((M.choose (k + 1) : ℕ) : ZMod p)) := by
        ring

private lemma choose_prime_sub_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hpoly : (1 + Polynomial.X : Polynomial (ZMod p)) * (1 + Polynomial.X) ^ (p - 1) =
      1 + Polynomial.X ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp_pos, add_pow_char]
    simp
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < p := Nat.lt_of_succ_lt hk
    have hcoeff := congrArg (fun q => Polynomial.coeff q (k + 1)) hpoly
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
      if_neg (Nat.succ_ne_zero k), zero_add, Polynomial.coeff_X_pow, if_neg (by omega),
      Polynomial.coeff_X_mul, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one_add_X_pow] at hcoeff
    rw [ih hk'] at hcoeff
    rw [pow_succ]
    linear_combination hcoeff

private lemma catalan_prime_sub_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((catalan (p - 1) : ℤ) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcat : p * catalan (p - 1) = (2 * (p - 1)).choose (p - 1) := by
    have := succ_mul_catalan_eq_centralBinom (p - 1)
    rwa [Nat.sub_add_cancel hp_pos, Nat.centralBinom_eq_two_mul_choose] at this
  have hmul : (p.factorial * (p - 1).factorial) * catalan (p - 1) = (2 * (p - 1)).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ 2 * (p - 1) by omega)
    rw [show 2 * (p - 1) - (p - 1) = p - 1 by omega, ← hcat] at hch
    calc
      p.factorial * (p - 1).factorial * catalan (p - 1) =
          p * (p - 1).factorial * (p - 1).factorial * catalan (p - 1) := by
        rw [← Nat.mul_factorial_pred hp.ne_zero]
      _ = p * catalan (p - 1) * (p - 1).factorial * (p - 1).factorial := by ring
      _ = (2 * (p - 1)).factorial := by rw [← hch]
  have hprod : ∀ m : ℕ, (p + m).factorial = p.factorial * ∏ i ∈ range m, (p + 1 + i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, ih, prod_range_succ]
      ring
  have hfac : (2 * (p - 1)).factorial =
      p.factorial * ∏ i ∈ range (p - 2), (p + 1 + i) := by
    rw [show 2 * (p - 1) = p + (p - 2) by omega]
    exact hprod (p - 2)
  rw [hfac] at hmul
  have hcancel : (p - 1).factorial * catalan (p - 1) = ∏ i ∈ range (p - 2), (p + 1 + i) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p) (by rw [← hmul]; ring)
  have hcast := congrArg (Nat.cast (R := ZMod p)) hcancel
  push_cast at hcast
  have hprodZ : (∏ i ∈ range (p - 2), ((p : ZMod p) + 1 + i)) = (((p - 2).factorial : ℕ) : ZMod p) := by
    have h1 : (∏ i ∈ range (p - 2), ((p : ZMod p) + 1 + i)) = ∏ i ∈ range (p - 2), ((i + 1 : ℕ) : ZMod p) := by
      refine prod_congr rfl fun i _ => ?_
      simp [add_comm]
    rw [h1]
    clear h1
    induction (p - 2) with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, ih]
      ring
  have hfac1 : (((p - 1).factorial : ℕ) : ZMod p) =
      (-1 : ZMod p) * (((p - 2).factorial : ℕ) : ZMod p) := by
    have hstep : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      rw [show p - 2 = p - 1 - 1 by omega]
      exact (Nat.mul_factorial_pred (by omega)).symm
    have hstepZ := congrArg (Nat.cast (R := ZMod p)) hstep
    push_cast [show 1 ≤ p by omega] at hstepZ
    rw [hstepZ]
    simp
  have hfac2_ne : (((p - 2).factorial : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd := (ZMod.natCast_eq_zero_iff (p - 2).factorial p).mp hz
    have := hp.dvd_factorial.mp hdvd
    omega
  rw [hprodZ, hfac1, mul_assoc] at hcast
  have hmul_eq : (-1 : ZMod p) * ((catalan (p - 1) : ℤ) : ZMod p) * (((p - 2).factorial : ℕ) : ZMod p) =
      1 * (((p - 2).factorial : ℕ) : ZMod p) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcast
  have hneg : (-1 : ZMod p) * ((catalan (p - 1) : ℤ) : ZMod p) = 1 :=
    mul_right_cancel₀ hfac2_ne hmul_eq
  linear_combination -hneg

/-! ### Shift identities for `b₁`, `b₂`, and `a` -/

private lemma b1_shift (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : r < p) :
    (OMA.S_oeis_a228511.b₁ (p + r) : ZMod p) =
      9 * (OMA.S_oeis_a228511.b₁ r : ZMod p) := by
  have hp : p.Prime := Fact.out
  simp only [OMA.S_oeis_a228511.b₁, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat]
  rw [add_assoc, sum_range_add]
  have hsum1 : ∑ k ∈ range p, (((p + r).choose k : ℕ) : ZMod p) ^ 2 *
      (((2 * k).choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k =
      ∑ k ∈ range (r + 1), ((r.choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k := by
    have hsub : range (r + 1) ⊆ range p := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [choose_add_prime_lt p (by omega)]
    · intro k hk hkr
      rw [mem_range] at hk hkr
      rw [choose_add_prime_lt p hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hsum2 : ∑ j ∈ range (r + 1), (((p + r).choose (p + j) : ℕ) : ZMod p) ^ 2 *
      (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) * (4 : ZMod p) ^ (p + j) =
      8 * ∑ j ∈ range (r + 1), ((r.choose j : ℕ) : ZMod p) ^ 2 *
        (((2 * j).choose j : ℕ) : ZMod p) * (4 : ZMod p) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj_lt : j < p := by omega
    rw [choose_add_prime_add p hr, choose_double_add_prime p hj_lt, pow_add, ZMod.pow_card]
    ring
  rw [hsum1, hsum2]
  ring

private lemma b2_shift (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {r : ℕ} (hr : r < p) :
    (OMA.S_oeis_a228511.b₂ (p + r) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  simp only [OMA.S_oeis_a228511.b₂, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_ofNat]
  rw [add_assoc, sum_range_add]
  have hsum1 : ∑ k ∈ range p, (((p + r).choose k : ℕ) : ZMod p) ^ 2 *
      (((2 * k).choose k : ℕ) : ZMod p) * (-2 : ZMod p) ^ (p + r - k) =
      (-2 : ZMod p) * ∑ k ∈ range (r + 1), ((r.choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) * (-2 : ZMod p) ^ (r - k) := by
    have hsub : range (r + 1) ⊆ range p := range_mono (by omega)
    rw [mul_sum, ← sum_subset hsub]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [choose_add_prime_lt p (by omega), show p + r - k = p + (r - k) by omega,
        pow_add, ZMod.pow_card]
      ring
    · intro k hk hkr
      rw [mem_range] at hk hkr
      rw [choose_add_prime_lt p hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hsum2 : ∑ j ∈ range (r + 1), (((p + r).choose (p + j) : ℕ) : ZMod p) ^ 2 *
      (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) * (-2 : ZMod p) ^ (p + r - (p + j)) =
      2 * ∑ j ∈ range (r + 1), ((r.choose j : ℕ) : ZMod p) ^ 2 *
        (((2 * j).choose j : ℕ) : ZMod p) * (-2 : ZMod p) ^ (r - j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj_lt : j < p := by omega
    rw [choose_add_prime_add p hr, choose_double_add_prime p hj_lt,
      show p + r - (p + j) = r - j by omega]
    ring
  rw [hsum1, hsum2]
  ring

private lemma a_shift (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : r < p - 1) :
    (OMA.S_oeis_a228511.a (p + r) : ZMod p) =
      9 * (OMA.S_oeis_a228511.a r : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  simp only [OMA.S_oeis_a228511.a, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat]
  rw [add_assoc, sum_range_add]
  have hsum1 : ∑ k ∈ range p, (((p + r).choose k : ℕ) : ZMod p) ^ 2 * (4 : ZMod p) ^ k *
      ((catalan k : ℕ) : ZMod p) =
      ∑ k ∈ range (r + 1), ((r.choose k : ℕ) : ZMod p) ^ 2 * (4 : ZMod p) ^ k *
        ((catalan k : ℕ) : ZMod p) := by
    have hsub : range (r + 1) ⊆ range p := range_mono (by omega)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [choose_add_prime_lt p (by omega)]
    · intro k hk hkr
      rw [mem_range] at hk hkr
      rw [choose_add_prime_lt p hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hcat : ∀ j ∈ range (r + 1), ((catalan (p + j) : ℕ) : ZMod p) =
      2 * ((catalan j : ℕ) : ZMod p) := by
    intro j hj
    rw [mem_range] at hj
    have hj1_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hz
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    have h1 : (p + j + 1) * catalan (p + j) = (2 * (p + j)).choose (p + j) := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom (p + j)
    have h2 : (j + 1) * catalan j = (2 * j).choose j := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom j
    have h1Z := congrArg (Nat.cast (R := ZMod p)) h1
    have h2Z := congrArg (Nat.cast (R := ZMod p)) h2
    push_cast at h1Z h2Z
    have h1Z' : ((j + 1 : ℕ) : ZMod p) * ((catalan (p + j) : ℕ) : ZMod p) =
        (((2 * (p + j)).choose (p + j) : ℕ) : ZMod p) := by
      simpa [add_comm, add_left_comm, add_assoc] using h1Z
    rw [choose_double_add_prime p (by omega), ← h2Z] at h1Z'
    apply mul_left_cancel₀ hj1_ne
    rw [h1Z']
    push_cast
    ring
  have hsum2 : ∑ j ∈ range (r + 1), (((p + r).choose (p + j) : ℕ) : ZMod p) ^ 2 *
      (4 : ZMod p) ^ (p + j) * ((catalan (p + j) : ℕ) : ZMod p) =
      8 * ∑ j ∈ range (r + 1), ((r.choose j : ℕ) : ZMod p) ^ 2 * (4 : ZMod p) ^ j *
        ((catalan j : ℕ) : ZMod p) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj_lt : j < p := by omega
    rw [choose_add_prime_add p (by omega), hcat j (mem_range.mpr hj), pow_add, ZMod.pow_card]
    ring
  rw [hsum1, hsum2]
  ring

/-! ### Chu-Vandermonde & `PowerSeries` identities -/

private lemma choose_sq_eq_sum_choose_add (m k : ℕ) :
    (m.choose k) ^ 2 = ∑ r ∈ range (k + 1), (k.choose r) ^ 2 * (m + k - r).choose (2 * k) := by
  have h1 : ∀ r ∈ range (k + 1), (m + k - r).choose (2 * k) =
      ∑ s ∈ range (k - r + 1), (k - r).choose s * m.choose (2 * k - s) := by
    intro r hr
    rw [mem_range] at hr
    have hrk : r ≤ k := by omega
    rw [show m + k - r = (k - r) + m by omega, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (k - r).choose a * m.choose b) (2 * k)]
    rw [← Finset.sum_subset (range_mono (show k - r + 1 ≤ 2 * k + 1 by omega))]
    intro s hs hsr
    rw [mem_range] at hs hsr
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  symm
  calc
    ∑ r ∈ range (k + 1), (k.choose r) ^ 2 * (m + k - r).choose (2 * k)
        = ∑ r ∈ range (k + 1), ∑ s ∈ range (k - r + 1),
            (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s) := by
      refine sum_congr rfl fun r hr => ?_
      rw [h1 r hr, mul_sum]
      refine sum_congr rfl fun s _ => by ring
    _ = ∑ s ∈ range (k + 1), ∑ r ∈ range (k - s + 1),
          (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s) := by
      have hpad1 : ∀ r ∈ range (k + 1),
          (∑ s ∈ range (k - r + 1), (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s)) =
            ∑ s ∈ range (k + 1), (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s) := by
        intro r hr
        rw [mem_range] at hr
        rw [← Finset.sum_subset (range_mono (show k - r + 1 ≤ k + 1 by omega))]
        intro s hs hsr
        rw [mem_range] at hs hsr
        have h0 : (k - r).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, mul_zero, zero_mul]
      have hpad2 : ∀ s ∈ range (k + 1),
          (∑ r ∈ range (k - s + 1), (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s)) =
            ∑ r ∈ range (k + 1), (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s) := by
        intro s hs
        rw [mem_range] at hs
        rw [← Finset.sum_subset (range_mono (show k - s + 1 ≤ k + 1 by omega))]
        intro r hr hrs
        rw [mem_range] at hr hrs
        have h0 : (k - r).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, mul_zero, zero_mul]
      rw [sum_congr rfl hpad1, sum_comm, sum_congr rfl hpad2]
    _ = ∑ s ∈ range (k + 1), k.choose s * m.choose (2 * k - s) * (2 * k - s).choose k := by
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      have hinner : ∑ r ∈ range (k - s + 1), (k.choose r) ^ 2 * (k - r).choose s =
          k.choose s * (2 * k - s).choose k := by
        have hstep : ∀ r ∈ range (k - s + 1),
            (k.choose r) ^ 2 * (k - r).choose s =
              k.choose s * (k.choose r * (k - s).choose (k - s - r)) := by
          intro r hr
          rw [mem_range] at hr
          have hrs : r ≤ k - s := by omega
          rw [Nat.choose_symm hrs]
          have h1 := Nat.choose_mul (n := k) (show r ≤ r + s by omega)
          have h2 := Nat.choose_mul (n := k) (show s ≤ r + s by omega)
          rw [← Nat.choose_symm (show r ≤ r + s by omega), show r + s - r = s by omega] at h1
          rw [show r + s - s = r by omega] at h2
          calc
            (k.choose r) ^ 2 * (k - r).choose s = k.choose r * (k.choose r * (k - r).choose s) := by
              ring
            _ = k.choose r * (k.choose s * (k - s).choose r) := by rw [← h1, h2]
            _ = k.choose s * (k.choose r * (k - s).choose r) := by ring
        rw [sum_congr rfl hstep, ← mul_sum]
        congr 1
        have hcv := Nat.add_choose_eq k (k - s) (k - s)
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => k.choose a * (k - s).choose b) (k - s)] at hcv
        rw [← hcv, show k + (k - s) = 2 * k - s by omega,
          ← Nat.choose_symm (show k ≤ 2 * k - s by omega), show 2 * k - s - k = k - s by omega]
      calc
        ∑ r ∈ range (k - s + 1), (k.choose r) ^ 2 * (k - r).choose s * m.choose (2 * k - s)
            = (∑ r ∈ range (k - s + 1), (k.choose r) ^ 2 * (k - r).choose s) * m.choose (2 * k - s) := by
          rw [sum_mul]
        _ = k.choose s * m.choose (2 * k - s) * (2 * k - s).choose k := by
          rw [hinner]; ring
    _ = ∑ s ∈ range (k + 1), m.choose k * (k.choose s * (m - k).choose (k - s)) := by
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      by_cases hmk : k ≤ m
      · by_cases h2k : 2 * k - s ≤ m
        · have hc1 := Nat.choose_mul (n := m) (show k ≤ 2 * k - s by omega)
          rw [show 2 * k - s - k = k - s by omega] at hc1
          calc
            k.choose s * m.choose (2 * k - s) * (2 * k - s).choose k =
                k.choose s * (m.choose (2 * k - s) * (2 * k - s).choose k) := by ring
            _ = k.choose s * (m.choose k * (m - k).choose (k - s)) := by rw [hc1]
            _ = m.choose k * (k.choose s * (m - k).choose (k - s)) := by ring
        · have hz1 : m.choose (2 * k - s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hz2 : (m - k).choose (k - s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hz1, hz2]
          ring
      · have hz1 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : m.choose (2 * k - s) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz1, hz2]
        ring
    _ = (m.choose k) ^ 2 := by
      rw [← mul_sum]
      have hcv := Nat.add_choose_eq k (m - k) k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => k.choose a * (m - k).choose b) k] at hcv
      by_cases hmk : k ≤ m
      · rw [← hcv, show k + (m - k) = m by omega, sq]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; ring

private lemma m_sum_choose_sq_pow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ≤ (p - 1) / 2)
    (x : ZMod p) (hx : 1 - x ≠ 0) :
    ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m =
      (1 - x) ^ (p - 1 - 2 * k) * x ^ k *
        ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have h2k_le : 2 * k + 1 ≤ p := by omega
  have hper : ∀ m : ℕ, (((m + p).choose k : ℕ) : ZMod p) = (m.choose k : ZMod p) := by
    intro m
    simpa [Nat.add_comm] using choose_add_prime_lt p (show k < p by omega)
  let Sinf : PowerSeries (ZMod p) := PowerSeries.mk fun m => ((m.choose k : ℕ) : ZMod p) ^ 2
  let Apoly : Polynomial (ZMod p) :=
    ∑ m ∈ range p, Polynomial.C (((m.choose k : ℕ) : ZMod p) ^ 2) * Polynomial.X ^ m
  let Bpoly : Polynomial (ZMod p) :=
    ∑ j ∈ range (k + 1), Polynomial.C (((k.choose j : ℕ) : ZMod p) ^ 2) * Polynomial.X ^ j
  have hS_period : Sinf * (1 - PowerSeries.X ^ p) = (Apoly : PowerSeries (ZMod p)) := by
    ext n
    rw [mul_sub, mul_one, map_sub, mul_comm Sinf (PowerSeries.X ^ p), PowerSeries.coeff_X_pow_mul']
    have hAp : PowerSeries.coeff n (Apoly : PowerSeries (ZMod p)) =
        if n < p then ((n.choose k : ℕ) : ZMod p) ^ 2 else 0 := by
      simp only [Apoly, Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hn : n < p
      · rw [if_pos hn, Finset.sum_eq_single n]
        · simp
        · intro m _ hm; rw [if_neg (Ne.symm hm)]
        · intro h; exact (h (mem_range.mpr hn)).elim
      · rw [if_neg hn]
        refine sum_eq_zero fun m hm => ?_
        rw [mem_range] at hm
        rw [if_neg (by omega)]
    rw [hAp]
    by_cases hn : n < p
    · have hnp : ¬p ≤ n := by omega
      rw [if_neg hnp, if_pos hn, sub_zero]
      simp [Sinf]
    · have hnp : p ≤ n := by omega
      rw [if_pos hnp, if_neg hn]
      simp only [Sinf, PowerSeries.coeff_mk]
      have hsub : n = (n - p) + p := by omega
      have hk_eq : ((n.choose k : ℕ) : ZMod p) = (((n - p).choose k : ℕ) : ZMod p) := by
        conv_lhs => rw [hsub]
        exact hper (n - p)
      rw [hk_eq, sub_self]
  have hS_inv : Sinf = PowerSeries.X ^ k * (Bpoly : PowerSeries (ZMod p)) *
      (PowerSeries.invOneSubPow (ZMod p) (2 * k + 1)).val := by
    ext m
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      rw [PowerSeries.coeff_mul]
      simp only [Bpoly, Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
      have hsimp : (∑ xy ∈ antidiagonal (m - k),
          (∑ j ∈ range (k + 1), if xy.1 = j then ((k.choose j : ℕ) : ZMod p) ^ 2 else 0) *
            ((2 * k + xy.2).choose (2 * k) : ZMod p)) =
          ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 *
            (((m + k - j).choose (2 * k) : ℕ) : ZMod p) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (∑ j ∈ range (k + 1), if a = j then ((k.choose j : ℕ) : ZMod p) ^ 2 else 0) *
            ((2 * k + b).choose (2 * k) : ZMod p))]
        have hsum_step : ∀ a ∈ range (m - k + 1),
            (∑ j ∈ range (k + 1), if a = j then ((k.choose j : ℕ) : ZMod p) ^ 2 else 0) *
              ((2 * k + (m - k - a)).choose (2 * k) : ZMod p) =
              if a ≤ k then ((k.choose a : ℕ) : ZMod p) ^ 2 *
                (((m + k - a).choose (2 * k) : ℕ) : ZMod p) else 0 := by
          intro a ha
          rw [mem_range] at ha
          split_ifs with hak
          · rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, show 2 * k + (m - k - a) = m + k - a by omega]
            · intro j _ hj; rw [if_neg (Ne.symm hj)]
            · intro h; exact (h (mem_range.mpr (by omega))).elim
          · rw [Finset.sum_eq_zero]
            · ring
            · intro j hj; rw [mem_range] at hj; rw [if_neg (by omega)]
        rw [sum_congr rfl hsum_step]
        rw [← Finset.sum_filter]
        have hfilt : (range (m - k + 1)).filter (· ≤ k) = range (min (m - k) k + 1) := by
          ext a
          simp only [mem_filter, mem_range]
          omega
        rw [hfilt]
        have hsub : range (min (m - k) k + 1) ⊆ range (k + 1) := range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        intro j hj hjn
        rw [mem_range] at hj hjn
        have hlt : m + k - j < 2 * k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [hsimp]
      simp only [Sinf, PowerSeries.coeff_mk]
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
        congrArg (Nat.cast (R := ZMod p)) (choose_sq_eq_sum_choose_add m k)
    · rw [if_neg hkm]
      simp only [Sinf, PowerSeries.coeff_mk]
      have hzero : m.choose k = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hkm)
      simp [hzero]
  have hS_eq : Sinf * (1 - PowerSeries.X) ^ (2 * k + 1) =
      PowerSeries.X ^ k * (Bpoly : PowerSeries (ZMod p)) := by
    rw [hS_inv, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow (ZMod p) (2 * k + 1)).val_inv, mul_one]
  have hpoly_ps : ((Apoly * (1 - Polynomial.X) ^ (2 * k + 1) : Polynomial (ZMod p)) :
      PowerSeries (ZMod p)) =
      (((1 - Polynomial.X) ^ p * Polynomial.X ^ k * Bpoly : Polynomial (ZMod p)) :
        PowerSeries (ZMod p)) := by
    have h1p_poly : (1 - Polynomial.X : Polynomial (ZMod p)) ^ p = 1 - Polynomial.X ^ p := by
      rw [sub_pow_char, one_pow]
    have h1p : (1 - PowerSeries.X : PowerSeries (ZMod p)) ^ p =
        1 - PowerSeries.X ^ p := by
      have hc := congrArg (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))) h1p_poly
      simpa using hc
    push_cast
    rw [← hS_period, mul_assoc, mul_comm (1 - PowerSeries.X ^ p), ← mul_assoc, hS_eq, h1p]
    ring
  have hpoly : Apoly * (1 - Polynomial.X) ^ (2 * k + 1) =
      (1 - Polynomial.X) ^ p * Polynomial.X ^ k * Bpoly :=
    Polynomial.coe_inj.mp hpoly_ps
  have heval := congrArg (Polynomial.eval x) hpoly
  simp only [Apoly, Bpoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_finsetSum, Polynomial.eval_C] at heval
  have hpow : (1 - x) ^ p = (1 - x) ^ (p - 1 - 2 * k) * (1 - x) ^ (2 * k + 1) := by
    rw [← pow_add, show p - 1 - 2 * k + (2 * k + 1) = p by omega]
  have hne : (1 - x) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hx
  rw [hpow] at heval
  apply mul_right_cancel₀ hne
  calc
    (∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) * (1 - x) ^ (2 * k + 1) =
        ((1 - x) ^ (p - 1 - 2 * k) * (1 - x) ^ (2 * k + 1)) * x ^ k *
          ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j := heval
    _ = ((1 - x) ^ (p - 1 - 2 * k) * x ^ k *
          ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j) *
          (1 - x) ^ (2 * k + 1) := by ring

/-! ### Closed form over `ℤ` for `F_int` and `G_int` via `PowerSeries ℚ` -/

private lemma central_binom_gf :
    (1 - 4 * PowerSeries.X : PowerSeries ℚ) *
      (PowerSeries.mk fun n => ((2 * n).choose n : ℚ)) ^ 2 = 1 := by
  let C : PowerSeries ℚ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  let B : PowerSeries ℚ := PowerSeries.mk fun n => ((2 * n).choose n : ℚ)
  have hCeq : PowerSeries.X * C ^ 2 + 1 = C := by
    have hnat := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [C, mul_comm, map_add, map_mul, map_pow] using hnat
  have hBderiv : B = PowerSeries.derivative ℚ (PowerSeries.X * C) := by
    ext n
    rw [PowerSeries.coeff_derivative, mul_comm PowerSeries.X C, PowerSeries.coeff_succ_mul_X]
    simp only [B, PowerSeries.coeff_mk, C, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff]
    have hcat := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose, mul_comm] at hcat
    have hQ := congrArg (Nat.cast (R := ℚ)) hcat.symm
    push_cast at hQ
    exact hQ
  have hderivC : (1 - 2 * PowerSeries.X * C) * PowerSeries.derivative ℚ C = C ^ 2 := by
    have hd := congrArg (PowerSeries.derivative ℚ) hCeq
    simp only [map_add, Derivation.map_one_eq_zero, add_zero, Derivation.leibniz,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, PowerSeries.derivative_pow] at hd
    linear_combination -hd
  have hprod : (1 - 2 * PowerSeries.X * C) * B = 1 := by
    rw [hBderiv, Derivation.leibniz, PowerSeries.derivative_X]
    calc
      (1 - 2 * PowerSeries.X * C) * (PowerSeries.X • PowerSeries.derivative ℚ C + C • 1) =
          C - 2 * PowerSeries.X * C ^ 2 + PowerSeries.X * ((1 - 2 * PowerSeries.X * C) *
            PowerSeries.derivative ℚ C) := by
        simp only [smul_eq_mul, mul_one]; ring
      _ = C - PowerSeries.X * C ^ 2 := by rw [hderivC]; ring
      _ = 1 := by linear_combination -hCeq
  have hsq : (1 - 2 * PowerSeries.X * C) ^ 2 = 1 - 4 * PowerSeries.X := by
    calc
      (1 - 2 * PowerSeries.X * C) ^ 2 = 1 - 4 * PowerSeries.X * (C - PowerSeries.X * C ^ 2) := by
        ring
      _ = 1 - 4 * PowerSeries.X := by rw [show C - PowerSeries.X * C ^ 2 = 1 by linear_combination -hCeq]; ring
  calc
    (1 - 4 * PowerSeries.X) * B ^ 2 = ((1 - 2 * PowerSeries.X * C) * B) ^ 2 := by
      rw [← hsq]; ring
    _ = 1 := by rw [hprod, one_pow]

private lemma sum_choose_sq_mul_nine_pow (k : ℕ) :
    ∑ j ∈ range (k + 1), ((k.choose j : ℤ) ^ 2 * 9 ^ j) =
      ∑ j ∈ range (k + 1), (((2 * j).choose j : ℤ) * ((k + j).choose (2 * j) : ℤ) *
        9 ^ j * (-8) ^ (k - j)) := by
  suffices h : ∀ x : ℚ,
      ∑ j ∈ range (k + 1), ((k.choose j : ℚ) ^ 2 * x ^ j) =
        ∑ j ∈ range (k + 1), (((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          x ^ j * (1 - x) ^ (k - j)) by
    have h9 := h 9
    norm_num at h9
    exact_mod_cast h9
  intro x
  -- Expand `(1 - x)^(k - j)` and match `[x^r]` via Chu-Vandermonde.
  have hexp : ∑ j ∈ range (k + 1), (((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
      x ^ j * (1 - x) ^ (k - j)) =
      ∑ j ∈ range (k + 1), ∑ s ∈ range (k - j + 1),
        (((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          ((k - j).choose s : ℚ) * (-1 : ℚ) ^ s * x ^ (j + s)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hbin := add_pow (-x) (1 : ℚ) (k - j)
    rw [show (-x) + (1 : ℚ) = 1 - x by ring] at hbin
    rw [hbin, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  rw [hexp]
  have hre : (∑ j ∈ range (k + 1), ∑ s ∈ range (k - j + 1),
      (((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
        ((k - j).choose s : ℚ) * (-1 : ℚ) ^ s * x ^ (j + s))) =
      ∑ r ∈ range (k + 1), (∑ j ∈ range (r + 1),
        ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          ((k - j).choose (r - j) : ℚ) * (-1 : ℚ) ^ (r - j)) * x ^ r := by
    have hpad : ∀ j ∈ range (k + 1),
        (∑ s ∈ range (k - j + 1), ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          ((k - j).choose s : ℚ) * (-1 : ℚ) ^ s * x ^ (j + s)) =
        ∑ r ∈ range (k + 1), if j ≤ r then
          ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
            ((k - j).choose (r - j) : ℚ) * (-1 : ℚ) ^ (r - j) * x ^ r else 0 := by
      intro j hj
      rw [mem_range] at hj
      have hbij : ∑ s ∈ range (k - j + 1), ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          ((k - j).choose s : ℚ) * (-1 : ℚ) ^ s * x ^ (j + s) =
          ∑ r ∈ Ico j (k + 1), ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
            ((k - j).choose (r - j) : ℚ) * (-1 : ℚ) ^ (r - j) * x ^ r := by
        refine sum_nbij (j + ·) (fun s hs => ?_) (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun r hr => ⟨r - j, Finset.mem_coe.mpr (mem_range.mpr (by
            simp only [Finset.mem_coe, mem_Ico] at hr; omega)), by
            dsimp only; simp only [Finset.mem_coe, mem_Ico] at hr; omega⟩)
          (fun s _ => ?_)
        · simp only [mem_range] at hs
          exact Finset.mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩)
        · simp [show j + s - j = s by omega]
      rw [hbij, ← sum_filter]
      have hf : (range (k + 1)).filter (j ≤ ·) = Ico j (k + 1) := by
        ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hf]
    rw [sum_congr rfl hpad, sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [← Finset.sum_subset (range_mono (show r + 1 ≤ k + 1 by omega))]
    · rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [if_pos (by omega)]
    · intro j hj hjr
      rw [mem_range] at hj hjr
      rw [if_neg (by omega)]
  rw [hre]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  congr 1
  -- Inner sum: `∑ j ∈ range (r+1), C(2j, j) C(k+j, 2j) C(k-j, r-j) (-1)^{r-j} = C(k, r)^2`.
  have hterm : ∀ j ∈ range (r + 1),
      ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) * ((k - j).choose (r - j) : ℚ) =
        (k.choose r : ℚ) * (r.choose j : ℚ) * ((k + j).choose k : ℚ) := by
    intro j hj
    rw [mem_range] at hj
    have hnat : (2 * j).choose j * (k + j).choose (2 * j) * (k - j).choose (r - j) =
        k.choose r * r.choose j * (k + j).choose k := by
      have h1 : (2 * j).choose j * (k + j).choose (2 * j) = (k + j).choose k * k.choose j := by
        have hfac : ((2 * j).choose j * (k + j).choose (2 * j)) *
            (j.factorial * j.factorial * (k - j).factorial) =
            ((k + j).choose k * k.choose j) * (j.factorial * j.factorial * (k - j).factorial) := by
          have c1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
          have c2 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ k + j by omega)
          have c3 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + j by omega)
          have c4 := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
          rw [show 2 * j - j = j by omega] at c1
          rw [show k + j - 2 * j = k - j by omega] at c2
          rw [show k + j - k = j by omega] at c3
          calc
            (2 * j).choose j * (k + j).choose (2 * j) * (j.factorial * j.factorial * (k - j).factorial) =
                ((2 * j).choose j * j.factorial * j.factorial) *
                  ((k + j).choose (2 * j) * (k - j).factorial) := by ring
            _ = (2 * j).factorial * ((k + j).choose (2 * j) * (k - j).factorial) := by rw [c1]
            _ = ((k + j).choose (2 * j) * (2 * j).factorial * (k - j).factorial) := by ring
            _ = (k + j).factorial := by rw [c2]
            _ = ((k + j).choose k * k.factorial * j.factorial) := by rw [← c3]
            _ = (k + j).choose k * (k.choose j * j.factorial * (k - j).factorial) * j.factorial := by
              rw [c4]
            _ = (k + j).choose k * k.choose j * (j.factorial * j.factorial * (k - j).factorial) := by
              ring
        exact Nat.eq_of_mul_eq_mul_right (by positivity) hfac
      have h2 : k.choose j * (k - j).choose (r - j) = k.choose r * r.choose j := by
        have hfac : (k.choose j * (k - j).choose (r - j)) *
            (j.factorial * (r - j).factorial * (k - r).factorial) =
            (k.choose r * r.choose j) * (j.factorial * (r - j).factorial * (k - r).factorial) := by
          have c1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ k by omega)
          have c2 := Nat.choose_mul_factorial_mul_factorial (show r - j ≤ k - j by omega)
          have c3 := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
          have c4 := Nat.choose_mul_factorial_mul_factorial (show j ≤ r by omega)
          rw [show k - j - (r - j) = k - r by omega] at c2
          calc
            (k.choose j * (k - j).choose (r - j)) * (j.factorial * (r - j).factorial * (k - r).factorial) =
                k.choose j * j.factorial * ((k - j).choose (r - j) * (r - j).factorial * (k - r).factorial) := by
              ring
            _ = k.choose j * j.factorial * (k - j).factorial := by rw [c2]
            _ = k.factorial := by rw [c1]
            _ = k.choose r * r.factorial * (k - r).factorial := by rw [← c3]
            _ = k.choose r * (r.choose j * j.factorial * (r - j).factorial) * (k - r).factorial := by
              rw [c4]
            _ = (k.choose r * r.choose j) * (j.factorial * (r - j).factorial * (k - r).factorial) := by
              ring
        exact Nat.eq_of_mul_eq_mul_right (by positivity) hfac
      calc
        (2 * j).choose j * (k + j).choose (2 * j) * (k - j).choose (r - j) =
            (k + j).choose k * (k.choose j * (k - j).choose (r - j)) := by rw [h1]; ring
        _ = k.choose r * r.choose j * (k + j).choose k := by rw [h2]; ring
    exact_mod_cast hnat
  have hsum_step : ∀ j ∈ range (r + 1),
      ((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) * ((k - j).choose (r - j) : ℚ) *
        (-1 : ℚ) ^ (r - j) =
        (k.choose r : ℚ) * ((r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) * ((k + j).choose k : ℚ)) := by
    intro j hj
    rw [hterm j hj]
    ring
  rw [sum_congr rfl hsum_step, ← mul_sum]
  have hpoly2 : (Polynomial.X ^ r * (1 + Polynomial.X : Polynomial ℚ) ^ k) =
      ∑ j ∈ range (r + 1), Polynomial.C ((r.choose j : ℚ) * (-1 : ℚ) ^ (r - j)) *
        (1 + Polynomial.X : Polynomial ℚ) ^ (k + j) := by
    have hbin : (Polynomial.X : Polynomial ℚ) ^ r =
        ((1 + Polynomial.X : Polynomial ℚ) + (-1 : Polynomial ℚ)) ^ r := by ring_nf
    rw [hbin, add_pow, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hc2 := congrArg (fun q => Polynomial.coeff q k) hpoly2
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_one_add_X_pow,
    Polynomial.finsetSum_coeff] at hc2
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow] at hc2
  rw [Nat.choose_symm (by omega)] at hc2
  have hcomm : (∑ j ∈ range (r + 1), (r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) * ((k + j).choose k : ℚ)) =
      (k.choose r : ℚ) := by
    rw [← hc2]
  rw [hcomm, sq]

private lemma coeff_mul_subst_X_mul (g f w : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (g * f.subst (PowerSeries.X * w)) =
      ∑ j ∈ range (k + 1), PowerSeries.coeff j f *
        PowerSeries.coeff k (g * (PowerSeries.X * w) ^ j) := by
  have hb : PowerSeries.HasSubst (PowerSeries.X * w) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => PowerSeries.coeff m g * PowerSeries.coeff n (f.subst (PowerSeries.X * w)))]
  have hstep : ∀ m ∈ range (k + 1),
      PowerSeries.coeff m g * PowerSeries.coeff (k - m) (f.subst (PowerSeries.X * w)) =
        ∑ j ∈ range (k + 1), PowerSeries.coeff j f *
          (PowerSeries.coeff m g * PowerSeries.coeff (k - m) ((PowerSeries.X * w) ^ j)) := by
    intro m hm
    rw [mem_range] at hm
    rw [PowerSeries.coeff_subst' hb f (k - m)]
    have hsupp : Function.support (fun j : ℕ => PowerSeries.coeff j f •
        PowerSeries.coeff (k - m) ((PowerSeries.X * w) ^ j)) ⊆ range (k + 1) := by
      intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, mem_range]
      by_contra hnot
      have hklt : k - m < j := by omega
      rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hklt), smul_zero] at hj
      exact hj rfl
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul]
    ring
  rw [sum_congr rfl hstep, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => PowerSeries.coeff m g * PowerSeries.coeff n ((PowerSeries.X * w) ^ j))]

private lemma invOneSubPow_rescale (a : ℚ) (d : ℕ) :
    ((PowerSeries.invOneSubPow ℚ 1).val.rescale a) ^ d =
      (PowerSeries.invOneSubPow ℚ d).val.rescale a := by
  induction d with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ d ih =>
    rw [pow_succ, ih, PowerSeries.invOneSubPow_add, Units.val_mul, map_mul]

private lemma coeff_X_pow_mul_inv_rescale (a : ℚ) (j k : ℕ) (hj : j ≤ k) :
    PowerSeries.coeff k (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale a) =
      ((k + j).choose (2 * j) : ℚ) * a ^ (k - j) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hj, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  rw [show 2 * j + (k - j) = k + j by omega, mul_comm]

private lemma coeff_X_pow_mul_inv_rescale_single (a : ℚ) (j k : ℕ) (hj : j ≤ k) :
    PowerSeries.coeff k (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (j + 1)).val.rescale a) =
      (k.choose j : ℚ) * a ^ (k - j) := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos hj, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  rw [show j + (k - j) = k by omega, mul_comm]

private lemma F_int_closed (M : ℕ) :
    ∑ k ∈ range (M + 1), (M.choose k : ℤ) * (-16) ^ k * 64 ^ (M - k) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) ^ 2 * 9 ^ (k - j) =
      (-48) ^ M * ((2 * M).choose M : ℤ) := by
  suffices h : ∑ k ∈ range (M + 1), (M.choose k : ℚ) * (-1) ^ k * 4 ^ (M - k) *
      ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ j =
      (-3) ^ M * ((2 * M).choose M : ℚ) by
    have hmul := congrArg ((16 : ℚ) ^ M * ·) h
    have hsym : ∀ k : ℕ, ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ (k - j) =
        ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ j := by
      intro k
      rw [← sum_range_reflect (fun j => (k.choose j : ℚ) ^ 2 * 9 ^ j) (k + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show k + 1 - 1 - j = k - j by omega, Nat.choose_symm (by omega)]
    have hlhs : (16 : ℚ) ^ M * ∑ k ∈ range (M + 1), (M.choose k : ℚ) * (-1) ^ k * 4 ^ (M - k) *
        ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ j =
        ∑ k ∈ range (M + 1), (M.choose k : ℚ) * (-16) ^ k * 64 ^ (M - k) *
          ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ (k - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [hsym k, show (16 : ℚ) ^ M = 16 ^ k * 16 ^ (M - k) by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      rw [show (64 : ℚ) = 16 * 4 by norm_num, mul_pow]
      rw [show (-16 : ℚ) = 16 * (-1) by norm_num, mul_pow]
      ring
    have hrhs : (16 : ℚ) ^ M * ((-3 : ℚ) ^ M * ((2 * M).choose M : ℚ)) =
        (-48 : ℚ) ^ M * ((2 * M).choose M : ℚ) := by
      rw [show (-48 : ℚ) = 16 * (-3) by norm_num, mul_pow]
      ring
    rw [hlhs, hrhs] at hmul
    exact_mod_cast hmul
  let B : PowerSeries ℚ := PowerSeries.mk fun n => ((2 * n).choose n : ℚ)
  let L : PowerSeries ℚ := PowerSeries.mk fun k => ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ j
  let F : PowerSeries ℚ := PowerSeries.mk fun m =>
    ∑ k ∈ range (m + 1), (m.choose k : ℚ) * (-1) ^ k * 4 ^ (m - k) *
      ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 2 * 9 ^ j
  let inv8 : PowerSeries ℚ := (PowerSeries.invOneSubPow ℚ 1).val.rescale (-8)
  have hinv8 : (1 + 8 * PowerSeries.X) * inv8 = 1 := by
    have hbase : (1 - PowerSeries.X : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ 1).val = 1 := by
      rw [← pow_one (1 - PowerSeries.X : PowerSeries ℚ), ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
      exact (PowerSeries.invOneSubPow ℚ 1).inv_val
    have hr := congrArg (PowerSeries.rescale (-8 : ℚ)) hbase
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hr
    have h18 : (1 : PowerSeries ℚ) - PowerSeries.C (-8 : ℚ) * PowerSeries.X =
        1 + 8 * PowerSeries.X := by
      rw [map_neg, neg_mul, sub_neg_eq_add]
      have hC8 : PowerSeries.C (8 : ℚ) = (8 : PowerSeries ℚ) := (map_ofNat PowerSeries.C 8).symm
      rw [hC8]
    rw [h18] at hr
    exact hr
  let u : PowerSeries ℚ := PowerSeries.X * (9 * inv8 ^ 2)
  have hu_subst : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hL_eq : L = inv8 * B.subst u := by
    ext k
    rw [coeff_mul_subst_X_mul]
    simp only [L, B, PowerSeries.coeff_mk]
    have h9 : ∑ j ∈ range (k + 1), ((2 * j).choose j : ℚ) *
        PowerSeries.coeff k (inv8 * u ^ j) =
        ∑ j ∈ range (k + 1), (((2 * j).choose j : ℚ) * ((k + j).choose (2 * j) : ℚ) *
          9 ^ j * (-8) ^ (k - j)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have huj : inv8 * u ^ j = (9 : PowerSeries ℚ) ^ j *
          (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale (-8)) := by
        have hp : inv8 * inv8 ^ (2 * j) =
            (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale (-8) := by
          rw [← pow_succ']
          dsimp only [inv8]
          rw [invOneSubPow_rescale]
        calc
          inv8 * (PowerSeries.X * (9 * inv8 ^ 2)) ^ j =
              (9 : PowerSeries ℚ) ^ j * (PowerSeries.X ^ j * (inv8 * inv8 ^ (2 * j))) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 j]; ring
          _ = (9 : PowerSeries ℚ) ^ j *
              (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale (-8)) := by
            rw [hp]
      rw [huj]
      have hc9 : PowerSeries.coeff k ((9 : PowerSeries ℚ) ^ j *
          (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale (-8))) =
          9 ^ j * PowerSeries.coeff k
            (PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℚ (2 * j + 1)).val.rescale (-8)) := by
        have : (9 : PowerSeries ℚ) ^ j = PowerSeries.C ((9 : ℚ) ^ j) := by
          rw [map_pow]
          rfl
        rw [this, PowerSeries.coeff_C_mul]
      rw [hc9, coeff_X_pow_mul_inv_rescale (-8) j k (by omega)]
      ring
    rw [h9]
    have hZ := sum_choose_sq_mul_nine_pow k
    have hQ := congrArg (Int.cast (R := ℚ)) hZ
    push_cast at hQ
    exact hQ
  have hL_sq : (1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2) * L ^ 2 = 1 := by
    have hB : (1 - 4 * PowerSeries.X) * B ^ 2 = 1 := central_binom_gf
    have hs := congrArg (PowerSeries.substAlgHom hu_subst) hB
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hs
    have hlin : (1 + 8 * PowerSeries.X) * u = 9 * PowerSeries.X * inv8 := by
      calc
        (1 + 8 * PowerSeries.X) * (PowerSeries.X * (9 * inv8 ^ 2)) =
            9 * PowerSeries.X * ((1 + 8 * PowerSeries.X) * inv8) * inv8 := by ring
        _ = 9 * PowerSeries.X * inv8 := by rw [hinv8, mul_one]
    have hquad : (1 + 8 * PowerSeries.X) ^ 2 * (1 - 4 * u) =
        1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2 := by
      calc
        (1 + 8 * PowerSeries.X) ^ 2 * (1 - 4 * u) =
            (1 + 8 * PowerSeries.X) ^ 2 - 4 * (1 + 8 * PowerSeries.X) * ((1 + 8 * PowerSeries.X) * u) := by
          ring
        _ = (1 + 8 * PowerSeries.X) ^ 2 - 4 * (9 * PowerSeries.X * ((1 + 8 * PowerSeries.X) * inv8)) := by
          rw [hlin]; ring
        _ = 1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2 := by
          rw [hinv8]; ring
    have hL2 : (1 + 8 * PowerSeries.X) ^ 2 * inv8 ^ 2 = 1 := by
      rw [← mul_pow, hinv8, one_pow]
    calc
      (1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2) * L ^ 2 =
          (1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2) * (inv8 ^ 2 * (B.subst u) ^ 2) := by
        rw [hL_eq, mul_pow]
      _ = (1 - 20 * PowerSeries.X + 64 * PowerSeries.X ^ 2) * inv8 ^ 2 * (B.subst u) ^ 2 := by ring
      _ = ((1 + 8 * PowerSeries.X) ^ 2 * inv8 ^ 2) *
            ((1 - 4 * u) * (B.subst u) ^ 2) := by
        rw [← hquad]; ring
      _ = 1 := by rw [hL2, hs, mul_one]
  let inv4 : PowerSeries ℚ := (PowerSeries.invOneSubPow ℚ 1).val.rescale 4
  have hinv4 : (1 - 4 * PowerSeries.X) * inv4 = 1 := by
    have hbase : (1 - PowerSeries.X : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ 1).val = 1 := by
      rw [← pow_one (1 - PowerSeries.X : PowerSeries ℚ), ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
      exact (PowerSeries.invOneSubPow ℚ 1).inv_val
    have hr := congrArg (PowerSeries.rescale (4 : ℚ)) hbase
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hr
    have hC4 : PowerSeries.C (4 : ℚ) = 4 := (map_ofNat PowerSeries.C 4).symm
    rw [hC4] at hr
    exact hr
  let v : PowerSeries ℚ := PowerSeries.X * (-inv4)
  have hv_subst : PowerSeries.HasSubst v :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v])
  have hF_eq : F = inv4 * L.subst v := by
    ext M'
    rw [coeff_mul_subst_X_mul]
    simp only [F, L, PowerSeries.coeff_mk]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hvj : inv4 * v ^ k = (-1 : PowerSeries ℚ) ^ k *
        (PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℚ (k + 1)).val.rescale 4) := by
      have hp : inv4 * inv4 ^ k = (PowerSeries.invOneSubPow ℚ (k + 1)).val.rescale 4 := by
        rw [← pow_succ']
        dsimp only [inv4]
        rw [invOneSubPow_rescale]
      calc
        inv4 * (PowerSeries.X * (-inv4)) ^ k =
            (-1 : PowerSeries ℚ) ^ k * (PowerSeries.X ^ k * (inv4 * inv4 ^ k)) := by
          rw [mul_pow, show (-inv4) = (-1 : PowerSeries ℚ) * inv4 by ring, mul_pow]
          ring
        _ = (-1 : PowerSeries ℚ) ^ k *
            (PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℚ (k + 1)).val.rescale 4) := by
          rw [hp]
    rw [hvj]
    have hcm1 : PowerSeries.coeff M' ((-1 : PowerSeries ℚ) ^ k *
        (PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℚ (k + 1)).val.rescale 4)) =
        (-1 : ℚ) ^ k * PowerSeries.coeff M'
          (PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℚ (k + 1)).val.rescale 4) := by
      have : (-1 : PowerSeries ℚ) ^ k = PowerSeries.C ((-1 : ℚ) ^ k) := by
        rw [map_pow, map_neg, map_one]
      rw [this, PowerSeries.coeff_C_mul]
    rw [hcm1, coeff_X_pow_mul_inv_rescale_single 4 k M' (by omega)]
    ring
  have hF_sq : (1 + 12 * PowerSeries.X) * F ^ 2 = 1 := by
    have hs := congrArg (PowerSeries.substAlgHom hv_subst) hL_sq
    simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hs
    have hlin : (1 - 4 * PowerSeries.X) * v = -PowerSeries.X := by
      calc
        (1 - 4 * PowerSeries.X) * (PowerSeries.X * (-inv4)) =
            -PowerSeries.X * ((1 - 4 * PowerSeries.X) * inv4) := by ring
        _ = -PowerSeries.X := by rw [hinv4, mul_one]
    have hquad : (1 - 4 * PowerSeries.X) ^ 2 *
        (1 - 20 * v + 64 * v ^ 2) = 1 + 12 * PowerSeries.X := by
      calc
        (1 - 4 * PowerSeries.X) ^ 2 * (1 - 20 * v + 64 * v ^ 2) =
            (1 - 4 * PowerSeries.X) ^ 2 - 20 * (1 - 4 * PowerSeries.X) * ((1 - 4 * PowerSeries.X) * v) +
              64 * ((1 - 4 * PowerSeries.X) * v) ^ 2 := by ring
        _ = (1 - 4 * PowerSeries.X) ^ 2 - 20 * (1 - 4 * PowerSeries.X) * (-PowerSeries.X) +
              64 * (-PowerSeries.X) ^ 2 := by rw [hlin]
        _ = 1 + 12 * PowerSeries.X := by ring
    have hF2 : (1 - 4 * PowerSeries.X) ^ 2 * inv4 ^ 2 = 1 := by
      rw [← mul_pow, hinv4, one_pow]
    calc
      (1 + 12 * PowerSeries.X) * F ^ 2 =
          (1 + 12 * PowerSeries.X) * inv4 ^ 2 * (L.subst v) ^ 2 := by
        rw [hF_eq, mul_pow]; ring
      _ = ((1 - 4 * PowerSeries.X) ^ 2 * inv4 ^ 2) *
            ((1 - 20 * v + 64 * v ^ 2) * (L.subst v) ^ 2) := by
        rw [← hquad]; ring
      _ = 1 := by rw [hF2, hs, mul_one]
  let B3 : PowerSeries ℚ := B.rescale (-3)
  have hB3_sq : (1 + 12 * PowerSeries.X) * B3 ^ 2 = 1 := by
    have hr := congrArg (PowerSeries.rescale (-3 : ℚ)) central_binom_gf
    simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, PowerSeries.rescale_X] at hr
    have h12 : (1 : PowerSeries ℚ) - (4 : PowerSeries ℚ) * (PowerSeries.C (-3 : ℚ) * PowerSeries.X) =
        1 + 12 * PowerSeries.X := by
      rw [map_neg]
      have hC3 : PowerSeries.C (3 : ℚ) = 3 := (map_ofNat PowerSeries.C 3).symm
      rw [hC3]
      ring
    rw [h12] at hr
    exact hr
  have hsq_diff : (1 + 12 * PowerSeries.X) * ((F - B3) * (F + B3)) = 0 := by
    calc
      (1 + 12 * PowerSeries.X) * ((F - B3) * (F + B3)) =
          (1 + 12 * PowerSeries.X) * F ^ 2 - (1 + 12 * PowerSeries.X) * B3 ^ 2 := by ring
      _ = 0 := by rw [hF_sq, hB3_sq, sub_self]
  have hunit1 : IsUnit (1 + 12 * PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hunit2 : IsUnit (F + B3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hcF : PowerSeries.constantCoeff F = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [F]
    have hcB3 : PowerSeries.constantCoeff B3 = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [B3, B, PowerSeries.coeff_rescale]
    rw [map_add, hcF, hcB3]
    norm_num
  have hdiff0 : (F - B3) * (F + B3) = 0 := hunit1.mul_right_eq_zero.mp hsq_diff
  have hFB3 : F = B3 := sub_eq_zero.mp (hunit2.mul_left_eq_zero.mp hdiff0)
  have hcoeffM := congrArg (PowerSeries.coeff M) hFB3
  simpa [F, B3, B, PowerSeries.coeff_rescale, PowerSeries.coeff_mk] using hcoeffM

private lemma G_int_closed (M : ℕ) :
    ∑ k ∈ range (M + 1), ((M + 1).choose (k + 1) : ℤ) * (-16) ^ k * 64 ^ (M - k) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) ^ 2 * 9 ^ (k - j) =
      ∑ j ∈ range (M + 1), 64 ^ (M - j) * (-48) ^ j * ((2 * j).choose j : ℤ) := by
  let L : ℕ → ℤ := fun k => ∑ j ∈ range (k + 1), (k.choose j : ℤ) ^ 2 * 9 ^ (k - j)
  let Gint : ℕ → ℤ := fun m =>
    ∑ k ∈ range (m + 1), ((m + 1).choose (k + 1) : ℤ) * (-16) ^ k * 64 ^ (m - k) * L k
  change Gint M = ∑ j ∈ range (M + 1), 64 ^ (M - j) * (-48) ^ j * ((2 * j).choose j : ℤ)
  induction M with
  | zero => simp [Gint, L]
  | succ M ih =>
    have hrec : Gint (M + 1) =
        (∑ k ∈ range (M + 2), ((M + 1).choose k : ℤ) * (-16) ^ k * 64 ^ (M + 1 - k) * L k) +
          64 * Gint M := by
      simp only [Gint]
      have hsplit : ∀ k ∈ range (M + 2),
          ((M + 2).choose (k + 1) : ℤ) * (-16) ^ k * 64 ^ (M + 1 - k) * L k =
            ((M + 1).choose k : ℤ) * (-16) ^ k * 64 ^ (M + 1 - k) * L k +
              64 * (((M + 1).choose (k + 1) : ℤ) * (-16) ^ k * 64 ^ (M - k) * L k) := by
        intro k hk
        rw [mem_range] at hk
        have hpas : (M + 2).choose (k + 1) = (M + 1).choose k + (M + 1).choose (k + 1) :=
          Nat.choose_succ_succ (M + 1) k
        have hpasZ : ((M + 2).choose (k + 1) : ℤ) =
            ((M + 1).choose k : ℤ) + ((M + 1).choose (k + 1) : ℤ) := by exact_mod_cast hpas
        rw [hpasZ]
        by_cases hkM : k = M + 1
        · subst hkM
          simp
        · have h64 : (64 : ℤ) ^ (M + 1 - k) = 64 * 64 ^ (M - k) := by
            rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ']
          rw [h64]
          ring
      rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum]
      congr 1
      rw [sum_range_succ]
      simp
    have h64 : ∑ j ∈ range (M + 1), (64 : ℤ) * (64 ^ (M - j) * (-48) ^ j * ((2 * j).choose j : ℤ)) =
        ∑ j ∈ range (M + 1), (64 : ℤ) ^ (M + 1 - j) * (-48) ^ j * ((2 * j).choose j : ℤ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show M + 1 - j = (M - j) + 1 by omega, pow_succ']
      ring
    rw [hrec, F_int_closed (M + 1), ih, mul_sum, h64, add_comm]
    symm
    rw [sum_range_succ]
    simp

/-! ### Legendre symbol helper for `(-1)^((p-1)/2) * 3^((p-1)/2)` -/

private lemma neg_one_pow_mul_three_pow_eq_legendreSym (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (-1 : ZMod p) ^ ((p - 1) / 2) * (3 : ZMod p) ^ ((p - 1) / 2) =
      (legendreSym 3 p : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 3) hp2 (by decide) hp3
  simp only [show (3 : ℕ) / 2 = 1 by decide, mul_one, hdiv] at hqr
  rw [show (↑(3 : ℕ) : ℤ) = 3 from rfl] at hqr
  have hmod : (legendreSym p 3) ^ 2 = 1 := by
    have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using hz
      have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp h'
      exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
    have heq := legendreSym.eq_one_or_neg_one (p := p) h3
    rcases heq with h | h <;> rw [h] <;> norm_num
  have hleg : legendreSym 3 p = (-1 : ℤ) ^ ((p - 1) / 2) * legendreSym p 3 := by
    calc
      legendreSym 3 p = legendreSym 3 p * (legendreSym p 3) ^ 2 := by rw [hmod, mul_one]
      _ = (legendreSym 3 p * legendreSym p 3) * legendreSym p 3 := by ring
      _ = (-1 : ℤ) ^ ((p - 1) / 2) * legendreSym p 3 := by rw [hqr]
  have hpow := legendreSym.eq_pow p 3
  rw [hdiv] at hpow
  have hcast := congrArg (Int.cast (R := ZMod p)) hleg
  push_cast at hcast
  rw [hcast, hpow]
  norm_cast

/-! ### Proofs for `b₂`, `b₁`, and `a` (`3 < p`) -/

private lemma part_b2_gt_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    OMA.S_oeis_a228511.hankelDet OMA.S_oeis_a228511.b₂ p ≡ legendreSym 3 p [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hshift := hankelDet_eq_of_shift OMA.S_oeis_a228511.b₂ p hp2 0
    (fun r hr => by rw [b2_shift p hp2 (by omega), zero_mul])
  rw [hshift]
  have hsum_single : (∑ m ∈ range p, (OMA.S_oeis_a228511.b₂ m : ZMod p) *
      (0 : ZMod p) ^ (p - 1 - m)) = (OMA.S_oeis_a228511.b₂ (p - 1) : ZMod p) := by
    rw [Finset.sum_eq_single (p - 1)]
    · simp
    · intro m hm hne
      rw [mem_range] at hm
      rw [zero_pow (by omega), mul_zero]
    · intro h; exact (h (mem_range.mpr (by omega))).elim
  rw [hsum_single]
  let M := (p - 1) / 2
  have hb2 : (OMA.S_oeis_a228511.b₂ (p - 1) : ZMod p) = (3 : ZMod p) ^ M := by
    simp only [OMA.S_oeis_a228511.b₂, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
    rw [Nat.sub_add_cancel hp_pos]
    have htrunc : (∑ k ∈ range p, (((p - 1).choose k : ℕ) : ZMod p) ^ 2 *
        (((2 * k).choose k : ℕ) : ZMod p) * (-2 : ZMod p) ^ (p - 1 - k)) =
        ∑ k ∈ range (M + 1), (((p - 1).choose k : ℕ) : ZMod p) ^ 2 *
          (((2 * k).choose k : ℕ) : ZMod p) * (-2 : ZMod p) ^ (p - 1 - k) := by
      have hsub : range (M + 1) ⊆ range p := range_mono (by omega)
      rw [← sum_subset hsub]
      intro k hk hkm
      rw [mem_range] at hk hkm
      rw [centralBinom_eq_zero_mod_prime p (by omega) hk]
      simp
    rw [htrunc]
    have h2ne : (-2 : ZMod p) ≠ 0 := by
      intro hz
      have hneg : ((2 : ℕ) : ZMod p) = 0 := by linear_combination -hz
      have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp hneg
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
    have hpow2 : (-2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hterm : ∀ k ∈ range (M + 1),
        (((p - 1).choose k : ℕ) : ZMod p) ^ 2 * (((2 * k).choose k : ℕ) : ZMod p) *
          (-2 : ZMod p) ^ (p - 1 - k) =
          (M.choose k : ZMod p) * (2 : ZMod p) ^ k := by
      intro k hk
      rw [mem_range] at hk
      have hk_lt : k < p := by omega
      rw [choose_prime_sub_one p hk_lt, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
        one_mul, centralBinom_eq_neg_four_pow_choose p hp2 (by omega)]
      have hneg2 : (-2 : ZMod p) ^ (p - 1 - k) = (-2 : ZMod p)⁻¹ ^ k := by
        apply mul_right_cancel₀ (pow_ne_zero k h2ne)
        calc
          (-2 : ZMod p) ^ (p - 1 - k) * (-2 : ZMod p) ^ k = (-2 : ZMod p) ^ (p - 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ = 1 := hpow2
          _ = ((-2 : ZMod p)⁻¹ * (-2 : ZMod p)) ^ k := by rw [inv_mul_cancel₀ h2ne, one_pow]
          _ = (-2 : ZMod p)⁻¹ ^ k * (-2 : ZMod p) ^ k := mul_pow _ _ _
      rw [hneg2]
      calc
        (-4 : ZMod p) ^ k * (M.choose k : ZMod p) * (-2 : ZMod p)⁻¹ ^ k =
            (M.choose k : ZMod p) * ((-4 : ZMod p) * (-2 : ZMod p)⁻¹) ^ k := by
          rw [mul_pow]; ring
        _ = (M.choose k : ZMod p) * (2 : ZMod p) ^ k := by
          congr 1
          have h42 : (-4 : ZMod p) = (2 : ZMod p) * (-2 : ZMod p) := by ring
          rw [h42, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
    rw [sum_congr rfl hterm]
    have hbin := add_pow (2 : ZMod p) (1 : ZMod p) M
    norm_num at hbin
    rw [hbin]
    refine sum_congr rfl fun k _ => by simp [mul_comm]
  rw [hb2]
  exact neg_one_pow_mul_three_pow_eq_legendreSym p hp2 hp3

private lemma b1_and_a_aux (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    let M := (p - 1) / 2
    (9 : ZMod p) ≠ 0 ∧ (1 - (9 : ZMod p)⁻¹) ≠ 0 ∧
      ((81 : ZMod p) ^ M = 1) ∧ ((9 : ZMod p) ^ (p - 1) = 1) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro hz
    have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using hz
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp h'
    exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
  have h9ne : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3 * 3 by norm_num]
    exact mul_ne_zero h3ne h3ne
  have h9p : (9 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h9ne
  have h1sub : 1 - (9 : ZMod p)⁻¹ ≠ 0 := by
    intro hz
    have hinv : (9 : ZMod p)⁻¹ = 1 := by linear_combination -hz
    have h91 : (9 : ZMod p) = 1 := by
      calc
        (9 : ZMod p) = (9 : ZMod p) * 1 := (mul_one _).symm
        _ = (9 : ZMod p) * (9 : ZMod p)⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel₀ h9ne
    have h8 : ((8 : ℕ) : ZMod p) = 0 := by
      have : (9 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h91
      norm_num at this
      exact_mod_cast this
    have hdvd := (ZMod.natCast_eq_zero_iff 8 p).mp h8
    have hdvd2 : p ∣ 2 ^ 3 := by simpa using hdvd
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd2)).resolve_left hp.ne_one)
  have h81 : (81 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [show (81 : ZMod p) = 9 ^ 2 by norm_num, ← pow_mul,
      show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact h9p
  exact ⟨h9ne, h1sub, h81, h9p⟩

private lemma part_b1_gt_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    OMA.S_oeis_a228511.hankelDet OMA.S_oeis_a228511.b₁ p ≡ legendreSym 3 p [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨h9ne, h1sub, h81, h9p⟩ := b1_and_a_aux p hp2 hp3
  let M := (p - 1) / 2
  have h2M : 2 * M = p - 1 := by omega
  have hshift := hankelDet_eq_of_shift OMA.S_oeis_a228511.b₁ p hp2 9
    (fun r hr => b1_shift p (by omega))
  rw [hshift]
  let x : ZMod p := (9 : ZMod p)⁻¹
  have h9pow : ∀ m ∈ range p, (9 : ZMod p) ^ (p - 1 - m) = x ^ m := by
    intro m hm
    rw [mem_range] at hm
    apply mul_right_cancel₀ (pow_ne_zero m h9ne)
    rw [← pow_add, Nat.sub_add_cancel (by omega), h9p, ← mul_pow, inv_mul_cancel₀ h9ne, one_pow]
  have hsum_eq : (∑ m ∈ range p, (OMA.S_oeis_a228511.b₁ m : ZMod p) * (9 : ZMod p) ^ (p - 1 - m)) =
      ∑ m ∈ range p, (OMA.S_oeis_a228511.b₁ m : ZMod p) * x ^ m := by
    refine sum_congr rfl fun m hm => ?_
    rw [h9pow m hm]
  rw [hsum_eq]
  have hpad : ∑ m ∈ range p, (OMA.S_oeis_a228511.b₁ m : ZMod p) * x ^ m =
      ∑ k ∈ range p, (((2 * k).choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k *
        ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m := by
    have hsplit : ∀ m ∈ range p,
        (OMA.S_oeis_a228511.b₁ m : ZMod p) * x ^ m =
          ∑ k ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * (((2 * k).choose k : ℕ) : ZMod p) *
            (4 : ZMod p) ^ k * x ^ m := by
      intro m hm
      rw [mem_range] at hm
      simp only [OMA.S_oeis_a228511.b₁, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, Int.cast_ofNat, sum_mul]
      rw [← sum_subset (range_mono (show m + 1 ≤ p by omega))]
      intro k hk hkm
      rw [mem_range] at hk hkm
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [sum_congr rfl hsplit, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => by ring
  rw [hpad]
  have htrunc : (∑ k ∈ range p, (((2 * k).choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k *
      ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) =
      ∑ k ∈ range (M + 1), (((2 * k).choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k *
        ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m := by
    rw [← sum_subset (range_mono (show M + 1 ≤ p by omega))]
    intro k hk hkm
    rw [mem_range] at hk hkm
    rw [centralBinom_eq_zero_mod_prime p (by omega) hk]
    simp
  rw [htrunc]
  have h81_sum : (81 : ZMod p) ^ M * (∑ k ∈ range (M + 1), (((2 * k).choose k : ℕ) : ZMod p) *
      (4 : ZMod p) ^ k * ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) =
      ((∑ k ∈ range (M + 1), (M.choose k : ℤ) * (-16) ^ k * 64 ^ (M - k) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) ^ 2 * 9 ^ (k - j) : ℤ) : ZMod p) := by
    rw [mul_sum]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hk_le : k ≤ M := by omega
    rw [m_sum_choose_sq_pow p hk_le x h1sub, centralBinom_eq_neg_four_pow_choose p hp2 hk_le]
    have h9pow_j : ∀ j ∈ range (k + 1),
        (9 : ZMod p) ^ k * x ^ j = (9 : ZMod p) ^ (k - j) := by
      intro j hj
      rw [mem_range] at hj
      conv_lhs => rw [show k = (k - j) + j by omega, pow_add, mul_assoc]
      have hx9 : (9 : ZMod p) ^ j * x ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h9ne, one_pow]
      rw [hx9, mul_one]
    have h1x : 1 - x = 8 * x := by
      have : (9 : ZMod p) * (1 - x) = 8 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h9ne]; norm_num
      calc
        1 - x = (1 - x) * ((9 : ZMod p) * x) := by rw [mul_inv_cancel₀ h9ne, mul_one]
        _ = ((9 : ZMod p) * (1 - x)) * x := by ring
        _ = 8 * x := by rw [this]
    have h81split : (81 : ZMod p) ^ M = (81 : ZMod p) ^ (M - k) * ((9 : ZMod p) ^ k * (9 : ZMod p) ^ k) := by
      rw [← pow_add, show k + k = 2 * k by omega, show (81 : ZMod p) = 9 ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hk_le]
    have hp1k : p - 1 - 2 * k = 2 * (M - k) := by omega
    have h8_64 : (8 : ZMod p) ^ (2 * (M - k)) = (64 : ZMod p) ^ (M - k) := by
      rw [pow_mul]; norm_num
    rw [hp1k, h1x, mul_pow, h8_64]
    have hxpow : x ^ (2 * (M - k)) * (81 : ZMod p) ^ (M - k) = 1 := by
      rw [show (81 : ZMod p) = 9 ^ 2 by norm_num, ← pow_mul, ← mul_pow, inv_mul_cancel₀ h9ne,
        one_pow]
    have hxk : (9 : ZMod p) ^ k * x ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h9ne, one_pow]
    have hsum_in : (9 : ZMod p) ^ k * ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j =
        ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * (9 : ZMod p) ^ (k - j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← h9pow_j j hj]
      ring
    have h16eq : (-4 : ZMod p) ^ k * (4 : ZMod p) ^ k = (-16 : ZMod p) ^ k := by
      rw [← mul_pow]
      norm_num
    calc
      (81 : ZMod p) ^ M * ((-4 : ZMod p) ^ k * (M.choose k : ZMod p) * (4 : ZMod p) ^ k *
          ((64 : ZMod p) ^ (M - k) * x ^ (2 * (M - k)) * x ^ k *
            ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j)) =
          (M.choose k : ZMod p) * ((-4 : ZMod p) ^ k * (4 : ZMod p) ^ k) * (64 : ZMod p) ^ (M - k) *
            (x ^ (2 * (M - k)) * (81 : ZMod p) ^ (M - k)) *
            ((9 : ZMod p) ^ k * x ^ k) *
            ((9 : ZMod p) ^ k * ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j) := by
        rw [h81split]
        ring
      _ = (M.choose k : ZMod p) * (-16 : ZMod p) ^ k * (64 : ZMod p) ^ (M - k) *
            ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * (9 : ZMod p) ^ (k - j) := by
        rw [h16eq, hxpow, hxk, hsum_in, mul_one, mul_one]
  conv_lhs => rhs; rw [← one_mul (∑ k ∈ range (M + 1), _), ← h81, h81_sum, F_int_closed M]
  push_cast
  rw [centralBinom_eq_neg_four_pow_choose p hp2 (le_refl M), Nat.choose_self, Nat.cast_one, mul_one]
  have hval' : (-48 : ZMod p) ^ M * (-4 : ZMod p) ^ M = (3 : ZMod p) ^ M := by
    have h8ne : (8 : ZMod p) ≠ 0 := by
      intro hz
      have h8 : ((8 : ℕ) : ZMod p) = 0 := by simpa using hz
      have hdvd := (ZMod.natCast_eq_zero_iff 8 p).mp h8
      have hdvd2 : p ∣ 2 ^ 3 := by simpa using hdvd
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd2)).resolve_left hp.ne_one)
    calc
      (-48 : ZMod p) ^ M * (-4 : ZMod p) ^ M = ((-48 : ZMod p) * (-4 : ZMod p)) ^ M :=
        (mul_pow _ _ _).symm
      _ = ((8 : ZMod p) ^ 2 * 3) ^ M := by norm_num
      _ = (8 : ZMod p) ^ (2 * M) * (3 : ZMod p) ^ M := by rw [mul_pow, ← pow_mul]
      _ = (3 : ZMod p) ^ M := by rw [h2M, ZMod.pow_card_sub_one_eq_one h8ne, one_mul]
  rw [hval']
  exact neg_one_pow_mul_three_pow_eq_legendreSym p hp2 hp3

private lemma part_a_gt_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    OMA.S_oeis_a228511.hankelDet OMA.S_oeis_a228511.a p ≡ (-1) ^ ((p - 1) / 2) [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp5 : 5 ≤ p := by
    rcases Nat.lt_trichotomy p 5 with hlt | rfl | hgt
    · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd rfl hp2
      · exact absurd rfl hp3
      · exact absurd hp (by decide)
    · omega
    · omega
  obtain ⟨h9ne, h1sub, h81, h9p⟩ := b1_and_a_aux p hp2 hp3
  let M := (p - 1) / 2
  have h2M : 2 * M = p - 1 := by omega
  have hshift := hankelDet_eq_of_shift OMA.S_oeis_a228511.a p hp2 9
    (fun r hr => a_shift p hr)
  rw [hshift]
  let x : ZMod p := (9 : ZMod p)⁻¹
  have h9pow : ∀ m ∈ range p, (9 : ZMod p) ^ (p - 1 - m) = x ^ m := by
    intro m hm
    rw [mem_range] at hm
    apply mul_right_cancel₀ (pow_ne_zero m h9ne)
    rw [← pow_add, Nat.sub_add_cancel (by omega), h9p, ← mul_pow, inv_mul_cancel₀ h9ne, one_pow]
  have hsum_eq : (∑ m ∈ range p, (OMA.S_oeis_a228511.a m : ZMod p) * (9 : ZMod p) ^ (p - 1 - m)) =
      ∑ m ∈ range p, (OMA.S_oeis_a228511.a m : ZMod p) * x ^ m := by
    refine sum_congr rfl fun m hm => ?_
    rw [h9pow m hm]
  have hswap : (∑ m ∈ range p, (OMA.S_oeis_a228511.a m : ZMod p) * x ^ m) =
      ∑ k ∈ range p, (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
        ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m := by
    have hsplit : ∀ m ∈ range p,
        (OMA.S_oeis_a228511.a m : ZMod p) * x ^ m =
          ∑ k ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * (4 : ZMod p) ^ k *
            ((catalan k : ℕ) : ZMod p) * x ^ m := by
      intro m hm
      rw [mem_range] at hm
      simp only [OMA.S_oeis_a228511.a, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, Int.cast_ofNat, sum_mul]
      rw [← sum_subset (range_mono (show m + 1 ≤ p by omega))]
      intro k hk hkm
      rw [mem_range] at hk hkm
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [sum_congr rfl hsplit, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => by ring
  have hlast : (4 : ZMod p) ^ (p - 1) * ((catalan (p - 1) : ℕ) : ZMod p) *
      ∑ m ∈ range p, ((m.choose (p - 1) : ℕ) : ZMod p) ^ 2 * x ^ m = -1 := by
    have h4ne : (4 : ZMod p) ≠ 0 := by
      intro hz
      have h4 : ((4 : ℕ) : ZMod p) = 0 := by simpa using hz
      have hdvd := (ZMod.natCast_eq_zero_iff 4 p).mp h4
      have hdvd2 : p ∣ 2 ^ 2 := by simpa using hdvd
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd2)).resolve_left hp.ne_one)
    have h4p : (4 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h4ne
    have hmsum : (∑ m ∈ range p, ((m.choose (p - 1) : ℕ) : ZMod p) ^ 2 * x ^ m) = x ^ (p - 1) := by
      rw [Finset.sum_eq_single (p - 1)]
      · simp
      · intro m hm hne
        rw [mem_range] at hm
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    have hxp : x ^ (p - 1) = 1 := by
      dsimp only [x]
      rw [inv_pow, h9p, inv_one]
    have hcat : ((catalan (p - 1) : ℕ) : ZMod p) = -1 := by
      simpa using catalan_prime_sub_one p hp2
    rw [h4p, hmsum, hxp, hcat]
    ring
  have hsplit_top : (∑ k ∈ range p, (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
      ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) =
      (∑ k ∈ range (M + 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
        ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) + (-1) := by
    have hp_sub : range p = insert (p - 1) (range (p - 1)) := by
      ext k; simp only [mem_insert, mem_range]; omega
    have hsub_sum : ∑ k ∈ range (p - 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
          ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m =
        ∑ k ∈ range (M + 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
          ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m := by
      rw [← sum_subset (range_mono (show M + 1 ≤ p - 1 by omega))]
      intro k hk hkm
      rw [mem_range] at hk hkm
      have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp hz
        have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
        omega
      have hcat : (k + 1) * catalan k = (2 * k).choose k := by
        simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom k
      have hcatZ := congrArg (Nat.cast (R := ZMod p)) hcat
      push_cast at hcatZ
      rw [centralBinom_eq_zero_mod_prime p (by omega) (by omega)] at hcatZ
      have hcat0 : ((catalan k : ℕ) : ZMod p) = 0 := by
        have : ((k + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p) = 0 := by
          simpa using hcatZ
        exact (mul_eq_zero.mp this).resolve_left hk1_ne
      rw [hcat0, mul_zero, zero_mul]
    calc
      ∑ k ∈ range p, (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
          ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m =
          (4 : ZMod p) ^ (p - 1) * ((catalan (p - 1) : ℕ) : ZMod p) *
            ∑ m ∈ range p, ((m.choose (p - 1) : ℕ) : ZMod p) ^ 2 * x ^ m +
            ∑ k ∈ range (p - 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
              ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m := by
        rw [hp_sub, sum_insert (by simp)]
      _ = (∑ k ∈ range (M + 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
            ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m) + (-1) := by
        rw [hlast, hsub_sum, add_comm]
  let S_trunc : ZMod p :=
    ∑ k ∈ range (M + 1), (4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
      ∑ m ∈ range p, ((m.choose k : ℕ) : ZMod p) ^ 2 * x ^ m
  have hM1 : ((M + 1 : ℕ) : ZMod p) * (81 : ZMod p) ^ M * S_trunc =
      ((∑ k ∈ range (M + 1), ((M + 1).choose (k + 1) : ℤ) * (-16) ^ k * 64 ^ (M - k) *
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) ^ 2 * 9 ^ (k - j) : ℤ) : ZMod p) := by
    dsimp only [S_trunc]
    rw [Finset.mul_sum]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hk_le : k ≤ M := by omega
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp hz
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    have hcat : (k + 1) * catalan k = (2 * k).choose k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom k
    have hcatZ := congrArg (Nat.cast (R := ZMod p)) hcat
    push_cast at hcatZ
    have hchoose_rel : ((k + 1 : ℕ) : ZMod p) * ((M + 1).choose (k + 1) : ZMod p) =
        ((M + 1 : ℕ) : ZMod p) * (M.choose k : ZMod p) := by
      have hnat : (k + 1) * (M + 1).choose (k + 1) = (M + 1) * M.choose k := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq M k).symm
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod p)) hnat
    have hcat_sub : ((M + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p) =
        ((M + 1).choose (k + 1) : ZMod p) * (-4 : ZMod p) ^ k := by
      apply mul_left_cancel₀ hk1_ne
      calc
        ((k + 1 : ℕ) : ZMod p) * (((M + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p)) =
            ((M + 1 : ℕ) : ZMod p) * (((k + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p)) := by ring
        _ = ((M + 1 : ℕ) : ZMod p) * (((2 * k).choose k : ℕ) : ZMod p) := by
          rw [show ((k + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p) =
            (((2 * k).choose k : ℕ) : ZMod p) by simpa using hcatZ]
        _ = ((M + 1 : ℕ) : ZMod p) * (M.choose k : ZMod p) * (-4 : ZMod p) ^ k := by
          rw [centralBinom_eq_neg_four_pow_choose p hp2 hk_le]; ring
        _ = ((k + 1 : ℕ) : ZMod p) * (((M + 1).choose (k + 1) : ZMod p) * (-4 : ZMod p) ^ k) := by
          rw [← hchoose_rel]; ring
    rw [m_sum_choose_sq_pow p hk_le x h1sub]
    have h9pow_j : ∀ j ∈ range (k + 1),
        (9 : ZMod p) ^ k * x ^ j = (9 : ZMod p) ^ (k - j) := by
      intro j hj
      rw [mem_range] at hj
      conv_lhs => rw [show k = (k - j) + j by omega, pow_add, mul_assoc]
      have hx9 : (9 : ZMod p) ^ j * x ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h9ne, one_pow]
      rw [hx9, mul_one]
    have h1x : 1 - x = 8 * x := by
      have : (9 : ZMod p) * (1 - x) = 8 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ h9ne]; norm_num
      calc
        1 - x = (1 - x) * ((9 : ZMod p) * x) := by rw [mul_inv_cancel₀ h9ne, mul_one]
        _ = ((9 : ZMod p) * (1 - x)) * x := by ring
        _ = 8 * x := by rw [this]
    have h81split : (81 : ZMod p) ^ M = (81 : ZMod p) ^ (M - k) * ((9 : ZMod p) ^ k * (9 : ZMod p) ^ k) := by
      rw [← pow_add, show k + k = 2 * k by omega, show (81 : ZMod p) = 9 ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hk_le]
    have hp1k : p - 1 - 2 * k = 2 * (M - k) := by omega
    have h8_64 : (8 : ZMod p) ^ (2 * (M - k)) = (64 : ZMod p) ^ (M - k) := by
      rw [pow_mul]; norm_num
    rw [hp1k, h1x, mul_pow, h8_64]
    have hxpow : x ^ (2 * (M - k)) * (81 : ZMod p) ^ (M - k) = 1 := by
      rw [show (81 : ZMod p) = 9 ^ 2 by norm_num, ← pow_mul, ← mul_pow, inv_mul_cancel₀ h9ne,
        one_pow]
    have hxk : (9 : ZMod p) ^ k * x ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h9ne, one_pow]
    have hsum_in : (9 : ZMod p) ^ k * ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j =
        ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * (9 : ZMod p) ^ (k - j) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← h9pow_j j hj]
      ring
    have h16eq : (-4 : ZMod p) ^ k * (4 : ZMod p) ^ k = (-16 : ZMod p) ^ k := by
      rw [← mul_pow]
      norm_num
    calc
      ((M : ZMod p) + 1) * (81 : ZMod p) ^ M *
          ((4 : ZMod p) ^ k * ((catalan k : ℕ) : ZMod p) *
            ((64 : ZMod p) ^ (M - k) * x ^ (2 * (M - k)) * x ^ k *
              ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j)) =
          (((M + 1 : ℕ) : ZMod p) * ((catalan k : ℕ) : ZMod p)) * (4 : ZMod p) ^ k *
            (64 : ZMod p) ^ (M - k) * (x ^ (2 * (M - k)) * (81 : ZMod p) ^ (M - k)) *
            ((9 : ZMod p) ^ k * x ^ k) *
            ((9 : ZMod p) ^ k * ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * x ^ j) := by
        rw [h81split, Nat.cast_add, Nat.cast_one]
        ring
      _ = ((M + 1).choose (k + 1) : ZMod p) * (-16 : ZMod p) ^ k * (64 : ZMod p) ^ (M - k) *
            ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ZMod p) ^ 2 * (9 : ZMod p) ^ (k - j) := by
        rw [hcat_sub, hxpow, hxk, hsum_in, mul_one, mul_one, mul_assoc _ ((-4 : ZMod p) ^ k) _, h16eq]
  have hGval : ((∑ j ∈ range (M + 1), 64 ^ (M - j) * (-48) ^ j * ((2 * j).choose j : ℤ) : ℤ) : ZMod p) =
      1 := by
    push_cast
    have hterm : ∀ j ∈ range (M + 1),
        (64 : ZMod p) ^ (M - j) * (-48 : ZMod p) ^ j * (((2 * j).choose j : ℕ) : ZMod p) =
          (M.choose j : ZMod p) * (64 : ZMod p) ^ (M - j) * (192 : ZMod p) ^ j := by
      intro j hj
      rw [mem_range] at hj
      rw [centralBinom_eq_neg_four_pow_choose p hp2 (by omega)]
      have h192 : (-48 : ZMod p) ^ j * (-4 : ZMod p) ^ j = (192 : ZMod p) ^ j := by
        rw [← mul_pow]; norm_num
      calc
        (64 : ZMod p) ^ (M - j) * (-48 : ZMod p) ^ j * ((-4 : ZMod p) ^ j * (M.choose j : ZMod p)) =
            (M.choose j : ZMod p) * (64 : ZMod p) ^ (M - j) * ((-48 : ZMod p) ^ j * (-4 : ZMod p) ^ j) := by
          ring
        _ = (M.choose j : ZMod p) * (64 : ZMod p) ^ (M - j) * (192 : ZMod p) ^ j := by rw [h192]
    rw [sum_congr rfl hterm]
    have hsum_bin : (∑ j ∈ range (M + 1), (M.choose j : ZMod p) * (64 : ZMod p) ^ (M - j) *
        (192 : ZMod p) ^ j) = ((192 : ZMod p) + 64) ^ M := by
      rw [add_pow (192 : ZMod p) (64 : ZMod p) M]
      refine sum_congr rfl fun j _ => by ring
    rw [hsum_bin]
    have h256 : ((192 : ZMod p) + 64) ^ M = (16 : ZMod p) ^ (p - 1) := by
      rw [show (192 : ZMod p) + 64 = 16 ^ 2 by norm_num, ← pow_mul, h2M]
    rw [h256]
    apply ZMod.pow_card_sub_one_eq_one
    intro hz
    have h16 : ((16 : ℕ) : ZMod p) = 0 := by simpa using hz
    have hdvd := (ZMod.natCast_eq_zero_iff 16 p).mp h16
    have hdvd2 : p ∣ 2 ^ 4 := by simpa using hdvd
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd2)).resolve_left hp.ne_one)
  rw [G_int_closed M, hGval, h81, mul_one] at hM1
  have h2M2 : (2 : ZMod p) * ((M + 1 : ℕ) : ZMod p) = 1 := by
    have hp1 : 2 * (M + 1) = p + 1 := by omega
    have hz : ((2 * (M + 1) : ℕ) : ZMod p) = 1 := by rw [hp1]; simp
    simpa [Nat.cast_mul, Nat.cast_add] using hz
  have hS : S_trunc = 2 := by
    calc
      S_trunc = 1 * S_trunc := (one_mul _).symm
      _ = (2 : ZMod p) * (((M + 1 : ℕ) : ZMod p) * S_trunc) := by rw [← mul_assoc, h2M2]
      _ = 2 := by rw [hM1, mul_one]
  rw [hsum_eq, hswap, hsplit_top]
  push_cast
  change (-1 : ZMod p) ^ M * (S_trunc + -1) = (-1 : ZMod p) ^ M
  rw [hS]
  ring

/-! ### Main theorem `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_oeis_a228511.main := by
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp3 : p = 3
  · subst hp3
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    have h9 : (9 : ZMod 3) = 0 := by
      rw [show (9 : ZMod 3) = ((3 : ℕ) : ZMod 3) * ((3 : ℕ) : ZMod 3) by norm_num, h3, mul_zero]
    have hleg3 : legendreSym 3 (3 : ℕ) = 0 :=
      (legendreSym.eq_zero_iff 3 3).mpr (by simpa using h3)
    have ha2 : OMA.S_oeis_a228511.a 2 = 49 := by
      simp [OMA.S_oeis_a228511.a, sum_range_succ, catalan_zero, catalan_one, catalan_two]
    have hb1_2 : OMA.S_oeis_a228511.b₁ 2 = 129 := by
      simp [OMA.S_oeis_a228511.b₁, sum_range_succ]
      decide
    have hb2_2 : OMA.S_oeis_a228511.b₂ 2 = -6 := by
      simp [OMA.S_oeis_a228511.b₂, sum_range_succ]
      decide
    refine ⟨?_, ?_, ?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff]
      have ha := hankelDet_eq_of_shift OMA.S_oeis_a228511.a 3 (by decide) 0
        (fun r hr => by rw [a_shift 3 hr, h9, zero_mul])
      rw [ha, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      simp [ha2]
      rw [show (49 : ZMod 3) = 16 * ((3 : ℕ) : ZMod 3) + 1 by norm_num, h3]
      norm_num
    · rw [← ZMod.intCast_eq_intCast_iff]
      have hb1 := hankelDet_eq_of_shift OMA.S_oeis_a228511.b₁ 3 (by decide) 0
        (fun r hr => by rw [b1_shift 3 (by omega), h9, zero_mul])
      rw [hb1, hleg3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      simp [hb1_2]
      rw [show (129 : ZMod 3) = 43 * ((3 : ℕ) : ZMod 3) by norm_num, h3]
      norm_num
    · rw [← ZMod.intCast_eq_intCast_iff]
      have hb2 := hankelDet_eq_of_shift OMA.S_oeis_a228511.b₂ 3 (by decide) 0
        (fun r hr => by rw [b2_shift 3 (by decide) (by omega), zero_mul])
      rw [hb2, hleg3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
      simp [hb2_2]
      rw [show (6 : ZMod 3) = 2 * ((3 : ℕ) : ZMod 3) by norm_num, h3]
      norm_num
  · exact ⟨part_a_gt_three p hp2 hp3, part_b1_gt_three p hp2 hp3, part_b2_gt_three p hp2 hp3⟩

end Proof_oeis_a228511

