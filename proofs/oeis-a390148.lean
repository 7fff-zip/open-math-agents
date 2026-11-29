import OMAStatements.S_oeis_a390148
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Proof of `oeis-a390148`: for any coprime positive quadruple `r : Fin 4 → ℕ` satisfying the
sphere Descartes relation `(∑ i, 1 / r i)^2 = 3 * ∑ i, (1 / r i)^2`, if a prime `p ≡ 1 (mod 3)`
and `k > 0` satisfy `p ^ k ∣ r i`, then either 1 or 2 of the other three radii are also divisible
by `p ^ k`.

Method:
- Let `S = {j ≠ i | p ^ k ∣ r j}`. Since `S ⊆ univ.erase i`, `S.card ≤ 3`.
- If `S.card = 3`, then `p ^ k ∣ r j` for all `j`, so `p ∣ gcd4 r = 1`, contradiction.
- If `S.card = 0`, then `v_p(r j) < k ≤ v_p(r i)` for all `j ≠ i`. Setting
  `x j = ∏ m ∈ univ.erase j, r m`, clearing denominators gives `(∑ x j)^2 = 3 ∑ (x j)^2`, and
  `M = v_p(x i) < v_p(x j)` for all `j ≠ i`. Dividing by `p ^ M` gives `y j = x j / p ^ M` with
  `p ∤ y i`, `p ∣ y j` (`j ≠ i`), and `(∑ y j)^2 = 3 ∑ (y j)^2`. Reducing modulo `p` yields
  `2 * (y i : ZMod p)^2 = 0`, contradicting `p ≥ 7` and `p ∤ y i`.
-/

namespace OeisA390148Proof

open Finset OMA.S_oeis_a390148

private lemma cleared_descartes {r : Fin 4 → ℕ} (hr : ∀ j, 0 < r j) (hdesc : sphereDescartes r) :
    let x : Fin 4 → ℕ := fun j => ∏ m ∈ univ.erase j, r m
    (∑ j, x j) ^ 2 = 3 * ∑ j, x j ^ 2 := by
  intro x
  let P : ℕ := ∏ m : Fin 4, r m
  have hPpos : 0 < P := Finset.prod_pos fun m _ => hr m
  have hPne : (P : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have hterm : ∀ j : Fin 4, (P : ℚ) * (1 / (r j : ℚ)) = (x j : ℚ) := by
    intro j
    have hrj : (r j : ℚ) ≠ 0 := by exact_mod_cast (hr j).ne'
    have hmul : r j * x j = P := Finset.mul_prod_erase univ r (mem_univ j)
    have hmulQ : (r j : ℚ) * (x j : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    rw [← hmulQ]; field_simp
  have hsum1 : (P : ℚ) * ∑ j, (1 / (r j : ℚ)) = ∑ j, (x j : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have hsum2 : (P : ℚ) ^ 2 * ∑ j, (1 / (r j : ℚ)) ^ 2 = ∑ j, (x j : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_pow, hterm j]
  have hQ : (∑ j, (x j : ℚ)) ^ 2 = 3 * ∑ j, (x j : ℚ) ^ 2 := by
    have h1 := congrArg (fun t : ℚ => (P : ℚ) ^ 2 * t) hdesc
    rw [← mul_pow, hsum1] at h1
    rw [show (P : ℚ) ^ 2 * (3 * ∑ j, (1 / (r j : ℚ)) ^ 2) =
        3 * ((P : ℚ) ^ 2 * ∑ j, (1 / (r j : ℚ)) ^ 2) by ring, hsum2] at h1
    exact h1
  have hQ' : (((∑ j, x j) ^ 2 : ℕ) : ℚ) = ((3 * ∑ j, x j ^ 2 : ℕ) : ℚ) := by
    push_cast; exact hQ
  exact_mod_cast hQ'

end OeisA390148Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a390148.main := by
  open Finset OMA.S_oeis_a390148 OeisA390148Proof in
  intro r hr hgcd hdesc p hp hp3 k hk i hpi
  set S := univ.filter fun j : Fin 4 => j ≠ i ∧ p ^ k ∣ r j
  have hSsub : S ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ j⟩
  have hScard_le : S.card ≤ 3 := by
    have h1 := card_le_card hSsub
    have h2 : (univ.erase i).card = 3 := by simp
    omega
  have hne3 : S.card ≠ 3 := by
    intro h3
    have hSeq : S = univ.erase i := eq_of_subset_of_card_le hSsub (by simp [h3])
    have hall : ∀ j : Fin 4, p ∣ r j := by
      intro j
      have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
      by_cases hji : j = i
      · subst hji; exact dvd_trans hpk hpi
      · have hjS : j ∈ S := hSeq ▸ mem_erase.mpr ⟨hji, mem_univ j⟩
        exact dvd_trans hpk (mem_filter.mp hjS).2.2
    have hpgcd : p ∣ gcd4 r := Finset.dvd_gcd fun j _ => hall j
    rw [hgcd] at hpgcd
    have := Nat.le_of_dvd (by decide) hpgcd
    have := hp.two_le; omega
  have hne0 : S.card ≠ 0 := by
    intro h0
    have hSemp : S = ∅ := card_eq_zero.mp h0
    have hndvd : ∀ j : Fin 4, j ≠ i → ¬ p ^ k ∣ r j := by
      intro j hji hdvd
      have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ j, hji, hdvd⟩
      rw [hSemp] at hjS; cases hjS
    let x : Fin 4 → ℕ := fun j => ∏ m ∈ univ.erase j, r m
    have hxpos : ∀ j, 0 < x j := fun j => Finset.prod_pos fun m _ => hr m
    have heq : (∑ j, x j) ^ 2 = 3 * ∑ j, x j ^ 2 := cleared_descartes hr hdesc
    have hvi : k ≤ (r i).factorization p := (hp.pow_dvd_iff_le_factorization (hr i).ne').mp hpi
    have hvj : ∀ j : Fin 4, j ≠ i → (r j).factorization p < k := by
      intro j hji
      by_contra hge
      exact hndvd j hji ((hp.pow_dvd_iff_le_factorization (hr j).ne').mpr (by omega))
    let M : ℕ := (x i).factorization p
    have hxfac : ∀ j : Fin 4, (x j).factorization p = ∑ m ∈ univ.erase j, (r m).factorization p := by
      intro j
      dsimp only [x]
      rw [Nat.factorization_prod (fun m _ => (hr m).ne')]
      simp only [Finsupp.finsetSum_apply]
    have hMlt : ∀ j : Fin 4, j ≠ i → M < (x j).factorization p := by
      intro j hji
      have htot : ∀ t : Fin 4, (r t).factorization p + (x t).factorization p =
          ∑ m : Fin 4, (r m).factorization p := by
        intro t
        rw [hxfac t, Finset.add_sum_erase univ (fun m => (r m).factorization p) (mem_univ t)]
      have h1 := htot i
      have h2 := htot j
      have hlt := hvj j hji
      change (x i).factorization p < (x j).factorization p
      omega
    have hpdvd_x : ∀ j : Fin 4, p ^ M ∣ x j := by
      intro j
      rw [hp.pow_dvd_iff_le_factorization (hxpos j).ne']
      by_cases hji : j = i
      · subst hji; exact le_refl M
      · exact le_of_lt (hMlt j hji)
    let y : Fin 4 → ℕ := fun j => x j / p ^ M
    have hpy : ∀ j, p ^ M * y j = x j := fun j => Nat.mul_div_cancel' (hpdvd_x j)
    have hnot_yi : ¬ p ∣ y i := by
      intro hdvd
      have hdvd1 : p ^ (M + 1) ∣ x i := by
        rw [pow_succ, ← hpy i]
        exact Nat.mul_dvd_mul_left (p ^ M) hdvd
      have hle := (hp.pow_dvd_iff_le_factorization (hxpos i).ne').mp hdvd1
      change M + 1 ≤ M at hle
      omega
    have hdvd_yj : ∀ j : Fin 4, j ≠ i → p ∣ y j := by
      intro j hji
      have hdvd1 : p ^ (M + 1) ∣ x j :=
        (hp.pow_dvd_iff_le_factorization (hxpos j).ne').mpr (hMlt j hji)
      rw [pow_succ, ← hpy j] at hdvd1
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos M)).mp hdvd1
    have hyeq : (∑ j, y j) ^ 2 = 3 * ∑ j, y j ^ 2 := by
      have h1 : (p ^ M) ^ 2 * (∑ j, y j) ^ 2 = (p ^ M) ^ 2 * (3 * ∑ j, y j ^ 2) := by
        have hs1 : p ^ M * ∑ j, y j = ∑ j, x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hpy j
        have hs2 : (p ^ M) ^ 2 * ∑ j, y j ^ 2 = ∑ j, x j ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [← mul_pow, hpy j]
        calc (p ^ M) ^ 2 * (∑ j, y j) ^ 2 = (p ^ M * ∑ j, y j) ^ 2 := (mul_pow _ _ 2).symm
          _ = (∑ j, x j) ^ 2 := by rw [hs1]
          _ = 3 * ∑ j, x j ^ 2 := heq
          _ = 3 * ((p ^ M) ^ 2 * ∑ j, y j ^ 2) := by rw [hs2]
          _ = (p ^ M) ^ 2 * (3 * ∑ j, y j ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hp.pos M) 2) h1
    have : Fact p.Prime := ⟨hp⟩
    have hy0 : ∀ j : Fin 4, j ≠ i → (y j : ZMod p) = 0 := fun j hji =>
      (ZMod.natCast_eq_zero_iff _ _).mpr (hdvd_yj j hji)
    have hZ : ((∑ j, y j : ℕ) : ZMod p) ^ 2 = 3 * ∑ j, (y j : ZMod p) ^ 2 := by
      have h := congrArg (Nat.cast (R := ZMod p)) hyeq
      push_cast at h
      simpa using h
    have hsumZ1 : ((∑ j, y j : ℕ) : ZMod p) = (y i : ZMod p) := by
      push_cast
      rw [Finset.sum_eq_single i (fun j _ hji => hy0 j hji) (fun h => absurd (mem_univ i) h)]
    have hsumZ2 : ∑ j, (y j : ZMod p) ^ 2 = (y i : ZMod p) ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hy0 j hji, zero_pow (by decide)])
        (fun h => absurd (mem_univ i) h)]
    rw [hsumZ1, hsumZ2] at hZ
    have h2y : (2 : ZMod p) * (y i : ZMod p) ^ 2 = 0 := by linear_combination -hZ
    rcases mul_eq_zero.mp h2y with h2 | hyi2
    · have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hp2
      have := hp.two_le
      omega
    · have hyi0 : (y i : ZMod p) = 0 := sq_eq_zero_iff.mp hyi2
      exact hnot_yi ((ZMod.natCast_eq_zero_iff _ _).mp hyi0)
  omega
