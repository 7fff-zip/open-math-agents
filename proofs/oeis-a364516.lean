import OMAStatements.S_oeis_a364516
import Mathlib

/-!
# Proof of OEIS A364516: `a(n * p^r) ≡ a(n * p^(r-1)) [MOD p^(3*r)]`

Adapted from Volkopat's merged proof of A364515 (unit-product supercongruence and the
`(M p)! = U(p, M p) p^M M!` decomposition are reused verbatim).  New here: integrality of
`a(n) = (2/3) (8n)! (3n)!^2 / ((6n)! (4n)! (2n)! n!^2)` via Landau's floor inequality on `Fin 24`,
with strict excess for `q = 3` at `i = v_3(n) + 1` (where `n / 3^i` has fractional part 1/3 or 2/3);
then `8 + 3 + 3 = 6 + 4 + 2 + 1 + 1 = 14`.
-/

namespace OeisA364516Proof

open Finset

/-- Product of all integers in `[1, N]` not divisible by `p`. -/
private def unitProd (p N : ℕ) : ℕ :=
  ∏ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ p ∣ j), j

private lemma unitProd_coprime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Nat.Coprime (unitProd p N) p := by
  unfold unitProd
  refine Nat.Coprime.prod_left fun j hj => ?_
  have hndvd : ¬ p ∣ j := (mem_filter.mp hj).2
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

/-- `(M * p)! = unitProd p (M * p) * p^M * M!`. -/
private lemma factorial_mul_prime (p : ℕ) (hp : 0 < p) (M : ℕ) :
    (M * p).factorial = unitProd p (M * p) * p ^ M * M.factorial := by
  induction M with
  | zero => simp [unitProd]
  | succ M ih =>
    have hstep : ((M + 1) * p).factorial =
        (M * p).factorial * ∏ j ∈ Finset.Ioc (M * p) ((M + 1) * p), j := by
      have h1 : ∀ k : ℕ, (M * p + k).factorial =
          (M * p).factorial * ∏ j ∈ Finset.Ioc (M * p) (M * p + k), j := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show M * p + (k + 1) = (M * p + k) + 1 by omega, Nat.factorial_succ, ihk]
          have hIoc : Finset.Ioc (M * p) (M * p + k + 1) =
              insert (M * p + k + 1) (Finset.Ioc (M * p) (M * p + k)) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          have hnm : M * p + k + 1 ∉ Finset.Ioc (M * p) (M * p + k) := by
            simp only [mem_Ioc]; omega
          rw [hIoc, prod_insert hnm]; ring
      simpa [add_mul, one_mul] using h1 p
    have hsplit : Finset.Ioc (M * p) ((M + 1) * p) =
        insert ((M + 1) * p) ((Finset.Ioc (M * p) ((M + 1) * p)).filter (fun j => ¬ p ∣ j)) := by
      ext j
      simp only [mem_Ioc, mem_insert, mem_filter]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hd : p ∣ j
        · left
          rcases hd with ⟨k, rfl⟩
          have hk1 : M < k := by nlinarith
          have hk2 : k ≤ M + 1 := by nlinarith
          have : k = M + 1 := by omega
          rw [this, mul_comm]
        · right; exact ⟨⟨h1, h2⟩, hd⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, _⟩)
        · exact ⟨by nlinarith, le_rfl⟩
        · exact ⟨h1, h2⟩
    have hnm : (M + 1) * p ∉ (Finset.Ioc (M * p) ((M + 1) * p)).filter (fun j => ¬ p ∣ j) := by
      simp only [mem_filter, not_and, not_not]; intro _; exact dvd_mul_left p (M + 1)
    have hU : unitProd p ((M + 1) * p) =
        unitProd p (M * p) * ∏ j ∈ (Finset.Ioc (M * p) ((M + 1) * p)).filter (fun j => ¬ p ∣ j), j := by
      unfold unitProd
      have hunion : (Finset.Icc 1 ((M + 1) * p)).filter (fun j => ¬ p ∣ j) =
          (Finset.Icc 1 (M * p)).filter (fun j => ¬ p ∣ j) ∪
          (Finset.Ioc (M * p) ((M + 1) * p)).filter (fun j => ¬ p ∣ j) := by
        have hle : M * p ≤ (M + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ M)
        ext j; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (M * p)).filter (fun j => ¬ p ∣ j))
          ((Finset.Ioc (M * p) ((M + 1) * p)).filter (fun j => ¬ p ∣ j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
      rw [hunion, prod_union hdisj]
    rw [hstep, hsplit, prod_insert hnm, ih, hU, pow_succ, Nat.factorial_succ]
    ring

/-- First-order expansion of `∏ (a i + d i)` when every product `d i * d j = 0`. -/
private lemma prod_add_of_mul_eq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a d : ι → R) (hd : ∀ i j, d i * d j = 0) :
    ∏ i ∈ s, (a i + d i) = (∏ i ∈ s, a i) + ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, ih, prod_insert hx, sum_insert hx, erase_insert hx]
    have hcross : d x * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun i _ => by rw [← mul_assoc, hd x i, zero_mul]
    have hsum : a x * ∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j =
        ∑ i ∈ s, d i * ∏ j ∈ (insert x s).erase i, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hne : x ≠ i := fun h => hx (h ▸ hi)
      have her : (insert x s).erase i = insert x (s.erase i) := erase_insert_of_ne hne
      have hnx : x ∉ s.erase i := fun h => hx (mem_of_mem_erase h)
      rw [her, prod_insert hnx]; ring
    linear_combination hcross + hsum

/-- Sum of `j⁻²` over units mod `p^r` vanishes in `ZMod (p^r)` for prime `p ≥ 5`. -/
private lemma sum_inv_sq_units_eq_zero {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    let Q := p ^ r
    ∑ j ∈ (Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j), ((j : ZMod Q) ^ 2)⁻¹ = 0 := by
  intro Q
  have hQ_pos : 0 < Q := by positivity
  have : NeZero Q := ⟨by omega⟩
  set S := (Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j)
  have h2cop : Nat.Coprime 2 Q := (hp.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide) h; omega)).symm.pow_right r
  have h3cop : Nat.Coprime 3 Q := (hp.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide) h; omega)).symm.pow_right r
  have h2u : IsUnit (2 : ZMod Q) := (ZMod.isUnit_iff_coprime 2 Q).mpr h2cop
  have h3u : IsUnit (3 : ZMod Q) := (ZMod.isUnit_iff_coprime 3 Q).mpr h3cop
  -- Multiplication by `2` permutes `S` modulo `Q`
  let f : ℕ → ℕ := fun j => (2 * j) % Q
  have hf_mem : ∀ j ∈ S, f j ∈ S := by
    intro j hj
    have hndvd : ¬ p ∣ j := (mem_filter.mp hj).2
    have hndvd2j : ¬ p ∣ 2 * j := by
      intro h; rcases hp.dvd_mul.mp h with h2 | hj'
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact hndvd hj'
    have hpQ : p ∣ Q := dvd_pow_self p (by omega)
    have hndvdf : ¬ p ∣ f j := by
      intro h
      have : p ∣ 2 * j := by
        have hdiv := Nat.div_add_mod (2 * j) Q
        have h1 : p ∣ Q * (2 * j / Q) := dvd_mul_of_dvd_left hpQ _
        have h2 : p ∣ Q * (2 * j / Q) + f j := dvd_add h1 h
        rwa [hdiv] at h2
      exact hndvd2j this
    have hf_pos : 1 ≤ f j := by
      by_contra h0
      have hfz : f j = 0 := by omega
      exact hndvdf (hfz ▸ dvd_zero p)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hf_pos, (Nat.mod_lt _ hQ_pos).le⟩, hndvdf⟩
  have hf_inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    have hmod : ((2 : ZMod Q) * (a : ZMod Q)) = ((2 : ZMod Q) * (b : ZMod Q)) := by
      dsimp only [f] at hab
      have h1 : ((2 * a % Q : ℕ) : ZMod Q) = ((2 * b % Q : ℕ) : ZMod Q) := by rw [hab]
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] using h1
    have hab_z : (a : ZMod Q) = (b : ZMod Q) := h2u.mul_left_cancel hmod
    have ha_le : a < Q := by
      have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).2
      have hna := (mem_filter.mp ha).2
      have hne : a ≠ Q := fun h => hna (h ▸ dvd_pow_self p (by omega))
      omega
    have hb_le : b < Q := by
      have hb1 := (mem_Icc.mp (mem_filter.mp hb).1).2
      have hnb := (mem_filter.mp hb).2
      have hne : b ≠ Q := fun h => hnb (h ▸ dvd_pow_self p (by omega))
      omega
    have ha_val : (a : ZMod Q).val = a := ZMod.val_natCast_of_lt ha_le
    have hb_val : (b : ZMod Q).val = b := ZMod.val_natCast_of_lt hb_le
    rw [← ha_val, ← hb_val, hab_z]
  have hf_img : S.image f = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hf_mem)
      (by rw [Finset.card_image_of_injOn hf_inj])
  set T : ZMod Q := ∑ j ∈ S, ((j : ZMod Q) ^ 2)⁻¹
  have hT_eq : T = ∑ j ∈ S, ((f j : ZMod Q) ^ 2)⁻¹ := by
    dsimp only [T]
    conv_lhs => rw [← hf_img]
    exact Finset.sum_image hf_inj
  have h4T : (4 : ZMod Q) * T = T := by
    conv_lhs => rw [hT_eq]
    rw [Finset.mul_sum]
    dsimp only [T]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hfj : (f j : ZMod Q) = 2 * (j : ZMod Q) := by
      simp only [f, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
    rw [hfj]
    have hju : IsUnit ((j : ZMod Q) ^ 2) :=
      ((ZMod.isUnit_iff_coprime j Q).mpr
        ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right r)).pow 2
    have h4u : IsUnit (4 : ZMod Q) := by
      have : (4 : ZMod Q) = 2 * 2 := by norm_num
      rw [this]; exact h2u.mul h2u
    have hsq : (2 * (j : ZMod Q)) ^ 2 = 4 * (j : ZMod Q) ^ 2 := by ring
    rw [hsq]
    have h1 : (4 * (j : ZMod Q) ^ 2) * (4 * (j : ZMod Q) ^ 2)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (h4u.mul hju)
    have h2 : (j : ZMod Q) ^ 2 * ((j : ZMod Q) ^ 2)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hju
    linear_combination ((j : ZMod Q) ^ 2)⁻¹ * h1 - 4 * (4 * (j : ZMod Q) ^ 2)⁻¹ * h2
  have h3T : (3 : ZMod Q) * T = 0 := by linear_combination h4T
  exact h3u.mul_left_cancel (by rw [h3T, mul_zero])

/-- Single-block congruence: `∏_{1 ≤ j ≤ Q, ¬ p ∣ j} (t * Q + j) ≡ unitProd p Q [MOD Q^3]`. -/
private lemma block_prod_congr {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (t : ℕ) :
    let Q := p ^ r
    (∏ j ∈ (Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j), (t * Q + j)) ≡
      unitProd p Q [MOD Q ^ 3] := by
  intro Q
  have hQ_pos : 0 < Q := by positivity
  have : NeZero (Q ^ 3) := ⟨by positivity⟩
  have : NeZero Q := ⟨by omega⟩
  set S := (Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j)
  set B := ∏ j ∈ S, (t * Q + j)
  set U := unitProd p Q
  rw [← ZMod.natCast_eq_natCast_iff]
  -- Symmetry `j ↦ Q - j` on `S`
  let rev : ℕ → ℕ := fun j => Q - j
  have hrev_mem : ∀ j ∈ S, rev j ∈ S := by
    intro j hj
    have hj1 := (mem_Icc.mp (mem_filter.mp hj).1).1
    have hj2 := (mem_Icc.mp (mem_filter.mp hj).1).2
    have hndvd := (mem_filter.mp hj).2
    have hpQ : p ∣ Q := dvd_pow_self p (by omega)
    have hjlt : j < Q := lt_of_le_of_ne hj2 (fun h => hndvd (h ▸ hpQ))
    have hndvd' : ¬ p ∣ Q - j := by
      intro h
      have h1 : p ∣ Q - j + j := by rwa [Nat.sub_add_cancel hj2]
      exact hndvd ((Nat.dvd_add_right h).mp h1)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only [rev]; omega, by dsimp only [rev]; omega⟩, hndvd'⟩
  have hrev_inj : Set.InjOn rev (S : Set ℕ) := by
    intro a ha b hb hab
    have ha2 := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hb2 := (mem_Icc.mp (mem_filter.mp hb).1).2
    dsimp only [rev] at hab; omega
  have hrev_img : S.image rev = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hrev_mem)
      (by rw [Finset.card_image_of_injOn hrev_inj])
  -- Compute `B^2` in `ZMod (Q^3)` using `j ↦ Q - j`
  have hB_sq : ((B : ZMod (Q ^ 3)) ^ 2) =
      ∏ j ∈ S, (((j : ZMod (Q ^ 3)) * ((Q - j : ℕ) : ZMod (Q ^ 3))) +
        ((t * (t + 1) : ℕ) : ZMod (Q ^ 3)) * (Q : ZMod (Q ^ 3)) ^ 2) := by
    rw [sq]
    have hB1 : (B : ZMod (Q ^ 3)) = ∏ j ∈ S, ((t * Q + j : ℕ) : ZMod (Q ^ 3)) := by
      simp [B]
    have hB2 : (B : ZMod (Q ^ 3)) = ∏ j ∈ S, ((t * Q + (Q - j) : ℕ) : ZMod (Q ^ 3)) := by
      rw [hB1]; conv_lhs => rw [← hrev_img]
      exact Finset.prod_image hrev_inj
    conv_lhs => arg 1; rw [hB1]
    conv_lhs => arg 2; rw [hB2]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj2 : j ≤ Q := (mem_Icc.mp (mem_filter.mp hj).1).2
    have hcast : ((Q - j : ℕ) : ZMod (Q ^ 3)) = (Q : ZMod (Q ^ 3)) - (j : ZMod (Q ^ 3)) :=
      Nat.cast_sub hj2
    push_cast
    rw [hcast]; ring
  -- Expand `hB_sq` to first order since `(Q^2)^2 = Q^4 = 0` in `ZMod (Q^3)`
  have hQ4 : (Q : ZMod (Q ^ 3)) ^ 2 * (Q : ZMod (Q ^ 3)) ^ 2 = 0 := by
    have : (Q : ZMod (Q ^ 3)) ^ 2 * (Q : ZMod (Q ^ 3)) ^ 2 = ((Q ^ 3 * Q : ℕ) : ZMod (Q ^ 3)) := by
      push_cast; ring
    rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [prod_add_of_mul_eq_zero S
        (fun j => (j : ZMod (Q ^ 3)) * ((Q - j : ℕ) : ZMod (Q ^ 3)))
        (fun _ => ((t * (t + 1) : ℕ) : ZMod (Q ^ 3)) * (Q : ZMod (Q ^ 3)) ^ 2)
        (fun _ _ => by linear_combination ((t * (t + 1) : ℕ) : ZMod (Q ^ 3)) ^ 2 * hQ4)] at hB_sq
  have hprod_U2 : (∏ j ∈ S, (j : ZMod (Q ^ 3)) * ((Q - j : ℕ) : ZMod (Q ^ 3))) =
      (U : ZMod (Q ^ 3)) ^ 2 := by
    rw [Finset.prod_mul_distrib, sq]
    have hU1 : (U : ZMod (Q ^ 3)) = ∏ j ∈ S, (j : ZMod (Q ^ 3)) := by simp [U, unitProd, S]
    have hU2 : (U : ZMod (Q ^ 3)) = ∏ j ∈ S, ((Q - j : ℕ) : ZMod (Q ^ 3)) := by
      rw [hU1]; conv_lhs => rw [← hrev_img]
      exact Finset.prod_image hrev_inj
    rw [← hU1, ← hU2]
  -- Show the first-order correction vanishes in `ZMod (Q^3)`
  have hcorr_zero : ∑ j ∈ S,
      (((t * (t + 1) : ℕ) : ZMod (Q ^ 3)) * (Q : ZMod (Q ^ 3)) ^ 2) *
        ∏ i ∈ S.erase j, (i : ZMod (Q ^ 3)) * ((Q - i : ℕ) : ZMod (Q ^ 3)) = 0 := by
    rw [← Finset.mul_sum]
    suffices hsum0 : (Q : ZMod (Q ^ 3)) ^ 2 *
        ∑ j ∈ S, ∏ i ∈ S.erase j, (i : ZMod (Q ^ 3)) * ((Q - i : ℕ) : ZMod (Q ^ 3)) = 0 by
      linear_combination ((t * (t + 1) : ℕ) : ZMod (Q ^ 3)) * hsum0
    -- It suffices to show `∑ j ∈ S, ∏ i ∈ S.erase j, i * (Q - i) = 0` in `ZMod Q`!
    set M : ℕ := ∑ j ∈ S, ∏ i ∈ S.erase j, i * (Q - i)
    have hM_cast : (∑ j ∈ S, ∏ i ∈ S.erase j,
        (i : ZMod (Q ^ 3)) * ((Q - i : ℕ) : ZMod (Q ^ 3))) = (M : ZMod (Q ^ 3)) := by
      simp [M]
    rw [hM_cast]
    have hQ_dvd_M : Q ∣ M := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hM_Q : (M : ZMod Q) =
          ∑ j ∈ S, ∏ i ∈ S.erase j, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q) := by
        simp [M]
      rw [hM_Q]
      have hU2_Q : (U : ZMod Q) ^ 2 = ∏ i ∈ S, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q) := by
        rw [Finset.prod_mul_distrib, sq]
        have h1 : (U : ZMod Q) = ∏ i ∈ S, (i : ZMod Q) := by simp [U, unitProd, S]
        have h2 : (U : ZMod Q) = ∏ i ∈ S, ((Q - i : ℕ) : ZMod Q) := by
          rw [h1]; conv_lhs => rw [← hrev_img]; exact Finset.prod_image hrev_inj
        rw [← h1, ← h2]
      have hterm : ∀ j ∈ S,
          (∏ i ∈ S.erase j, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q)) =
          -((U : ZMod Q) ^ 2) * ((j : ZMod Q) ^ 2)⁻¹ := by
        intro j hj
        have hj2 : j ≤ Q := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hqj : ((Q - j : ℕ) : ZMod Q) = -(j : ZMod Q) := by
          rw [Nat.cast_sub hj2, ZMod.natCast_self, zero_sub]
        have hju : IsUnit ((j : ZMod Q) ^ 2) :=
          ((ZMod.isUnit_iff_coprime j Q).mpr
            ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2).symm.pow_right r)).pow 2
        have hmul : ((j : ZMod Q) * ((Q - j : ℕ) : ZMod Q)) *
            (∏ i ∈ S.erase j, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q)) = (U : ZMod Q) ^ 2 := by
          rw [hU2_Q, Finset.mul_prod_erase S (fun i => (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q)) hj]
        rw [hqj] at hmul
        have hmul' : (j : ZMod Q) ^ 2 *
            (∏ i ∈ S.erase j, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q)) = -((U : ZMod Q) ^ 2) := by
          linear_combination -hmul
        have hinv : (j : ZMod Q) ^ 2 * ((j : ZMod Q) ^ 2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hju
        linear_combination ((j : ZMod Q) ^ 2)⁻¹ * hmul' -
          (∏ i ∈ S.erase j, (i : ZMod Q) * ((Q - i : ℕ) : ZMod Q)) * hinv
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          sum_inv_sq_units_eq_zero hp hp5 hr, mul_zero]
    rcases hQ_dvd_M with ⟨k, hk⟩
    rw [hk]
    have : (Q : ZMod (Q ^ 3)) ^ 2 * ((Q * k : ℕ) : ZMod (Q ^ 3)) =
        ((Q ^ 3 : ℕ) : ZMod (Q ^ 3)) * (k : ZMod (Q ^ 3)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self, zero_mul]
  rw [hprod_U2, hcorr_zero, add_zero] at hB_sq
  -- Cancel the unit `B + U` from `(B - U) * (B + U) = 0`
  have hB_mod_p : B ≡ U [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hpQ : p ∣ Q := dvd_pow_self p (by omega)
    have hQ0 : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
    simp only [B, U, unitProd, S, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; rw [hQ0, mul_zero, zero_add]
  have hBU_cop : Nat.Coprime (B + U) (Q ^ 3) := by
    apply Nat.Coprime.pow_right 3
    dsimp only [Q]
    apply Nat.Coprime.pow_right r
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h0 : ((B + U : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have hBU_p : (B : ZMod p) = (U : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hB_mod_p
    have h2U : (2 : ZMod p) * (U : ZMod p) = 0 := by
      push_cast at h0; linear_combination h0 - hBU_p
    have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h2u : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
      (hp.coprime_iff_not_dvd.mpr hp2).symm
    have hU0 : (U : ZMod p) = 0 := h2u.mul_left_cancel (by rw [h2U, mul_zero])
    have hpU : p ∣ U := (ZMod.natCast_eq_zero_iff U p).mp hU0
    exact (hp.coprime_iff_not_dvd.mp (unitProd_coprime hp Q).symm) hpU
  have hBU_u : IsUnit ((B : ZMod (Q ^ 3)) + (U : ZMod (Q ^ 3))) := by
    rw [← Nat.cast_add]; exact (ZMod.isUnit_iff_coprime _ _).mpr hBU_cop
  have hdiff : ((B : ZMod (Q ^ 3)) + (U : ZMod (Q ^ 3))) *
      ((B : ZMod (Q ^ 3)) - (U : ZMod (Q ^ 3))) = 0 := by
    linear_combination hB_sq
  have hsub0 : (B : ZMod (Q ^ 3)) - (U : ZMod (Q ^ 3)) = 0 :=
    hBU_u.mul_left_cancel (by rw [hdiff, mul_zero])
  exact sub_eq_zero.mp hsub0

/-- Universal unit-product supercongruence: `unitProd p (m * p^r) ≡ (unitProd p (p^r))^m [MOD p^(3*r)]`. -/
private lemma unitProd_mul_pow_congr {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) (m : ℕ) :
    unitProd p (m * p ^ r) ≡ (unitProd p (p ^ r)) ^ m [MOD p ^ (3 * r)] := by
  have hQ3 : p ^ (3 * r) = (p ^ r) ^ 3 := by rw [← pow_mul, mul_comm]
  rw [hQ3]
  set Q := p ^ r
  induction m with
  | zero => simp [unitProd]; exact Nat.ModEq.refl 1
  | succ m ih =>
    have hsplit : unitProd p ((m + 1) * Q) =
        unitProd p (m * Q) * ∏ j ∈ (Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j), (m * Q + j) := by
      unfold unitProd
      have hmQ_le : m * Q ≤ (m + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ m)
      have hunion : (Finset.Icc 1 ((m + 1) * Q)).filter (fun j => ¬ p ∣ j) =
          (Finset.Icc 1 (m * Q)).filter (fun j => ¬ p ∣ j) ∪
          (Finset.Ioc (m * Q) ((m + 1) * Q)).filter (fun j => ¬ p ∣ j) := by
        ext j; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (m * Q)).filter (fun j => ¬ p ∣ j))
          ((Finset.Ioc (m * Q) ((m + 1) * Q)).filter (fun j => ¬ p ∣ j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
      rw [hunion, prod_union hdisj]
      congr 1
      have hpQ : p ∣ Q := dvd_pow_self p (by omega)
      have himg : ((Finset.Icc 1 Q).filter (fun j => ¬ p ∣ j)).image (fun j => m * Q + j) =
          (Finset.Ioc (m * Q) ((m + 1) * Q)).filter (fun j => ¬ p ∣ j) := by
        ext x
        simp only [mem_image, mem_filter, mem_Icc, mem_Ioc]
        have hmQ_add : (m + 1) * Q = m * Q + Q := by ring
        constructor
        · rintro ⟨j, ⟨⟨h1, h2⟩, hndvd⟩, rfl⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro hd
          have hmQ : p ∣ m * Q := dvd_mul_of_dvd_right hpQ m
          exact hndvd ((Nat.dvd_add_right hmQ).mp hd)
        · rintro ⟨⟨h1, h2⟩, hndvd⟩
          refine ⟨x - m * Q, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          intro hd
          have hmQ : p ∣ m * Q := dvd_mul_of_dvd_right hpQ m
          have : p ∣ m * Q + (x - m * Q) := dvd_add hmQ hd
          exact hndvd (by rwa [Nat.add_sub_cancel' (by omega)] at this)
      rw [← himg, prod_image (fun a _ b _ h => by omega)]
    rw [hsplit, pow_succ]
    exact ih.mul (block_prod_congr hp hp5 hr m)



private lemma div_mul_eq_of_dvd {a L b r d : ℕ} (hL : L = a * b) (ha : 0 < a) (hb : 0 < b) :
    (a * r) / d = (a * ((L * r) / d)) / L := by
  have h1 : (a * r) / d = (a * r * b) / (d * b) := (Nat.mul_div_mul_right (a * r) d hb).symm
  have h2 : a * r * b = L * r := by rw [hL]; ring
  have h3 : (L * r) / (d * b) = ((L * r) / d) / b := (Nat.div_div_eq_div_mul (L * r) d b).symm
  have h4 : ((L * r) / d) / b = (a * ((L * r) / d)) / (a * b) := (Nat.mul_div_mul_left _ _ ha).symm
  rw [h1, h2, h3, h4, ← hL]

private lemma padic_factorial_eq {q K m : ℕ} (hq : q.Prime) (hK_pos : 0 < K) (hK : m < q ^ K) :
    m.factorial.factorization q = ∑ i ∈ Finset.Ico 1 K, m / q ^ i := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq]
  have hlog : Nat.log q m < K := by
    by_cases hm0 : m = 0
    · subst hm0; simpa using hK_pos
    · exact Nat.log_lt_of_lt_pow hm0 hK
  exact padicValNat_factorial hlog

private lemma mul_div_mod_decomp (a n d : ℕ) (hd : 0 < d) :
    (a * n) / d = a * (n / d) + (a * (n % d)) / d := by
  have h := Nat.div_add_mod n d
  have h1 : a * n = d * (a * (n / d)) + a * (n % d) := by
    calc a * n = a * (d * (n / d) + n % d) := by rw [h]
      _ = d * (a * (n / d)) + a * (n % d) := by ring
  rw [h1, Nat.mul_add_div hd]


private lemma floor_ineq_24 : ∀ m : Fin 24,
    (6 * m.val) / 24 + (4 * m.val) / 24 + (2 * m.val) / 24 + 2 * (m.val / 24) ≤
      (8 * m.val) / 24 + 2 * ((3 * m.val) / 24) := by decide

private lemma floor_strict_24 : ∀ m : Fin 24, (m.val = 8 ∨ m.val = 16) →
    (6 * m.val) / 24 + (4 * m.val) / 24 + (2 * m.val) / 24 + 2 * (m.val / 24) + 1 ≤
      (8 * m.val) / 24 + 2 * ((3 * m.val) / 24) := by decide

/-- Writing `r = n % d` and `m = ⌊24 r / d⌋`, each `⌊c n / d⌋ = c ⌊n/d⌋ + ⌊c m / 24⌋`. -/
private lemma floor_reduce (c n d : ℕ) (hd : 0 < d) (hc : c ∣ 24) (hc0 : 0 < c) :
    (c * n) / d = c * (n / d) + (c * ((24 * (n % d)) / d)) / 24 := by
  rw [mul_div_mod_decomp c n d hd]
  congr 1
  obtain ⟨b, hb⟩ := hc
  exact div_mul_eq_of_dvd (a := c) (L := 24) (b := b) (r := n % d) (d := d) hb hc0
    (by rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at hb
        · exact h)

private lemma a_dvd {n : ℕ} (hn : 0 < n) :
    (3 * (6 * n).factorial * (4 * n).factorial * (2 * n).factorial * n.factorial ^ 2) ∣
      (2 * (8 * n).factorial * (3 * n).factorial ^ 2) := by
  have hpos1 : 3 * (6 * n).factorial * (4 * n).factorial * (2 * n).factorial * n.factorial ^ 2 ≠ 0 := by
    positivity
  have hpos2 : 2 * (8 * n).factorial * (3 * n).factorial ^ 2 ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hpos1 hpos2]
  intro q
  by_cases hq : q.Prime
  · set K := 8 * n + 2
    have hpow : ∀ m ≤ 8 * n, m < q ^ K := fun m hm =>
      lt_of_le_of_lt hm (lt_of_lt_of_le (by omega : 8 * n < K)
        (Nat.le_of_lt (Nat.lt_pow_self hq.one_lt)))
    simp only [Nat.factorization_mul, Nat.factorization_pow, ne_eq,
               Nat.factorial_ne_zero, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
               not_false_eq_true, or_self, false_and,
               Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [padic_factorial_eq hq (by omega) (hpow (6 * n) (by omega)),
        padic_factorial_eq hq (by omega) (hpow (4 * n) (by omega)),
        padic_factorial_eq hq (by omega) (hpow (2 * n) (by omega)),
        padic_factorial_eq hq (by omega) (hpow n (by omega)),
        padic_factorial_eq hq (by omega) (hpow (8 * n) le_rfl),
        padic_factorial_eq hq (by omega) (hpow (3 * n) (by omega))]
    have hred : ∀ d : ℕ, 0 < d →
        (6 * n) / d + (4 * n) / d + (2 * n) / d + 2 * (n / d) =
          14 * (n / d) + ((6 * ((24 * (n % d)) / d)) / 24 + (4 * ((24 * (n % d)) / d)) / 24 +
              (2 * ((24 * (n % d)) / d)) / 24 + 2 * ((1 * ((24 * (n % d)) / d)) / 24)) ∧
        (8 * n) / d + 2 * ((3 * n) / d) =
          14 * (n / d) + ((8 * ((24 * (n % d)) / d)) / 24 + 2 * ((3 * ((24 * (n % d)) / d)) / 24)) := by
      intro d hd
      have e6 := floor_reduce 6 n d hd (by norm_num) (by norm_num)
      have e4 := floor_reduce 4 n d hd (by norm_num) (by norm_num)
      have e2 := floor_reduce 2 n d hd (by norm_num) (by norm_num)
      have e1 := floor_reduce 1 n d hd (by norm_num) (by norm_num)
      have e8 := floor_reduce 8 n d hd (by norm_num) (by norm_num)
      have e3 := floor_reduce 3 n d hd (by norm_num) (by norm_num)
      simp only [one_mul] at e1 ⊢
      constructor <;> omega
    have hterm : ∀ i ∈ Finset.Ico 1 K,
        (6 * n) / q ^ i + (4 * n) / q ^ i + (2 * n) / q ^ i + 2 * (n / q ^ i) ≤
          (8 * n) / q ^ i + 2 * ((3 * n) / q ^ i) := by
      intro i _
      set d := q ^ i
      have hd : 0 < d := pow_pos hq.pos i
      obtain ⟨h1, h2⟩ := hred d hd
      have hm : (24 * (n % d)) / d < 24 := by
        rw [Nat.div_lt_iff_lt_mul hd]; have := Nat.mod_lt n hd; nlinarith
      have hstep := floor_ineq_24 ⟨_, hm⟩
      simp only [one_mul] at h1 hstep
      omega
    by_cases hq3 : q = 3
    · subst hq3
      have h3f : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
      have h2f : (2 : ℕ).factorization 3 = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two]; simp
      rw [h3f, h2f]
      obtain ⟨e, n', hn', hne⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
      set i0 := e + 1
      have he : e < n := by
        have h1 : e < 3 ^ e := Nat.lt_pow_self (by norm_num)
        have h2 : 3 ^ e ≤ n := by
          rw [hne]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hn'))
        omega
      have hi0_mem : i0 ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hstrict : (6 * n) / 3 ^ i0 + (4 * n) / 3 ^ i0 + (2 * n) / 3 ^ i0 + 2 * (n / 3 ^ i0) + 1 ≤
          (8 * n) / 3 ^ i0 + 2 * ((3 * n) / 3 ^ i0) := by
        set d := 3 ^ i0
        have hd : 0 < d := by positivity
        obtain ⟨h1, h2⟩ := hred d hd
        have hc : n' % 3 = 1 ∨ n' % 3 = 2 := by omega
        have hdE : d = 3 * 3 ^ e := by simp only [d, i0, pow_succ]; ring
        have hE : 0 < 3 ^ e := by positivity
        have hnmod : n % d = 3 ^ e * (n' % 3) := by
          rw [hne, hdE]
          have : 3 ^ e * n' = 3 * 3 ^ e * (n' / 3) + 3 ^ e * (n' % 3) := by
            have := Nat.div_add_mod n' 3
            calc 3 ^ e * n' = 3 ^ e * (3 * (n' / 3) + n' % 3) := by rw [this]
              _ = _ := by ring
          rw [this, Nat.mul_add_mod]
          apply Nat.mod_eq_of_lt
          have : n' % 3 < 3 := Nat.mod_lt _ (by norm_num)
          nlinarith
        have hm : (24 * (n % d)) / d = 8 * (n' % 3) := by
          rw [hnmod, hdE]
          apply Nat.div_eq_of_eq_mul_left (by positivity)
          ring
        have hm24 : (24 * (n % d)) / d < 24 := by rw [hm]; omega
        have hstep := floor_strict_24 ⟨_, hm24⟩ (by simp only [hm]; omega)
        simp only [one_mul] at h1 hstep
        omega
      have hsum_le : ∑ i ∈ Finset.Ico 1 K,
          ((6 * n) / 3 ^ i + (4 * n) / 3 ^ i + (2 * n) / 3 ^ i + 2 * (n / 3 ^ i)) + 1 ≤
          ∑ i ∈ Finset.Ico 1 K, ((8 * n) / 3 ^ i + 2 * ((3 * n) / 3 ^ i)) := by
        rw [← Finset.add_sum_erase _ _ hi0_mem, ← Finset.add_sum_erase _ _ hi0_mem]
        have hrest := Finset.sum_le_sum (s := (Finset.Ico 1 K).erase i0)
          fun i hi => hterm i (Finset.mem_of_mem_erase hi)
        omega
      simp only [Finset.mul_sum, Finset.sum_add_distrib] at hsum_le ⊢
      omega
    · have h3f : (3 : ℕ).factorization q = 0 := by
        rw [Nat.Prime.factorization Nat.prime_three]; simp [hq3]
      rw [h3f, zero_add]
      have := Finset.sum_le_sum hterm
      simp only [Finset.mul_sum, Finset.sum_add_distrib] at this ⊢
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end OeisA364516Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364516.main := by
  intro p n r hp hp5 hn hr
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hN_pos : 0 < N := by positivity
  have hM_pos : 0 < M := by positivity
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    have h : r = (r - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [pow_succ]; ring
  have hp_pos : 0 < p := hp.pos
  have hmul_N : OMA.S_oeis_a364516.a N *
      (3 * (6 * N).factorial * (4 * N).factorial * (2 * N).factorial * N.factorial ^ 2) =
      2 * (8 * N).factorial * (3 * N).factorial ^ 2 := by
    simp only [OMA.S_oeis_a364516.a, hN_pos.ne', ↓reduceIte]
    exact Nat.div_mul_cancel (OeisA364516Proof.a_dvd hN_pos)
  have hmul_M : OMA.S_oeis_a364516.a M *
      (3 * (6 * M).factorial * (4 * M).factorial * (2 * M).factorial * M.factorial ^ 2) =
      2 * (8 * M).factorial * (3 * M).factorial ^ 2 := by
    simp only [OMA.S_oeis_a364516.a, hM_pos.ne', ↓reduceIte]
    exact Nat.div_mul_cancel (OeisA364516Proof.a_dvd hM_pos)
  have hf : ∀ c : ℕ, (c * N).factorial =
      OeisA364516Proof.unitProd p (c * N) * p ^ (c * M) * (c * M).factorial := by
    intro c
    have h := OeisA364516Proof.factorial_mul_prime p hp_pos (c * M)
    rwa [show c * M * p = c * N by rw [hN_eq]; ring] at h
  have hf1 : N.factorial = OeisA364516Proof.unitProd p N * p ^ M * M.factorial := by
    simpa using hf 1
  set U_num := OeisA364516Proof.unitProd p (8 * N) * OeisA364516Proof.unitProd p (3 * N) ^ 2
  set U_den := OeisA364516Proof.unitProd p (6 * N) * OeisA364516Proof.unitProd p (4 * N) *
      OeisA364516Proof.unitProd p (2 * N) * OeisA364516Proof.unitProd p N ^ 2
  have hcancel_pos : 0 < 3 * p ^ (14 * M) *
      ((6 * M).factorial * (4 * M).factorial * (2 * M).factorial * M.factorial ^ 2) := by
    positivity
  have hrel : OMA.S_oeis_a364516.a N * U_den = OMA.S_oeis_a364516.a M * U_num := by
    apply Nat.eq_of_mul_eq_mul_right hcancel_pos
    have hp_den : p ^ (6 * M) * p ^ (4 * M) * p ^ (2 * M) * (p ^ M) ^ 2 = p ^ (14 * M) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hp_num : p ^ (8 * M) * (p ^ (3 * M)) ^ 2 = p ^ (14 * M) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    calc OMA.S_oeis_a364516.a N * U_den *
          (3 * p ^ (14 * M) * ((6 * M).factorial * (4 * M).factorial * (2 * M).factorial *
            M.factorial ^ 2))
        = OMA.S_oeis_a364516.a N *
            (3 * (6 * N).factorial * (4 * N).factorial * (2 * N).factorial * N.factorial ^ 2) := by
            rw [hf 6, hf 4, hf 2, hf1, ← hp_den]; dsimp only [U_den]; ring
      _ = 2 * (8 * N).factorial * (3 * N).factorial ^ 2 := hmul_N
      _ = U_num * p ^ (14 * M) * (2 * (8 * M).factorial * (3 * M).factorial ^ 2) := by
            rw [hf 8, hf 3, ← hp_num]; dsimp only [U_num]; ring
      _ = OMA.S_oeis_a364516.a M * U_num *
          (3 * p ^ (14 * M) * ((6 * M).factorial * (4 * M).factorial * (2 * M).factorial *
            M.factorial ^ 2)) := by
            rw [← hmul_M]; ring
  set u0 := OeisA364516Proof.unitProd p (p ^ r)
  have hc : ∀ c : ℕ, OeisA364516Proof.unitProd p (c * N) ≡ u0 ^ (c * n) [MOD p ^ (3 * r)] := by
    intro c; simpa [N, mul_assoc] using OeisA364516Proof.unitProd_mul_pow_congr hp hp5 hr (c * n)
  have hc1 : OeisA364516Proof.unitProd p N ≡ u0 ^ n [MOD p ^ (3 * r)] := by simpa using hc 1
  have hU_num : U_num ≡ u0 ^ (14 * n) [MOD p ^ (3 * r)] := by
    have h := (hc 8).mul ((hc 3).pow 2)
    rwa [← pow_mul, ← pow_add, show 8 * n + 3 * n * 2 = 14 * n by ring] at h
  have hU_den : U_den ≡ u0 ^ (14 * n) [MOD p ^ (3 * r)] := by
    have h := (((hc 6).mul (hc 4)).mul (hc 2)).mul (hc1.pow 2)
    rwa [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
      show 6 * n + 4 * n + 2 * n + n * 2 = 14 * n by ring] at h
  have hU_eq : U_num ≡ U_den [MOD p ^ (3 * r)] := hU_num.trans hU_den.symm
  have hcop_den : Nat.Coprime U_den (p ^ (3 * r)) := by
    apply Nat.Coprime.pow_right
    exact (((OeisA364516Proof.unitProd_coprime hp (6 * N)).mul_left
      (OeisA364516Proof.unitProd_coprime hp (4 * N))).mul_left
      (OeisA364516Proof.unitProd_coprime hp (2 * N))).mul_left
      ((OeisA364516Proof.unitProd_coprime hp N).pow_left 2)
  have hcongr_mul : OMA.S_oeis_a364516.a N * U_den ≡
      OMA.S_oeis_a364516.a M * U_den [MOD p ^ (3 * r)] := by
    rw [hrel]; exact Nat.ModEq.mul_left _ hU_eq
  exact Nat.ModEq.cancel_right_of_coprime hcop_den.symm hcongr_mul
