import OMAReductions.R_Erdos396_erdos_396_R6
import Mathlib

/-!
The medium prime bound. A failure at a prime p above B forces one term n - i of the window to
carry p to a power v above the p-adic valuation of the central binomial coefficient. Either v
exceeds half of the base p length of T, which a single congruence counts, or the cofactor of that
term has fewer than v digits in the upper half, which a weighted digit count bounds. The primes are
then summed over dyadic blocks with the primorial bound and a telescoping estimate.

The carry criterion is Kummer's theorem. The residue count `congruence_count` comes from the
parent reduction.
-/

namespace OMA.E396R6H1

open Finset

lemma carry_count {p n : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ j ∈ s, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) :
    s.card ≤ n.centralBinom.factorization p := by
  have hlog : Nat.log p (2 * n) < max (Nat.log p (2 * n)) (s.sup id) + 1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) hlog]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨h1, h2⟩ := hs j hj
  have h3 : j ≤ s.sup id := Finset.le_sup (f := id) hj
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨h1, by omega⟩, ?_⟩
  have h4 : 2 * n - n = n := by omega
  rw [h4]
  omega

def upper (p m L : ℕ) : Finset ℕ := (range L).filter (fun j => p < 2 * (m / p ^ j % p))

lemma upper_le {p i v m n L : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hi : i < p)
    (hn : n = i + p ^ v * m) : (upper p m L).card ≤ n.centralBinom.factorization p := by
  have himg : ((upper p m L).image (fun j => v + j + 1)).card = (upper p m L).card :=
    card_image_of_injective _ (fun a b h => by omega)
  rw [← himg]
  apply carry_count hp
  intro l hl
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
  have hd := (mem_filter.mp hj).2
  refine ⟨by omega, ?_⟩
  have hiv : i < p ^ v := hi.trans_le (Nat.le_self_pow (by omega) p)
  have e : n % p ^ (v + j + 1) = i + p ^ v * (m % p ^ (j + 1)) := by
    rw [show v + j + 1 = v + (j + 1) by omega, pow_add, Nat.mod_mul, hn, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hiv, Nat.add_mul_div_left _ _ (pow_pos hp.pos v), Nat.div_eq_of_lt hiv,
      Nat.zero_add]
  rw [e, Nat.mod_pow_succ]
  calc p ^ (v + j + 1) = p ^ v * p ^ j * p := by rw [pow_succ, pow_add]
    _ ≤ p ^ v * p ^ j * (2 * (m / p ^ j % p)) := Nat.mul_le_mul_left _ hd.le
    _ = 2 * (p ^ v * (p ^ j * (m / p ^ j % p))) := by ring
    _ ≤ 2 * (i + p ^ v * (m % p ^ j + p ^ j * (m / p ^ j % p))) :=
        Nat.mul_le_mul_left 2
          ((Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _))

def sparse (p L s : ℕ) : Finset (Fin L → Fin p) :=
  univ.filter (fun f => (univ.filter (fun j => p < 2 * (f j).val)).card ≤ s)

lemma sparse_card (p h L s : ℕ) (hp : p = 2 * h + 1) :
    (sparse p L s).card * 2 ^ (L - s) ≤ (3 * h + 2) ^ L := by
  let w : Fin p → ℕ := fun x => if p < 2 * x.val then 1 else 2
  have hsum : ∑ x, w x = 3 * h + 2 := by
    change ∑ x : Fin p, (fun y : ℕ => if p < 2 * y then 1 else 2) x.val = 3 * h + 2
    rw [Fin.sum_univ_eq_sum_range (fun y : ℕ => if p < 2 * y then 1 else 2), sum_ite,
      sum_const, sum_const]
    have h1 : (range p).filter (fun y => p < 2 * y) = Ico (h + 1) p := by
      ext y
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have h2 : (range p).filter (fun y => ¬ p < 2 * y) = range (h + 1) := by
      ext y
      simp only [mem_filter, mem_range]
      omega
    rw [h1, h2, Nat.card_Ico, card_range, smul_eq_mul, smul_eq_mul]
    omega
  have hpow : ∑ f : Fin L → Fin p, ∏ j, w (f j) = (3 * h + 2) ^ L := by
    rw [← hsum, Fintype.sum_pow]
  have hlow : ∀ f ∈ sparse p L s, 2 ^ (L - s) ≤ ∏ j, w (f j) := by
    intro f hf
    have hc := (mem_filter.mp hf).2
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
      (fun j => p < 2 * (f j).val)
    rw [card_univ, Fintype.card_fin] at hsplit
    simp only [w]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (sparse p L s).card * 2 ^ (L - s)
      = ∑ _f ∈ sparse p L s, 2 ^ (L - s) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ f ∈ sparse p L s, ∏ j, w (f j) := sum_le_sum hlow
    _ ≤ ∑ f : Fin L → Fin p, ∏ j, w (f j) := sum_le_sum_of_subset (subset_univ _)
    _ = (3 * h + 2) ^ L := hpow

def fewSet (M T p i v L : ℕ) : Finset ℕ :=
  (range T).filter (fun t => p ^ v ∣ M * (t + 1) - 1 - i ∧
    (upper p ((M * (t + 1) - 1 - i) / p ^ v) L).card ≤ v - 1)

def deepSet (M T p i s : ℕ) : Finset ℕ :=
  (range T).filter (fun t => p ^ s ∣ M * (t + 1) - 1 - i)

lemma fewSet_card (M T p i v L : ℕ) (hp : 0 < p) (hcop : p.Coprime M) (hi : i + 1 < M) :
    (fewSet M T p i v L).card ≤ (T / p ^ (v + L) + 1) * (sparse p L (v - 1)).card := by
  -- the lowest `K` base-`p` digits determine the residue modulo `p ^ K`
  have digits : ∀ a b K : ℕ, (∀ j < K, a / p ^ j % p = b / p ^ j % p) →
      a % p ^ K = b % p ^ K := by
    intro a b K
    induction K with
    | zero => intro _; simp [Nat.mod_one]
    | succ k ih =>
      intro h
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (fun j hj => h j (by omega)), h k (by omega)]
  -- encode `t` by its block number and the digits of the cofactor
  let g : ℕ → ℕ × (Fin L → Fin p) := fun t =>
    (t / p ^ (v + L),
      fun j => ⟨(M * (t + 1) - 1 - i) / p ^ v / p ^ (j : ℕ) % p, Nat.mod_lt _ hp⟩)
  have hmaps : ∀ t ∈ fewSet M T p i v L,
      g t ∈ range (T / p ^ (v + L) + 1) ×ˢ sparse p L (v - 1) := by
    intro t ht
    simp only [fewSet, mem_filter, mem_range] at ht
    obtain ⟨htT, _, hcard⟩ := ht
    rw [mem_product, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right htT.le), ?_⟩
    simp only [g, sparse, mem_filter, mem_univ, true_and]
    refine le_trans ?_ hcard
    refine card_le_card_of_injOn (fun j : Fin L => (j : ℕ)) ?_ Fin.val_injective.injOn
    intro j hj
    rw [mem_coe, mem_filter] at hj
    rw [mem_coe, upper, mem_filter, mem_range]
    exact ⟨j.isLt, hj.2⟩
  have hinj : Set.InjOn g (fewSet M T p i v L) := by
    intro a ha b hb hab
    rw [mem_coe, fewSet, mem_filter] at ha hb
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨hq, hf⟩ := hab
    have hm : (M * (a + 1) - 1 - i) / p ^ v % p ^ L
        = (M * (b + 1) - 1 - i) / p ^ v % p ^ L := by
      apply digits
      intro j hj
      exact congrArg Fin.val (congrFun hf ⟨j, hj⟩)
    have hN : (M * (a + 1) - 1 - i) % p ^ (v + L)
        = (M * (b + 1) - 1 - i) % p ^ (v + L) := by
      obtain ⟨x, hx⟩ := ha.2.1
      obtain ⟨y, hy⟩ := hb.2.1
      have hpv : 0 < p ^ v := pow_pos hp _
      rw [hx, hy, Nat.mul_div_cancel_left _ hpv, Nat.mul_div_cancel_left _ hpv] at hm
      rw [hx, hy, pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hm]
    have key : ∀ t, M * (t + 1) - 1 - i = M * t + (M - 1 - i) := by
      intro t
      rw [Nat.mul_succ]
      omega
    rw [key a, key b] at hN
    have h1 : M * a ≡ M * b [MOD p ^ (v + L)] := Nat.ModEq.add_right_cancel' _ hN
    have h2 : a % p ^ (v + L) = b % p ^ (v + L) :=
      Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (v + L)) h1
    calc a = p ^ (v + L) * (a / p ^ (v + L)) + a % p ^ (v + L) := (Nat.div_add_mod _ _).symm
      _ = p ^ (v + L) * (b / p ^ (v + L)) + b % p ^ (v + L) := by rw [hq, h2]
      _ = b := Nat.div_add_mod _ _
  have hle := card_le_card_of_injOn g hmaps hinj
  rwa [card_product, card_range] at hle

lemma deepSet_card (M T p i s : ℕ) (hcop : p.Coprime M) (hi : i + 1 < M) :
    (deepSet M T p i s).card ≤ T / p ^ s + 1 := by
  refine le_trans (card_le_card ?_)
    (OMA.R_Erdos396_erdos_396_R6.congruence_count M T (p ^ s) (i + 1) (hcop.pow_left s))
  intro t ht
  obtain ⟨htT, hdvd⟩ := mem_filter.mp ht
  have hle : i + 1 ≤ M * (t + 1) := by
    have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
    omega
  have e : M * (t + 1) - 1 - i = M * (t + 1) - (i + 1) := by omega
  rw [e] at hdvd
  have h := ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
  exact mem_filter.mpr ⟨htT, by convert h⟩

lemma ceil_bound (T q : ℕ) (hq : 0 < q) (hle : q ≤ T) :
    ((T / q + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := Nat.cast_div_le
  have h2 : (1 : ℝ) ≤ (T : ℝ) / q := by
    rw [le_div_iff₀ hqr, one_mul]
    exact_mod_cast hle
  have e : 2 * (T : ℝ) / q = (T : ℝ) / q + (T : ℝ) / q := by ring
  rw [e]
  push_cast
  linarith

lemma pair_bound (M T p i : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hcop : p.Coprime M) (hi : i + 1 < M)
    (r : ℕ) (hr : 2 ≤ r) (hrT : p ^ r ≤ T) :
    (∑ v ∈ Icc 1 (r / 2), ((fewSet M T p i v (r - v)).card : ℝ))
        + ((deepSet M T p i (r / 2 + 1)).card : ℝ)
      ≤ 15 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h3r : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have hh1 : 1 ≤ h := by omega
  set x : ℝ := 12 / (5 * p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx8 : x ≤ 4 / 5 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith
  have each : ∀ v ∈ Icc 1 (r / 2),
      ((fewSet M T p i v (r - v)).card : ℝ) ≤ (T : ℝ) * (5 / 6 : ℝ) ^ r * x ^ v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
    obtain ⟨L, hL⟩ : ∃ L, r = v + L := ⟨r - v, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hrv : r - v = L := by omega
    have hvw : v - 1 = w := by omega
    have hsL : w ≤ L := by omega
    rw [hrv]
    have c1 := fewSet_card M T p i v L hp.pos hcop hi
    rw [← hL, hvw] at c1
    have c2 : ((fewSet M T p i v L).card : ℝ)
        ≤ ((T / p ^ r + 1 : ℕ) : ℝ) * ((sparse p L w).card : ℝ) := by exact_mod_cast c1
    have c3 := ceil_bound T (p ^ r) (pow_pos hp.pos r) hrT
    have c4 : ((sparse p L w).card : ℝ) * 2 ^ (L - w) ≤ (3 * (h : ℝ) + 2) ^ L := by
      exact_mod_cast sparse_card p h L w hh
    have c5 : (3 * (h : ℝ) + 2) ^ L ≤ (2 * ((5 / 6 : ℝ) * p)) ^ L := by
      apply pow_le_pow_left₀ (by positivity)
      have e : (p : ℝ) = 2 * h + 1 := by exact_mod_cast hh
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      rw [e]
      linarith
    have c6 : ((sparse p L w).card : ℝ) ≤ 2 ^ w * ((5 / 6 : ℝ) * p) ^ L := by
      have e : (2 * ((5 / 6 : ℝ) * p)) ^ L = (2 ^ w * ((5 / 6 : ℝ) * p) ^ L) * 2 ^ (L - w) := by
        have e2 : (2 : ℝ) ^ L = 2 ^ w * 2 ^ (L - w) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_pow, e2]
        ring
      exact le_of_mul_le_mul_right ((c4.trans c5).trans_eq e) (by positivity)
    refine c2.trans ((mul_le_mul c3 c6 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    have hp0 : (p : ℝ) ≠ 0 := hpr.ne'
    rw [hx, hL, hw]
    push_cast
    rw [show (12 : ℝ) / (5 * p) = 2 / ((5 / 6) * p) by field_simp; ring]
    simp only [pow_add, mul_pow, div_pow, pow_one]
    field_simp
  have small : (∑ v ∈ Icc 1 (r / 2), ((fewSet M T p i v (r - v)).card : ℝ))
      ≤ 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
    have geo : ∑ v ∈ Icc 1 (r / 2), x ^ v ≤ 12 / p := by
      have e : Icc 1 (r / 2) = Ico 1 (r / 2 + 1) := by
        ext v
        simp only [mem_Icc, mem_Ico]
        omega
      rw [e]
      refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
      rw [pow_one, div_le_iff₀ (by linarith)]
      have e2 : (12 : ℝ) / p = 5 * x := by
        rw [hx]
        field_simp
      rw [e2]
      nlinarith
    calc (∑ v ∈ Icc 1 (r / 2), ((fewSet M T p i v (r - v)).card : ℝ))
        ≤ ∑ v ∈ Icc 1 (r / 2), (T : ℝ) * (5 / 6 : ℝ) ^ r * x ^ v := sum_le_sum each
      _ = (T : ℝ) * (5 / 6 : ℝ) ^ r * ∑ v ∈ Icc 1 (r / 2), x ^ v := by rw [mul_sum]
      _ ≤ (T : ℝ) * (5 / 6 : ℝ) ^ r * (12 / p) := mul_le_mul_of_nonneg_left geo (by positivity)
      _ = 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by ring
  have deep : ((deepSet M T p i (r / 2 + 1)).card : ℝ)
      ≤ 3 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by
    have hs : r / 2 + 1 ≤ r := by omega
    have c1 := deepSet_card M T p i (r / 2 + 1) hcop hi
    have c2 : ((deepSet M T p i (r / 2 + 1)).card : ℝ)
        ≤ ((T / p ^ (r / 2 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast c1
    have c3 := ceil_bound T (p ^ (r / 2 + 1)) (pow_pos hp.pos _)
      ((Nat.pow_le_pow_right hp.pos hs).trans hrT)
    have key : (1 : ℝ) ≤ 6 / 5 * (5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2) := by
      have e : (5 / 6 : ℝ) ^ r = ((5 / 6 : ℝ) ^ 2) ^ (r / 2) * (5 / 6 : ℝ) ^ (r % 2) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      have low : (5 / 6 : ℝ) ≤ (5 / 6 : ℝ) ^ (r % 2) := by
        have : r % 2 ≤ 1 := by omega
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) this
      have base : (1 : ℝ) ≤ ((5 / 6 : ℝ) ^ 2 * p) ^ (r / 2) := by
        apply one_le_pow₀
        nlinarith
      calc (1 : ℝ) ≤ ((5 / 6 : ℝ) ^ 2 * p) ^ (r / 2) := base
        _ = 6 / 5 * (((5 / 6 : ℝ) ^ 2) ^ (r / 2) * (5 / 6)) * (p : ℝ) ^ (r / 2) := by
            rw [mul_pow]
            ring
        _ ≤ 6 / 5 * (5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2) := by
            rw [e]
            gcongr
    refine c2.trans (c3.trans ?_)
    push_cast
    rw [div_le_div_iff₀ (by positivity) hpr, pow_succ]
    have hc : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ r := by positivity
    have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 2 * T * p by positivity)
    have hnn : (0 : ℝ) ≤ (T : ℝ) * p * ((5 / 6 : ℝ) ^ r * (p : ℝ) ^ (r / 2)) := by positivity
    nlinarith
  have e : 15 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p
      = 12 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p + 3 * (T : ℝ) * (5 / 6 : ℝ) ^ r / p := by ring
  rw [e]
  exact add_le_add small deep

lemma block_sum (a : ℕ) (ha : 1 ≤ a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = a) : ∑ p ∈ s, (1 : ℝ) / p ≤ 4 / a := by
  have hlow : ∀ p ∈ s, 2 ^ a ≤ p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    rw [← h2]
    exact Nat.pow_log_le_self 2 h1.ne_zero
  have hsub : s ⊆ (range (2 ^ (a + 1) + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    have : p < 2 ^ (a + 1) := by
      rw [← h2]
      exact Nat.lt_pow_succ_log_self (by omega) p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h1⟩
  have hprod : ∏ p ∈ s, p ≤ 4 ^ (2 ^ (a + 1)) := by
    refine le_trans ?_ (primorial_le_four_pow (2 ^ (a + 1)))
    unfold primorial
    exact prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  have hcard : a * s.card ≤ 2 ^ (a + 2) := by
    have h1 : (2 ^ a) ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod s (fun p => p) (2 ^ a) hlow
    have h2 : (2 : ℕ) ^ (a * s.card) ≤ 2 ^ (2 ^ (a + 2)) := by
      rw [pow_mul]
      refine h1.trans (hprod.trans_eq ?_)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1
      ring
    exact (Nat.pow_le_pow_iff_right (by omega)).mp h2
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hsum : ∑ p ∈ s, (1 : ℝ) / p ≤ (s.card : ℝ) * (1 / 2 ^ a) := by
    have : ∀ p ∈ s, (1 : ℝ) / p ≤ 1 / 2 ^ a := by
      intro p hp
      apply one_div_le_one_div_of_le h2a
      exact_mod_cast hlow p hp
    refine (sum_le_sum this).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  refine hsum.trans ?_
  have hc : (a : ℝ) * s.card ≤ 4 * 2 ^ a := by
    have : (a : ℝ) * s.card ≤ 2 ^ (a + 2) := by exact_mod_cast hcard
    refine this.trans_eq ?_
    rw [pow_add]
    ring
  rw [mul_one_div, div_le_div_iff₀ h2a har]
  linarith

lemma telescope (J A R : ℕ) (hR : (5 / 6 : ℝ) ^ R ≤ 1 / 100) (hJ : R * A ≤ J) :
    ∑ a ∈ Icc 1 A, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (A + 1)) := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  have main : ∀ B, B ≤ A → ∑ a ∈ Icc 1 B, (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)
      ≤ 100 / 99 * (5 / 6 : ℝ) ^ ((J : ℝ) / (B + 1)) := by
    intro B
    induction B with
    | zero =>
        intro _
        rw [Finset.Icc_eq_empty (by omega), sum_empty]
        positivity
    | succ B ih =>
        intro hB
        rw [sum_Icc_succ_top (by omega)]
        have prev := ih (by omega)
        set a : ℕ := B + 1 with ha
        have hBa : (B : ℝ) + 1 = a := by
          rw [ha]
          push_cast
          ring
        rw [hBa] at prev
        have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
        set F : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) + 1)) with hF
        set G : ℝ := (5 / 6 : ℝ) ^ ((J : ℝ) / (a : ℝ)) with hG
        have hFpos : 0 < F := Real.rpow_pos_of_pos c0 _
        set t : ℝ := 1 / ((a : ℝ) + 1) with ht
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by
          rw [ht, div_le_one ha1]
          linarith
        have split : G = F * (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) := by
          rw [hF, hG, ← Real.rpow_add c0]
          congr 1
          field_simp
        have hJa : (R : ℝ) * a ≤ J := by
          have : R * a ≤ J := (Nat.mul_le_mul_left R hB).trans hJ
          exact_mod_cast this
        have step : (5 / 6 : ℝ) ^ ((J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1))) ≤ 1 - 99 / 100 * t := by
          have e1 : (R : ℝ) * t ≤ (J : ℝ) / ((a : ℝ) * ((a : ℝ) + 1)) := by
            rw [ht, mul_one_div, div_le_div_iff₀ ha1 (mul_pos har ha1), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hJa ha1.le
          refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e1).trans ?_
          rw [Real.rpow_natCast_mul c0.le]
          refine (Real.rpow_le_rpow (by positivity) hR ht0).trans ?_
          have b := rpow_one_add_le_one_add_mul_self (s := (-99 / 100 : ℝ)) (by norm_num) ht0 ht1
          have e2 : (1 : ℝ) + -99 / 100 = 1 / 100 := by norm_num
          rw [e2] at b
          linarith
        have hGF : G ≤ F * (1 - 99 / 100 * t) := by
          rw [split]
          exact mul_le_mul_of_nonneg_left step hFpos.le
        have term : F / ((a : ℝ) + 1) = F * t := by
          rw [ht, mul_one_div]
        have hcast : (a : ℝ) + 1 = ((B + 1 : ℕ) : ℝ) + 1 := by rw [ha]
        rw [term]
        nlinarith
  exact main A le_rfl

lemma prime_sum (T Q d : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ Q) (hQ : 0 < Q)
    (hT : Q ^ (2 * d + 1) ≤ T) (hd : 27 ≤ d) :
    ∑ p ∈ s, (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ 48 / 5 * (100 / 99) * (5 / 6 : ℝ) ^ d := by
  have c0 : (0 : ℝ) < 5 / 6 := by norm_num
  rcases s.eq_empty_or_nonempty with he | ⟨q, hq⟩
  · rw [he, sum_empty]
    positivity
  set A := Nat.log 2 Q with hA
  set J := Nat.log 2 T with hJ
  have hT0 : T ≠ 0 := by
    have : 0 < Q ^ (2 * d + 1) := pow_pos hQ _
    omega
  have hA1 : 1 ≤ A := by
    obtain ⟨_, h2, h3⟩ := hs q hq
    exact Nat.le_log_of_pow_le (by omega) (by omega)
  have hAJ : (2 * d + 1) * A ≤ J := by
    apply Nat.le_log_of_pow_le (by omega)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _).trans hT
  have maps : ∀ p ∈ s, Nat.log 2 p ∈ Icc 1 A := by
    intro p hp
    obtain ⟨_, h2, h3⟩ := hs p hp
    exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by omega) (by omega), Nat.log_mono_right h3⟩
  rw [← sum_fiberwise_of_maps_to maps]
  have block : ∀ a ∈ Icc 1 A,
      ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by
    intro a ha
    obtain ⟨ha1, _⟩ := mem_Icc.mp ha
    set k := J / (a + 1) with hk
    have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have each : ∀ p ∈ s.filter (fun p => Nat.log 2 p = a),
        (5 / 6 : ℝ) ^ (Nat.log p T) / p ≤ (5 / 6 : ℝ) ^ k * (1 / p) := by
      intro p hp
      obtain ⟨hps, hlog⟩ := mem_filter.mp hp
      obtain ⟨hpp, h3, _⟩ := hs p hps
      have hlt : p < 2 ^ (a + 1) := by
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by omega) p
      have hk' : k ≤ Nat.log p T := by
        apply Nat.le_log_of_pow_le (by omega)
        refine (Nat.pow_le_pow_left hlt.le k).trans ?_
        rw [← pow_mul]
        refine (Nat.pow_le_pow_right (by omega) ?_).trans (Nat.pow_log_le_self 2 hT0)
        exact Nat.mul_div_le J (a + 1)
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      exact pow_le_pow_of_le_one c0.le (by norm_num) hk'
    have hsum := block_sum a ha1 (s.filter (fun p => Nat.log 2 p = a))
      (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
    have floor : (5 / 6 : ℝ) ^ k ≤ 6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) := by
      have hlt : J < (a + 1) * (k + 1) := Nat.lt_mul_div_succ J (by omega)
      have ha1r : (0 : ℝ) < (a : ℝ) + 1 := by linarith
      have e : (J : ℝ) / (a + 1) ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ ha1r, mul_comm]
        exact_mod_cast hlt.le
      have m := Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e
      rw [Real.rpow_add c0, Real.rpow_natCast, Real.rpow_one] at m
      linarith
    have h48 : (4 : ℝ) / a ≤ 8 / (a + 1) := by
      rw [div_le_div_iff₀ har (by linarith)]
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      linarith
    calc ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ (Nat.log p T) / p
        ≤ ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (5 / 6 : ℝ) ^ k * (1 / p) := sum_le_sum each
      _ = (5 / 6 : ℝ) ^ k * ∑ p ∈ s.filter (fun p => Nat.log 2 p = a), (1 : ℝ) / p := by
          rw [mul_sum]
      _ ≤ (6 / 5 * (5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1))) * (8 / (a + 1)) :=
          mul_le_mul floor (hsum.trans h48) (sum_nonneg (fun p _ => by positivity)) (by positivity)
      _ = 48 / 5 * ((5 / 6 : ℝ) ^ ((J : ℝ) / (a + 1)) / (a + 1)) := by ring
  refine (sum_le_sum block).trans ?_
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 48 / 5)
  have hR : (5 / 6 : ℝ) ^ (2 * d + 1) ≤ 1 / 100 := by
    refine (pow_le_pow_of_le_one c0.le (by norm_num) (show 55 ≤ 2 * d + 1 by omega)).trans ?_
    norm_num
  refine (telescope J A (2 * d + 1) hR hAJ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 100 / 99)
  have e : (d : ℝ) ≤ (J : ℝ) / (A + 1) := by
    have hA1r : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hA1r]
    have : d * (A + 1) ≤ J := by
      refine le_trans ?_ hAJ
      have : d ≤ d * A := Nat.le_mul_of_pos_right d (by omega)
      have e1 : d * (A + 1) = d * A + d := by ring
      have e2 : (2 * d + 1) * A = d * A + d * A + A := by ring
      omega
    exact_mod_cast this
  refine (Real.rpow_le_rpow_of_exponent_ge c0 (by norm_num) e).trans_eq ?_
  rw [Real.rpow_natCast]

lemma window_failure (n k p b : ℕ) (hn : k < n) (hp : k < p)
    (hfail : b < (n.descFactorial (k + 1)).factorization p) :
    ∃ i ∈ range (k + 1), b < (n - i).factorization p := by
  have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := by
    intro i hi
    have := mem_range.mp hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hne] at hfail
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ range (k + 1), (n - i).factorization p ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by omega)
  have honly : ∀ j ∈ range (k + 1), j ≠ i → (n - j).factorization p = 0 := by
    intro j hj hji
    by_contra hj0
    have hdi : p ∣ n - i := Nat.dvd_of_factorization_pos hpos
    have hdj : p ∣ n - j := Nat.dvd_of_factorization_pos hj0
    have hik := mem_range.mp hi
    have hjk := mem_range.mp hj
    rcases lt_or_gt_of_ne hji with h | h
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdj hdi)
      omega
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdi hdj)
      omega
  rw [sum_eq_single_of_mem i hi honly] at hfail
  exact ⟨i, hi, hfail⟩

theorem bound (k M B Q T d : ℕ) (hkM : k + 1 < M) (hB : 2 ≤ B) (hkB : k ≤ B) (hQ : 0 < Q)
    (hT : Q ^ (2 * d + 1) ≤ T) (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < T ∧ ∃ p ∈ Ioc B Q, p.Prime ∧
      (M * (t + 1) - 1).centralBinom.factorization p
        < ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p) :
    (E.card : ℝ) ≤ 160 * (k + 1) * (5 / 6 : ℝ) ^ d * T := by
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  by_cases hd : d ≤ 26
  · have hsub : E ⊆ range T := fun t ht => mem_range.mpr (hE t ht).1
    have h1 : (E.card : ℝ) ≤ T := by
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 160 * (5 / 6 : ℝ) ^ d := by
      have m := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num) hd
      have n : (1 : ℝ) ≤ 160 * (5 / 6 : ℝ) ^ 26 := by norm_num
      linarith
    have h3 : (1 : ℝ) ≤ 160 * (k + 1) * (5 / 6 : ℝ) ^ d := by
      have := mul_le_mul h2 hk1 (by norm_num) (by positivity)
      nlinarith
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h3 hTr
    linarith
  have hd27 : 27 ≤ d := by omega
  set P := (Ioc B Q).filter Nat.Prime with hP
  have facts : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ Q ∧ k < p ∧ p.Coprime M ∧
      2 * d + 1 ≤ Nat.log p T ∧ p ^ Nat.log p T ≤ T := by
    intro p hp
    obtain ⟨hI, hpp⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    have hT0 : T ≠ 0 := by
      have : 0 < Q ^ (2 * d + 1) := pow_pos hQ _
      omega
    refine ⟨hpp, by omega, h2, by omega, ?_, ?_, Nat.pow_log_le_self p hT0⟩
    · apply (Nat.Prime.coprime_iff_not_dvd hpp).mpr
      intro hdv
      have := hsm p hpp hdv
      omega
    · exact Nat.le_log_of_pow_le hpp.one_lt ((Nat.pow_le_pow_left h2 _).trans hT)
  let U : ℕ → ℕ → Finset ℕ := fun p i =>
    ((Icc 1 (Nat.log p T / 2)).biUnion (fun v => fewSet M T p i v (Nat.log p T - v)))
      ∪ deepSet M T p i (Nat.log p T / 2 + 1)
  have cover : E ⊆ P.biUnion (fun p => (range (k + 1)).biUnion (U p)) := by
    intro t ht
    obtain ⟨htT, p, hpI, hpp, hfail⟩ := hE t ht
    have hpP : p ∈ P := mem_filter.mpr ⟨hpI, hpp⟩
    obtain ⟨_, _, _, hkp, _, _, _⟩ := facts p hpP
    set n := M * (t + 1) - 1 with hn
    have hkn : k < n := by
      have := Nat.le_mul_of_pos_right M (show 0 < t + 1 by omega)
      omega
    obtain ⟨i, hi, hv⟩ := window_failure n k p _ hkn hkp hfail
    have hik := mem_range.mp hi
    refine mem_biUnion.mpr ⟨p, hpP, mem_biUnion.mpr ⟨i, hi, ?_⟩⟩
    set v := (n - i).factorization p with hvdef
    have hdvd : p ^ v ∣ n - i := Nat.ordProj_dvd (n - i) p
    by_cases hdeep : Nat.log p T / 2 < v
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_range.mpr htT, (pow_dvd_pow p (by omega)).trans hdvd⟩
    · apply mem_union_left
      have hv1 : 1 ≤ v := by omega
      refine mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv1, by omega⟩,
        mem_filter.mpr ⟨mem_range.mpr htT, hdvd, ?_⟩⟩
      have hdec : n = i + p ^ v * ((n - i) / p ^ v) := by
        rw [Nat.mul_div_cancel' hdvd]
        omega
      have := upper_le (L := Nat.log p T - v) hpp hv1 (show i < p by omega) hdec
      change (upper p ((n - i) / p ^ v) (Nat.log p T - v)).card ≤ v - 1
      omega
  have count : (E.card : ℝ) ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1),
      ((∑ v ∈ Icc 1 (Nat.log p T / 2), ((fewSet M T p i v (Nat.log p T - v)).card : ℝ))
        + ((deepSet M T p i (Nat.log p T / 2 + 1)).card : ℝ)) := by
    have h1 : E.card ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1),
        ((∑ v ∈ Icc 1 (Nat.log p T / 2), (fewSet M T p i v (Nat.log p T - v)).card)
          + (deepSet M T p i (Nat.log p T / 2 + 1)).card) := by
      refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => ?_)))
      refine card_biUnion_le.trans (sum_le_sum (fun i _ => ?_))
      exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    exact_mod_cast h1
  have each : ∀ p ∈ P, ∑ i ∈ range (k + 1),
      ((∑ v ∈ Icc 1 (Nat.log p T / 2), ((fewSet M T p i v (Nat.log p T - v)).card : ℝ))
        + ((deepSet M T p i (Nat.log p T / 2 + 1)).card : ℝ))
      ≤ (15 * (T : ℝ) * (k + 1)) * ((5 / 6 : ℝ) ^ (Nat.log p T) / p) := by
    intro p hp
    obtain ⟨hpp, h3, _, _, hcop, hlog, hpow⟩ := facts p hp
    have h1 : ∀ i ∈ range (k + 1),
        ((∑ v ∈ Icc 1 (Nat.log p T / 2), ((fewSet M T p i v (Nat.log p T - v)).card : ℝ))
          + ((deepSet M T p i (Nat.log p T / 2 + 1)).card : ℝ))
        ≤ 15 * (T : ℝ) * (5 / 6 : ℝ) ^ (Nat.log p T) / p := by
      intro i hi
      have := mem_range.mp hi
      exact pair_bound M T p i hpp h3 hcop (by omega) (Nat.log p T) (by omega) hpow
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have total := prime_sum T Q d P
    (fun p hp => ⟨(facts p hp).1, (facts p hp).2.1, (facts p hp).2.2.1⟩) hQ hT hd27
  refine count.trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left total (by positivity)).trans ?_
  have hnn : (0 : ℝ) ≤ (T : ℝ) * (k + 1) * (5 / 6 : ℝ) ^ d := by positivity
  nlinarith

end OMA.E396R6H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6.H1 := by
  intro k M B Q T d hkM hB hkB hQ _ hT hsm
  refine OMA.E396R6H1.bound k M B Q T d hkM hB hkB hQ hT hsm _ ?_
  intro t ht
  rw [Finset.mem_filter] at ht
  exact ⟨Finset.mem_range.mp ht.1, ht.2⟩
