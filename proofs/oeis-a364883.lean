import OMAStatements.S_oeis_a364883
import Mathlib

/-!
# Proof of OEIS A364883

Proves all four claims of `OMA.S_oeis_a364883.main` (`n ≥ 2`):
1. Every value of `a(n)` occurs only finitely many times (via Størmer's theorem using Pell
   equations `Mathlib.NumberTheory.Pell`, adapted from `SmoothPell`).
2. No four consecutive terms are equal (`q ∈ {3, 5}`; `q = 3` contradicts `5 ∣ (n-1)..(n+4)` and
   `q = 5` forces `5 ∣ (n-1)` and `5 ∣ (n+4)`, leaving two odd `{2,3}`-smooth numbers `u, u+2`).
3. Every first occurrence index is even (`n = p_r - 1` for `r = a(n) - 2 ≥ 1`, where `p_r ≥ 3`).
4. First occurrences are strictly increasing in value (`m < n` implies `p_{r₁} < p_{r₂}`).
-/

namespace A364883

open OMA.S_oeis_a364883 Finset

private lemma infinite_prime : (Set.ofPred Nat.Prime).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (B + 1)
  have hle : p ≤ B := hB hp
  omega

namespace SmoothPell

open Pell Pell.Solution₁

private lemma expansion (a : Solution₁ d) (k : ℕ) : ∃ u v : ℤ,
    (a ^ (k + 1)).x = a.x ^ (k + 1) + a.y ^ 2 * u ∧
    (a ^ (k + 1)).y = a.y * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    refine ⟨u * a.x + d * ((k + 1 : ℕ) * a.x ^ k + a.y ^ 2 * v), u + v * a.x, ?_, ?_⟩
    · rw [pow_succ a, x_mul, hu, hv, pow_succ a.x]; ring
    · rw [pow_succ a, y_mul, hu, hv, pow_succ a.x]; push_cast; ring

private lemma y_dvd_pow (a : Solution₁ d) (k : ℕ) : a.y ∣ (a ^ k).y := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨_, v, _, hy⟩ := expansion a k
    exact ⟨_, hy⟩

private lemma posY {a : Solution₁ d} (hx : 0 < a.x) (hy : 0 < a.y) {n : ℕ} (hn : n ≠ 0) :
    0 < (a ^ n).y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact y_pow_succ_pos hx hy _

private lemma val_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ q).y.natAbs.factorization p = a.y.natAbs.factorization p + q.factorization p := by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ a.x := by
    intro hh
    apply hpz.not_dvd_one
    rw [← a.prop]
    exact dvd_sub (dvd_pow hh (by decide : 2 ≠ 0)) ((dvd_pow hd (by decide : 2 ≠ 0)).mul_left _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  obtain ⟨_, v, _, hyq⟩ := expansion a k
  change q = k + 1 at hk
  rw [← hk] at hyq
  have hxy := posY hx hy hq.ne_zero
  have hfac {z : ℤ} (hz : (a ^ q).y = a.y * z) : (a ^ q).y.natAbs.factorization p =
      a.y.natAbs.factorization p + z.natAbs.factorization p := by
    rw [hz, Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hy.ne')
      (Int.natAbs_ne_zero.mpr (fun he => by rw [hz, he, mul_zero] at hxy; omega))]
    rfl
  rw [hfac hyq]
  congr 1
  obtain ⟨w, hw⟩ := hd
  have hxn : ¬ (p : ℤ) ∣ a.x ^ k := fun hh => hpx (hpz.dvd_of_dvd_pow hh)
  clear hk
  by_cases he : p = q
  · subst q
    have hz : (p : ℤ) * a.x ^ k + a.y ^ 2 * v = p * (a.x ^ k + p * w ^ 2 * v) := by
      rw [hw]; ring
    have hn : ¬ (p : ℤ) ∣ a.x ^ k + p * w ^ 2 * v := fun hh =>
      hxn ((dvd_add_left (⟨w ^ 2 * v, by ring⟩ : (p : ℤ) ∣ p * w ^ 2 * v)).mp hh)
    have hne : a.x ^ k + (p : ℤ) * w ^ 2 * v ≠ 0 := fun hh => hn (hh ▸ dvd_zero _)
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hp.ne_zero
      (Int.natAbs_ne_zero.mpr hne), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd
      (fun hh => hn (Int.natCast_dvd.mpr hh)), add_zero]
  · have hnq : ¬ p ∣ q := fun hh => he ((Nat.dvd_prime hq).mp hh |>.resolve_left hp.ne_one)
    have hn : ¬ (p : ℤ) ∣ (q : ℤ) * a.x ^ k + a.y ^ 2 * v := by
      intro hh
      have h1 := (dvd_add_left ((dvd_pow (show (p : ℤ) ∣ a.y from ⟨w, hw⟩)
        (by decide : 2 ≠ 0)).mul_right v)).mp hh
      exact (hpz.dvd_or_dvd h1).elim (fun hq' => hnq (Int.natCast_dvd_natCast.mp hq')) hxn
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hh => hn (Int.natCast_dvd.mpr hh)),
      Nat.factorization_eq_zero_of_not_dvd hnq]

private lemma val_power {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (a : Solution₁ d)
    (hx : 0 < a.x) (hy : 0 < a.y) (hd : (p : ℤ) ∣ a.y) :
    (a ^ n).y.natAbs.factorization p = a.y.natAbs.factorization p + n.factorization p := by
  induction n using Nat.recOnMul generalizing a with
  | zero => contradiction
  | one => simp
  | prime q hq => exact val_prime hp hq a hx hy hd
  | mul n m ih jh =>
    have ⟨hn', hm'⟩ := mul_ne_zero_iff.mp hn
    rw [pow_mul, jh hm' _ (x_pow_pos hx n) (posY hx hy hn') (hd.trans (y_dvd_pow a n)),
      ih hn' _ hx hy hd, Nat.factorization_mul hn' hm', Finsupp.add_apply, add_assoc]

private lemma growth (a : Solution₁ d) (h : IsFundamental a) (n : ℕ) :
    (n : ℤ) ^ 2 ≤ 4 * (a ^ n).y := by
  induction n with
  | zero => simp
  | succ n _ =>
    have hx := x_pow_pos h.x_pos n
    have hy : 0 ≤ (a ^ n).y := by
      cases n with
      | zero => simp
      | succ n => exact (y_pow_succ_pos h.x_pos h.2.1 n).le
    have hx2 : 2 ≤ a.x := h.1
    have hm := mul_le_mul_of_nonneg_left hx2 hy
    have h1 := Int.mul_pos hx h.2.1
    rw [pow_succ a, y_mul]
    push_cast
    nlinarith [sq_nonneg ((n : ℤ) - 1)]

private lemma bounded_index {a : Solution₁ d} (h : IsFundamental a) (K : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → (a ^ n).y.natAbs.primeFactors ⊆ range K → n ≤ B := by
  classical
  let rank := fun p : ℕ => if he : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (a ^ k).y then he.choose else 1
  have rankpos (p : ℕ) : 0 < rank p := by
    dsimp [rank]
    split <;> rename_i hh
    · exact hh.choose_spec.1
    · decide
  let m := ∏ p ∈ range K, rank p
  have hm : 0 < m := prod_pos (fun p _ => rankpos p)
  have hmy := posY h.x_pos h.2.1 hm.ne'
  refine ⟨4 * (a ^ m).y.natAbs, fun n hn hs => ?_⟩
  have hny := posY h.x_pos h.2.1 hn.ne'
  have divides : (a ^ n).y.natAbs ∣ (a ^ m).y.natAbs * n := by
    apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hny.ne')
      (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne')).mp
    intro p
    by_cases hf : p ∈ (a ^ n).y.natAbs.primeFactors
    swap
    · simp [Finsupp.notMem_support_iff.mp
        (show p ∉ (a ^ n).y.natAbs.factorization.support from hf)]
    obtain ⟨hp, hnp, _⟩ := Nat.mem_primeFactors.mp hf
    have ex : ∃ k : ℕ, 0 < k ∧ (p : ℤ) ∣ (a ^ k).y := ⟨n, hn, Int.natCast_dvd.mpr hnp⟩
    have hd : (p : ℤ) ∣ (a ^ (rank p)).y := by simpa [rank, dif_pos ex] using ex.choose_spec.2
    have hdiv : rank p ∣ m := dvd_prod_of_mem rank (hs hf)
    obtain ⟨j, hj⟩ := hdiv
    have hd' : (p : ℤ) ∣ (a ^ m).y := by rw [hj, pow_mul]; exact hd.trans (y_dvd_pow _ _)
    have hbig := posY h.x_pos h.2.1 (Nat.mul_ne_zero hn.ne' hm.ne')
    have hnd : (a ^ n).y.natAbs ∣ (a ^ (n * m)).y.natAbs := by
      rw [pow_mul]; exact Int.natAbs_dvd_natAbs.mpr (y_dvd_pow _ _)
    have hh := (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hny.ne')
      (Int.natAbs_ne_zero.mpr hbig.ne')).mpr hnd p
    rw [Nat.mul_comm n m, pow_mul, val_power hp n hn.ne' _ (x_pow_pos h.x_pos _) hmy hd'] at hh
    rwa [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hmy.ne') hn.ne', Finsupp.add_apply]
  have hh := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hmy.ne') hn) divides
  have hg : n ^ 2 ≤ 4 * (a ^ n).y.natAbs := by
    have hr := growth a h n
    rw [← Int.natAbs_of_nonneg hny.le] at hr
    exact_mod_cast hr
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  nlinarith only [hh, hg]

private lemma bounded_x (d : ℤ) (K : ℕ) : ∃ B : ℕ, ∀ a : Solution₁ d,
    1 < a.x → 0 < a.y → a.y.natAbs.primeFactors ⊆ range K → a.x.natAbs ≤ B := by
  classical
  by_cases hex : ∃ g : Solution₁ d, IsFundamental g
  · obtain ⟨g, hg⟩ := hex
    obtain ⟨B, hB⟩ := bounded_index hg K
    refine ⟨(range (B + 1)).sup (fun i => (g ^ i).x.natAbs), fun a hx hy hs => ?_⟩
    obtain ⟨n, rfl⟩ := hg.eq_pow_of_nonneg (by omega) hy.le
    have hn : 0 < n := by
      cases n with
      | zero => simp at hx
      | succ n => omega
    exact le_sup (f := fun i => (g ^ i).x.natAbs) (mem_range.mpr (Nat.lt_succ_of_le (hB n hn hs)))
  · refine ⟨0, fun a hx _ _ => ?_⟩
    exact (hex (IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x hx)
      (d_nonsquare_of_one_lt_x hx))).elim

theorem stormer_bound (K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p < K) → n < C + 1 := by
  classical
  let D := ∏ t ∈ Icc 1 K, t
  choose B hB using fun (e : ℕ) => bounded_x (4 * (e : ℤ)) K
  let C := (range (D + 1)).sup B
  refine ⟨C, fun n hn0 hs => ?_⟩
  by_contra! hf
  have hN : 0 < n * (n + 1) := by positivity
  obtain ⟨e, b, he, hb, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hd : e ∣ n * (n + 1) := heq ▸ dvd_mul_left e (b ^ 2)
  have hbdiv : b ∣ n * (n + 1) := heq ▸ (dvd_pow_self b (by decide : 2 ≠ 0)).mul_right e
  have heD : e ≤ D := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp, hpe, _⟩ := Nat.mem_primeFactors.mp hp
      exact mem_Icc.mpr ⟨hp.pos, (hs p hp (hpe.trans hd)).le⟩
    · intro p _; exact Nat.zero_le p
    · intro p hp _; exact (mem_Icc.mp hp).1
  have heqZ : (b : ℤ) ^ 2 * e = (n : ℤ) * (n + 1) := by exact_mod_cast heq
  let a : Solution₁ (4 * (e : ℤ)) := Solution₁.mk (2 * (n : ℤ) + 1) b (by nlinarith only [heqZ])
  have hx : 1 < a.x := by change 1 < 2 * (n : ℤ) + 1; omega
  have hy : 0 < a.y := by change 0 < (b : ℤ); exact_mod_cast hb
  have hpr : a.y.natAbs.primeFactors ⊆ range K := by
    change b.primeFactors ⊆ range K
    intro p hp
    obtain ⟨hp, hpb, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_range.mpr (hs p hp (hpb.trans hbdiv))
  have hbound := (hB e a hx hy hpr).trans
    (le_sup (f := B) (mem_range.mpr (Nat.lt_succ_of_le heD)))
  change (2 * (n : ℤ) + 1).natAbs ≤ C at hbound
  omega

end SmoothPell

private lemma two_dvd_mul_sq_sub_one (n : ℕ) : 2 ∣ n * (n ^ 2 - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * ((k + k) ^ 2 - 1), by ring⟩
  · have h : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := Nat.sub_eq_of_eq_add (by ring)
    rw [h]
    exact ⟨(2 * k + 1) * (2 * k ^ 2 + 2 * k), by ring⟩

private lemma three_dvd_mul_sq_sub_one (n : ℕ) : 3 ∣ n * (n ^ 2 - 1) := by
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [hn]
  rcases hr with hr0 | hr1 | hr2
  · rw [hr0]; exact ⟨(n / 3) * ((3 * (n / 3) + 0) ^ 2 - 1), by ring⟩
  · rw [hr1]
    have h : (3 * (n / 3) + 1) ^ 2 - 1 = 3 * (3 * (n / 3) ^ 2 + 2 * (n / 3)) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h]
    exact ⟨(3 * (n / 3) + 1) * (3 * (n / 3) ^ 2 + 2 * (n / 3)), by ring⟩
  · rw [hr2]
    have h : (3 * (n / 3) + 2) ^ 2 - 1 = 3 * (3 * (n / 3) ^ 2 + 4 * (n / 3) + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h]
    exact ⟨(3 * (n / 3) + 2) * (3 * (n / 3) ^ 2 + 4 * (n / 3) + 1), by ring⟩

private lemma fq_div_iff {n j : ℕ} (hn : 2 ≤ n) (_hj : 1 ≤ j) :
    (∃ z : ℤ, Fq n j = ((n : ℚ) ^ 2 - 1) * z) ↔
      Nat.nth Nat.Prime (j - 1) * (n ^ 2 - 1) ∣ n ^ (Nat.nth Nat.Prime (j - 1) - 1) - 1 := by
  set p := Nat.nth Nat.Prime (j - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite infinite_prime (j - 1)
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow_ge : 1 ≤ n ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hsq_ge : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  constructor
  · rintro ⟨z, hz⟩
    rw [Fq] at hz
    have hq : (n : ℚ) ^ (p - 1) - 1 = (p : ℚ) * (((n : ℚ) ^ 2 - 1) * z) := by
      have := congrArg (fun x : ℚ => x * p) hz
      rw [div_mul_cancel₀ _ hp_ne] at this
      linarith
    have hq' : (((n ^ (p - 1) - 1 : ℕ) : ℤ) : ℚ) =
        (((p * (n ^ 2 - 1) : ℕ) : ℤ) * z : ℤ) := by
      push_cast [Nat.cast_sub hpow_ge, Nat.cast_sub hsq_ge]
      linarith
    have hz_eq : ((n ^ (p - 1) - 1 : ℕ) : ℤ) = ((p * (n ^ 2 - 1) : ℕ) : ℤ) * z :=
      Int.cast_injective hq'
    exact Int.natCast_dvd.mp ⟨z, hz_eq⟩
  · rintro ⟨w, hw⟩
    refine ⟨(w : ℤ), ?_⟩
    rw [Fq]
    have hwq : ((n ^ (p - 1) - 1 : ℕ) : ℚ) = ((p * (n ^ 2 - 1) * w : ℕ) : ℚ) := by
      rw [hw]
    push_cast [Nat.cast_sub hpow_ge, Nat.cast_sub hsq_ge] at hwq
    rw [div_eq_iff hp_ne]
    push_cast
    linarith

private lemma prime_dvd_fq_iff {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) :
    (p * (n ^ 2 - 1) ∣ n ^ (p - 1) - 1) ↔ ¬ (p ∣ n * (n ^ 2 - 1)) := by
  have h2_dvd := two_dvd_mul_sq_sub_one n
  rcases eq_or_ne p 2 with rfl | hp2
  · simp only [h2_dvd, not_true_eq_false, iff_false]
    intro hdvd
    norm_num at hdvd
    have hpos : 0 < n - 1 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    zify [show 1 ≤ n by omega, Nat.one_le_pow 2 n (by omega)] at hle
    nlinarith
  · have hp_odd := hp.eq_two_or_odd.resolve_left hp2
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    set m := (p - 1) / 2
    have h2m : p - 1 = 2 * m := by omega
    have hm_pos : 1 ≤ m := by omega
    have hm_lt : m < p := by omega
    constructor
    · intro hdvd hpm
      rcases hp.dvd_mul.mp hpm with hpn | hpsub
      · have hp1 : p - 1 ≠ 0 := by omega
        have hpow : p ∣ n ^ (p - 1) := dvd_pow hpn hp1
        have hsub : p ∣ n ^ (p - 1) - 1 := dvd_trans (dvd_mul_right p (n ^ 2 - 1)) hdvd
        have hpow_ge : 1 ≤ n ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
        have h1 : p ∣ 1 := by
          have : n ^ (p - 1) = (n ^ (p - 1) - 1) + 1 := (Nat.sub_add_cancel hpow_ge).symm
          exact (Nat.dvd_add_right hsub).mp (this ▸ hpow)
        exact hp.not_dvd_one h1
      · set S : ℕ := ∑ i ∈ range m, (n ^ 2) ^ i
        have hsq_ge : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hpow_ge : 1 ≤ n ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
        have hgeomZ : (S : ℤ) * ((n ^ 2 : ℤ) - 1) = (n ^ 2 : ℤ) ^ m - 1 := by
          simpa [S] using geom_sum_mul ((n : ℤ) ^ 2) m
        have hgeom : (n ^ 2 - 1) * S = n ^ (p - 1) - 1 := by
          zify [hsq_ge, hpow_ge]
          rw [h2m, pow_mul]
          linarith
        have hsq4 : 4 ≤ n ^ 2 := by nlinarith
        have hpos_sub : 0 < n ^ 2 - 1 := by omega
        rw [← hgeom, mul_comm p (n ^ 2 - 1), Nat.mul_dvd_mul_iff_left hpos_sub] at hdvd
        have := Fact.mk hp
        have hS0 : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hdvd
        have hn2 : ((n ^ 2 : ℕ) : ZMod p) = 1 := by
          have hdZ : ((n ^ 2 - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpsub
          have h1 : ((n ^ 2 - 1 + 1 : ℕ) : ZMod p) = 1 := by push_cast; rw [hdZ, zero_add]
          rwa [Nat.sub_add_cancel hsq_ge] at h1
        have hn2' : (n : ZMod p) ^ 2 = 1 := by exact_mod_cast hn2
        have hSm : (S : ZMod p) = (m : ZMod p) := by
          dsimp [S]
          push_cast
          simp [hn2']
        rw [hSm] at hS0
        have hpm_dvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hS0
        have := Nat.le_of_dvd hm_pos hpm_dvd
        omega
    · intro hnp
      have hpn : ¬ p ∣ n := fun h => hnp (h.mul_right _)
      have hpsub : ¬ p ∣ n ^ 2 - 1 := fun h => hnp (h.mul_left _)
      have hcop_n : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hpn).symm
      have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp hcop_n
      have hd_p : p ∣ n ^ (p - 1) - 1 :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hflt)
      have hd_sub : n ^ 2 - 1 ∣ n ^ (p - 1) - 1 := by
        refine ⟨∑ i ∈ range m, (n ^ 2) ^ i, ?_⟩
        have hsq_ge : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hpow_ge : 1 ≤ n ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
        have hgz := geom_sum_mul ((n : ℤ) ^ 2) m
        zify [hsq_ge, hpow_ge]
        rw [h2m, pow_mul]
        linarith
      have hcop_sub : p.Coprime (n ^ 2 - 1) := hp.coprime_iff_not_dvd.mpr hpsub
      exact hcop_sub.mul_dvd_of_dvd_of_dvd hd_p hd_sub

private lemma exists_max_prime {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.nth Nat.Prime r ∣ n * (n ^ 2 - 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ Nat.nth Nat.Prime r := by
  have hsq4 : 4 ≤ n ^ 2 := by nlinarith
  have hsub_pos : 0 < n ^ 2 - 1 := by omega
  have hMpos : 0 < n * (n ^ 2 - 1) := Nat.mul_pos (by omega) hsub_pos
  set S := (n * (n ^ 2 - 1)).primeFactors
  have h3mem : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, three_dvd_mul_sq_sub_one n, hMpos.ne'⟩
  have hS : S.Nonempty := ⟨3, h3mem⟩
  set q := S.max' hS
  have hqmem : q ∈ S := Finset.max'_mem S hS
  obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hqmem
  have hmax : ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ q := fun p hp hd =>
    Finset.le_max' S p (Nat.mem_primeFactors.mpr ⟨hp, hd, hMpos.ne'⟩)
  have h3le : 3 ≤ q := Finset.le_max' S 3 h3mem
  set r := Nat.count Nat.Prime q
  have hr_eq : Nat.nth Nat.Prime r = q := Nat.nth_count hq_prime
  have hr_ge : 1 ≤ r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0', Nat.nth_prime_zero_eq_two] at hr_eq
    omega
  exact ⟨r, hr_ge, hr_eq ▸ hq_dvd, fun p hp hd => hr_eq ▸ hmax p hp hd⟩

private lemma good_iff {n r k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k)
    (hdvd : Nat.nth Nat.Prime r ∣ n * (n ^ 2 - 1))
    (hmax : ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ Nat.nth Nat.Prime r) :
    Good n k ↔ r + 2 ≤ k := by
  constructor
  · intro hg
    by_contra hlt
    have hk_le : k ≤ r + 1 := by omega
    obtain ⟨z, hz⟩ := hg (r + 1) hk_le
    have hdz := (fq_div_iff hn (by omega)).mp ⟨z, hz⟩
    rw [Nat.add_sub_cancel, prime_dvd_fq_iff hn (Nat.nth_mem_of_infinite infinite_prime r)] at hdz
    exact hdz hdvd
  · intro hrk j hj
    have hj1 : 1 ≤ j := by omega
    rw [fq_div_iff hn hj1,
      prime_dvd_fq_iff hn (Nat.nth_mem_of_infinite infinite_prime (j - 1))]
    intro hd_j
    have hlt_idx : r < j - 1 := by omega
    have hlt_p := Nat.nth_strictMono infinite_prime hlt_idx
    have hle_p := hmax _ (Nat.nth_mem_of_infinite infinite_prime (j - 1)) hd_j
    omega

private lemma a_spec {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ a n ∧ Nat.nth Nat.Prime (a n - 2) ∣ n * (n ^ 2 - 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ Nat.nth Nat.Prime (a n - 2) := by
  obtain ⟨r, hr1, hdvd, hmax⟩ := exists_max_prime hn
  have hmem : r + 2 ∈ {k : ℕ | 1 ≤ k ∧ Good n k} :=
    ⟨by omega, (good_iff hn (by omega) hdvd hmax).mpr le_rfl⟩
  have ha_eq : a n = r + 2 := by
    apply le_antisymm
    · exact Nat.sInf_le hmem
    · exact le_csInf ⟨r + 2, hmem⟩ fun k ⟨hk1, hgk⟩ => (good_iff hn hk1 hdvd hmax).mp hgk
  rw [ha_eq]
  refine ⟨by omega, ?_, ?_⟩
  · simpa using hdvd
  · simpa using hmax

private lemma a_eq_iff {n v : ℕ} (hn : 2 ≤ n) (hv : 3 ≤ v) :
    a n = v ↔ Nat.nth Nat.Prime (v - 2) ∣ n * (n ^ 2 - 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ Nat.nth Nat.Prime (v - 2) := by
  obtain ⟨ha3, hdvd, hmax⟩ := a_spec hn
  constructor
  · rintro rfl; exact ⟨hdvd, hmax⟩
  · rintro ⟨hdv, hmv⟩
    have hle1 : Nat.nth Nat.Prime (a n - 2) ≤ Nat.nth Nat.Prime (v - 2) :=
      hmv _ (Nat.nth_mem_of_infinite infinite_prime (a n - 2)) hdvd
    have hle2 : Nat.nth Nat.Prime (v - 2) ≤ Nat.nth Nat.Prime (a n - 2) :=
      hmax _ (Nat.nth_mem_of_infinite infinite_prime (v - 2)) hdv
    have heq_p : Nat.nth Nat.Prime (a n - 2) = Nat.nth Nat.Prime (v - 2) := le_antisymm hle1 hle2
    have heq_idx : a n - 2 = v - 2 := (Nat.nth_strictMono infinite_prime).injective heq_p
    omega

private lemma a_prime_sub_one {t : ℕ} (ht : 1 ≤ t) : a (Nat.nth Nat.Prime t - 1) = t + 2 := by
  set p := Nat.nth Nat.Prime t
  have hp : p.Prime := Nat.nth_mem_of_infinite infinite_prime t
  have hp3 : 3 ≤ p := by
    have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime t :=
      Nat.nth_strictMono infinite_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at this
    omega
  have hn : 2 ≤ p - 1 := by omega
  rw [a_eq_iff hn (by omega), show t + 2 - 2 = t by omega]
  have hfac : (p - 1) * ((p - 1) ^ 2 - 1) = (p - 2) * (p - 1) * p := by
    have h1 : 1 ≤ p - 1 := by omega
    have hsq : 1 ≤ (p - 1) ^ 2 := Nat.one_le_pow _ _ h1
    zify [h1, hsq, show 1 ≤ p by omega, show 2 ≤ p by omega]
    ring
  rw [hfac]
  refine ⟨dvd_mul_left p _, fun q hq hqd => ?_⟩
  rcases hq.dvd_mul.mp hqd with hq12 | hqp
  · rcases hq.dvd_mul.mp hq12 with hq1 | hq2
    · exact le_trans (Nat.le_of_dvd (by omega) hq1) (by omega)
    · exact le_trans (Nat.le_of_dvd (by omega) hq2) (by omega)
  · exact Nat.le_of_dvd (by omega) hqp

private lemma a_lt_of_lt_prime_sub_one {m t : ℕ} (hm : 2 ≤ m) (_ht : 1 ≤ t)
    (hlt : m < Nat.nth Nat.Prime t - 1) : a m < t + 2 := by
  set p := Nat.nth Nat.Prime t
  obtain ⟨ha3, hdvd, _⟩ := a_spec hm
  set q := Nat.nth Nat.Prime (a m - 2)
  have hq : q.Prime := Nat.nth_mem_of_infinite infinite_prime (a m - 2)
  have hfac : m * (m ^ 2 - 1) = (m - 1) * m * (m + 1) := by
    have hsq : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [show 1 ≤ m by omega, hsq]
    ring
  rw [hfac] at hdvd
  have hq_le : q ≤ m + 1 := by
    rcases hq.dvd_mul.mp hdvd with h12 | h3
    · rcases hq.dvd_mul.mp h12 with h1 | h2
      · exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact le_trans (Nat.le_of_dvd (by omega) h2) (by omega)
    · exact Nat.le_of_dvd (by omega) h3
  have hqp : q < p := by omega
  have hidx : a m - 2 < t := (Nat.nth_lt_nth infinite_prime).mp hqp
  omega

private lemma firstOcc_eq {n : ℕ} (hn : 2 ≤ n) (hf : FirstOcc n) :
    n = Nat.nth Nat.Prime (a n - 2) - 1 := by
  obtain ⟨ha3, _, _⟩ := a_spec hn
  set t := a n - 2
  have ht : 1 ≤ t := by omega
  set m := Nat.nth Nat.Prime t - 1
  have hp : (Nat.nth Nat.Prime t).Prime := Nat.nth_mem_of_infinite infinite_prime t
  have hp3 : 3 ≤ Nat.nth Nat.Prime t := by
    have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime t :=
      Nat.nth_strictMono infinite_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at this
    omega
  have hm2 : 2 ≤ m := by omega
  have ham : a m = a n := by rw [a_prime_sub_one ht]; omega
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have := a_lt_of_lt_prime_sub_one hn ht hlt
    omega
  · exact heq
  · exact absurd ham (hf m hm2 hgt)

private lemma part1 (v : ℕ) : {n : ℕ | 2 ≤ n ∧ a n = v}.Finite := by
  by_cases hv : v < 3
  · have hempty : {n : ℕ | 2 ≤ n ∧ a n = v} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hn ha
      obtain ⟨ha3, _, _⟩ := a_spec hn
      omega
    rw [hempty]
    exact Set.finite_empty
  · set K := Nat.nth Nat.Prime (v - 1)
    obtain ⟨C, hC⟩ := SmoothPell.stormer_bound K
    refine (Set.finite_lt_nat (C + 1)).subset ?_
    intro n ⟨hn2, han⟩
    apply hC n (by omega)
    intro p hp hpdvd
    obtain ⟨_, _, hmax⟩ := a_spec hn2
    have hdv_M : p ∣ n * (n ^ 2 - 1) := by
      rcases hp.dvd_mul.mp hpdvd with hpn | hp1
      · exact hpn.mul_right _
      · have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
          have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
          zify [show 1 ≤ n by omega, hsq]
          ring
        rw [hfac]
        exact (hp1.mul_left (n - 1)).mul_left n
    have hle : p ≤ Nat.nth Nat.Prime (v - 2) := han ▸ hmax p hp hdv_M
    have hlt : Nat.nth Nat.Prime (v - 2) < K :=
      Nat.nth_strictMono infinite_prime (by omega)
    omega

private lemma part2 (n : ℕ) (hn : 2 ≤ n) :
    ¬ (a n = a (n + 1) ∧ a (n + 1) = a (n + 2) ∧ a (n + 2) = a (n + 3)) := by
  rintro ⟨h01, h12, h23⟩
  obtain ⟨ha3, hdn, hmn⟩ := a_spec hn
  obtain ⟨_, hdn3, hmn3⟩ := a_spec (show 2 ≤ n + 3 by omega)
  rw [← h23, ← h12, ← h01] at hdn3 hmn3
  set q := Nat.nth Nat.Prime (a n - 2)
  have hq : q.Prime := Nat.nth_mem_of_infinite infinite_prime (a n - 2)
  have hq3 : 3 ≤ q := hmn 3 Nat.prime_three (three_dvd_mul_sq_sub_one n)
  have hfac0 : n * (n ^ 2 - 1) = (n - 1) * n * (n + 1) := by
    have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [show 1 ≤ n by omega, hsq]
    ring
  have hfac3 : (n + 3) * ((n + 3) ^ 2 - 1) = (n + 2) * (n + 3) * (n + 4) := by
    have hsq : 1 ≤ (n + 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [hsq]
    ring
  rw [hfac0] at hdn hmn
  rw [hfac3] at hdn3 hmn3
  have hq_le5 : q ≤ 5 := by
    have ex_i : (q ∣ n - 1 ∧ (n - 1 ≤ n + 1)) ∨ (q ∣ n) ∨ (q ∣ n + 1) := by
      rcases hq.dvd_mul.mp hdn with h12' | h3
      · rcases hq.dvd_mul.mp h12' with h1 | h2
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have ex_j : ∃ j, n + 2 ≤ j ∧ j ≤ n + 4 ∧ q ∣ j := by
      rcases hq.dvd_mul.mp hdn3 with h12' | h3
      · rcases hq.dvd_mul.mp h12' with h1 | h2
        · exact ⟨n + 2, by omega, by omega, h1⟩
        · exact ⟨n + 3, by omega, by omega, h2⟩
      · exact ⟨n + 4, by omega, by omega, h3⟩
    obtain ⟨j, hj1, hj2, hqj⟩ := ex_j
    rcases ex_i with ⟨hqi, _⟩ | hqi | hqi
    · have hqd : q ∣ j - (n - 1) := Nat.dvd_sub hqj hqi
      exact le_trans (Nat.le_of_dvd (by omega) hqd) (by omega)
    · have hqd : q ∣ j - n := Nat.dvd_sub hqj hqi
      exact le_trans (Nat.le_of_dvd (by omega) hqd) (by omega)
    · have hqd : q ∣ j - (n + 1) := Nat.dvd_sub hqj hqi
      exact le_trans (Nat.le_of_dvd (by omega) hqd) (by omega)
  have hq5 : q = 5 := by
    by_contra hne
    have hlt5 : q < 5 := lt_of_le_of_ne hq_le5 hne
    have hdiv5 : 5 ∣ (n - 1) * n * (n + 1) * ((n + 2) * (n + 3) * (n + 4)) := by
      have hr : (n - 1) % 5 = 0 ∨ (n - 1) % 5 = 1 ∨ (n - 1) % 5 = 2 ∨
          (n - 1) % 5 = 3 ∨ (n - 1) % 5 = 4 := by omega
      rcases hr with hr0 | hr1 | hr2 | hr3 | hr4
      · have h5 : 5 ∣ n - 1 := Nat.dvd_of_mod_eq_zero hr0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5 _) _) _
      · have h5 : 5 ∣ n + 3 := Nat.dvd_of_mod_eq_zero (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) _
      · have h5 : 5 ∣ n + 2 := Nat.dvd_of_mod_eq_zero (by omega)
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5 _) _) _
      · have h5 : 5 ∣ n + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _
      · have h5 : 5 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) _
    rcases Nat.prime_five.dvd_mul.mp hdiv5 with hL | hR
    · have := hmn 5 Nat.prime_five hL; omega
    · have := hmn3 5 Nat.prime_five hR; omega
  have h5_n1 : 5 ∣ n - 1 := by
    have hnot : ¬ (5 ∣ n) ∧ ¬ (5 ∣ n + 1) := by
      constructor <;> intro h5
      · have : 5 ∣ n + 2 ∨ 5 ∣ n + 3 ∨ 5 ∣ n + 4 := by
          rcases Nat.prime_five.dvd_mul.mp (hq5 ▸ hdn3) with h12' | h3
          · rcases Nat.prime_five.dvd_mul.mp h12' with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        rcases this with h | h | h
        · have : 5 ∣ 2 := by simpa [show n + 2 - n = 2 by omega] using Nat.dvd_sub h h5
          omega
        · have : 5 ∣ 3 := by simpa [show n + 3 - n = 3 by omega] using Nat.dvd_sub h h5
          omega
        · have : 5 ∣ 4 := by simpa [show n + 4 - n = 4 by omega] using Nat.dvd_sub h h5
          omega
      · have : 5 ∣ n + 2 ∨ 5 ∣ n + 3 ∨ 5 ∣ n + 4 := by
          rcases Nat.prime_five.dvd_mul.mp (hq5 ▸ hdn3) with h12' | h3
          · rcases Nat.prime_five.dvd_mul.mp h12' with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        rcases this with h | h | h
        · have : 5 ∣ 1 := by simpa [show n + 2 - (n + 1) = 1 by omega] using Nat.dvd_sub h h5
          omega
        · have : 5 ∣ 2 := by simpa [show n + 3 - (n + 1) = 2 by omega] using Nat.dvd_sub h h5
          omega
        · have : 5 ∣ 3 := by simpa [show n + 4 - (n + 1) = 3 by omega] using Nat.dvd_sub h h5
          omega
    rcases Nat.prime_five.dvd_mul.mp (hq5 ▸ hdn) with h12' | h3
    · rcases Nat.prime_five.dvd_mul.mp h12' with h1 | h2
      · exact h1
      · exact absurd h2 hnot.1
    · exact absurd h3 hnot.2
  have odd_three_dvd : ∀ x : ℕ, 2 ≤ x → (∀ p : ℕ, p.Prime → p ∣ x → p ≤ 5) → ¬ 5 ∣ x → ¬ 2 ∣ x → 3 ∣ x := by
    intro x hx2 hpx h5 h2
    have hx1 : x ≠ 1 := by omega
    set p := x.minFac
    have hp := Nat.minFac_prime hx1
    have hd := Nat.minFac_dvd x
    have hple := hpx p hp hd
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hd)
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hd)
    have hp4 : p ≠ 4 := fun h => (show ¬ Nat.Prime 4 by norm_num) (by simpa [p, h] using hp)
    have hp_ge2 := hp.two_le
    have hp3 : p = 3 := by omega
    exact hp3 ▸ hd
  have h5_none : ¬ 5 ∣ n ∧ ¬ 5 ∣ n + 1 ∧ ¬ 5 ∣ n + 2 ∧ ¬ 5 ∣ n + 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h5
    · have : 5 ∣ 1 := by simpa [show n - (n - 1) = 1 by omega] using Nat.dvd_sub h5 h5_n1
      omega
    · have : 5 ∣ 2 := by simpa [show n + 1 - (n - 1) = 2 by omega] using Nat.dvd_sub h5 h5_n1
      omega
    · have : 5 ∣ 3 := by simpa [show n + 2 - (n - 1) = 3 by omega] using Nat.dvd_sub h5 h5_n1
      omega
    · have : 5 ∣ 4 := by simpa [show n + 3 - (n - 1) = 4 by omega] using Nat.dvd_sub h5 h5_n1
      omega
  have hp_n : ∀ p, p.Prime → p ∣ n → p ≤ 5 := fun p hp h => hq5 ▸ hmn p hp ((h.mul_left _).mul_right _)
  have hp_n1 : ∀ p, p.Prime → p ∣ n + 1 → p ≤ 5 := fun p hp h => hq5 ▸ hmn p hp (h.mul_left _)
  have hp_n2 : ∀ p, p.Prime → p ∣ n + 2 → p ≤ 5 := fun p hp h => hq5 ▸ hmn3 p hp ((h.mul_right _).mul_right _)
  have hp_n3 : ∀ p, p.Prime → p ∣ n + 3 → p ≤ 5 := fun p hp h => hq5 ▸ hmn3 p hp ((h.mul_left _).mul_right _)
  by_cases h2n : 2 ∣ n
  · have h2_1 : ¬ 2 ∣ n + 1 := by omega
    have h2_3 : ¬ 2 ∣ n + 3 := by omega
    have h3_1 := odd_three_dvd (n + 1) (by omega) hp_n1 h5_none.2.1 h2_1
    have h3_3 := odd_three_dvd (n + 3) (by omega) hp_n3 h5_none.2.2.2 h2_3
    have h3_2 : 3 ∣ 2 := by simpa [show n + 3 - (n + 1) = 2 by omega] using Nat.dvd_sub h3_3 h3_1
    omega
  · have h2_2 : ¬ 2 ∣ n + 2 := by omega
    have h3_0 := odd_three_dvd n (by omega) hp_n h5_none.1 h2n
    have h3_2 := odd_three_dvd (n + 2) (by omega) hp_n2 h5_none.2.2.1 h2_2
    have h3_two : 3 ∣ 2 := by simpa [show n + 2 - n = 2 by omega] using Nat.dvd_sub h3_2 h3_0
    omega

private lemma part3 (n : ℕ) (hn : 2 ≤ n) (hf : FirstOcc n) : Even n := by
  have heq := firstOcc_eq hn hf
  obtain ⟨ha3, _, _⟩ := a_spec hn
  set t := a n - 2
  have ht : 1 ≤ t := by omega
  set p := Nat.nth Nat.Prime t
  have hp : p.Prime := Nat.nth_mem_of_infinite infinite_prime t
  have hp_ne2 : p ≠ 2 := by
    have : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime t :=
      Nat.nth_strictMono infinite_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at this
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  obtain ⟨k, hk⟩ := hp_odd
  rw [heq, hk]
  exact ⟨k, by omega⟩

private lemma part4 (m n : ℕ) (hm : 2 ≤ m) (hmn : m < n) (hfm : FirstOcc m) (hfn : FirstOcc n) :
    a m < a n := by
  have hm_eq := firstOcc_eq hm hfm
  have hn_eq := firstOcc_eq (by omega : 2 ≤ n) hfn
  obtain ⟨hm3, _, _⟩ := a_spec hm
  obtain ⟨hn3, _, _⟩ := a_spec (show 2 ≤ n by omega)
  set p₁ := Nat.nth Nat.Prime (a m - 2)
  set p₂ := Nat.nth Nat.Prime (a n - 2)
  have hp₁ : p₁.Prime := Nat.nth_mem_of_infinite infinite_prime (a m - 2)
  have hp₂ : p₂.Prime := Nat.nth_mem_of_infinite infinite_prime (a n - 2)
  have hp_lt : p₁ < p₂ := by
    have h1 := hp₁.two_le
    have h2 := hp₂.two_le
    omega
  have hidx_lt : a m - 2 < a n - 2 := (Nat.nth_lt_nth infinite_prime).mp hp_lt
  omega

theorem main_proof : type_of% @OMA.S_oeis_a364883.main :=
  ⟨part1, part2, part3, part4⟩

end A364883

theorem OMA.solution : type_of% @OMA.S_oeis_a364883.main := A364883.main_proof
