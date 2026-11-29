import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H1
-- Credit: @novnski
--
-- The step: n unitary perfect, 3 does not divide n, and the set S of repeated odd primes has at
-- least three elements (and is not admissible).  Bound a = padicValNat 2 n.
--
-- PROVED BELOW, no hypothesis needed:
-- * triple_all: if S has exactly three elements then a <= 9.
-- * quad_bound: if S has exactly four elements then a <= 9, unless 5 and 11 are both in S.
-- * mass_bound: for S of any size, if the product over S of z/(z - 1) is at most 7/6, then
--   a <= 9.
-- * mass_bound7: the same with 13/10 in place of 7/6 when 7 is not a simple prime of n (7 does not
--   divide n, or 49 does).
-- * mass_bound31: the same with 6/5 when 31 is not a simple prime of n.
--
-- Where it comes from.  This extends the merged proof of the sibling step H2 (two repeated
-- primes, by @futurum-dev, which builds on the reductions of @adammcarter and on desk notes of
-- @pwamsley2015); the lemmas expand, mass, retained and the shape of the certificate are taken
-- from that proof and extended from two primes to three, four, and then to a set of any size.
-- Graham's weight argument (master_gen of the reduction R1.H2.R1.H1.R1) bounds 2 by
--   (1 + 2^-a) * prod over S of (1 + z^-e) * prod over the terminal simple primes q of
--   (q + 1)/(q - 1),
-- where q is terminal when q + 1 = t is even with t/2 supported on 2 and S.  Since 3 does not
-- divide n, q = t - 1 is 1 mod 3.  The reciprocals of all such t sum to at most the product of
-- z/(z - 1) over S (mass, even_mass3, even_mass_gen).  A certificate row lists the small t
-- explicitly (keys), keeps the factor t/(t - 2) for the keys that can be terminal, and charges
-- the rest of the mass at the rate 2/t (certificate3, certificate_gen).
--
-- Each row is one theorem cert_..., checked by the kernel: the keys have the right shape, and
-- one rational inequality holds.  The keys that can be terminal are picked by a filter: t - 1
-- is 1 mod 3, is not one of the exact primes of the row, and has no divisor f with
-- 2 <= f < R.  Primality of t - 1 is never decided.
--
-- Three primes (row3, all_triples).  66 rows.  58 of them cover every triple u < v < w other
-- than 5, 11, 17: rows with lower bounds only, rows with one or two exact small primes, and exact
-- triples below the bounds.  For 5, 11, 17 the bound with every terminal prime present is about
-- 2.025, so that set does not close; but leaving out any one of the terminal primes
-- 7, 19, 31, 43, 67, 79, 109, 127 brings the bound below 2 (eight more rows, x8 to x128).  So in
-- the one remaining case all eight primes divide n.  That case closes too (five_cubed,
-- special_bound): 19, 79 and 109 are then simple primes of n, their factors 20, 80 and 110 of
-- the unitary divisor sum carry three factors 5, so 5^3 divides n; the coefficient of 5 drops
-- from 1 + 1/25 to 1 + 1/125 and the row cert_y3 holds.
--
-- Four primes (row_core, row_coreE, row_gen, row4, quad_bound).  140 rows, named cert_q..., found by the same
-- search: a row with lower bounds for the primes not yet fixed, then one branch for each
-- smaller value of the next prime.  Every branch closes except the sets that contain both 5
-- and 11.
--
-- Any number of primes (mass_core).  Terminal shifts t are 2 mod 3, and the numbers 2 mod 3 carry
-- at most two thirds of the mass (even_mass_two_thirds: doubling them gives numbers 1 mod 3 of
-- the same kind).  The keys are the powers of 2 up to 8192 that are 2 mod 3, which need no
-- knowledge of S; the terminal ones are among 8, 32, 128, 512, 2048, 8192.  coeff_le bounds the
-- product of 1 + 1/z^2 by 1 + (M - 1)/5, where M is the product of z/(z - 1).  With M <= 7/6 the
-- row holds; without the key 8 (7 not a simple prime of n) it holds up to M <= 13/10, and
-- without the key 32 (31 not a simple prime of n) up to M <= 6/5.
--
-- H1 (OPEN): exactly four repeated primes, 5 and 11 among them.
-- H2 (OPEN): exactly five repeated primes.
-- H3 (OPEN): exactly six repeated primes.
-- H4 (OPEN): at least seven repeated primes with a large product of z/(z - 1): above 7/6 when
--   7 divides n exactly once (above 6/5 if in addition 31 is not a simple prime of n), above
--   13/10 when 7 is not a simple prime of n.
--
-- For later steps: row_coreE is the general certificate row (any set S, any set E of exact
-- repeated primes, bounds Mb and Cb); mass_bound, mass_bound7 and mass_bound31 hold for sets of
-- every size, so they also apply to five and six primes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

open Finset

/-- A positive integer is the product of its prime powers over any set holding its primes. -/
theorem expand {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p ∈ S, p ^ n.factorization p := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

/-- The reciprocals of distinct integers supported on a set S of primes sum to at most the
product over S of p / (p - 1). -/
theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n ∈ X, n ≠ 0 ∧ n.primeFactors ⊆ S) :
    ∑ n ∈ X, (1 / (n : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S, (1 / (p.val : ℚ)) ^ (g p)
  have val (n : ℕ) (hn : n ∈ X) : w (f n) = 1 / (n : ℚ) := by
    rw [show w (f n) = ∏ p ∈ S, (1 / (p : ℚ)) ^ n.factorization p from
      Finset.prod_coe_sort S (fun p => (1 / (p : ℚ)) ^ n.factorization p)]
    simp_rw [one_div, inv_pow, Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k : ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [← ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p ∈ S) : x.factorization p = y.factorization p := congrFun heq ⟨p, hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2, expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m + 1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f := fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f := fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2 ≤ p) : ∑ i ∈ range k, (1 / (p : ℚ)) ^ i ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    have hpos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    have big : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
    have eq := geom_sum_mul (1 / (p : ℚ)) k
    have pos : 0 ≤ (1 / (p : ℚ)) ^ k := by positivity
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i ∈ range k, (1 / (p : ℚ)) ^ i
    change z * ((p : ℚ) - 1) ≤ p
    change z * (1 / (p : ℚ) - 1) = _ at eq
    have aux : z * ((p : ℚ) - 1) = (p : ℚ) - p * (1 / (p : ℚ)) ^ k := by
      calc _ = -((p : ℚ) * (z * (1 / (p : ℚ) - 1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n ∈ X, (1 / (n : ℚ)) = ∑ g ∈ X.image f, w g := by
      rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g ∈ box, w g := sum_le_sum_of_subset_of_nonneg sub
      (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i ∈ range (m + 1), (1 / (p.val : ℚ)) ^ i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, ((p.val : ℚ) / ((p.val : ℚ) - 1)) :=
      prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity))
        (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S (fun p => (p : ℚ) / ((p : ℚ) - 1))

/-- The mass bound for even numbers whose half is supported on 2 and three odd primes. -/
theorem even_mass3 {u v w : ℕ} (hu : 5 ≤ u) (huv : u < v) (hvw : v < w) (X : Finset ℕ)
    (hx : ∀ t ∈ X, 0 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ {2, u, v, w}) :
    ∑ t ∈ X, (1 / (t : ℚ)) ≤
      (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1)) * ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  let Y := X.image (fun t => t / 2)
  have scale (t : ℕ) (h : t ∈ X) : 2 * (t / 2) = t := Nat.mul_div_cancel' (hx t h).2.1
  have inj : Set.InjOn (fun t : ℕ => t / 2) X := by
    intro s hs t ht eq
    change s / 2 = t / 2 at eq
    have := scale s hs
    have := scale t ht
    omega
  have tot := mass (S := {2, u, v, w}) (X := Y) (fun p hp => by
    simp only [mem_insert, mem_singleton] at hp
    omega) (fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact ⟨by have := scale z hz; have := (hx z hz).1; omega, (hx z hz).2.2⟩)
  have eq : (∑ t ∈ Y, (1 / (t : ℚ))) = 2 * ∑ t ∈ X, (1 / (t : ℚ)) := by
    dsimp only [Y]
    rw [sum_image inj, mul_sum]
    apply sum_congr rfl
    intro t ht
    have et := congrArg (fun k : ℕ => (k : ℚ)) (scale t ht)
    push_cast at et
    rw [← et]
    ring
  rw [eq] at tot
  have n2 : (2 : ℕ) ∉ ({u, v, w} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have nu : u ∉ ({v, w} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have nv : v ∉ ({w} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  rw [prod_insert n2, prod_insert nu, prod_insert nv, prod_singleton] at tot
  have two : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
  rw [two] at tot
  have e : (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1) * ((w : ℚ) / ((w : ℚ) - 1))) =
      (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1)) * ((w : ℚ) / ((w : ℚ) - 1)) := by ring
  rw [e] at tot
  linarith

/-- Removing the factors 1 - 2/t loses at most twice the sum of the 1/t. -/
theorem retained (T : Finset ℕ) (hT : ∀ t ∈ T, 2 < t) :
    1 - 2 * ∑ t ∈ T, (1 / (t : ℚ)) ≤ ∏ t ∈ T, (1 - 2 * (1 / (t : ℚ))) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have gt := hT t (mem_insert_self t T)
    have hq : (2 : ℚ) < t := by exact_mod_cast gt
    have pos : 0 ≤ 1 - 2 * (1 / (t : ℚ)) := by
      rw [mul_one_div]
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
    have ih' := ih fun z hz => hT z (mem_insert_of_mem hz)
    have mul := mul_le_mul_of_nonneg_left ih' pos
    have s : 0 ≤ ∑ z ∈ T, (1 / (z : ℚ)) := sum_nonneg fun z _ => by positivity
    have v : 0 ≤ 1 / (t : ℚ) := by positivity
    rw [sum_insert ht, prod_insert ht]
    nlinarith [mul_nonneg v s]

/-- The certificate: the keys K are listed, G holds the keys that can be terminal shifts, and the
mass of everything outside K is charged at the rate 2/t. -/
theorem certificate3 {u v w : ℕ} (hu : 5 ≤ u) (huv : u < v) (hvw : v < w) (K G X : Finset ℕ)
    (C M : ℚ) (hc : 0 ≤ C)
    (hm : (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1)) * ((w : ℚ) / ((w : ℚ) - 1)) ≤ M)
    (hs : ∀ t ∈ X ∪ K, 0 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ {2, u, v, w})
    (hx : ∀ t ∈ X, 2 < t) (hg : ∀ t ∈ G, 2 < t) (hnear : X ∩ K ⊆ G)
    (numeric : C * ∏ t ∈ G, ((t : ℚ) / ((t : ℚ) - 2)) < 2 * (1 - 2 * (M - ∑ t ∈ K, 1 / (t : ℚ)))) :
    C * ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) < 2 := by
  classical
  let T := X \ K
  have dis : Disjoint T K := disjoint_sdiff_self_left
  have unionEq : T ∪ K = X ∪ K := by
    ext t
    simp [T]
  have mass := (even_mass3 hu huv hvw (X ∪ K) hs).trans hm
  rw [← unionEq, sum_union dis] at mass
  have pos (t : ℕ) (h : 2 < t) : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 2) := by
    have qt : (2 : ℚ) < t := by exact_mod_cast h
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have tpos (t : ℕ) (h : t ∈ T) : 2 < t := hx t (mem_sdiff.mp h).1
  have ret := retained T tpos
  have rpos : 0 < ∏ t ∈ T, (1 - 2 * (1 / (t : ℚ))) :=
    prod_pos fun t ht => by
      have qt : (2 : ℚ) < t := by exact_mod_cast tpos t ht
      rw [mul_one_div]
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr qt)
  have identity : (∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 2))) * ∏ t ∈ T, (1 - 2 * (1 / (t : ℚ))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro t ht
    have qt : (2 : ℚ) < t := by exact_mod_cast tpos t ht
    have h2 : (t : ℚ) - 2 ≠ 0 := by linarith
    have h0 : (t : ℚ) ≠ 0 := by linarith
    field_simp
  have nears := prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => (t : ℚ) / ((t : ℚ) - 2)) hnear
    (fun t ht => zero_le_one.trans (pos t (hg t (hnear ht)))) (fun t ht _ => pos t (hg t ht))
  have split := prod_inter_mul_prod_sdiff X K (fun t : ℕ => (t : ℚ) / ((t : ℚ) - 2))
  generalize (∏ t ∈ T, (1 - 2 * (1 / (t : ℚ)))) = r at ret rpos identity
  have upper : C * (∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2))) * r ≤ C * ∏ t ∈ G, ((t : ℚ) / ((t : ℚ) - 2)) := by
    rw [← split]
    calc C * ((∏ t ∈ X ∩ K, ((t : ℚ) / ((t : ℚ) - 2))) * ∏ t ∈ X \ K, ((t : ℚ) / ((t : ℚ) - 2))) * r
        = C * (∏ t ∈ X ∩ K, ((t : ℚ) / ((t : ℚ) - 2))) *
            ((∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 2))) * r) := by ring
      _ ≤ _ := by
        rw [identity, mul_one]
        exact mul_le_mul_of_nonneg_left nears hc
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right bad rpos.le
  linarith

/-- One row of the certificate: u, v, w are bounded below by U, V, W, and each of b, c, d is
either 1 or the exact prime.  The product runs over the keys that can be terminal shifts: t - 1
is 1 mod 3, is none of b, c, d, has no divisor f with 2 <= f < R, and t is not in the list D of
shifts the caller excludes. -/
theorem row3 {u v w U V W b c d : ℕ} (uPrime : u.Prime) (vPrime : v.Prime) (wPrime : w.Prime)
    (hu : 5 ≤ U) (hv : 5 ≤ V) (hw : 5 ≤ W) (ul : U ≤ u) (vl : V ≤ v) (wl : W ≤ w)
    (uv : u < v) (vw : v < w)
    (bu : b = 1 ∨ b = u) (cv : c = 1 ∨ c = v) (dw : d = 1 ∨ d = w)
    (K D X : Finset ℕ) (R : ℕ)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * b ^ 9 * c ^ 9 * d ^ 9)
    (hx : ∀ t ∈ X, 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ {2, u, v, w} ∧
      (t - 1).Prime ∧ (t - 1) % 3 = 1 ∧ t - 1 ≠ u ∧ t - 1 ≠ v ∧ t - 1 ≠ w)
    (hD : ∀ t ∈ X, t ∉ D)
    (val : 1025 / 1024 * (1 + 1 / (U : ℚ) ^ 2) * (1 + 1 / (V : ℚ) ^ 2) * (1 + 1 / (W : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ D ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * ((U : ℚ) / ((U : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) * ((W : ℚ) / ((W : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ)))) :
    1025 / 1024 * (1 + 1 / (u : ℚ) ^ 2) * (1 + 1 / (v : ℚ) ^ 2) * (1 + 1 / (w : ℚ) ^ 2) *
      ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) < 2 := by
  classical
  have monotoneG {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
      (n : ℚ) / ((n : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
    have mpos : (1 : ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    have npos : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
    have le : (m : ℚ) ≤ n := by exact_mod_cast hmn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have gpos {m : ℕ} (hm : 5 ≤ m) : (0 : ℚ) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
    have le : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_nonneg (by positivity) (by linarith)
  have fpos (m : ℕ) : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) ^ 2 := by positivity
  have monotoneF {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
      (1 : ℚ) + 1 / (n : ℚ) ^ 2 ≤ 1 + 1 / (m : ℚ) ^ 2 := by
    have mp : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have le : (m : ℚ) ≤ n := by exact_mod_cast hmn
    have h := one_div_le_one_div_of_le (sq_pos_of_pos mp) (pow_le_pow_left₀ mp.le le 2)
    linarith
  have c0 : (0 : ℚ) ≤ 1025 / 1024 := by norm_num
  have cc : 1025 / 1024 * (1 + 1 / (u : ℚ) ^ 2) * (1 + 1 / (v : ℚ) ^ 2) * (1 + 1 / (w : ℚ) ^ 2) ≤
      1025 / 1024 * (1 + 1 / (U : ℚ) ^ 2) * (1 + 1 / (V : ℚ) ^ 2) * (1 + 1 / (W : ℚ) ^ 2) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (monotoneF hu ul) c0) (monotoneF hv vl)
      (fpos v) (mul_nonneg c0 (fpos U))) (monotoneF hw wl) (fpos w)
      (mul_nonneg (mul_nonneg c0 (fpos U)) (fpos V))
  have gg : (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1)) * ((w : ℚ) / ((w : ℚ) - 1)) ≤
      (U : ℚ) / ((U : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) * ((W : ℚ) / ((W : ℚ) - 1)) :=
    mul_le_mul (mul_le_mul (monotoneG hu ul) (monotoneG hv vl) (gpos (by omega)) (gpos hu))
      (monotoneG hw wl) (gpos (by omega)) (mul_nonneg (gpos hu) (gpos hv))
  have bound := certificate3 (u := u) (v := v) (w := w) (by omega) uv vw K
    (K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ D ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1)) X
    (1025 / 1024 * (1 + 1 / (U : ℚ) ^ 2) * (1 + 1 / (V : ℚ) ^ 2) * (1 + 1 / (W : ℚ) ^ 2))
    ((U : ℚ) / ((U : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) * ((W : ℚ) / ((W : ℚ) - 1)))
    (mul_nonneg (mul_nonneg (mul_nonneg c0 (fpos U)) (fpos V)) (fpos W)) gg
    (fun t ht => by
      rcases mem_union.mp ht with h | h
      · obtain ⟨gt, even, sub, _⟩ := hx t h
        exact ⟨by omega, even, sub⟩
      · obtain ⟨gt, even, dv⟩ := checkK t h
        refine ⟨gt, even, ?_⟩
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors hr
        have rd := (Nat.dvd_of_mem_primeFactors hr).trans dv
        rcases pr.dvd_mul.mp rd with h | h
        · rcases pr.dvd_mul.mp h with h | h
          · rcases pr.dvd_mul.mp h with h | h
            · have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
              simp [this]
            · have hh := pr.dvd_of_dvd_pow h
              rcases bu with e | e
              · exact False.elim (pr.not_dvd_one (e ▸ hh))
              · have := (Nat.prime_dvd_prime_iff_eq pr uPrime).mp (e ▸ hh)
                simp [this]
          · have hh := pr.dvd_of_dvd_pow h
            rcases cv with e | e
            · exact False.elim (pr.not_dvd_one (e ▸ hh))
            · have := (Nat.prime_dvd_prime_iff_eq pr vPrime).mp (e ▸ hh)
              simp [this]
        · have hh := pr.dvd_of_dvd_pow h
          rcases dw with e | e
          · exact False.elim (pr.not_dvd_one (e ▸ hh))
          · have := (Nat.prime_dvd_prime_iff_eq pr wPrime).mp (e ▸ hh)
            simp [this])
    (fun t ht => (hx t ht).1)
    (fun t ht => by
      have := (mem_filter.mp ht).2.2.1
      omega)
    (fun t ht => by
      obtain ⟨mem, km⟩ := mem_inter.mp ht
      obtain ⟨gt, _, _, pr, md, nu, nv, nw⟩ := hx t mem
      have p2 := pr.two_le
      refine mem_filter.mpr ⟨km, md, p2, hD t mem, by rcases bu with e | e <;> omega,
        by rcases cv with e | e <;> omega, by rcases dw with e | e <;> omega, ?_⟩
      intro f _ hf2 hft hdv
      rcases (Nat.dvd_prime pr).mp hdv with h1 | h1 <;> omega)
    val
  have xp : 0 ≤ ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) := prod_nonneg fun t ht => by
    have gt : (2 : ℚ) < t := by exact_mod_cast (hx t ht).1
    exact div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right cc xp).trans_lt bound

set_option maxRecDepth 100000 in
theorem cert_a : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 64, 128, 256, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 1 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 23 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 38, 64, 76, 128, 152, 256, 304, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 19 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 64, 68, 128, 136, 256, 272, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1719 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 38, 64, 68, 76, 128, 136, 152, 256, 272, 304, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b13 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 52, 64, 104, 128, 208, 256, 338, 416, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1317 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 34, 52, 64, 68, 104, 128, 136, 208, 256, 272, 338, 416, 442, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1319 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 38, 52, 64, 76, 104, 128, 152, 208, 256, 304, 338, 416, 494, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b11 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 44, 64, 88, 128, 176, 242, 256, 352, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1113 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 26, 32, 44, 52, 64, 88, 104, 128, 176, 208, 242, 256, 286, 338, 352, 416, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 13 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1117 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 34, 44, 64, 68, 88, 128, 136, 176, 242, 256, 272, 352, 374, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c1119 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 38, 44, 64, 76, 88, 128, 152, 176, 242, 256, 304, 352, 418, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_b7 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 28, 32, 56, 64, 98, 112, 128, 196, 224, 256, 392, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c711 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 22, 28, 32, 44, 56, 64, 88, 98, 112, 128, 154, 176, 196, 224, 242, 256, 308, 352, 392, 448, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 11 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_c713 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 26, 28, 32, 52, 56, 64, 98, 104, 112, 128, 182, 196, 208, 224, 256, 338, 364, 392, 416, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 13 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_s5 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 100, 128, 160, 200, 250, 256, 320, 400, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_7 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 40, 50, 56, 64, 70, 80, 98, 100, 112, 128, 140, 160, 196, 200, 224, 250, 256, 280, 320, 350, 392, 400, 448, 490, 500, 512, 560, 640, 686, 700, 784, 800, 896, 980, 1000, 1024, 1120, 1250, 1280, 1372, 1400, 1568, 1600, 1750, 1792, 1960, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((20 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((20 : ℕ) : ℚ) / (((20 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_7_11 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 22, 28, 32, 40, 44, 50, 56, 64, 70, 80, 88, 98, 100, 110, 112, 128, 140, 154, 160, 176, 196, 200, 220, 224, 242, 250, 256, 280, 308, 320, 350, 352, 392, 400, 440, 448, 484, 490, 500, 512, 550, 560, 616, 640, 686, 700, 704, 770, 784, 800, 880, 896, 968, 980, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 11 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 11 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_7_13 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 26, 28, 32, 40, 50, 52, 56, 64, 70, 80, 98, 100, 104, 112, 128, 130, 140, 160, 182, 196, 200, 208, 224, 250, 256, 260, 280, 320, 338, 350, 364, 392, 400, 416, 448, 490, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 13 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 13 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_7_17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 34, 40, 50, 56, 64, 68, 70, 80, 98, 100, 112, 128, 136, 140, 160, 170, 196, 200, 224, 238, 250, 256, 272, 280, 320, 340, 350, 392, 400, 448, 476, 490, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_7_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 38, 40, 50, 56, 64, 70, 76, 80, 98, 100, 112, 128, 140, 152, 160, 190, 196, 200, 224, 250, 256, 266, 280, 304, 320, 350, 380, 392, 400, 448, 490, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_11 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 128, 160, 176, 200, 220, 242, 250, 256, 320, 352, 400, 440, 484, 500, 512, 550, 640, 704, 800, 880, 968, 1000, 1024, 1100, 1210, 1250, 1280, 1408, 1600, 1760, 1936, 2000, 2048, 2200, 2420, 2500, 2560, 2662, 2750, 2816, 3200, 3520, 3872, 4000, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((82 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((82 : ℕ) : ℚ) / (((82 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_13 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 26, 32, 40, 44, 50, 52, 64, 80, 88, 100, 104, 110, 128, 130, 160, 176, 200, 208, 220, 242, 250, 256, 260, 286, 320, 338, 352, 400, 416, 440, 484, 500, 512, 520, 550, 572, 640, 650, 676, 704, 800, 832, 880, 968, 1000, 1024, 1040, 1100, 1144, 1210, 1250, 1280, 1300, 1352, 1408, 1430, 1600, 1664, 1690, 1760, 1936, 2000, 2048, 2080, 2200, 2288, 2420, 2500, 2560, 2600, 2662, 2704, 2750, 2816, 2860, 3146, 3200, 3250, 3328, 3380, 3520, 3718, 3872, 4000, 4096, 4160, 4394, 4400, 4576, 4840, 5000, 5120, 5200, 5324, 5408, 5500, 5632, 5720, 6050, 6250, 6292, 6400, 6500, 6656, 6760, 7040, 7150, 7436, 7744, 8000, 8192, 8320, 8450, 8788, 8800, 9152, 9680, 10000, 10240, 10400, 10648, 10816, 11000, 11264, 11440, 12100, 12500, 12584, 12800, 13000, 13310, 13312, 13520, 13750, 14080, 14300, 14872, 15488, 15730, 16000, 16250, 16384, 16640, 16900, 17576, 17600, 18304, 18590, 19360, 20000, 20480, 20800, 21296, 21632, 21970, 22000, 22528, 22880, 24200, 25000, 25168, 25600, 26000, 26620, 26624, 27040, 27500, 28160, 28600, 29282, 29744, 30250, 30976, 31250, 31460, 32000, 32500, 32768, 33280, 33800, 34606, 35152, 35200, 35750, 36608, 37180, 38720, 40000, 40898, 40960, 41600, 42250, 42592, 43264, 43940, 44000, 45056, 45760, 48334, 48400, 50000, 50336, 51200, 52000, 53240, 53248, 54080, 55000, 56320, 57122, 57200, 58564, 59488, 60500, 61952, 62500, 62920, 64000, 65000, 65536, 66550, 66560, 67600, 68750, 69212, 70304, 70400, 71500, 73216, 74360, 77440, 78650, 80000, 81250, 81796, 81920, 83200, 84500, 85184, 86528, 87880, 88000, 90112, 91520, 92950, 96668, 96800, 100000, 100672, 102400, 104000, 106480, 106496, 108160, 109850, 110000, 112640, 114244, 114400, 117128, 118976, 121000, 123904, 125000, 125840, 128000, 130000, 131072, 133100, 133120, 135200, 137500, 138424, 140608, 140800, 143000, 146410, 146432, 148720, 151250, 154880, 156250, 157300, 160000, 162500, 163592, 163840, 166400, 169000, 170368, 173030, 173056, 175760, 176000, 178750, 180224, 183040, 185900, 193336, 193600, 200000, 201344, 204490, 204800, 208000, 211250, 212960, 212992, 216320, 219700, 220000, 225280, 228488, 228800, 234256, 237952, 241670, 242000, 247808, 250000, 251680, 256000, 260000, 262144} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 13 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 13 ∧ ∀ f ∈ Finset.range 514, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x8 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({8} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x20 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({20} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x32 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({32} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x44 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({44} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x68 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048, 2176, 2200, 2312, 2420, 2500, 2560, 2662, 2720, 2750, 2816, 2890, 2992, 3200, 3400, 3520, 3740, 3872, 4000, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({68} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x80 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048, 2176, 2200, 2312, 2420, 2500, 2560, 2662, 2720, 2750, 2816, 2890, 2992, 3200, 3400, 3520, 3740, 3872, 4000, 4096, 4114, 4250, 4352, 4400, 4624, 4840, 5000, 5120, 5324, 5440, 5500, 5632, 5780, 5984, 6050, 6250, 6358, 6400, 6800, 7040, 7480, 7744, 8000, 8192, 8228, 8500, 8704, 8800, 9248, 9350, 9680, 9826, 10000, 10240, 10648, 10880, 11000, 11264, 11560, 11968, 12100, 12500, 12716, 12800, 13310, 13600, 13750, 14080, 14450, 14960, 15488, 16000, 16384} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({80} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 130, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x110 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048, 2176, 2200, 2312, 2420, 2500, 2560, 2662, 2720, 2750, 2816, 2890, 2992, 3200, 3400, 3520, 3740, 3872, 4000, 4096, 4114, 4250, 4352, 4400, 4624, 4840, 5000, 5120, 5324, 5440, 5500, 5632, 5780, 5984, 6050, 6250, 6358, 6400, 6800, 7040, 7480, 7744, 8000, 8192, 8228, 8500, 8704, 8800, 9248, 9350, 9680, 9826, 10000, 10240, 10648, 10880, 11000, 11264, 11560, 11968, 12100, 12500, 12716, 12800, 13310, 13600, 13750, 14080, 14450, 14960, 15488, 16000, 16384, 16456, 17000, 17408, 17600, 18496, 18700, 19360, 19652, 20000, 20480, 20570, 21250, 21296, 21760, 22000, 22528, 23120, 23936, 24200, 25000, 25432, 25600, 26620, 27200, 27500, 28160, 28900, 29282, 29920, 30250, 30976, 31250, 31790, 32000, 32768, 32912, 34000, 34816, 35200, 36992, 37400, 38720, 39304, 40000, 40960, 41140, 42500, 42592, 43520, 44000, 45056, 45254, 46240, 46750, 47872, 48400, 49130, 50000, 50864, 51200, 53240, 54400, 55000, 56320, 57800, 58564, 59840, 60500, 61952, 62500, 63580, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({110} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_x128 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048, 2176, 2200, 2312, 2420, 2500, 2560, 2662, 2720, 2750, 2816, 2890, 2992, 3200, 3400, 3520, 3740, 3872, 4000, 4096, 4114, 4250, 4352, 4400, 4624, 4840, 5000, 5120, 5324, 5440, 5500, 5632, 5780, 5984, 6050, 6250, 6358, 6400, 6800, 7040, 7480, 7744, 8000, 8192, 8228, 8500, 8704, 8800, 9248, 9350, 9680, 9826, 10000, 10240, 10648, 10880, 11000, 11264, 11560, 11968, 12100, 12500, 12716, 12800, 13310, 13600, 13750, 14080, 14450, 14960, 15488, 16000, 16384, 16456, 17000, 17408, 17600, 18496, 18700, 19360, 19652, 20000, 20480, 20570, 21250, 21296, 21760, 22000, 22528, 23120, 23936, 24200, 25000, 25432, 25600, 26620, 27200, 27500, 28160, 28900, 29282, 29920, 30250, 30976, 31250, 31790, 32000, 32768, 32912, 34000, 34816, 35200, 36992, 37400, 38720, 39304, 40000, 40960, 41140, 42500, 42592, 43520, 44000, 45056, 45254, 46240, 46750, 47872, 48400, 49130, 50000, 50864, 51200, 53240, 54400, 55000, 56320, 57800, 58564, 59840, 60500, 61952, 62500, 63580, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ ({128} : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 38, 40, 44, 50, 64, 76, 80, 88, 100, 110, 128, 152, 160, 176, 190, 200, 220, 242, 250, 256, 304, 320, 352, 380, 400, 418, 440, 484, 500, 512, 550, 608, 640, 704, 722, 760, 800, 836, 880, 950, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 46, 50, 64, 80, 88, 92, 100, 110, 128, 160, 176, 184, 200, 220, 230, 242, 250, 256, 320, 352, 368, 400, 440, 460, 484, 500, 506, 512, 550, 640, 704, 736, 800, 880, 920, 968, 1000, 1012, 1024, 1058, 1100, 1150, 1210, 1250, 1280, 1408, 1472, 1600, 1760, 1840, 1936, 2000, 2024, 2048, 2116, 2200, 2300, 2420, 2500, 2530, 2560, 2662, 2750, 2816, 2944, 3200, 3520, 3680, 3872, 4000, 4048, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 58, 64, 80, 88, 100, 110, 116, 128, 160, 176, 200, 220, 232, 242, 250, 256, 290, 320, 352, 400, 440, 464, 484, 500, 512, 550, 580, 638, 640, 704, 800, 880, 928, 968, 1000, 1024, 1100, 1160, 1210, 1250, 1276, 1280, 1408, 1450, 1600, 1682, 1760, 1856, 1936, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 62, 64, 80, 88, 100, 110, 124, 128, 160, 176, 200, 220, 242, 248, 250, 256, 310, 320, 352, 400, 440, 484, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 74, 80, 88, 100, 110, 128, 148, 160, 176, 200, 220, 242, 250, 256, 296, 320, 352, 370, 400, 440, 484, 500, 512, 550, 592, 640, 704, 740, 800, 814, 880, 968, 1000, 1024, 1100, 1184, 1210, 1250, 1280, 1408, 1480, 1600, 1628, 1760, 1850, 1936, 2000, 2048, 2200, 2368, 2420, 2500, 2560, 2662, 2738, 2750, 2816, 2960, 3200, 3256, 3520, 3700, 3872, 4000, 4070, 4096, 4400, 4736, 4840, 5000, 5120, 5324, 5476, 5500, 5632, 5920, 6050, 6250, 6400, 6512, 7040, 7400, 7744, 8000, 8140, 8192, 8800, 8954, 9250, 9472, 9680, 10000, 10240, 10648, 10952, 11000, 11264, 11840, 12100, 12500, 12800, 13024, 13310, 13690, 13750, 14080, 14800, 15488, 16000, 16280, 16384} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 130, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 82, 88, 100, 110, 128, 160, 164, 176, 200, 220, 242, 250, 256, 320, 328, 352, 400, 410, 440, 484, 500, 512, 550, 640, 656, 704, 800, 820, 880, 902, 968, 1000, 1024, 1100, 1210, 1250, 1280, 1312, 1408, 1600, 1640, 1760, 1804, 1936, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 41 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 41 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 86, 88, 100, 110, 128, 160, 172, 176, 200, 220, 242, 250, 256, 320, 344, 352, 400, 430, 440, 484, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 94, 100, 110, 128, 160, 176, 188, 200, 220, 242, 250, 256, 320, 352, 376, 400, 440, 470, 484, 500, 512, 550, 640, 704, 752, 800, 880, 940, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 47 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 47 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 106, 110, 128, 160, 176, 200, 212, 220, 242, 250, 256, 320, 352, 400, 424, 440, 484, 500, 512, 530, 550, 640, 704, 800, 848, 880, 968, 1000, 1024, 1060, 1100, 1166, 1210, 1250, 1280, 1408, 1600, 1696, 1760, 1936, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 53 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 53 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 118, 128, 160, 176, 200, 220, 236, 242, 250, 256, 320, 352, 400, 440, 472, 484, 500, 512, 550, 590, 640, 704, 800, 880, 944, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 59 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 59 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 122, 128, 160, 176, 200, 220, 242, 244, 250, 256, 320, 352, 400, 440, 484, 488, 500, 512, 550, 610, 640, 704, 800, 880, 968, 976, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 61 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((61 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 61 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_67 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 128, 134, 160, 176, 200, 220, 242, 250, 256, 268, 320, 352, 400, 440, 484, 500, 512, 536, 550, 640, 670, 704, 800, 880, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 67 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((67 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 67 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_71 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 128, 142, 160, 176, 200, 220, 242, 250, 256, 284, 320, 352, 400, 440, 484, 500, 512, 550, 568, 640, 704, 710, 800, 880, 968, 1000, 1024, 1100, 1136, 1210, 1250, 1280, 1408, 1420, 1562, 1600, 1760, 1936, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 71 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((71 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 71 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((71 : ℕ) : ℚ) / (((71 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_73 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 128, 146, 160, 176, 200, 220, 242, 250, 256, 292, 320, 352, 400, 440, 484, 500, 512, 550, 584, 640, 704, 730, 800, 880, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 73 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((73 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 73 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((73 : ℕ) : ℚ) / (((73 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_11_79 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 40, 44, 50, 64, 80, 88, 100, 110, 128, 158, 160, 176, 200, 220, 242, 250, 256, 316, 320, 352, 400, 440, 484, 500, 512, 550, 632, 640, 704, 790, 800, 880, 968, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 79 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((79 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 79 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((79 : ℕ) : ℚ) / (((79 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_13 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 100, 104, 128, 130, 160, 200, 208, 250, 256, 260, 320, 338, 400, 416, 500, 512, 520, 640, 650, 676, 800, 832, 1000, 1024, 1040, 1250, 1280, 1300, 1352, 1600, 1664, 1690, 2000, 2048, 2080, 2500, 2560, 2600, 2704, 3200, 3250, 3328, 3380, 4000, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((33 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((33 : ℕ) : ℚ) / (((33 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_13_17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 100, 104, 128, 130, 136, 160, 170, 200, 208, 250, 256, 260, 272, 320, 338, 340, 400, 416, 442, 500, 512, 520, 544, 578, 640, 650, 676, 680, 800, 832, 850, 884, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_13_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 38, 40, 50, 52, 64, 76, 80, 100, 104, 128, 130, 152, 160, 190, 200, 208, 250, 256, 260, 304, 320, 338, 380, 400, 416, 494, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_13_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 46, 50, 52, 64, 80, 92, 100, 104, 128, 130, 160, 184, 200, 208, 230, 250, 256, 260, 320, 338, 368, 400, 416, 460, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_13_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 58, 64, 80, 100, 104, 116, 128, 130, 160, 200, 208, 232, 250, 256, 260, 290, 320, 338, 400, 416, 464, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_13_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 62, 64, 80, 100, 104, 124, 128, 130, 160, 200, 208, 248, 250, 256, 260, 310, 320, 338, 400, 416, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 128, 136, 160, 170, 200, 250, 256, 272, 320, 340, 400, 500, 512, 544, 578, 640, 680, 800, 850, 1000, 1024, 1088, 1156, 1250, 1280, 1360, 1600, 1700, 2000, 2048, 2176, 2312, 2500, 2560, 2720, 2890, 3200, 3400, 4000, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((38 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((38 : ℕ) : ℚ) / (((38 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_17_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 38, 40, 50, 64, 68, 76, 80, 100, 128, 136, 152, 160, 170, 190, 200, 250, 256, 272, 304, 320, 340, 380, 400, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_17_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 64, 68, 80, 92, 100, 128, 136, 160, 170, 184, 200, 230, 250, 256, 272, 320, 340, 368, 400, 460, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_17_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 58, 64, 68, 80, 100, 116, 128, 136, 160, 170, 200, 232, 250, 256, 272, 290, 320, 340, 400, 464, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_17_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 62, 64, 68, 80, 100, 124, 128, 136, 160, 170, 200, 248, 250, 256, 272, 310, 320, 340, 400, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_e5_17_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 100, 128, 136, 148, 160, 170, 200, 250, 256, 272, 296, 320, 340, 370, 400, 500, 512, 544, 578, 592, 640, 680, 740, 800, 850, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 50, 64, 76, 80, 100, 128, 152, 160, 190, 200, 250, 256, 304, 320, 380, 400, 500, 512, 608, 640, 722, 760, 800, 950, 1000, 1024, 1216, 1250, 1280, 1444, 1520, 1600, 1900, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((21 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((21 : ℕ) : ℚ) / (((21 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 80, 92, 100, 128, 160, 184, 200, 230, 250, 256, 320, 368, 400, 460, 500, 512, 640, 736, 800, 920, 1000, 1024, 1058, 1150, 1250, 1280, 1472, 1600, 1840, 2000, 2048, 2116, 2300, 2500, 2560, 2944, 3200, 3680, 4000, 4096} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((28 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 66, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((28 : ℕ) : ℚ) / (((28 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 64, 80, 100, 116, 128, 160, 200, 232, 250, 256, 290, 320, 400, 464, 500, 512, 580, 640, 800, 928, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((30 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((30 : ℕ) : ℚ) / (((30 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 62, 64, 80, 100, 124, 128, 160, 200, 248, 250, 256, 310, 320, 400, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((32 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((32 : ℕ) : ℚ) / (((32 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 100, 128, 148, 160, 200, 250, 256, 296, 320, 370, 400, 500, 512, 592, 640, 740, 800, 1000, 1024} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((38 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 34, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((38 : ℕ) : ℚ) / (((38 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 82, 100, 128, 160, 164, 200, 250, 256, 320, 328, 400, 410, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((42 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) * (((42 : ℕ) : ℚ) / (((42 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 86, 100, 128, 160, 172, 200, 250, 256, 320, 344, 400, 430, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((44 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) * (((44 : ℕ) : ℚ) / (((44 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_p5_47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 94, 100, 128, 160, 188, 200, 250, 256, 320, 376, 400, 470, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((48 : ℕ) : ℚ) ^ 2) *
      ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t ∉ (∅ : Finset ℕ) ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) * (((48 : ℕ) : ℚ) / (((48 : ℕ) : ℚ) - 1)) -
        ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Every set of three repeated primes passes one of the rows, except 5, 11, 17 when each of
7, 19, 31, 43, 67, 79, 109, 127 divides n. -/
theorem all_triples {n u v w : ℕ} (up : u.Prime) (vp : v.Prime) (wp : w.Prime) (hu5 : 5 ≤ u)
    (hex : ¬ (u = 5 ∧ v = 11 ∧ w = 17 ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n ∧ 79 ∣ n ∧ 109 ∣ n ∧ 127 ∣ n))
    (uv : u < v) (vw : v < w) (X : Finset ℕ)
    (hx : ∀ t ∈ X, 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ {2, u, v, w} ∧
      (t - 1).Prime ∧ (t - 1) % 3 = 1 ∧ t - 1 ≠ u ∧ t - 1 ≠ v ∧ t - 1 ≠ w)
    (hdv : ∀ t ∈ X, (t - 1) ∣ n) :
    1025 / 1024 * (1 + 1 / (u : ℚ) ^ 2) * (1 + 1 / (v : ℚ) ^ 2) * (1 + 1 / (w : ℚ) ^ 2) *
      ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) < 2 := by
  have small83 : ∀ x : ℕ, x.Prime → 6 ≤ x → x < 83 →
      x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 19 ∨ x = 23 ∨ x = 29 ∨ x = 31 ∨ x = 37 ∨ x = 41 ∨ x = 43 ∨ x = 47 ∨ x = 53 ∨ x = 59 ∨ x = 61 ∨ x = 67 ∨ x = 71 ∨ x = 73 ∨ x = 79 := by
    intro x hxp h6 h83
    interval_cases x <;> first
      | omega
      | exact absurd hxp (by norm_num)
  have small : ∀ x : ℕ, x.Prime → 7 ≤ x → x < 29 →
      x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 19 ∨ x = 23 := by
    intro x hxp h7 h29
    interval_cases x <;> first
      | omega
      | exact absurd hxp (by norm_num)
  have lift : ∀ x lo hi : ℕ, x.Prime → 7 ≤ lo → lo < x → hi ≤ 29 →
      (∀ y : ℕ, y = 7 ∨ y = 11 ∨ y = 13 ∨ y = 17 ∨ y = 19 ∨ y = 23 → lo < y → hi ≤ y) → hi ≤ x := by
    intro x lo hi hxp hlo hlt hhi hall
    by_contra hcon
    exact hcon (hall x (small x hxp (by omega) (by omega)) hlt)
  by_cases h0 : 29 ≤ u
  · exact row3 (U := 29) (V := 29) (W := 29) (b := 1) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_a _ rfl).1 hx (fun t _ => by simp) (cert_a _ rfl).2
  by_cases h5 : u = 5
  · subst h5
    by_cases hv : 53 ≤ v
    · exact row3 (U := 5) (V := 53) (W := 53) (b := 5) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_s5 _ rfl).1 hx (fun t _ => by simp) (cert_s5 _ rfl).2
    · rcases small83 v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases hw : 20 ≤ w
        · exact row3 (U := 5) (V := 7) (W := 20) (b := 5) (c := 7) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_p5_7 _ rfl).1 hx (fun t _ => by simp) (cert_p5_7 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · exact row3 (U := 5) (V := 7) (W := 11) (b := 5) (c := 7) (d := 11) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_7_11 _ rfl).1 hx (fun t _ => by simp) (cert_e5_7_11 _ rfl).2
          · exact row3 (U := 5) (V := 7) (W := 13) (b := 5) (c := 7) (d := 13) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_7_13 _ rfl).1 hx (fun t _ => by simp) (cert_e5_7_13 _ rfl).2
          · exact row3 (U := 5) (V := 7) (W := 17) (b := 5) (c := 7) (d := 17) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_7_17 _ rfl).1 hx (fun t _ => by simp) (cert_e5_7_17 _ rfl).2
          · exact row3 (U := 5) (V := 7) (W := 19) (b := 5) (c := 7) (d := 19) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_7_19 _ rfl).1 hx (fun t _ => by simp) (cert_e5_7_19 _ rfl).2
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 82 ≤ w
        · exact row3 (U := 5) (V := 11) (W := 82) (b := 5) (c := 11) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 66 (cert_p5_11 _ rfl).1 hx (fun t _ => by simp) (cert_p5_11 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact row3 (U := 5) (V := 11) (W := 13) (b := 5) (c := 11) (d := 13) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 514 (cert_e5_11_13 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_13 _ rfl).2
          · by_cases q7 : 7 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({8} : Finset ℕ) X 24 (cert_x8 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q7 hd) (cert_x8 _ rfl).2
            by_cases q19 : 19 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({20} : Finset ℕ) X 24 (cert_x20 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q19 hd) (cert_x20 _ rfl).2
            by_cases q31 : 31 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({32} : Finset ℕ) X 34 (cert_x32 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q31 hd) (cert_x32 _ rfl).2
            by_cases q43 : 43 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({44} : Finset ℕ) X 47 (cert_x44 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q43 hd) (cert_x44 _ rfl).2
            by_cases q67 : 67 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({68} : Finset ℕ) X 66 (cert_x68 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q67 hd) (cert_x68 _ rfl).2
            by_cases q79 : 79 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({80} : Finset ℕ) X 130 (cert_x80 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q79 hd) (cert_x80 _ rfl).2
            by_cases q109 : 109 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({110} : Finset ℕ) X 258 (cert_x110 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q109 hd) (cert_x110 _ rfl).2
            by_cases q127 : 127 ∣ n
            swap
            · exact row3 (U := 5) (V := 11) (W := 17) (b := 5) (c := 11) (d := 17) up vp wp (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl uv vw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) _ ({128} : Finset ℕ) X 258 (cert_x128 _ rfl).1 hx (fun t ht h => by rw [Finset.mem_singleton] at h; have hd := hdv t ht; rw [h] at hd; exact q127 hd) (cert_x128 _ rfl).2
            exact absurd ⟨rfl, rfl, rfl, q7, q19, q31, q43, q67, q79, q109, q127⟩ hex
          · exact row3 (U := 5) (V := 11) (W := 19) (b := 5) (c := 11) (d := 19) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_19 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_19 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 23) (b := 5) (c := 11) (d := 23) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 66 (cert_e5_11_23 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_23 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 29) (b := 5) (c := 11) (d := 29) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_e5_11_29 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_29 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 31) (b := 5) (c := 11) (d := 31) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_11_31 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_31 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 37) (b := 5) (c := 11) (d := 37) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 130 (cert_e5_11_37 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_37 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 41) (b := 5) (c := 11) (d := 41) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_e5_11_41 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_41 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 43) (b := 5) (c := 11) (d := 43) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_11_43 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_43 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 47) (b := 5) (c := 11) (d := 47) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_47 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_47 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 53) (b := 5) (c := 11) (d := 53) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_e5_11_53 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_53 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 59) (b := 5) (c := 11) (d := 59) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_59 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_59 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 61) (b := 5) (c := 11) (d := 61) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_61 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_61 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 67) (b := 5) (c := 11) (d := 67) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_67 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_67 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 71) (b := 5) (c := 11) (d := 71) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_e5_11_71 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_71 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 73) (b := 5) (c := 11) (d := 73) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_73 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_73 _ rfl).2
          · exact row3 (U := 5) (V := 11) (W := 79) (b := 5) (c := 11) (d := 79) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_11_79 _ rfl).1 hx (fun t _ => by simp) (cert_e5_11_79 _ rfl).2
      · by_cases hw : 33 ≤ w
        · exact row3 (U := 5) (V := 13) (W := 33) (b := 5) (c := 13) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 66 (cert_p5_13 _ rfl).1 hx (fun t _ => by simp) (cert_p5_13 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · exact row3 (U := 5) (V := 13) (W := 17) (b := 5) (c := 13) (d := 17) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_13_17 _ rfl).1 hx (fun t _ => by simp) (cert_e5_13_17 _ rfl).2
          · exact row3 (U := 5) (V := 13) (W := 19) (b := 5) (c := 13) (d := 19) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_13_19 _ rfl).1 hx (fun t _ => by simp) (cert_e5_13_19 _ rfl).2
          · exact row3 (U := 5) (V := 13) (W := 23) (b := 5) (c := 13) (d := 23) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_13_23 _ rfl).1 hx (fun t _ => by simp) (cert_e5_13_23 _ rfl).2
          · exact row3 (U := 5) (V := 13) (W := 29) (b := 5) (c := 13) (d := 29) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_13_29 _ rfl).1 hx (fun t _ => by simp) (cert_e5_13_29 _ rfl).2
          · exact row3 (U := 5) (V := 13) (W := 31) (b := 5) (c := 13) (d := 31) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_13_31 _ rfl).1 hx (fun t _ => by simp) (cert_e5_13_31 _ rfl).2
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 38 ≤ w
        · exact row3 (U := 5) (V := 17) (W := 38) (b := 5) (c := 17) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 66 (cert_p5_17 _ rfl).1 hx (fun t _ => by simp) (cert_p5_17 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · exact row3 (U := 5) (V := 17) (W := 19) (b := 5) (c := 17) (d := 19) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_17_19 _ rfl).1 hx (fun t _ => by simp) (cert_e5_17_19 _ rfl).2
          · exact row3 (U := 5) (V := 17) (W := 23) (b := 5) (c := 17) (d := 23) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_17_23 _ rfl).1 hx (fun t _ => by simp) (cert_e5_17_23 _ rfl).2
          · exact row3 (U := 5) (V := 17) (W := 29) (b := 5) (c := 17) (d := 29) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_17_29 _ rfl).1 hx (fun t _ => by simp) (cert_e5_17_29 _ rfl).2
          · exact row3 (U := 5) (V := 17) (W := 31) (b := 5) (c := 17) (d := 31) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_e5_17_31 _ rfl).1 hx (fun t _ => by simp) (cert_e5_17_31 _ rfl).2
          · exact row3 (U := 5) (V := 17) (W := 37) (b := 5) (c := 17) (d := 37) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_e5_17_37 _ rfl).1 hx (fun t _ => by simp) (cert_e5_17_37 _ rfl).2
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 21 ≤ w
        · exact row3 (U := 5) (V := 19) (W := 21) (b := 5) (c := 19) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 47 (cert_p5_19 _ rfl).1 hx (fun t _ => by simp) (cert_p5_19 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 28 ≤ w
        · exact row3 (U := 5) (V := 23) (W := 28) (b := 5) (c := 23) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 66 (cert_p5_23 _ rfl).1 hx (fun t _ => by simp) (cert_p5_23 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 30 ≤ w
        · exact row3 (U := 5) (V := 29) (W := 30) (b := 5) (c := 29) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_p5_29 _ rfl).1 hx (fun t _ => by simp) (cert_p5_29 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 32 ≤ w
        · exact row3 (U := 5) (V := 31) (W := 32) (b := 5) (c := 31) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_p5_31 _ rfl).1 hx (fun t _ => by simp) (cert_p5_31 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 38 ≤ w
        · exact row3 (U := 5) (V := 37) (W := 38) (b := 5) (c := 37) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 34 (cert_p5_37 _ rfl).1 hx (fun t _ => by simp) (cert_p5_37 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 42 ≤ w
        · exact row3 (U := 5) (V := 41) (W := 42) (b := 5) (c := 41) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_p5_41 _ rfl).1 hx (fun t _ => by simp) (cert_p5_41 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 44 ≤ w
        · exact row3 (U := 5) (V := 43) (W := 44) (b := 5) (c := 43) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_p5_43 _ rfl).1 hx (fun t _ => by simp) (cert_p5_43 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · by_cases hw : 48 ≤ w
        · exact row3 (U := 5) (V := 47) (W := 48) (b := 5) (c := 47) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_p5_47 _ rfl).1 hx (fun t _ => by simp) (cert_p5_47 _ rfl).2
        · rcases small83 w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  have hu7 : 7 ≤ u := by
    by_contra hlt
    have h6 : u = 6 := by omega
    rw [h6] at up
    exact absurd up (by norm_num)
  rcases small u up hu7 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · -- u = 7
    by_cases hv : 17 ≤ v
    · exact row3 (U := 7) (V := 17) (W := 17) (b := 7) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b7 _ rfl).1 hx (fun t _ => by simp) (cert_b7 _ rfl).2
    · rcases small v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · have hW : 13 ≤ w := lift w 11 13 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 7) (V := 11) (W := 13) (b := 7) (c := 11) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c711 _ rfl).1 hx (fun t _ => by simp) (cert_c711 _ rfl).2
      · have hW : 17 ≤ w := lift w 13 17 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 7) (V := 13) (W := 17) (b := 7) (c := 13) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c713 _ rfl).1 hx (fun t _ => by simp) (cert_c713 _ rfl).2
      · omega
      · omega
      · omega
  · -- u = 11
    by_cases hv : 23 ≤ v
    · exact row3 (U := 11) (V := 23) (W := 23) (b := 11) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b11 _ rfl).1 hx (fun t _ => by simp) (cert_b11 _ rfl).2
    · rcases small v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · have hW : 17 ≤ w := lift w 13 17 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 11) (V := 13) (W := 17) (b := 11) (c := 13) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1113 _ rfl).1 hx (fun t _ => by simp) (cert_c1113 _ rfl).2
      · have hW : 19 ≤ w := lift w 17 19 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 11) (V := 17) (W := 19) (b := 11) (c := 17) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1117 _ rfl).1 hx (fun t _ => by simp) (cert_c1117 _ rfl).2
      · have hW : 23 ≤ w := lift w 19 23 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 11) (V := 19) (W := 23) (b := 11) (c := 19) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1119 _ rfl).1 hx (fun t _ => by simp) (cert_c1119 _ rfl).2
      · omega
  · -- u = 13
    by_cases hv : 23 ≤ v
    · exact row3 (U := 13) (V := 23) (W := 23) (b := 13) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b13 _ rfl).1 hx (fun t _ => by simp) (cert_b13 _ rfl).2
    · rcases small v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · have hW : 19 ≤ w := lift w 17 19 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 13) (V := 17) (W := 19) (b := 13) (c := 17) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1317 _ rfl).1 hx (fun t _ => by simp) (cert_c1317 _ rfl).2
      · have hW : 23 ≤ w := lift w 19 23 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 13) (V := 19) (W := 23) (b := 13) (c := 19) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1319 _ rfl).1 hx (fun t _ => by simp) (cert_c1319 _ rfl).2
      · omega
  · -- u = 17
    by_cases hv : 23 ≤ v
    · exact row3 (U := 17) (V := 23) (W := 23) (b := 17) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b17 _ rfl).1 hx (fun t _ => by simp) (cert_b17 _ rfl).2
    · rcases small v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · have hW : 23 ≤ w := lift w 19 23 wp (by omega) vw (by omega) (by omega)
        exact row3 (U := 17) (V := 19) (W := 23) (b := 17) (c := 19) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_c1719 _ rfl).1 hx (fun t _ => by simp) (cert_c1719 _ rfl).2
      · omega
  · -- u = 19
    have hV : 23 ≤ v := lift v 19 23 vp (by omega) uv (by omega) (by omega)
    exact row3 (U := 19) (V := 23) (W := 23) (b := 19) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b19 _ rfl).1 hx (fun t _ => by simp) (cert_b19 _ rfl).2
  · -- u = 23
    have hV : 29 ≤ v := lift v 23 29 vp (by omega) uv (by omega) (by omega)
    exact row3 (U := 23) (V := 29) (W := 29) (b := 23) (c := 1) (d := 1) up vp wp (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) uv vw (by omega) (by omega) (by omega) _ (∅ : Finset ℕ) X 24 (cert_b23 _ rfl).1 hx (fun t _ => by simp) (cert_b23 _ rfl).2

/-- Three repeated odd primes, 3 not dividing n: the exponent of 2 is at most 9, unless the three
primes are 5, 11, 17 and each of 7, 19, 31, 43, 67, 79, 109, 127 divides n. -/
theorem ternary_bound {n u v w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (uv : u < v) (vw : v < w)
    (hex : ¬ (u = 5 ∧ v = 11 ∧ w = 17 ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n ∧ 79 ∣ n ∧ 109 ∣ n ∧ 127 ∣ n))
    (hS : ∀ z, z ∈ ({u, v, w} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) :
    padicValNat 2 n ≤ 9 := by
  classical
  let S : Finset ℕ := {u, v, w}
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let a := n.factorization 2
  have um : u ∈ S := by simp [S]
  have vm : v ∈ S := by simp [S]
  have wm : w ∈ S := by simp [S]
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr, h2, sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨pr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩⟩
  have up := (source u um).1
  have vp := (source v vm).1
  have wp := (source w wm).1
  have hu : 5 ≤ u := by
    have u3 : u ≠ 3 := fun e =>
      h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf u um)))
    have := (source u um).2.1
    have := up.two_le
    have := up.eq_two_or_odd
    omega
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (nr : r ∉ S) : n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S) = S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨zpf r h, h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2 ^ a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), z ^ n.factorization z) * (∏ p ∈ P, p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ p ∈ S, p ^ n.factorization p) : c ∈ S := by
    obtain ⟨r, hr, dv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow dv)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h), ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s := S) (f := fun p => p ^ n.factorization p)
    fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpβ (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le, le_rfl⟩
  obtain ⟨L, sub, term, bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p + 1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ {2, u, v, w} ∧
      (t - 1).Prime ∧ (t - 1) % 3 = 1 ∧ t - 1 ≠ u ∧ t - 1 ≠ v ∧ t - 1 ≠ w := by
    obtain ⟨p, pl, rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn, ep, pow_one, add_comm 1 p] at dv
    have prime3 : ¬ 3 ∣ p := fun dd => h3 (dd.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬ 3 ∣ p + 1 := fun dd =>
      h3 ((Nat.prime_three.dvd_mul.mp (dd.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p + 1 := by omega
    refine ⟨by omega, ev, ?_, pr.1, by omega, fun eq => no (eq ▸ um), fun eq => no (eq ▸ vm),
      fun eq => no (eq ▸ wm)⟩
    intro r hr
    by_cases e : r = 2
    · simp [e]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have xdv (t : ℕ) (ht : t ∈ X) : (t - 1) ∣ n := by
    obtain ⟨p, pl, rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (sub pl)).1)
  have num := all_triples up vp wp hu hex uv vw X xin xdv
  have same : ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by
      change p + 1 = q + 1 at eq
      omega)]
    apply prod_congr rfl
    intro p _
    dsimp [beta]
    push_cast
    ring_nf
  rw [same] at num
  have power (z : ℕ) (hz : z ∈ S) :
      (1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    obtain ⟨pr, _, sq⟩ := source z hz
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1 : ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0 : ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
    rw [add_div, div_self (pow_pos zp _).ne']
    linarith
  have nuS : u ∉ ({v, w} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have nvS : v ∉ ({w} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  have ratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) ≤
      (1 + 1 / (u : ℚ) ^ 2) * ((1 + 1 / (v : ℚ) ^ 2) * (1 + 1 / (w : ℚ) ^ 2)) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := prod_le_prod (fun p _ => by positivity) power
         _ = _ := by
          change ∏ p ∈ ({u, v, w} : Finset ℕ), (1 + 1 / (p : ℚ) ^ 2) = _
          rw [prod_insert nuS, prod_insert nvS, prod_singleton]
  have b2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have e : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 10) e
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2 : ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  linarith [bound, bd]

/-- The mass bound for even numbers whose half is supported on 2 and a set S of odd primes. -/
theorem even_mass_gen (S X : Finset ℕ) (hS : ∀ z ∈ S, 3 ≤ z)
    (hx : ∀ t ∈ X, 0 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ insert 2 S) :
    ∑ t ∈ X, (1 / (t : ℚ)) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) := by
  classical
  let Y := X.image (fun t => t / 2)
  have scale (t : ℕ) (h : t ∈ X) : 2 * (t / 2) = t := Nat.mul_div_cancel' (hx t h).2.1
  have inj : Set.InjOn (fun t : ℕ => t / 2) X := by
    intro s hs t ht eq
    change s / 2 = t / 2 at eq
    have := scale s hs
    have := scale t ht
    omega
  have tot := mass (S := insert 2 S) (X := Y) (fun p hp => by
    rcases mem_insert.mp hp with h | h
    · omega
    · have := hS p h
      omega) (fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact ⟨by have := scale z hz; have := (hx z hz).1; omega, (hx z hz).2.2⟩)
  have eq : (∑ t ∈ Y, (1 / (t : ℚ))) = 2 * ∑ t ∈ X, (1 / (t : ℚ)) := by
    dsimp only [Y]
    rw [sum_image inj, mul_sum]
    apply sum_congr rfl
    intro t ht
    have et := congrArg (fun k : ℕ => (k : ℚ)) (scale t ht)
    push_cast at et
    rw [← et]
    ring
  rw [eq] at tot
  have n2 : (2 : ℕ) ∉ S := fun h => by
    have := hS 2 h
    omega
  rw [prod_insert n2] at tot
  have two : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
  rw [two] at tot
  linarith

/-- The numbers that are 2 mod 3 carry at most two thirds of the mass: doubling them gives
numbers that are 1 mod 3, of the same kind, with half the reciprocal sum. -/
theorem even_mass_two_thirds (S X : Finset ℕ) (hS : ∀ z ∈ S, 3 ≤ z)
    (hx : ∀ t ∈ X, 0 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ insert 2 S ∧ t % 3 = 2) :
    ∑ t ∈ X, (1 / (t : ℚ)) ≤ 2 / 3 * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) := by
  classical
  let Y := X.image (fun t => 2 * t)
  have dis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro t ht hty
    obtain ⟨s, hs, hst⟩ := mem_image.mp hty
    have h1 := (hx s hs).2.2.2
    have h2 := (hx t ht).2.2.2
    omega
  have tot := even_mass_gen S (X ∪ Y) hS (fun t ht => by
    rcases mem_union.mp ht with h | h
    · exact ⟨(hx t h).1, (hx t h).2.1, (hx t h).2.2.1⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      obtain ⟨s0, s2, ssub, -⟩ := hx s hs
      refine ⟨by omega, dvd_mul_right 2 s, ?_⟩
      rw [Nat.mul_div_cancel_left s (by norm_num : 0 < 2)]
      intro r hr
      have hr' := Nat.mem_primeFactors.mp hr
      have e : s = 2 * (s / 2) := (Nat.mul_div_cancel' s2).symm
      have hd : r ∣ 2 * (s / 2) := e ▸ hr'.2.1
      rcases (hr'.1.dvd_mul).mp hd with h2 | h2
      · have e2 := (Nat.prime_dvd_prime_iff_eq hr'.1 Nat.prime_two).mp h2
        simp [e2]
      · exact ssub (Nat.mem_primeFactors.mpr ⟨hr'.1, h2, by omega⟩))
  rw [sum_union dis] at tot
  have img : ∑ t ∈ Y, (1 / (t : ℚ)) = (1 / 2) * ∑ t ∈ X, (1 / (t : ℚ)) := by
    dsimp only [Y]
    rw [sum_image (fun a _ b _ h => by
      change 2 * a = 2 * b at h
      omega), mul_sum]
    apply sum_congr rfl
    intro t ht
    have tpos : (0 : ℚ) < t := by exact_mod_cast (hx t ht).1
    push_cast
    field_simp
  rw [img] at tot
  linarith

/-- The certificate for an arbitrary mass bound M on the keys and terminal shifts together. -/
theorem certificate_gen (K G X : Finset ℕ) (C M : ℚ) (hc : 0 ≤ C)
    (hmass : ∑ t ∈ X ∪ K, (1 / (t : ℚ)) ≤ M)
    (hx : ∀ t ∈ X, 2 < t) (hg : ∀ t ∈ G, 2 < t) (hnear : X ∩ K ⊆ G)
    (numeric : C * ∏ t ∈ G, ((t : ℚ) / ((t : ℚ) - 2)) < 2 * (1 - 2 * (M - ∑ t ∈ K, 1 / (t : ℚ)))) :
    C * ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) < 2 := by
  classical
  let T := X \ K
  have dis : Disjoint T K := disjoint_sdiff_self_left
  have unionEq : T ∪ K = X ∪ K := by
    ext t
    simp [T]
  have mass := hmass
  rw [← unionEq, sum_union dis] at mass
  have pos (t : ℕ) (h : 2 < t) : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 2) := by
    have qt : (2 : ℚ) < t := by exact_mod_cast h
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have tpos (t : ℕ) (h : t ∈ T) : 2 < t := hx t (mem_sdiff.mp h).1
  have ret := retained T tpos
  have rpos : 0 < ∏ t ∈ T, (1 - 2 * (1 / (t : ℚ))) :=
    prod_pos fun t ht => by
      have qt : (2 : ℚ) < t := by exact_mod_cast tpos t ht
      rw [mul_one_div]
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr qt)
  have identity : (∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 2))) * ∏ t ∈ T, (1 - 2 * (1 / (t : ℚ))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro t ht
    have qt : (2 : ℚ) < t := by exact_mod_cast tpos t ht
    have h2 : (t : ℚ) - 2 ≠ 0 := by linarith
    have h0 : (t : ℚ) ≠ 0 := by linarith
    field_simp
  have nears := prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => (t : ℚ) / ((t : ℚ) - 2)) hnear
    (fun t ht => zero_le_one.trans (pos t (hg t (hnear ht)))) (fun t ht _ => pos t (hg t ht))
  have split := prod_inter_mul_prod_sdiff X K (fun t : ℕ => (t : ℚ) / ((t : ℚ) - 2))
  generalize (∏ t ∈ T, (1 - 2 * (1 / (t : ℚ)))) = r at ret rpos identity
  have upper : C * (∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2))) * r ≤ C * ∏ t ∈ G, ((t : ℚ) / ((t : ℚ) - 2)) := by
    rw [← split]
    calc C * ((∏ t ∈ X ∩ K, ((t : ℚ) / ((t : ℚ) - 2))) * ∏ t ∈ X \ K, ((t : ℚ) / ((t : ℚ) - 2))) * r
        = C * (∏ t ∈ X ∩ K, ((t : ℚ) / ((t : ℚ) - 2))) *
            ((∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 2))) * r) := by ring
      _ ≤ _ := by
        rw [identity, mul_one]
        exact mul_le_mul_of_nonneg_left nears hc
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right bad rpos.le
  linarith

/-- For primes at least 5, the product of 1 + 1/z^2 exceeds 1 by at most a fifth of what the
product of z/(z - 1) does. -/
theorem coeff_le (S : Finset ℕ) (hS : ∀ z ∈ S, 5 ≤ z) :
    ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) ≤ 1 + (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) - 1) / 5 ∧
    1 ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    obtain ⟨ih1, ih2⟩ := ih fun y hy => hS y (mem_insert_of_mem hy)
    have z5 : (5 : ℚ) ≤ z := by exact_mod_cast hS z (mem_insert_self z S)
    have hQ0 : 0 ≤ ∏ y ∈ S, (1 + 1 / (y : ℚ) ^ 2) := prod_nonneg fun y _ => by positivity
    have hx : (z : ℚ) / ((z : ℚ) - 1) = 1 + 1 / ((z : ℚ) - 1) := by
      have h1 : (z : ℚ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hx0 : 0 ≤ 1 / ((z : ℚ) - 1) := by
      have h1 : 0 < (z : ℚ) - 1 := by linarith
      positivity
    have ha : 1 / (z : ℚ) ^ 2 ≤ 1 / ((z : ℚ) - 1) / 5 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    rw [prod_insert hz, prod_insert hz, hx]
    generalize (∏ y ∈ S, ((y : ℚ) / ((y : ℚ) - 1))) = P at ih1 ih2 ⊢
    generalize (∏ y ∈ S, (1 + 1 / (y : ℚ) ^ 2)) = Q at ih1 hQ0 ⊢
    generalize 1 / ((z : ℚ) - 1) = x at hx0 ha ⊢
    generalize 1 / (z : ℚ) ^ 2 = a at ha ⊢
    have h1 := mul_nonneg (sub_nonneg.mpr ha) hQ0
    have h2 := mul_nonneg (by linarith : (0 : ℚ) ≤ 1 + x / 5) (sub_nonneg.mpr ih1)
    have h3 := mul_nonneg hx0 (sub_nonneg.mpr ih2)
    constructor
    · nlinarith
    · nlinarith

theorem pow_keys : ∀ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ),
    0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 12 ∧ t % 3 = 2 ∧
      (2 < t → t = 8 ∨ t = 32 ∨ t ∈ ({128, 512, 2048, 8192} : Finset ℕ)) := by decide +kernel

theorem pow_numeric : (1025 / 1024 : ℚ) * (31 / 30) *
    ∏ t ∈ ({8, 32, 128, 512, 2048, 8192} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 2)) <
    2 * (1 - 2 * (2 / 3 * (7 / 6) -
      ∑ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ), 1 / (t : ℚ))) := by
  decide +kernel

theorem pow_numeric7 : (1025 / 1024 : ℚ) * (53 / 50) *
    ∏ t ∈ ({32, 128, 512, 2048, 8192} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 2)) <
    2 * (1 - 2 * (2 / 3 * (13 / 10) -
      ∑ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ), 1 / (t : ℚ))) := by
  decide +kernel

theorem pow_numeric31 : (1025 / 1024 : ℚ) * (26 / 25) *
    ∏ t ∈ ({8, 128, 512, 2048, 8192} : Finset ℕ), ((t : ℚ) / ((t : ℚ) - 2)) <
    2 * (1 - 2 * (2 / 3 * (6 / 5) -
      ∑ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ), 1 / (t : ℚ))) := by
  decide +kernel

/-- The certificate with keys the powers of 2 that are 2 mod 3, for any set S of repeated odd
primes: Mb bounds the product of z / (z - 1), Cb the product of 1 + 1/z^2, and G holds the keys
that can be terminal shifts.  Terminal shifts are 2 mod 3, so their mass is at most 2/3 of Mb. -/
theorem mass_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (G : Finset ℕ) (Mb Cb : ℚ)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ Mb)
    (hC : 1 + (Mb - 1) / 5 ≤ Cb)
    (hG : ∀ t ∈ G, 2 < t)
    (hkeys : ∀ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ),
      2 < t → (t - 1) % 3 = 1 → (t - 1) ∣ n → ¬ (t - 1) ^ 2 ∣ n → t ∈ G)
    (numeric : 1025 / 1024 * Cb * ∏ t ∈ G, ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (2 / 3 * Mb - ∑ t ∈ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ), 1 / (t : ℚ)))) :
    padicValNat 2 n ≤ 9 := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let a := n.factorization 2
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr, h2, sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨pr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩⟩
  have z5 (z : ℕ) (hz : z ∈ S) : 5 ≤ z := by
    have z3 : z ≠ 3 := fun e =>
      h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf z hz)))
    have := (source z hz).2.1
    have := (source z hz).1.two_le
    have := (source z hz).1.eq_two_or_odd
    omega
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (nr : r ∉ S) : n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S) = S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨zpf r h, h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2 ^ a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), z ^ n.factorization z) * (∏ p ∈ P, p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ p ∈ S, p ^ n.factorization p) : c ∈ S := by
    obtain ⟨r, hr, dv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow dv)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h), ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s := S) (f := fun p => p ^ n.factorization p)
    fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpβ (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le, le_rfl⟩
  obtain ⟨L, sub, term, bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p + 1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ insert 2 S ∧
      (t - 1) % 3 = 1 ∧ (t - 1) ∣ n ∧ ¬ (t - 1) ^ 2 ∣ n := by
    obtain ⟨p, pl, rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn, ep, pow_one, add_comm 1 p] at dv
    have prime3 : ¬ 3 ∣ p := fun dd => h3 (dd.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬ 3 ∣ p + 1 := fun dd =>
      h3 ((Nat.prime_three.dvd_mul.mp (dd.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p + 1 := by omega
    refine ⟨by omega, ev, ?_, by omega, Nat.dvd_of_mem_primeFactors pf,
      fun sq => no ((hS p).mpr ⟨pr.1, pr.2, sq⟩)⟩
    intro r hr
    by_cases e : r = 2
    · simp [e]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have hmass : ∑ t ∈ X ∪ ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ),
      (1 / (t : ℚ)) ≤ 2 / 3 * Mb :=
    (even_mass_two_thirds S _ (fun z hz => by have := z5 z hz; omega) (fun t ht => by
      rcases mem_union.mp ht with h | h
      · exact ⟨by have := (xin t h).1; omega, (xin t h).2.1, (xin t h).2.2.1, by
          have g2 := (xin t h).1
          have m3 := (xin t h).2.2.2.1
          omega⟩
      · obtain ⟨k0, k2, kd, km, -⟩ := pow_keys t h
        refine ⟨k0, k2, (Nat.primeFactors_mono kd (by norm_num)).trans ?_, km⟩
        rw [Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
        exact singleton_subset_iff.mpr (mem_insert_self 2 S))).trans
      (mul_le_mul_of_nonneg_left hM (by norm_num))
  have c1 := (coeff_le S z5).1
  have c2 := (coeff_le S z5).2
  have num := certificate_gen ({2, 8, 32, 128, 512, 2048, 8192} : Finset ℕ)
    G X (1025 / 1024 * Cb) (2 / 3 * Mb) (mul_nonneg (by norm_num) (by linarith)) hmass
    (fun t ht => (xin t ht).1) hG
    (fun t ht => hkeys t (mem_inter.mp ht).2 (xin t (mem_inter.mp ht).1).1
      (xin t (mem_inter.mp ht).1).2.2.2.1 (xin t (mem_inter.mp ht).1).2.2.2.2.1
      (xin t (mem_inter.mp ht).1).2.2.2.2.2) numeric
  have same : ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by
      change p + 1 = q + 1 at eq
      omega)]
    apply prod_congr rfl
    intro p _
    dsimp [beta]
    push_cast
    ring_nf
  rw [same] at num
  have power (z : ℕ) (hz : z ∈ S) :
      (1 + (z : ℚ) ^ n.factorization z) / (z : ℚ) ^ n.factorization z ≤ 1 + 1 / (z : ℚ) ^ 2 := by
    obtain ⟨pr, _, sq⟩ := source z hz
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1 : ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0 : ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
    rw [add_div, div_self (pow_pos zp _).ne']
    linarith
  have ratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) ≤ Cb := by
    push_cast
    rw [← Finset.prod_div_distrib]
    calc _ ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := prod_le_prod (fun p _ => by positivity) power
         _ ≤ Cb := by linarith
  have b2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have e : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 10) e
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2 : ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  linarith [bound, bd]

/-- Any number of repeated odd primes, 3 not dividing n: if the product of z / (z - 1) over the
repeated odd primes is at most 7/6, the exponent of 2 is at most 9. -/
theorem mass_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 7 / 6) :
    padicValNat 2 n ≤ 9 :=
  mass_core hn h3 S hS ({8, 32, 128, 512, 2048, 8192} : Finset ℕ) (7 / 6) (31 / 30) hM (by norm_num)
    (by decide) (fun t ht h2 hm _ _ => by
      rcases (pow_keys t ht).2.2.2.2 h2 with h | h | h
      · rw [h]
        decide
      · rw [h]
        decide
      · exact mem_insert_of_mem (mem_insert_of_mem h)) pow_numeric

/-- The same when 7 is not a simple prime of n (7 does not divide n, or 49 does): the product of
z / (z - 1) may be as large as 13/10. -/
theorem mass_bound7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h7 : 7 ∣ n → 7 ^ 2 ∣ n)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 13 / 10) :
    padicValNat 2 n ≤ 9 :=
  mass_core hn h3 S hS ({32, 128, 512, 2048, 8192} : Finset ℕ) (13 / 10) (53 / 50) hM (by norm_num)
    (by decide) (fun t ht h2 hm hd hsq => by
      rcases (pow_keys t ht).2.2.2.2 h2 with h | h | h
      · rw [h] at hd hsq
        exact absurd (h7 hd) hsq
      · rw [h]
        decide
      · exact mem_insert_of_mem h) pow_numeric7

/-- The same when 31 is not a simple prime of n: the product of z / (z - 1) may be as large
as 6/5. -/
theorem mass_bound31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h31 : 31 ∣ n → 31 ^ 2 ∣ n)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 6 / 5) :
    padicValNat 2 n ≤ 9 :=
  mass_core hn h3 S hS ({8, 128, 512, 2048, 8192} : Finset ℕ) (6 / 5) (26 / 25) hM (by norm_num)
    (by decide) (fun t ht h2 hm hd hsq => by
      rcases (pow_keys t ht).2.2.2.2 h2 with h | h | h
      · rw [h]
        decide
      · rw [h] at hd hsq
        exact absurd (h31 hd) hsq
      · exact mem_insert_of_mem h) pow_numeric31

/-- A certificate row for a set S of repeated odd primes of any size.  Mb bounds the product of
z / (z - 1) over S and Cb the product of (1 + z^e) / z^e over S; each of b, c, d, e is 1 or an
element of S;
the keys K are supported on 2, b, c, d, e.  The product runs over the keys that can be terminal
shifts: t - 1 is 1 mod 3, is none of b, c, d, e, and has no divisor f with 2 <= f < R. -/
theorem row_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (K : Finset ℕ) (R b c d e : ℕ) (Mb Cb : ℚ)
    (hb : b = 1 ∨ b ∈ S) (hc : c = 1 ∨ c ∈ S) (hd : d = 1 ∨ d ∈ S) (he : e = 1 ∨ e ∈ S)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ Mb)
    (hC : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) ≤ Cb)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * b ^ 9 * c ^ 9 * d ^ 9 * e ^ 9)
    (val : 1025 / 1024 * Cb * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ t - 1 ≠ e ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (Mb - ∑ t ∈ K, 1 / (t : ℚ)))) :
    padicValNat 2 n ≤ 9 := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let a := n.factorization 2
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr, h2, sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨pr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩⟩
  have z5 (z : ℕ) (hz : z ∈ S) : 5 ≤ z := by
    have z3 : z ≠ 3 := fun e =>
      h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf z hz)))
    have := (source z hz).2.1
    have := (source z hz).1.two_le
    have := (source z hz).1.eq_two_or_odd
    omega
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (nr : r ∉ S) : n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S) = S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨zpf r h, h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2 ^ a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), z ^ n.factorization z) * (∏ p ∈ P, p) at E
  rw [actual] at E
  have hK (q : ℕ) (hq : q.Prime) (hdv : q ∣ ∏ p ∈ S, p ^ n.factorization p) : q ∈ S := by
    obtain ⟨r, hr, dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdv
    exact ((Nat.prime_dvd_prime_iff_eq hq (source r hr).1).mp (hq.dvd_of_dvd_pow dv)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h), ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s := S) (f := fun p => p ^ n.factorization p)
    fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpβ (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le, le_rfl⟩
  obtain ⟨L, sub, term, bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p + 1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ insert 2 S ∧
      (t - 1).Prime ∧ (t - 1) % 3 = 1 ∧ t - 1 ∉ S := by
    obtain ⟨p, pl, rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn, ep, pow_one, add_comm 1 p] at dv
    have prime3 : ¬ 3 ∣ p := fun dd => h3 (dd.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬ 3 ∣ p + 1 := fun dd =>
      h3 ((Nat.prime_three.dvd_mul.mp (dd.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p + 1 := by omega
    refine ⟨by omega, ev, ?_, pr.1, by omega, no⟩
    intro r hr
    by_cases e2 : r = 2
    · simp [e2]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e2
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have hmass : ∑ t ∈ X ∪ K, (1 / (t : ℚ)) ≤ Mb :=
    (even_mass_gen S _ (fun z hz => by have := z5 z hz; omega) (fun t ht => by
      rcases mem_union.mp ht with h | h
      · exact ⟨by have := (xin t h).1; omega, (xin t h).2.1, (xin t h).2.2.1⟩
      · obtain ⟨k0, k2, kd⟩ := checkK t h
        refine ⟨k0, k2, ?_⟩
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors hr
        have rd := (Nat.dvd_of_mem_primeFactors hr).trans kd
        have slot : ∀ y : ℕ, (y = 1 ∨ y ∈ S) → r ∣ y ^ 9 → r ∈ insert 2 S := by
          intro y hy hdv
          have hh := pr.dvd_of_dvd_pow hdv
          rcases hy with e1 | e1
          · rw [e1] at hh
            exact False.elim (pr.not_dvd_one hh)
          · have e2 := (Nat.prime_dvd_prime_iff_eq pr (source y e1).1).mp hh
            rw [e2]
            exact mem_insert_of_mem e1
        rcases pr.dvd_mul.mp rd with h | h
        · rcases pr.dvd_mul.mp h with h | h
          · rcases pr.dvd_mul.mp h with h | h
            · rcases pr.dvd_mul.mp h with h | h
              · have e2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
                simp [e2]
              · exact slot b hb h
            · exact slot c hc h
          · exact slot d hd h
        · exact slot e he h)).trans hM
  have num := certificate_gen K (K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ t - 1 ≠ e ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1))
    X (1025 / 1024 * Cb) Mb
    (mul_nonneg (by norm_num) (le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC)) hmass
    (fun t ht => (xin t ht).1)
    (fun t ht => by
      have := (mem_filter.mp ht).2.2.1
      omega)
    (fun t ht => by
      obtain ⟨mem, km⟩ := mem_inter.mp ht
      obtain ⟨gt, _, _, pr, md, ns⟩ := xin t mem
      have p2 := pr.two_le
      have slot : ∀ y : ℕ, (y = 1 ∨ y ∈ S) → t - 1 ≠ y := by
        intro y hy e1
        rcases hy with e2 | e2
        · omega
        · rw [e1] at ns
          exact ns e2
      refine mem_filter.mpr ⟨km, md, p2, slot b hb, slot c hc, slot d hd, slot e he, ?_⟩
      intro f _ hf2 hft hdv
      rcases (Nat.dvd_prime pr).mp hdv with h1 | h1 <;> omega) val
  have same : ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by
      change p + 1 = q + 1 at eq
      omega)]
    apply prod_congr rfl
    intro p _
    dsimp [beta]
    push_cast
    ring_nf
  rw [same] at num
  have ratio := hC
  have b2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have e1 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 10) e1
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2 : ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  linarith [bound, bd]

/-- The same row with any number of exact primes: Ex is a set of repeated primes, the keys K are
supported on 2 and Ex, and the product runs over the keys t with t - 1 equal to 1 mod 3, outside
Ex,
and without a divisor f, 2 <= f < R. -/
theorem row_coreE {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (K Ex : Finset ℕ) (R : ℕ) (Mb Cb : ℚ) (hE : Ex ⊆ S)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ Mb)
    (hC : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) ≤ Cb)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * (∏ z ∈ Ex, z) ^ 9)
    (val : 1025 / 1024 * Cb * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ∉ Ex ∧
        ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (Mb - ∑ t ∈ K, 1 / (t : ℚ)))) :
    padicValNat 2 n ≤ 9 := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p ∉ S)
  let a := n.factorization 2
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr, h2, sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨pr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq, hn.2.ne'⟩⟩
  have z5 (z : ℕ) (hz : z ∈ S) : 5 ≤ z := by
    have z3 : z ≠ 3 := fun e =>
      h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf z hz)))
    have := (source z hz).2.1
    have := (source z hz).1.two_le
    have := (source z hz).1.eq_two_or_odd
    omega
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (nr : r ∉ S) : n.factorization r = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S) = S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨zpf r h, h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2 ^ a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * (∏ z ∈ T.filter (fun r => r ∈ S), z ^ n.factorization z) * (∏ p ∈ P, p) at E
  rw [actual] at E
  have hK (q : ℕ) (hq : q.Prime) (hdv : q ∣ ∏ p ∈ S, p ^ n.factorization p) : q ∈ S := by
    obtain ⟨r, hr, dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdv
    exact ((Nat.prime_dvd_prime_iff_eq hq (source r hr).1).mp (hq.dvd_of_dvd_pow dv)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h), ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s := S) (f := fun p => p ^ n.factorization p)
    fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpβ (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le, le_rfl⟩
  obtain ⟨L, sub, term, bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p + 1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t / 2).primeFactors ⊆ insert 2 S ∧
      (t - 1).Prime ∧ (t - 1) % 3 = 1 ∧ t - 1 ∉ S := by
    obtain ⟨p, pl, rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn, ep, pow_one, add_comm 1 p] at dv
    have prime3 : ¬ 3 ∣ p := fun dd => h3 (dd.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬ 3 ∣ p + 1 := fun dd =>
      h3 ((Nat.prime_three.dvd_mul.mp (dd.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p + 1 := by omega
    refine ⟨by omega, ev, ?_, pr.1, by omega, no⟩
    intro r hr
    by_cases e2 : r = 2
    · simp [e2]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e2
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have hmass : ∑ t ∈ X ∪ K, (1 / (t : ℚ)) ≤ Mb :=
    (even_mass_gen S _ (fun z hz => by have := z5 z hz; omega) (fun t ht => by
      rcases mem_union.mp ht with h | h
      · exact ⟨by have := (xin t h).1; omega, (xin t h).2.1, (xin t h).2.2.1⟩
      · obtain ⟨k0, k2, kd⟩ := checkK t h
        refine ⟨k0, k2, ?_⟩
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors hr
        have rd := (Nat.dvd_of_mem_primeFactors hr).trans kd
        rcases pr.dvd_mul.mp rd with h | h
        · have e2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
          simp [e2]
        · obtain ⟨y, hy, hdy⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp (pr.dvd_of_dvd_pow h)
          have e2 := (Nat.prime_dvd_prime_iff_eq pr (source y (hE hy)).1).mp hdy
          rw [e2]
          exact mem_insert_of_mem (hE hy))).trans hM
  have num := certificate_gen K (K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ∉ Ex ∧
        ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1))
    X (1025 / 1024 * Cb) Mb
    (mul_nonneg (by norm_num) (le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC)) hmass
    (fun t ht => (xin t ht).1)
    (fun t ht => by
      have := (mem_filter.mp ht).2.2.1
      omega)
    (fun t ht => by
      obtain ⟨mem, km⟩ := mem_inter.mp ht
      obtain ⟨gt, _, _, pr, md, ns⟩ := xin t mem
      have p2 := pr.two_le
      refine mem_filter.mpr ⟨km, md, p2, fun hmem => ns (hE hmem), ?_⟩
      intro f _ hf2 hft hdv
      rcases (Nat.dvd_prime pr).mp hdv with h1 | h1 <;> omega) val
  have same : ∏ t ∈ X, ((t : ℚ) / ((t : ℚ) - 2)) = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by
      change p + 1 = q + 1 at eq
      omega)]
    apply prod_congr rfl
    intro p _
    dsimp [beta]
    push_cast
    ring_nf
  rw [same] at num
  have ratio := hC
  have b2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have e1 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 10) e1
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2 : ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  linarith [bound, bd]

/-- (1 + p^e) / p^e is at most 1 + 1 / p^k when k <= e. -/
theorem power_le (p : ℚ) (e k : ℕ) (hp : 1 ≤ p) (hk : k ≤ e) :
    (1 + p ^ e) / p ^ e ≤ 1 + 1 / p ^ k := by
  have zp : (0 : ℚ) < p := by linarith
  have h := one_div_le_one_div_of_le (pow_pos zp k) (pow_le_pow_right₀ hp hk)
  rw [add_div, div_self (pow_pos zp _).ne']
  linarith

/-- The same row with the coefficient bounded through the squares of the repeated primes. -/
theorem row_gen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (K : Finset ℕ) (R b c d e : ℕ) (Mb Cb : ℚ)
    (hb : b = 1 ∨ b ∈ S) (hc : c = 1 ∨ c ∈ S) (hd : d = 1 ∨ d ∈ S) (he : e = 1 ∨ e ∈ S)
    (hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ Mb)
    (hC : ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) ≤ Cb)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * b ^ 9 * c ^ 9 * d ^ 9 * e ^ 9)
    (val : 1025 / 1024 * Cb * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ t - 1 ≠ e ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (Mb - ∑ t ∈ K, 1 / (t : ℚ)))) :
    padicValNat 2 n ≤ 9 := by
  refine row_core hn h3 S hS K R b c d e Mb Cb hb hc hd he hM ?_ checkK val
  push_cast
  rw [← Finset.prod_div_distrib]
  refine le_trans (prod_le_prod (fun p _ => by positivity) fun z hz => ?_) hC
  obtain ⟨pr, _, sq⟩ := (hS z).mp hz
  exact power_le (z : ℚ) _ 2 (by exact_mod_cast pr.one_lt.le)
    ((pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq)

/-- A set of four natural numbers, listed in increasing order. -/
theorem sorted4 (S : Finset ℕ) (h : S.card = 4) :
    ∃ u v w x : ℕ, u < v ∧ v < w ∧ w < x ∧ S = {u, v, w, x} := by
  classical
  refine ⟨S.orderEmbOfFin h 0, S.orderEmbOfFin h 1, S.orderEmbOfFin h 2, S.orderEmbOfFin h 3,
    (S.orderEmbOfFin h).strictMono (by decide), (S.orderEmbOfFin h).strictMono (by decide),
    (S.orderEmbOfFin h).strictMono (by decide), ?_⟩
  ext z
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    have hr : z ∈ Set.range (S.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i, rfl⟩ := hr
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S h _

/-- One row for four repeated primes u < v < w < x: lower bounds U, V, W, Y, and each of
b, c, d, e is either 1 or the exact prime. -/
theorem row4 {n u v w x U V W Y b c d e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ z, z ∈ ({u, v, w, x} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (uv : u < v) (vw : v < w) (wx : w < x)
    (hu : 5 ≤ U) (hv : 5 ≤ V) (hw : 5 ≤ W) (hy : 5 ≤ Y)
    (ul : U ≤ u) (vl : V ≤ v) (wl : W ≤ w) (xl : Y ≤ x)
    (bu : b = 1 ∨ b = u) (cv : c = 1 ∨ c = v) (dw : d = 1 ∨ d = w) (ex : e = 1 ∨ e = x)
    (K : Finset ℕ) (R : ℕ)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * b ^ 9 * c ^ 9 * d ^ 9 * e ^ 9)
    (val : 1025 / 1024 * ((1 + 1 / (U : ℚ) ^ 2) * (1 + 1 / (V : ℚ) ^ 2) * (1 + 1 / (W : ℚ) ^ 2) *
        (1 + 1 / (Y : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ b ∧
        t - 1 ≠ c ∧ t - 1 ≠ d ∧ t - 1 ≠ e ∧ ∀ f ∈ Finset.range R, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * ((U : ℚ) / ((U : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) * ((W : ℚ) / ((W : ℚ) - 1)) *
        ((Y : ℚ) / ((Y : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ)))) :
    padicValNat 2 n ≤ 9 := by
  classical
  have monotoneG {m k : ℕ} (hm : 5 ≤ m) (hmk : m ≤ k) :
      (k : ℚ) / ((k : ℚ) - 1) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
    have mpos : (1 : ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    have npos : (1 : ℚ) < k := by exact_mod_cast (by omega : 1 < k)
    have le : (m : ℚ) ≤ k := by exact_mod_cast hmk
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have gpos {m : ℕ} (hm : 5 ≤ m) : (0 : ℚ) ≤ (m : ℚ) / ((m : ℚ) - 1) := by
    have le : (1 : ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_nonneg (by positivity) (by linarith)
  have fpos (m : ℕ) : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) ^ 2 := by positivity
  have monotoneF {m k : ℕ} (hm : 5 ≤ m) (hmk : m ≤ k) :
      (1 : ℚ) + 1 / (k : ℚ) ^ 2 ≤ 1 + 1 / (m : ℚ) ^ 2 := by
    have mp : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have le : (m : ℚ) ≤ k := by exact_mod_cast hmk
    have h := one_div_le_one_div_of_le (sq_pos_of_pos mp) (pow_le_pow_left₀ mp.le le 2)
    linarith
  have n1 : u ∉ ({v, w, x} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have n2 : v ∉ ({w, x} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  have n3 : w ∉ ({x} : Finset ℕ) := by
    simp only [mem_singleton]
    omega
  have hM : ∏ z ∈ ({u, v, w, x} : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) ≤
      (U : ℚ) / ((U : ℚ) - 1) * ((V : ℚ) / ((V : ℚ) - 1)) * ((W : ℚ) / ((W : ℚ) - 1)) *
        ((Y : ℚ) / ((Y : ℚ) - 1)) := by
    rw [prod_insert n1, prod_insert n2, prod_insert n3, prod_singleton]
    calc (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1) * ((w : ℚ) / ((w : ℚ) - 1) *
          ((x : ℚ) / ((x : ℚ) - 1))))
        = (u : ℚ) / ((u : ℚ) - 1) * ((v : ℚ) / ((v : ℚ) - 1)) * ((w : ℚ) / ((w : ℚ) - 1)) *
          ((x : ℚ) / ((x : ℚ) - 1)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (monotoneG hu ul) (monotoneG hv vl)
          (gpos (by omega)) (gpos hu)) (monotoneG hw wl) (gpos (by omega))
          (mul_nonneg (gpos hu) (gpos hv))) (monotoneG hy xl) (gpos (by omega))
          (mul_nonneg (mul_nonneg (gpos hu) (gpos hv)) (gpos hw))
  have hC : ∏ z ∈ ({u, v, w, x} : Finset ℕ), (1 + 1 / (z : ℚ) ^ 2) ≤
      (1 + 1 / (U : ℚ) ^ 2) * (1 + 1 / (V : ℚ) ^ 2) * (1 + 1 / (W : ℚ) ^ 2) *
        (1 + 1 / (Y : ℚ) ^ 2) := by
    rw [prod_insert n1, prod_insert n2, prod_insert n3, prod_singleton]
    calc (1 + 1 / (u : ℚ) ^ 2) * ((1 + 1 / (v : ℚ) ^ 2) * ((1 + 1 / (w : ℚ) ^ 2) *
          (1 + 1 / (x : ℚ) ^ 2)))
        = (1 + 1 / (u : ℚ) ^ 2) * (1 + 1 / (v : ℚ) ^ 2) * (1 + 1 / (w : ℚ) ^ 2) *
          (1 + 1 / (x : ℚ) ^ 2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (monotoneF hu ul) (monotoneF hv vl)
          (fpos v) (fpos U)) (monotoneF hw wl) (fpos w)
          (mul_nonneg (fpos U) (fpos V))) (monotoneF hy xl) (fpos x)
          (mul_nonneg (mul_nonneg (fpos U) (fpos V)) (fpos W))
  exact row_gen hn h3 {u, v, w, x} hS K R b c d e _ _
    (bu.imp id fun h => by rw [h]; simp) (cv.imp id fun h => by rw [h]; simp)
    (dw.imp id fun h => by rw [h]; simp) (ex.imp id fun h => by rw [h]; simp)
    hM hC checkK val

set_option maxRecDepth 100000 in
theorem cert_qg37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 64, 128, 256, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 1 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5g67 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 100, 128, 160, 200, 250, 256, 320, 400, 500, 512, 640, 800, 1000, 1024, 1250, 1280, 1600, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((67 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((67 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((67 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) * (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) *
        (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 40, 50, 56, 64, 70, 80, 98, 100, 112, 128, 140, 160, 196, 200, 224, 250, 256, 280, 320, 350, 392, 400, 448, 490, 500, 512, 560, 640, 686, 700, 784, 800, 896, 980, 1000, 1024, 1120, 1250, 1280, 1372, 1400, 1568, 1600, 1750, 1792, 1960, 2000, 2048, 2240, 2450, 2500, 2560, 2744, 2800, 3136, 3200, 3430, 3500, 3584, 3920, 4000, 4096, 4480, 4802, 4900, 5000, 5120, 5488, 5600, 6250, 6272, 6400, 6860, 7000, 7168, 7840, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_13g17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 26, 28, 32, 40, 50, 52, 56, 64, 70, 80, 98, 100, 104, 112, 128, 130, 140, 160, 182, 196, 200, 208, 224, 250, 256, 260, 280, 320, 338, 350, 364, 392, 400, 416, 448, 490, 500, 512, 520, 560, 640, 650, 676, 686, 700, 728, 784, 800, 832, 896, 910, 980, 1000, 1024, 1040, 1120, 1250, 1274, 1280, 1300, 1352, 1372, 1400, 1456, 1568, 1600, 1664, 1690, 1750, 1792, 1820, 1960, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 13 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((17 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) *
        (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_17g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 34, 40, 50, 56, 64, 68, 70, 80, 98, 100, 112, 128, 136, 140, 160, 170, 196, 200, 224, 238, 250, 256, 272, 280, 320, 340, 350, 392, 400, 448, 476, 490, 500, 512, 544, 560, 578, 640, 680, 686, 700, 784, 800, 850, 896, 952, 980, 1000, 1024, 1088, 1120, 1156, 1190, 1250, 1280, 1360, 1372, 1400, 1568, 1600, 1666, 1700, 1750, 1792, 1904, 1960, 2000, 2048, 2176, 2240, 2312, 2380, 2450, 2500, 2560, 2720, 2744, 2800, 2890, 3136, 3200, 3332, 3400, 3430, 3500, 3584, 3808, 3920, 4000, 4046, 4096, 4250, 4352, 4480, 4624, 4760, 4802, 4900, 5000, 5120, 5440, 5488, 5600, 5780, 5950, 6250, 6272, 6400, 6664, 6800, 6860, 7000, 7168, 7616, 7840, 8000, 8092, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_17_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 34, 38, 40, 50, 56, 64, 68, 70, 76, 80, 98, 100, 112, 128, 136, 140, 152, 160, 170, 190, 196, 200, 224, 238, 250, 256, 266, 272, 280, 304, 320, 340, 350, 380, 392, 400, 448, 476, 490, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 17 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((19 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_17_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 34, 40, 46, 50, 56, 64, 68, 70, 80, 92, 98, 100, 112, 128, 136, 140, 160, 170, 184, 196, 200, 224, 230, 238, 250, 256, 272, 280, 320, 322, 340, 350, 368, 392, 400, 448, 460, 476, 490, 500, 512, 544, 560, 578, 640, 644, 680, 686, 700, 736, 782, 784, 800, 850, 896, 920, 952, 980, 1000, 1024, 1058, 1088, 1120, 1150, 1156, 1190, 1250, 1280, 1288, 1360, 1372, 1400, 1472, 1564, 1568, 1600, 1610, 1666, 1700, 1750, 1792, 1840, 1904, 1960, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 17 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 38, 40, 50, 56, 64, 70, 76, 80, 98, 100, 112, 128, 140, 152, 160, 190, 196, 200, 224, 250, 256, 266, 280, 304, 320, 350, 380, 392, 400, 448, 490, 500, 512, 532, 560, 608, 640, 686, 700, 722, 760, 784, 800, 896, 950, 980, 1000, 1024, 1064, 1120, 1216, 1250, 1280, 1330, 1372, 1400, 1444, 1520, 1568, 1600, 1750, 1792, 1862, 1900, 1960, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 40, 46, 50, 56, 64, 70, 80, 92, 98, 100, 112, 128, 140, 160, 184, 196, 200, 224, 230, 250, 256, 280, 320, 322, 350, 368, 392, 400, 448, 460, 490, 500, 512, 560, 640, 644, 686, 700, 736, 784, 800, 896, 920, 980, 1000, 1024, 1058, 1120, 1150, 1250, 1280, 1288, 1372, 1400, 1472, 1568, 1600, 1610, 1750, 1792, 1840, 1960, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 40, 50, 56, 58, 64, 70, 80, 98, 100, 112, 116, 128, 140, 160, 196, 200, 224, 232, 250, 256, 280, 290, 320, 350, 392, 400, 406, 448, 464, 490, 500, 512, 560, 580, 640, 686, 700, 784, 800, 812, 896, 928, 980, 1000, 1024, 1120, 1160, 1250, 1280, 1372, 1400, 1450, 1568, 1600, 1624, 1682, 1750, 1792, 1856, 1960, 2000, 2030, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_7_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 14, 16, 20, 28, 32, 40, 50, 56, 62, 64, 70, 80, 98, 100, 112, 124, 128, 140, 160, 196, 200, 224, 248, 250, 256, 280, 310, 320, 350, 392, 400, 434, 448, 490, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 7 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 7 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13g61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 100, 104, 128, 130, 160, 200, 208, 250, 256, 260, 320, 338, 400, 416, 500, 512, 520, 640, 650, 676, 800, 832, 1000, 1024, 1040, 1250, 1280, 1300, 1352, 1600, 1664, 1690, 2000, 2048, 2080, 2500, 2560, 2600, 2704, 3200, 3250, 3328, 3380, 4000, 4096, 4160, 4394, 5000, 5120, 5200, 5408, 6250, 6400, 6500, 6656, 6760, 8000, 8192, 8320, 8450, 8788, 10000, 10240, 10400, 10816, 12500, 12800, 13000, 13312, 13520, 16000, 16250, 16384, 16640, 16900, 17576, 20000, 20480, 20800, 21632, 21970, 25000, 25600, 26000, 26624, 27040, 31250, 32000, 32500, 32768, 33280, 33800, 35152, 40000, 40960, 41600, 42250, 43264, 43940, 50000, 51200, 52000, 53248, 54080, 57122, 62500, 64000, 65000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((61 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((61 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) *
        (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17g67 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 100, 104, 128, 130, 136, 160, 170, 200, 208, 250, 256, 260, 272, 320, 338, 340, 400, 416, 442, 500, 512, 520, 544, 578, 640, 650, 676, 680, 800, 832, 850, 884, 1000, 1024, 1040, 1088, 1156, 1250, 1280, 1300, 1352, 1360, 1600, 1664, 1690, 1700, 1768, 2000, 2048, 2080, 2176, 2210, 2312, 2500, 2560, 2600, 2704, 2720, 2890, 3200, 3250, 3328, 3380, 3400, 3536, 4000, 4096, 4160, 4250, 4352, 4394, 4420, 4624, 5000, 5120, 5200, 5408, 5440, 5746, 5780, 6250, 6400, 6500, 6656, 6760, 6800, 7072, 7514, 8000, 8192, 8320, 8450, 8500, 8704, 8788, 8840, 9248, 9826, 10000, 10240, 10400, 10816, 10880, 11050, 11492, 11560, 12500, 12800, 13000, 13312, 13520, 13600, 14144, 14450, 15028, 16000, 16250, 16384, 16640, 16900, 17000, 17408, 17576, 17680, 18496, 19652, 20000, 20480, 20800, 21250, 21632, 21760, 21970, 22100, 22984, 23120, 25000, 25600, 26000, 26624, 27040, 27200, 28288, 28730, 28900, 30056, 31250, 32000, 32500, 32768, 33280, 33800, 34000, 34816, 35152, 35360, 36992, 37570, 39304, 40000, 40960, 41600, 42250, 42500, 43264, 43520, 43940, 44200, 45968, 46240, 49130, 50000, 51200, 52000, 53248, 54080, 54400, 55250, 56576, 57122, 57460, 57800, 60112, 62500, 64000, 65000, 65536, 66560, 67600, 68000, 69632, 70304, 70720, 72250, 73984, 74698, 75140, 78608, 80000, 81250, 81920, 83200, 84500, 85000, 86528, 87040, 87880, 88400, 91936, 92480, 97682, 98260, 100000, 102400, 104000, 106250, 106496, 108160, 108800, 109850, 110500, 113152, 114244, 114920, 115600, 120224, 125000, 127738, 128000, 130000, 131072, 133120, 135200, 136000, 139264, 140608, 141440, 143650, 144500, 147968, 149396, 150280, 156250, 157216, 160000, 162500, 163840, 166400, 167042, 169000, 170000, 173056, 174080, 175760, 176800, 183872, 184960, 187850, 195364, 196520, 200000, 204800, 208000, 211250, 212500, 212992, 216320, 217600, 219700, 221000, 226304, 228488, 229840, 231200, 240448, 245650, 250000, 255476, 256000, 260000, 262144} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((67 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 514, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 38, 40, 50, 52, 64, 68, 76, 80, 100, 104, 128, 130, 136, 152, 160, 170, 190, 200, 208, 250, 256, 260, 272, 304, 320, 338, 340, 380, 400, 416, 442, 494, 500, 512, 520, 544, 578, 608, 640, 646, 650, 676, 680, 722, 760, 800, 832, 850, 884, 950, 988, 1000, 1024, 1040, 1088, 1156, 1216, 1250, 1280, 1292, 1300, 1352, 1360, 1444, 1520, 1600, 1664, 1690, 1700, 1768, 1900, 1976, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 19 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((19 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 46, 50, 52, 64, 68, 80, 92, 100, 104, 128, 130, 136, 160, 170, 184, 200, 208, 230, 250, 256, 260, 272, 320, 338, 340, 368, 400, 416, 442, 460, 500, 512, 520, 544, 578, 598, 640, 650, 676, 680, 736, 782, 800, 832, 850, 884, 920, 1000, 1024, 1040, 1058, 1088, 1150, 1156, 1196, 1250, 1280, 1300, 1352, 1360, 1472, 1564, 1600, 1664, 1690, 1700, 1768, 1840, 2000, 2048, 2080, 2116, 2176, 2210, 2300, 2312, 2392, 2500, 2560, 2600, 2704, 2720, 2890, 2944, 2990, 3128, 3200, 3250, 3328, 3380, 3400, 3536, 3680, 3910, 4000, 4096, 4160, 4232, 4250, 4352, 4394, 4420, 4600, 4624, 4784, 5000, 5120, 5200, 5290, 5408, 5440, 5746, 5750, 5780, 5888, 5980, 6250, 6256, 6400, 6500, 6656, 6760, 6800, 7072, 7360, 7514, 7774, 7820, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 58, 64, 68, 80, 100, 104, 116, 128, 130, 136, 160, 170, 200, 208, 232, 250, 256, 260, 272, 290, 320, 338, 340, 400, 416, 442, 464, 500, 512, 520, 544, 578, 580, 640, 650, 676, 680, 754, 800, 832, 850, 884, 928, 986, 1000, 1024, 1040, 1088, 1156, 1160, 1250, 1280, 1300, 1352, 1360, 1450, 1508, 1600, 1664, 1682, 1690, 1700, 1768, 1856, 1972, 2000, 2048, 2080, 2176, 2210, 2312, 2320, 2500, 2560, 2600, 2704, 2720, 2890, 2900, 3016, 3200, 3250, 3328, 3364, 3380, 3400, 3536, 3712, 3770, 3944, 4000, 4096, 4160, 4250, 4352, 4394, 4420, 4624, 4640, 4930, 5000, 5120, 5200, 5408, 5440, 5746, 5780, 5800, 6032, 6250, 6400, 6500, 6656, 6728, 6760, 6800, 7072, 7250, 7424, 7514, 7540, 7888, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 62, 64, 68, 80, 100, 104, 124, 128, 130, 136, 160, 170, 200, 208, 248, 250, 256, 260, 272, 310, 320, 338, 340, 400, 416, 442, 496, 500, 512, 520, 544, 578, 620, 640, 650, 676, 680, 800, 806, 832, 850, 884, 992, 1000, 1024, 1040, 1054, 1088, 1156, 1240, 1250, 1280, 1300, 1352, 1360, 1550, 1600, 1612, 1664, 1690, 1700, 1768, 1922, 1984, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 74, 80, 100, 104, 128, 130, 136, 148, 160, 170, 200, 208, 250, 256, 260, 272, 296, 320, 338, 340, 370, 400, 416, 442, 500, 512, 520, 544, 578, 592, 640, 650, 676, 680, 740, 800, 832, 850, 884, 962, 1000, 1024, 1040, 1088, 1156, 1184, 1250, 1258, 1280, 1300, 1352, 1360, 1480, 1600, 1664, 1690, 1700, 1768, 1850, 1924, 2000, 2048, 2080, 2176, 2210, 2312, 2368, 2500, 2516, 2560, 2600, 2704, 2720, 2738, 2890, 2960, 3200, 3250, 3328, 3380, 3400, 3536, 3700, 3848, 4000, 4096, 4160, 4250, 4352, 4394, 4420, 4624, 4736, 4810, 5000, 5032, 5120, 5200, 5408, 5440, 5476, 5746, 5780, 5920, 6250, 6290, 6400, 6500, 6656, 6760, 6800, 7072, 7400, 7514, 7696, 8000, 8192, 8320, 8450, 8500, 8704, 8788, 8840, 9248, 9250, 9472, 9620, 9826, 10000, 10064, 10240, 10400, 10816, 10880, 10952, 11050, 11492, 11560, 11840, 12500, 12506, 12580, 12800, 13000, 13312, 13520, 13600, 13690, 14144, 14450, 14800, 15028, 15392, 16000, 16250, 16354, 16384, 16640, 16900, 17000, 17408, 17576, 17680, 18496, 18500, 18944, 19240, 19652, 20000, 20128, 20480, 20800, 21250, 21386, 21632, 21760, 21904, 21970, 22100, 22984, 23120, 23680, 24050, 25000, 25012, 25160, 25600, 26000, 26624, 27040, 27200, 27380, 28288, 28730, 28900, 29600, 30056, 30784, 31250, 31450, 32000, 32500, 32708, 32768, 33280, 33800, 34000, 34816, 35152, 35360, 35594, 36992, 37000, 37570, 37888, 38480, 39304, 40000, 40256, 40960, 41600, 42250, 42500, 42772, 43264, 43520, 43808, 43940, 44200, 45968, 46240, 46250, 46546, 47360, 48100, 49130, 50000, 50024, 50320, 51200, 52000, 53248, 54080, 54400, 54760, 55250, 56576, 57122, 57460, 57800, 59200, 60112, 61568, 62500, 62530, 62900, 64000, 65000, 65416, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 82, 100, 104, 128, 130, 136, 160, 164, 170, 200, 208, 250, 256, 260, 272, 320, 328, 338, 340, 400, 410, 416, 442, 500, 512, 520, 544, 578, 640, 650, 656, 676, 680, 800, 820, 832, 850, 884, 1000, 1024, 1040, 1066, 1088, 1156, 1250, 1280, 1300, 1312, 1352, 1360, 1394, 1600, 1640, 1664, 1690, 1700, 1768, 2000, 2048, 2050, 2080, 2132, 2176, 2210, 2312, 2500, 2560, 2600, 2624, 2704, 2720, 2788, 2890, 3200, 3250, 3280, 3328, 3362, 3380, 3400, 3536, 4000, 4096, 4100, 4160, 4250, 4264, 4352, 4394, 4420, 4624, 5000, 5120, 5200, 5248, 5330, 5408, 5440, 5576, 5746, 5780, 6250, 6400, 6500, 6560, 6656, 6724, 6760, 6800, 6970, 7072, 7514, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 41 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 41 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 86, 100, 104, 128, 130, 136, 160, 170, 172, 200, 208, 250, 256, 260, 272, 320, 338, 340, 344, 400, 416, 430, 442, 500, 512, 520, 544, 578, 640, 650, 676, 680, 688, 800, 832, 850, 860, 884, 1000, 1024, 1040, 1088, 1118, 1156, 1250, 1280, 1300, 1352, 1360, 1376, 1462, 1600, 1664, 1690, 1700, 1720, 1768, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 94, 100, 104, 128, 130, 136, 160, 170, 188, 200, 208, 250, 256, 260, 272, 320, 338, 340, 376, 400, 416, 442, 470, 500, 512, 520, 544, 578, 640, 650, 676, 680, 752, 800, 832, 850, 884, 940, 1000, 1024, 1040, 1088, 1156, 1222, 1250, 1280, 1300, 1352, 1360, 1504, 1598, 1600, 1664, 1690, 1700, 1768, 1880, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 47 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 47 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 100, 104, 106, 128, 130, 136, 160, 170, 200, 208, 212, 250, 256, 260, 272, 320, 338, 340, 400, 416, 424, 442, 500, 512, 520, 530, 544, 578, 640, 650, 676, 680, 800, 832, 848, 850, 884, 1000, 1024, 1040, 1060, 1088, 1156, 1250, 1280, 1300, 1352, 1360, 1378, 1600, 1664, 1690, 1696, 1700, 1768, 1802, 2000, 2048, 2080, 2120, 2176, 2210, 2312, 2500, 2560, 2600, 2650, 2704, 2720, 2756, 2890, 3200, 3250, 3328, 3380, 3392, 3400, 3536, 3604, 4000, 4096, 4160, 4240, 4250, 4352, 4394, 4420, 4624, 5000, 5120, 5200, 5300, 5408, 5440, 5512, 5618, 5746, 5780, 6250, 6400, 6500, 6656, 6760, 6784, 6800, 6890, 7072, 7208, 7514, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 53 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 53 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 100, 104, 118, 128, 130, 136, 160, 170, 200, 208, 236, 250, 256, 260, 272, 320, 338, 340, 400, 416, 442, 472, 500, 512, 520, 544, 578, 590, 640, 650, 676, 680, 800, 832, 850, 884, 944, 1000, 1024, 1040, 1088, 1156, 1180, 1250, 1280, 1300, 1352, 1360, 1534, 1600, 1664, 1690, 1700, 1768, 1888, 2000, 2006, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 59 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 59 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_17_61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 34, 40, 50, 52, 64, 68, 80, 100, 104, 122, 128, 130, 136, 160, 170, 200, 208, 244, 250, 256, 260, 272, 320, 338, 340, 400, 416, 442, 488, 500, 512, 520, 544, 578, 610, 640, 650, 676, 680, 800, 832, 850, 884, 976, 1000, 1024, 1040, 1088, 1156, 1220, 1250, 1280, 1300, 1352, 1360, 1586, 1600, 1664, 1690, 1700, 1768, 1952, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 17 ^ 9 * 61 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((61 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 61 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_19g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 38, 40, 50, 52, 64, 76, 80, 100, 104, 128, 130, 152, 160, 190, 200, 208, 250, 256, 260, 304, 320, 338, 380, 400, 416, 494, 500, 512, 520, 608, 640, 650, 676, 722, 760, 800, 832, 950, 988, 1000, 1024, 1040, 1216, 1250, 1280, 1300, 1352, 1444, 1520, 1600, 1664, 1690, 1900, 1976, 2000, 2048, 2080, 2432, 2470, 2500, 2560, 2600, 2704, 2888, 3040, 3200, 3250, 3328, 3380, 3610, 3800, 3952, 4000, 4096, 4160, 4394, 4750, 4864, 4940, 5000, 5120, 5200, 5408, 5776, 6080, 6250, 6400, 6422, 6500, 6656, 6760, 7220, 7600, 7904, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_19_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 38, 40, 46, 50, 52, 64, 76, 80, 92, 100, 104, 128, 130, 152, 160, 184, 190, 200, 208, 230, 250, 256, 260, 304, 320, 338, 368, 380, 400, 416, 460, 494, 500, 512, 520, 598, 608, 640, 650, 676, 722, 736, 760, 800, 832, 874, 920, 950, 988, 1000, 1024, 1040, 1058, 1150, 1196, 1216, 1250, 1280, 1300, 1352, 1444, 1472, 1520, 1600, 1664, 1690, 1748, 1840, 1900, 1976, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 19 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_23g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 46, 50, 52, 64, 80, 92, 100, 104, 128, 130, 160, 184, 200, 208, 230, 250, 256, 260, 320, 338, 368, 400, 416, 460, 500, 512, 520, 598, 640, 650, 676, 736, 800, 832, 920, 1000, 1024, 1040, 1058, 1150, 1196, 1250, 1280, 1300, 1352, 1472, 1600, 1664, 1690, 1840, 2000, 2048, 2080, 2116, 2300, 2392, 2500, 2560, 2600, 2704, 2944, 2990, 3200, 3250, 3328, 3380, 3680, 4000, 4096, 4160, 4232, 4394, 4600, 4784, 5000, 5120, 5200, 5290, 5408, 5750, 5888, 5980, 6250, 6400, 6500, 6656, 6760, 7360, 7774, 8000, 8192, 8320, 8450, 8464, 8788, 9200, 9568, 10000, 10240, 10400, 10580, 10816, 11500, 11776, 11960, 12500, 12800, 13000, 13312, 13520, 13754, 14720, 14950, 15548, 16000, 16250, 16384, 16640, 16900, 16928, 17576, 18400, 19136, 20000, 20480, 20800, 21160, 21632, 21970, 23000, 23552, 23920, 24334, 25000, 25600, 26000, 26450, 26624, 27040, 27508, 28750, 29440, 29900, 31096, 31250, 32000, 32500, 32768, 33280, 33800, 33856, 35152, 36800, 38272, 38870, 40000, 40960, 41600, 42250, 42320, 43264, 43940, 46000, 47104, 47840, 48668, 50000, 51200, 52000, 52900, 53248, 54080, 55016, 57122, 57500, 58880, 59800, 62192, 62500, 64000, 65000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_23_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 46, 50, 52, 58, 64, 80, 92, 100, 104, 116, 128, 130, 160, 184, 200, 208, 230, 232, 250, 256, 260, 290, 320, 338, 368, 400, 416, 460, 464, 500, 512, 520, 580, 598, 640, 650, 676, 736, 754, 800, 832, 920, 928, 1000, 1024, 1040, 1058, 1150, 1160, 1196, 1250, 1280, 1300, 1334, 1352, 1450, 1472, 1508, 1600, 1664, 1682, 1690, 1840, 1856, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 23 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_23_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 46, 50, 52, 62, 64, 80, 92, 100, 104, 124, 128, 130, 160, 184, 200, 208, 230, 248, 250, 256, 260, 310, 320, 338, 368, 400, 416, 460, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 23 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_23_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 46, 50, 52, 64, 74, 80, 92, 100, 104, 128, 130, 148, 160, 184, 200, 208, 230, 250, 256, 260, 296, 320, 338, 368, 370, 400, 416, 460, 500, 512, 520, 592, 598, 640, 650, 676, 736, 740, 800, 832, 920, 962, 1000, 1024, 1040, 1058, 1150, 1184, 1196, 1250, 1280, 1300, 1352, 1472, 1480, 1600, 1664, 1690, 1702, 1840, 1850, 1924, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 23 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_29g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 58, 64, 80, 100, 104, 116, 128, 130, 160, 200, 208, 232, 250, 256, 260, 290, 320, 338, 400, 416, 464, 500, 512, 520, 580, 640, 650, 676, 754, 800, 832, 928, 1000, 1024, 1040, 1160, 1250, 1280, 1300, 1352, 1450, 1508, 1600, 1664, 1682, 1690, 1856, 2000, 2048, 2080, 2320, 2500, 2560, 2600, 2704, 2900, 3016, 3200, 3250, 3328, 3364, 3380, 3712, 3770, 4000, 4096, 4160, 4394, 4640, 5000, 5120, 5200, 5408, 5800, 6032, 6250, 6400, 6500, 6656, 6728, 6760, 7250, 7424, 7540, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_29_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 58, 62, 64, 80, 100, 104, 116, 124, 128, 130, 160, 200, 208, 232, 248, 250, 256, 260, 290, 310, 320, 338, 400, 416, 464, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 29 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 62, 64, 80, 100, 104, 124, 128, 130, 160, 200, 208, 248, 250, 256, 260, 310, 320, 338, 400, 416, 496, 500, 512, 520, 620, 640, 650, 676, 800, 806, 832, 992, 1000, 1024, 1040, 1240, 1250, 1280, 1300, 1352, 1550, 1600, 1612, 1664, 1690, 1922, 1984, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_37g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 74, 80, 100, 104, 128, 130, 148, 160, 200, 208, 250, 256, 260, 296, 320, 338, 370, 400, 416, 500, 512, 520, 592, 640, 650, 676, 740, 800, 832, 962, 1000, 1024, 1040, 1184, 1250, 1280, 1300, 1352, 1480, 1600, 1664, 1690, 1850, 1924, 2000, 2048, 2080, 2368, 2500, 2560, 2600, 2704, 2738, 2960, 3200, 3250, 3328, 3380, 3700, 3848, 4000, 4096, 4160, 4394, 4736, 4810, 5000, 5120, 5200, 5408, 5476, 5920, 6250, 6400, 6500, 6656, 6760, 7400, 7696, 8000, 8192, 8320, 8450, 8788, 9250, 9472, 9620, 10000, 10240, 10400, 10816, 10952, 11840, 12500, 12506, 12800, 13000, 13312, 13520, 13690, 14800, 15392, 16000, 16250, 16384, 16640, 16900, 17576, 18500, 18944, 19240, 20000, 20480, 20800, 21632, 21904, 21970, 23680, 24050, 25000, 25012, 25600, 26000, 26624, 27040, 27380, 29600, 30784, 31250, 32000, 32500, 32768, 33280, 33800, 35152, 35594, 37000, 37888, 38480, 40000, 40960, 41600, 42250, 43264, 43808, 43940, 46250, 47360, 48100, 50000, 50024, 51200, 52000, 53248, 54080, 54760, 57122, 59200, 61568, 62500, 62530, 64000, 65000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_37_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 74, 80, 82, 100, 104, 128, 130, 148, 160, 164, 200, 208, 250, 256, 260, 296, 320, 328, 338, 370, 400, 410, 416, 500, 512, 520, 592, 640, 650, 656, 676, 740, 800, 820, 832, 962, 1000, 1024, 1040, 1066, 1184, 1250, 1280, 1300, 1312, 1352, 1480, 1600, 1640, 1664, 1690, 1850, 1924, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 37 ^ 9 * 41 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 41 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_37_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 74, 80, 86, 100, 104, 128, 130, 148, 160, 172, 200, 208, 250, 256, 260, 296, 320, 338, 344, 370, 400, 416, 430, 500, 512, 520, 592, 640, 650, 676, 688, 740, 800, 832, 860, 962, 1000, 1024, 1040, 1118, 1184, 1250, 1280, 1300, 1352, 1376, 1480, 1600, 1664, 1690, 1720, 1850, 1924, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 37 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_41g43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 82, 100, 104, 128, 130, 160, 164, 200, 208, 250, 256, 260, 320, 328, 338, 400, 410, 416, 500, 512, 520, 640, 650, 656, 676, 800, 820, 832, 1000, 1024, 1040, 1066, 1250, 1280, 1300, 1312, 1352, 1600, 1640, 1664, 1690, 2000, 2048, 2050, 2080, 2132, 2500, 2560, 2600, 2624, 2704, 3200, 3250, 3280, 3328, 3362, 3380, 4000, 4096, 4100, 4160, 4264, 4394, 5000, 5120, 5200, 5248, 5330, 5408, 6250, 6400, 6500, 6560, 6656, 6724, 6760, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 86, 100, 104, 128, 130, 160, 172, 200, 208, 250, 256, 260, 320, 338, 344, 400, 416, 430, 500, 512, 520, 640, 650, 676, 688, 800, 832, 860, 1000, 1024, 1040, 1118, 1250, 1280, 1300, 1352, 1376, 1600, 1664, 1690, 1720, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 94, 100, 104, 128, 130, 160, 188, 200, 208, 250, 256, 260, 320, 338, 376, 400, 416, 470, 500, 512, 520, 640, 650, 676, 752, 800, 832, 940, 1000, 1024, 1040, 1222, 1250, 1280, 1300, 1352, 1504, 1600, 1664, 1690, 1880, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_53g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 100, 104, 106, 128, 130, 160, 200, 208, 212, 250, 256, 260, 320, 338, 400, 416, 424, 500, 512, 520, 530, 640, 650, 676, 800, 832, 848, 1000, 1024, 1040, 1060, 1250, 1280, 1300, 1352, 1378, 1600, 1664, 1690, 1696, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 53 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 53 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_13_59g61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 26, 32, 40, 50, 52, 64, 80, 100, 104, 118, 128, 130, 160, 200, 208, 236, 250, 256, 260, 320, 338, 400, 416, 472, 500, 512, 520, 590, 640, 650, 676, 800, 832, 944, 1000, 1024, 1040, 1180, 1250, 1280, 1300, 1352, 1534, 1600, 1664, 1690, 1888, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 13 ^ 9 * 59 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((61 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 59 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) *
        (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17g71 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 128, 136, 160, 170, 200, 250, 256, 272, 320, 340, 400, 500, 512, 544, 578, 640, 680, 800, 850, 1000, 1024, 1088, 1156, 1250, 1280, 1360, 1600, 1700, 2000, 2048, 2176, 2312, 2500, 2560, 2720, 2890, 3200, 3400, 4000, 4096, 4250, 4352, 4624, 5000, 5120, 5440, 5780, 6250, 6400, 6800, 8000, 8192, 8500, 8704, 9248, 9826, 10000, 10240, 10880, 11560, 12500, 12800, 13600, 14450, 16000, 16384, 17000, 17408, 18496, 19652, 20000, 20480, 21250, 21760, 23120, 25000, 25600, 27200, 28900, 31250, 32000, 32768, 34000, 34816, 36992, 39304, 40000, 40960, 42500, 43520, 46240, 49130, 50000, 51200, 54400, 57800, 62500, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((71 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((71 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((71 : ℕ) : ℚ) / (((71 : ℕ) : ℚ) - 1)) *
        (((71 : ℕ) : ℚ) / (((71 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_19g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 38, 40, 50, 64, 68, 76, 80, 100, 128, 136, 152, 160, 170, 190, 200, 250, 256, 272, 304, 320, 340, 380, 400, 500, 512, 544, 578, 608, 640, 646, 680, 722, 760, 800, 850, 950, 1000, 1024, 1088, 1156, 1216, 1250, 1280, 1292, 1360, 1444, 1520, 1600, 1700, 1900, 2000, 2048, 2176, 2312, 2432, 2500, 2560, 2584, 2720, 2888, 2890, 3040, 3200, 3230, 3400, 3610, 3800, 4000, 4096, 4250, 4352, 4624, 4750, 4864, 5000, 5120, 5168, 5440, 5776, 5780, 6080, 6250, 6400, 6460, 6800, 7220, 7600, 8000, 8192, 8500, 8704, 9248, 9500, 9728, 9826, 10000, 10240, 10336, 10880, 10982, 11552, 11560, 12160, 12274, 12500, 12800, 12920, 13600, 13718, 14440, 14450, 15200, 16000, 16150, 16384, 17000, 17408, 18050, 18496, 19000, 19456, 19652, 20000, 20480, 20672, 21250, 21760, 21964, 23104, 23120, 23750, 24320, 24548, 25000, 25600, 25840, 27200, 27436, 28880, 28900, 30400, 31250, 32000, 32300, 32768, 34000, 34816, 36100, 36992, 38000, 38912, 39304, 40000, 40960, 41344, 42500, 43520, 43928, 46208, 46240, 47500, 48640, 49096, 49130, 50000, 51200, 51680, 54400, 54872, 54910, 57760, 57800, 60800, 61370, 62500, 64000, 64600, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_19_23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 38, 40, 46, 50, 64, 68, 76, 80, 92, 100, 128, 136, 152, 160, 170, 184, 190, 200, 230, 250, 256, 272, 304, 320, 340, 368, 380, 400, 460, 500, 512, 544, 578, 608, 640, 646, 680, 722, 736, 760, 782, 800, 850, 874, 920, 950, 1000, 1024, 1058, 1088, 1150, 1156, 1216, 1250, 1280, 1292, 1360, 1444, 1472, 1520, 1564, 1600, 1700, 1748, 1840, 1900, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 19 ^ 9 * 23 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_19_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 38, 40, 50, 58, 64, 68, 76, 80, 100, 116, 128, 136, 152, 160, 170, 190, 200, 232, 250, 256, 272, 290, 304, 320, 340, 380, 400, 464, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 19 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 64, 68, 80, 92, 100, 128, 136, 160, 170, 184, 200, 230, 250, 256, 272, 320, 340, 368, 400, 460, 500, 512, 544, 578, 640, 680, 736, 782, 800, 850, 920, 1000, 1024, 1058, 1088, 1150, 1156, 1250, 1280, 1360, 1472, 1564, 1600, 1700, 1840, 2000, 2048, 2116, 2176, 2300, 2312, 2500, 2560, 2720, 2890, 2944, 3128, 3200, 3400, 3680, 3910, 4000, 4096, 4232, 4250, 4352, 4600, 4624, 5000, 5120, 5290, 5440, 5750, 5780, 5888, 6250, 6256, 6400, 6800, 7360, 7820, 8000, 8192, 8464, 8500, 8704, 9200, 9248, 9826, 10000, 10240, 10580, 10880, 11500, 11560, 11776, 12500, 12512, 12800, 13294, 13600, 14450, 14720, 15640, 16000, 16384, 16928, 17000, 17408, 17986, 18400, 18496, 19550, 19652, 20000, 20480, 21160, 21250, 21760, 23000, 23120, 23552, 24334, 25000, 25024, 25600, 26450, 26588, 27200, 28750, 28900, 29440, 31250, 31280, 32000, 32768, 33856, 34000, 34816, 35972, 36800, 36992, 39100, 39304, 40000, 40960, 42320, 42500, 43520, 46000, 46240, 47104, 48668, 49130, 50000, 50048, 51200, 52900, 53176, 54400, 57500, 57800, 58880, 62500, 62560, 64000, 65536, 66470, 67712, 68000, 69632, 71944, 72250, 73600, 73984, 78200, 78608, 80000, 81920, 84640, 85000, 87040, 89930, 92000, 92480, 94208, 97336, 97750, 98260, 100000, 100096, 102400, 105800, 106250, 106352, 108800, 115000, 115600, 117760, 121670, 125000, 125120, 128000, 131072, 132250, 132940, 135424, 136000, 139264, 143750, 143888, 144500, 147200, 147968, 156250, 156400, 157216, 160000, 163840, 167042, 169280, 170000, 174080, 179860, 184000, 184960, 188416, 194672, 195500, 196520, 200000, 200192, 204800, 211600, 212500, 212704, 217600, 225998, 230000, 231200, 235520, 243340, 245650, 250000, 250240, 256000, 262144} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 514, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23_29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 58, 64, 68, 80, 92, 100, 116, 128, 136, 160, 170, 184, 200, 230, 232, 250, 256, 272, 290, 320, 340, 368, 400, 460, 464, 500, 512, 544, 578, 580, 640, 680, 736, 782, 800, 850, 920, 928, 986, 1000, 1024, 1058, 1088, 1150, 1156, 1160, 1250, 1280, 1334, 1360, 1450, 1472, 1564, 1600, 1682, 1700, 1840, 1856, 1972, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 29 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 29 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 62, 64, 68, 80, 92, 100, 124, 128, 136, 160, 170, 184, 200, 230, 248, 250, 256, 272, 310, 320, 340, 368, 400, 460, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 64, 68, 74, 80, 92, 100, 128, 136, 148, 160, 170, 184, 200, 230, 250, 256, 272, 296, 320, 340, 368, 370, 400, 460, 500, 512, 544, 578, 592, 640, 680, 736, 740, 782, 800, 850, 920, 1000, 1024, 1058, 1088, 1150, 1156, 1184, 1250, 1258, 1280, 1360, 1472, 1480, 1564, 1600, 1700, 1702, 1840, 1850, 2000, 2048, 2116, 2176, 2300, 2312, 2368, 2500, 2516, 2560, 2720, 2738, 2890, 2944, 2960, 3128, 3200, 3400, 3404, 3680, 3700, 3910, 4000, 4096, 4232, 4250, 4352, 4600, 4624, 4736, 5000, 5032, 5120, 5290, 5440, 5476, 5750, 5780, 5888, 5920, 6250, 6256, 6290, 6400, 6800, 6808, 7360, 7400, 7820, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 64, 68, 80, 82, 92, 100, 128, 136, 160, 164, 170, 184, 200, 230, 250, 256, 272, 320, 328, 340, 368, 400, 410, 460, 500, 512, 544, 578, 640, 656, 680, 736, 782, 800, 820, 850, 920, 1000, 1024, 1058, 1088, 1150, 1156, 1250, 1280, 1312, 1360, 1394, 1472, 1564, 1600, 1640, 1700, 1840, 1886, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 41 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 41 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_23_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 46, 50, 64, 68, 80, 86, 92, 100, 128, 136, 160, 170, 172, 184, 200, 230, 250, 256, 272, 320, 340, 344, 368, 400, 430, 460, 500, 512, 544, 578, 640, 680, 688, 736, 782, 800, 850, 860, 920, 1000, 1024, 1058, 1088, 1150, 1156, 1250, 1280, 1360, 1376, 1462, 1472, 1564, 1600, 1700, 1720, 1840, 1978, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 23 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_29g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 58, 64, 68, 80, 100, 116, 128, 136, 160, 170, 200, 232, 250, 256, 272, 290, 320, 340, 400, 464, 500, 512, 544, 578, 580, 640, 680, 800, 850, 928, 986, 1000, 1024, 1088, 1156, 1160, 1250, 1280, 1360, 1450, 1600, 1682, 1700, 1856, 1972, 2000, 2048, 2176, 2312, 2320, 2500, 2560, 2720, 2890, 2900, 3200, 3364, 3400, 3712, 3944, 4000, 4096, 4250, 4352, 4624, 4640, 4930, 5000, 5120, 5440, 5780, 5800, 6250, 6400, 6728, 6800, 7250, 7424, 7888, 8000, 8192, 8410, 8500, 8704, 9248, 9280, 9826, 9860, 10000, 10240, 10880, 11560, 11600, 12500, 12800, 13456, 13600, 14450, 14500, 14848, 15776, 16000, 16384, 16762, 16820, 17000, 17408, 18496, 18560, 19652, 19720, 20000, 20480, 21250, 21760, 23120, 23200, 24650, 25000, 25600, 26912, 27200, 28594, 28900, 29000, 29696, 31250, 31552, 32000, 32768, 33524, 33640, 34000, 34816, 36250, 36992, 37120, 39304, 39440, 40000, 40960, 42050, 42500, 43520, 46240, 46400, 48778, 49130, 49300, 50000, 51200, 53824, 54400, 57188, 57800, 58000, 59392, 62500, 63104, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_29_31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 58, 62, 64, 68, 80, 100, 116, 124, 128, 136, 160, 170, 200, 232, 248, 250, 256, 272, 290, 310, 320, 340, 400, 464, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 29 ^ 9 * 31 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 31 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_29_37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 58, 64, 68, 74, 80, 100, 116, 128, 136, 148, 160, 170, 200, 232, 250, 256, 272, 290, 296, 320, 340, 370, 400, 464, 500, 512, 544, 578, 580, 592, 640, 680, 740, 800, 850, 928, 986, 1000, 1024, 1088, 1156, 1160, 1184, 1250, 1258, 1280, 1360, 1450, 1480, 1600, 1682, 1700, 1850, 1856, 1972, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 29 ^ 9 * 37 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 37 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 62, 64, 68, 80, 100, 124, 128, 136, 160, 170, 200, 248, 250, 256, 272, 310, 320, 340, 400, 496, 500, 512, 544, 578, 620, 640, 680, 800, 850, 992, 1000, 1024, 1054, 1088, 1156, 1240, 1250, 1280, 1360, 1550, 1600, 1700, 1922, 1984, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_37g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 100, 128, 136, 148, 160, 170, 200, 250, 256, 272, 296, 320, 340, 370, 400, 500, 512, 544, 578, 592, 640, 680, 740, 800, 850, 1000, 1024, 1088, 1156, 1184, 1250, 1258, 1280, 1360, 1480, 1600, 1700, 1850, 2000, 2048, 2176, 2312, 2368, 2500, 2516, 2560, 2720, 2738, 2890, 2960, 3200, 3400, 3700, 4000, 4096, 4250, 4352, 4624, 4736, 5000, 5032, 5120, 5440, 5476, 5780, 5920, 6250, 6290, 6400, 6800, 7400, 8000, 8192, 8500, 8704, 9248, 9250, 9472, 9826, 10000, 10064, 10240, 10880, 10952, 11560, 11840, 12500, 12580, 12800, 13600, 13690, 14450, 14800, 16000, 16384, 17000, 17408, 18496, 18500, 18944, 19652, 20000, 20128, 20480, 21250, 21386, 21760, 21904, 23120, 23680, 25000, 25160, 25600, 27200, 27380, 28900, 29600, 31250, 31450, 32000, 32768, 34000, 34816, 36992, 37000, 37888, 39304, 40000, 40256, 40960, 42500, 42772, 43520, 43808, 46240, 46250, 46546, 47360, 49130, 50000, 50320, 51200, 54400, 54760, 57800, 59200, 62500, 62900, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_37_41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 82, 100, 128, 136, 148, 160, 164, 170, 200, 250, 256, 272, 296, 320, 328, 340, 370, 400, 410, 500, 512, 544, 578, 592, 640, 656, 680, 740, 800, 820, 850, 1000, 1024, 1088, 1156, 1184, 1250, 1258, 1280, 1312, 1360, 1394, 1480, 1600, 1640, 1700, 1850, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9 * 41 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 41 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_37_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 86, 100, 128, 136, 148, 160, 170, 172, 200, 250, 256, 272, 296, 320, 340, 344, 370, 400, 430, 500, 512, 544, 578, 592, 640, 680, 688, 740, 800, 850, 860, 1000, 1024, 1088, 1156, 1184, 1250, 1258, 1280, 1360, 1376, 1462, 1480, 1600, 1700, 1720, 1850, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_37_47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 94, 100, 128, 136, 148, 160, 170, 188, 200, 250, 256, 272, 296, 320, 340, 370, 376, 400, 470, 500, 512, 544, 578, 592, 640, 680, 740, 752, 800, 850, 940, 1000, 1024, 1088, 1156, 1184, 1250, 1258, 1280, 1360, 1480, 1504, 1598, 1600, 1700, 1850, 1880, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9 * 47 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 47 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_37_53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 74, 80, 100, 106, 128, 136, 148, 160, 170, 200, 212, 250, 256, 272, 296, 320, 340, 370, 400, 424, 500, 512, 530, 544, 578, 592, 640, 680, 740, 800, 848, 850, 1000, 1024, 1060, 1088, 1156, 1184, 1250, 1258, 1280, 1360, 1480, 1600, 1696, 1700, 1802, 1850, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 37 ^ 9 * 53 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 53 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_41g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 82, 100, 128, 136, 160, 164, 170, 200, 250, 256, 272, 320, 328, 340, 400, 410, 500, 512, 544, 578, 640, 656, 680, 800, 820, 850, 1000, 1024, 1088, 1156, 1250, 1280, 1312, 1360, 1394, 1600, 1640, 1700, 2000, 2048, 2050, 2176, 2312, 2500, 2560, 2624, 2720, 2788, 2890, 3200, 3280, 3362, 3400, 4000, 4096, 4100, 4250, 4352, 4624, 5000, 5120, 5248, 5440, 5576, 5780, 6250, 6400, 6560, 6724, 6800, 6970, 8000, 8192, 8200, 8500, 8704, 9248, 9826, 10000, 10240, 10250, 10496, 10880, 11152, 11560, 12500, 12800, 13120, 13448, 13600, 13940, 14450, 16000, 16384, 16400, 16810, 17000, 17408, 18496, 19652, 20000, 20480, 20500, 20992, 21250, 21760, 22304, 23120, 23698, 25000, 25600, 26240, 26896, 27200, 27880, 28900, 31250, 32000, 32768, 32800, 33620, 34000, 34816, 34850, 36992, 39304, 40000, 40960, 41000, 41984, 42500, 43520, 44608, 46240, 47396, 49130, 50000, 51200, 51250, 52480, 53792, 54400, 55760, 57154, 57800, 62500, 64000, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_41_43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 82, 86, 100, 128, 136, 160, 164, 170, 172, 200, 250, 256, 272, 320, 328, 340, 344, 400, 410, 430, 500, 512, 544, 578, 640, 656, 680, 688, 800, 820, 850, 860, 1000, 1024, 1088, 1156, 1250, 1280, 1312, 1360, 1376, 1394, 1462, 1600, 1640, 1700, 1720, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 41 ^ 9 * 43 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 43 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 86, 100, 128, 136, 160, 170, 172, 200, 250, 256, 272, 320, 340, 344, 400, 430, 500, 512, 544, 578, 640, 680, 688, 800, 850, 860, 1000, 1024, 1088, 1156, 1250, 1280, 1360, 1376, 1462, 1600, 1700, 1720, 2000, 2048, 2150, 2176, 2312, 2500, 2560, 2720, 2752, 2890, 2924, 3200, 3400, 3440, 3698, 4000, 4096, 4250, 4300, 4352, 4624, 5000, 5120, 5440, 5504, 5780, 5848, 6250, 6400, 6800, 6880, 7310, 7396, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 94, 100, 128, 136, 160, 170, 188, 200, 250, 256, 272, 320, 340, 376, 400, 470, 500, 512, 544, 578, 640, 680, 752, 800, 850, 940, 1000, 1024, 1088, 1156, 1250, 1280, 1360, 1504, 1598, 1600, 1700, 1880, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_53g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 106, 128, 136, 160, 170, 200, 212, 250, 256, 272, 320, 340, 400, 424, 500, 512, 530, 544, 578, 640, 680, 800, 848, 850, 1000, 1024, 1060, 1088, 1156, 1250, 1280, 1360, 1600, 1696, 1700, 1802, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 53 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 53 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_59g61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 118, 128, 136, 160, 170, 200, 236, 250, 256, 272, 320, 340, 400, 472, 500, 512, 544, 578, 590, 640, 680, 800, 850, 944, 1000, 1024, 1088, 1156, 1180, 1250, 1280, 1360, 1600, 1700, 1888, 2000, 2006, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 59 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((61 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 59 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) *
        (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_61g67 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 122, 128, 136, 160, 170, 200, 244, 250, 256, 272, 320, 340, 400, 488, 500, 512, 544, 578, 610, 640, 680, 800, 850, 976, 1000, 1024, 1088, 1156, 1220, 1250, 1280, 1360, 1600, 1700, 1952, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 61 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((61 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((67 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 61 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) *
        (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_17_67g71 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 34, 40, 50, 64, 68, 80, 100, 128, 134, 136, 160, 170, 200, 250, 256, 268, 272, 320, 340, 400, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 17 ^ 9 * 67 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((67 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((71 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 67 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) *
        (((71 : ℕ) : ℚ) / (((71 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_19g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 50, 64, 76, 80, 100, 128, 152, 160, 190, 200, 250, 256, 304, 320, 380, 400, 500, 512, 608, 640, 722, 760, 800, 950, 1000, 1024, 1216, 1250, 1280, 1444, 1520, 1600, 1900, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_19_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 46, 50, 64, 76, 80, 92, 100, 128, 152, 160, 184, 190, 200, 230, 250, 256, 304, 320, 368, 380, 400, 460, 500, 512, 608, 640, 722, 736, 760, 800, 874, 920, 950, 1000, 1024, 1058, 1150, 1216, 1250, 1280, 1444, 1472, 1520, 1600, 1748, 1840, 1900, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_19_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 50, 58, 64, 76, 80, 100, 116, 128, 152, 160, 190, 200, 232, 250, 256, 290, 304, 320, 380, 400, 464, 500, 512, 580, 608, 640, 722, 760, 800, 928, 950, 1000, 1024, 1102, 1160, 1216, 1250, 1280, 1444, 1450, 1520, 1600, 1682, 1856, 1900, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_19_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 50, 62, 64, 76, 80, 100, 124, 128, 152, 160, 190, 200, 248, 250, 256, 304, 310, 320, 380, 400, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_19_37g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 38, 40, 50, 64, 74, 76, 80, 100, 128, 148, 152, 160, 190, 200, 250, 256, 296, 304, 320, 370, 380, 400, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 19 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 80, 92, 100, 128, 160, 184, 200, 230, 250, 256, 320, 368, 400, 460, 500, 512, 640, 736, 800, 920, 1000, 1024, 1058, 1150, 1250, 1280, 1472, 1600, 1840, 2000, 2048, 2116, 2300, 2500, 2560, 2944, 3200, 3680, 4000, 4096, 4232, 4600, 5000, 5120, 5290, 5750, 5888, 6250, 6400, 7360, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 58, 64, 80, 92, 100, 116, 128, 160, 184, 200, 230, 232, 250, 256, 290, 320, 368, 400, 460, 464, 500, 512, 580, 640, 736, 800, 920, 928, 1000, 1024, 1058, 1150, 1160, 1250, 1280, 1334, 1450, 1472, 1600, 1682, 1840, 1856, 2000, 2048, 2116, 2300, 2320, 2500, 2560, 2668, 2900, 2944, 3200, 3364, 3680, 3712, 4000, 4096, 4232, 4600, 4640, 5000, 5120, 5290, 5336, 5750, 5800, 5888, 6250, 6400, 6670, 6728, 7250, 7360, 7424, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 62, 64, 80, 92, 100, 124, 128, 160, 184, 200, 230, 248, 250, 256, 310, 320, 368, 400, 460, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_37g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 74, 80, 92, 100, 128, 148, 160, 184, 200, 230, 250, 256, 296, 320, 368, 370, 400, 460, 500, 512, 592, 640, 736, 740, 800, 920, 1000, 1024, 1058, 1150, 1184, 1250, 1280, 1472, 1480, 1600, 1702, 1840, 1850, 2000, 2048, 2116, 2300, 2368, 2500, 2560, 2738, 2944, 2960, 3200, 3404, 3680, 3700, 4000, 4096, 4232, 4600, 4736, 5000, 5120, 5290, 5476, 5750, 5888, 5920, 6250, 6400, 6808, 7360, 7400, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_41g43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 80, 82, 92, 100, 128, 160, 164, 184, 200, 230, 250, 256, 320, 328, 368, 400, 410, 460, 500, 512, 640, 656, 736, 800, 820, 920, 1000, 1024, 1058, 1150, 1250, 1280, 1312, 1472, 1600, 1640, 1840, 1886, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 80, 86, 92, 100, 128, 160, 172, 184, 200, 230, 250, 256, 320, 344, 368, 400, 430, 460, 500, 512, 640, 688, 736, 800, 860, 920, 1000, 1024, 1058, 1150, 1250, 1280, 1376, 1472, 1600, 1720, 1840, 1978, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_23_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 46, 50, 64, 80, 92, 94, 100, 128, 160, 184, 188, 200, 230, 250, 256, 320, 368, 376, 400, 460, 470, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 23 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_29g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 64, 80, 100, 116, 128, 160, 200, 232, 250, 256, 290, 320, 400, 464, 500, 512, 580, 640, 800, 928, 1000, 1024, 1160, 1250, 1280, 1450, 1600, 1682, 1856, 2000, 2048, 2320, 2500, 2560, 2900, 3200, 3364, 3712, 4000, 4096, 4640, 5000, 5120, 5800, 6250, 6400, 6728, 7250, 7424, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_29_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 62, 64, 80, 100, 116, 124, 128, 160, 200, 232, 248, 250, 256, 290, 310, 320, 400, 464, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 31 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_29_37g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 64, 74, 80, 100, 116, 128, 148, 160, 200, 232, 250, 256, 290, 296, 320, 370, 400, 464, 500, 512, 580, 592, 640, 740, 800, 928, 1000, 1024, 1160, 1184, 1250, 1280, 1450, 1480, 1600, 1682, 1850, 1856, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_29_41g43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 64, 80, 82, 100, 116, 128, 160, 164, 200, 232, 250, 256, 290, 320, 328, 400, 410, 464, 500, 512, 580, 640, 656, 800, 820, 928, 1000, 1024, 1160, 1250, 1280, 1312, 1450, 1600, 1640, 1682, 1856, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_29_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 58, 64, 80, 86, 100, 116, 128, 160, 172, 200, 232, 250, 256, 290, 320, 344, 400, 430, 464, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 29 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_31g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 62, 64, 80, 100, 124, 128, 160, 200, 248, 250, 256, 310, 320, 400, 496, 500, 512, 620, 640, 800, 992, 1000, 1024, 1240, 1250, 1280, 1550, 1600, 1922, 1984, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 31 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_31_37g41 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 62, 64, 74, 80, 100, 124, 128, 148, 160, 200, 248, 250, 256, 296, 310, 320, 370, 400, 496, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 31 ^ 9 * 37 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((41 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 31 ∧ t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_37g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 100, 128, 148, 160, 200, 250, 256, 296, 320, 370, 400, 500, 512, 592, 640, 740, 800, 1000, 1024, 1184, 1250, 1280, 1480, 1600, 1850, 2000, 2048, 2368, 2500, 2560, 2738, 2960, 3200, 3700, 4000, 4096, 4736, 5000, 5120, 5476, 5920, 6250, 6400, 7400, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_37_41g43 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 82, 100, 128, 148, 160, 164, 200, 250, 256, 296, 320, 328, 370, 400, 410, 500, 512, 592, 640, 656, 740, 800, 820, 1000, 1024, 1184, 1250, 1280, 1312, 1480, 1600, 1640, 1850, 2000, 2048, 2050, 2368, 2500, 2560, 2624, 2738, 2960, 3034, 3200, 3280, 3362, 3700, 4000, 4096, 4100, 4736, 5000, 5120, 5248, 5476, 5920, 6068, 6250, 6400, 6560, 6724, 7400, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 41 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((43 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) *
        (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_37_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 86, 100, 128, 148, 160, 172, 200, 250, 256, 296, 320, 344, 370, 400, 430, 500, 512, 592, 640, 688, 740, 800, 860, 1000, 1024, 1184, 1250, 1280, 1376, 1480, 1600, 1720, 1850, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_37_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 94, 100, 128, 148, 160, 188, 200, 250, 256, 296, 320, 370, 376, 400, 470, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_37_53g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 74, 80, 100, 106, 128, 148, 160, 200, 212, 250, 256, 296, 320, 370, 400, 424, 500, 512, 530, 592, 640, 740, 800, 848, 1000, 1024, 1060, 1184, 1250, 1280, 1480, 1600, 1696, 1850, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 37 ^ 9 * 53 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 37 ∧ t - 1 ≠ 53 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_41g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 82, 100, 128, 160, 164, 200, 250, 256, 320, 328, 400, 410, 500, 512, 640, 656, 800, 820, 1000, 1024, 1250, 1280, 1312, 1600, 1640, 2000, 2048, 2050, 2500, 2560, 2624, 3200, 3280, 3362, 4000, 4096, 4100, 5000, 5120, 5248, 6250, 6400, 6560, 6724, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 41 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 41 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_41_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 82, 86, 100, 128, 160, 164, 172, 200, 250, 256, 320, 328, 344, 400, 410, 430, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 41 ^ 9 * 43 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 41 ∧ t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_41_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 82, 94, 100, 128, 160, 164, 188, 200, 250, 256, 320, 328, 376, 400, 410, 470, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 41 ^ 9 * 47 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((41 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 41 ∧ t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((41 : ℕ) : ℚ) / (((41 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_43g47 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 86, 100, 128, 160, 172, 200, 250, 256, 320, 344, 400, 430, 500, 512, 640, 688, 800, 860, 1000, 1024, 1250, 1280, 1376, 1600, 1720, 2000, 2048, 2150, 2500, 2560, 2752, 3200, 3440, 3698, 4000, 4096, 4300, 5000, 5120, 5504, 6250, 6400, 6880, 7396, 8000, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 43 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((43 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((47 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 43 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) - 1)) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) *
        (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_47g53 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 94, 100, 128, 160, 188, 200, 250, 256, 320, 376, 400, 470, 500, 512, 640, 752, 800, 940, 1000, 1024, 1250, 1280, 1504, 1600, 1880, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 47 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((47 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((53 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 47 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((47 : ℕ) : ℚ) / (((47 : ℕ) : ℚ) - 1)) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) *
        (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_53g59 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 100, 106, 128, 160, 200, 212, 250, 256, 320, 400, 424, 500, 512, 530, 640, 800, 848, 1000, 1024, 1060, 1250, 1280, 1600, 1696, 2000, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 53 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((53 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((59 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 53 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((53 : ℕ) : ℚ) / (((53 : ℕ) : ℚ) - 1)) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) *
        (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_59g61 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 100, 118, 128, 160, 200, 236, 250, 256, 320, 400, 472, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 59 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((59 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((61 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((61 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 59 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((59 : ℕ) : ℚ) / (((59 : ℕ) : ℚ) - 1)) * (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) *
        (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q5_61g67 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 32, 40, 50, 64, 80, 100, 122, 128, 160, 200, 244, 250, 256, 320, 400, 488, 500, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 61 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((5 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((61 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((67 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((67 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 61 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((5 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) - 1) * (((61 : ℕ) : ℚ) / (((61 : ℕ) : ℚ) - 1)) * (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) *
        (((67 : ℕ) : ℚ) / (((67 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 28, 32, 56, 64, 98, 112, 128, 196, 224, 256, 392, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_11g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 22, 28, 32, 44, 56, 64, 88, 98, 112, 128, 154, 176, 196, 224, 242, 256, 308, 352, 392, 448, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 11 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_11_13g17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 22, 26, 28, 32, 44, 52, 56, 64, 88, 98, 104, 112, 128, 154, 176, 182, 196, 208, 224, 242, 256, 286, 308, 338, 352, 364, 392, 416, 448, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 11 ^ 9 * 13 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((17 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) *
        (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_11_17g19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 22, 28, 32, 34, 44, 56, 64, 68, 88, 98, 112, 128, 136, 154, 176, 196, 224, 238, 242, 256, 272, 308, 352, 374, 392, 448, 476, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 11 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((19 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_11_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 22, 28, 32, 38, 44, 56, 64, 76, 88, 98, 112, 128, 152, 154, 176, 196, 224, 242, 256, 266, 304, 308, 352, 392, 418, 448, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 11 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_13g17 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 26, 28, 32, 52, 56, 64, 98, 104, 112, 128, 182, 196, 208, 224, 256, 338, 364, 392, 416, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 13 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((17 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_17g19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 28, 32, 34, 56, 64, 68, 98, 112, 128, 136, 196, 224, 238, 256, 272, 392, 448, 476, 512, 544, 578, 686, 784, 896, 952, 1024, 1088, 1156, 1372, 1568, 1666, 1792, 1904, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((19 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 28, 32, 38, 56, 64, 76, 98, 112, 128, 152, 196, 224, 256, 266, 304, 392, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q7_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 14, 16, 28, 32, 46, 56, 64, 92, 98, 112, 128, 184, 196, 224, 256, 322, 368, 392, 448, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 7 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((7 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 7 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 44, 64, 88, 128, 176, 242, 256, 352, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_13g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 26, 32, 44, 52, 64, 88, 104, 128, 176, 208, 242, 256, 286, 338, 352, 416, 484, 512, 572, 676, 704, 832, 968, 1024, 1144, 1352, 1408, 1664, 1936, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 13 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_13_17g19 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 26, 32, 34, 44, 52, 64, 68, 88, 104, 128, 136, 176, 208, 242, 256, 272, 286, 338, 352, 374, 416, 442, 484, 512, 544, 572, 578, 676, 704, 748, 832, 884, 968, 1024, 1088, 1144, 1156, 1352, 1408, 1496, 1664, 1768, 1936, 2048, 2176, 2288, 2312, 2662, 2704, 2816, 2992, 3146, 3328, 3536, 3718, 3872, 4096, 4114, 4352, 4394, 4576, 4624, 4862, 5324, 5408, 5632, 5746, 5984, 6292, 6358, 6656, 7072, 7436, 7514, 7744, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 13 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((19 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) *
        (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_13_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 26, 32, 38, 44, 52, 64, 76, 88, 104, 128, 152, 176, 208, 242, 256, 286, 304, 338, 352, 416, 418, 484, 494, 512, 572, 608, 676, 704, 722, 832, 836, 968, 988, 1024, 1144, 1216, 1352, 1408, 1444, 1664, 1672, 1936, 1976, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 13 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_13_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 26, 32, 44, 46, 52, 64, 88, 92, 104, 128, 176, 184, 208, 242, 256, 286, 338, 352, 368, 416, 484, 506, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 13 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 13 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_17g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 34, 44, 64, 68, 88, 128, 136, 176, 242, 256, 272, 352, 374, 484, 512, 544, 578, 704, 748, 968, 1024, 1088, 1156, 1408, 1496, 1936, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_17_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 34, 38, 44, 64, 68, 76, 88, 128, 136, 152, 176, 242, 256, 272, 304, 352, 374, 418, 484, 512, 544, 578, 608, 646, 704, 722, 748, 836, 968, 1024, 1088, 1156, 1216, 1292, 1408, 1444, 1496, 1672, 1936, 2048, 2176, 2312, 2432, 2584, 2662, 2816, 2888, 2992, 3344, 3872, 4096, 4114, 4352, 4598, 4624, 4864, 5168, 5324, 5632, 5776, 5984, 6358, 6688, 7106, 7744, 7942, 8192, 8228, 8704, 9196, 9248, 9728, 9826, 10336, 10648, 10982, 11264, 11552, 11968, 12274, 12716, 13376, 13718, 14212, 15488, 15884, 16384, 16456, 17408, 18392, 18496, 19456, 19652, 20672, 21296, 21964, 22528, 23104, 23936, 24548, 25432, 26752, 27436, 28424, 29282, 30976, 31768, 32768, 32912, 34816, 36784, 36992, 38912, 39304, 41344, 42592, 43928, 45056, 45254, 46208, 47872, 49096, 50578, 50864, 53504, 54872, 56848, 58564, 61952, 63536, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 17 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_17_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 34, 44, 46, 64, 68, 88, 92, 128, 136, 176, 184, 242, 256, 272, 352, 368, 374, 484, 506, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 17 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_19g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 38, 44, 64, 76, 88, 128, 152, 176, 242, 256, 304, 352, 418, 484, 512, 608, 704, 722, 836, 968, 1024, 1216, 1408, 1444, 1672, 1936, 2048, 2432, 2662, 2816, 2888, 3344, 3872, 4096, 4598, 4864, 5324, 5632, 5776, 6688, 7744, 7942, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_19_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 38, 44, 46, 64, 76, 88, 92, 128, 152, 176, 184, 242, 256, 304, 352, 368, 418, 484, 506, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 19 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_19_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 38, 44, 58, 64, 76, 88, 116, 128, 152, 176, 232, 242, 256, 304, 352, 418, 464, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 19 ^ 9 * 29 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 44, 46, 64, 88, 92, 128, 176, 184, 242, 256, 352, 368, 484, 506, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 44, 58, 64, 88, 116, 128, 176, 232, 242, 256, 352, 464, 484, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 29 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q11_31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 22, 32, 44, 62, 64, 88, 124, 128, 176, 242, 248, 256, 352, 484, 496, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 11 ^ 9 * 31 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 11 ∧
        t - 1 ≠ 31 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 52, 64, 104, 128, 208, 256, 338, 416, 512, 676, 832, 1024, 1352, 1664, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_17g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 34, 52, 64, 68, 104, 128, 136, 208, 256, 272, 338, 416, 442, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_17_19g23 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 34, 38, 52, 64, 68, 76, 104, 128, 136, 152, 208, 256, 272, 304, 338, 416, 442, 494, 512, 544, 578, 608, 646, 676, 722, 832, 884, 988, 1024, 1088, 1156, 1216, 1292, 1352, 1444, 1664, 1768, 1976, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 17 ^ 9 * 19 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((23 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) *
        (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_17_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 34, 46, 52, 64, 68, 92, 104, 128, 136, 184, 208, 256, 272, 338, 368, 416, 442, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 17 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 17 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_19g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 38, 52, 64, 76, 104, 128, 152, 208, 256, 304, 338, 416, 494, 512, 608, 676, 722, 832, 988, 1024, 1216, 1352, 1444, 1664, 1976, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_19_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 38, 46, 52, 64, 76, 92, 104, 128, 152, 184, 208, 256, 304, 338, 368, 416, 494, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 19 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q13_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 26, 32, 46, 52, 64, 92, 104, 128, 184, 208, 256, 338, 368, 416, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 13 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((13 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 13 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((13 : ℕ) : ℚ) / (((13 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q17g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 64, 68, 128, 136, 256, 272, 512, 544, 578, 1024, 1088, 1156, 2048, 2176, 2312, 4096, 4352, 4624, 8192} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 92, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q17_19g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 38, 64, 68, 76, 128, 136, 152, 256, 272, 304, 512, 544, 578, 608, 646, 722, 1024, 1088, 1156, 1216, 1292, 1444, 2048} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 47, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q17_19_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 38, 46, 64, 68, 76, 92, 128, 136, 152, 184, 256, 272, 304, 368, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 19 ^ 9 * 23 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 19 ∧ t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1)) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q17_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 34, 46, 64, 68, 92, 128, 136, 184, 256, 272, 368, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 17 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((17 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 17 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((17 : ℕ) : ℚ) / (((17 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q19g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 38, 64, 76, 128, 152, 256, 304, 512, 608, 722, 1024, 1216, 1444, 2048, 2432, 2888, 4096, 4864, 5776, 8192, 9728, 11552, 13718, 16384, 19456, 23104, 27436, 32768, 38912, 46208, 54872, 65536} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 19 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 19 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 258, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q19_23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 38, 46, 64, 76, 92, 128, 152, 184, 256, 304, 368, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 19 ^ 9 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 19 ∧
        t - 1 ≠ 23 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1) * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q19_29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 38, 58, 64, 76, 116, 128, 152, 232, 256, 304, 464, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 19 ^ 9 * 29 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((19 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 19 ∧
        t - 1 ≠ 29 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((19 : ℕ) : ℚ) / (((19 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q23g29 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 23 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((23 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((29 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((29 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 23 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((23 : ℕ) : ℚ) / (((23 : ℕ) : ℚ) - 1) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) *
        (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q29g31 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 58, 64, 116, 128, 232, 256, 464, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 29 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((29 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((31 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((31 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 29 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((29 : ℕ) : ℚ) / (((29 : ℕ) : ℚ) - 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) *
        (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem cert_q31g37 : ∀ K : Finset ℕ, K = ({2, 4, 8, 16, 32, 62, 64, 124, 128, 248, 256, 496, 512} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 31 ^ 9 * 1 ^ 9 * 1 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * ((1 + 1 / ((31 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((37 : ℕ) : ℚ) ^ 2) *
        (1 + 1 / ((37 : ℕ) : ℚ) ^ 2)) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 31 ∧
        t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 24, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) - 1) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) * (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) *
        (((37 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - 1)) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- Four repeated odd primes u < v < w < x, 3 not dividing n: the exponent of 2 is at most 9,
unless 5 and 11 are both among them. -/
theorem quad_bound {n u v w x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (uv : u < v) (vw : v < w) (wx : w < x)
    (hex : ¬ (u = 5 ∧ (v = 11 ∨ (v = 7 ∧ w = 11))))
    (hS : ∀ z, z ∈ ({u, v, w, x} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) :
    padicValNat 2 n ≤ 9 := by
  have up : u.Prime := ((hS u).mp (by simp)).1
  have vp : v.Prime := ((hS v).mp (by simp)).1
  have wp : w.Prime := ((hS w).mp (by simp)).1
  have xp : x.Prime := ((hS x).mp (by simp)).1
  have hu5 : 5 ≤ u := by
    have h2 := ((hS u).mp (by simp)).2.1
    have hsq := ((hS u).mp (by simp)).2.2
    have u3 : u ≠ 3 := fun e => h3 (e ▸ (dvd_pow_self u (by decide : 2 ≠ 0)).trans hsq)
    have := up.two_le
    have := up.eq_two_or_odd
    omega
  have smallP : ∀ y : ℕ, y.Prime → 5 ≤ y → y < 73 →
      y = 5 ∨ y = 7 ∨ y = 11 ∨ y = 13 ∨ y = 17 ∨ y = 19 ∨ y = 23 ∨ y = 29 ∨ y = 31 ∨ y = 37 ∨ y = 41 ∨ y = 43 ∨ y = 47 ∨ y = 53 ∨ y = 59 ∨ y = 61 ∨ y = 67 ∨ y = 71 := by
    intro y hyp h5 h73
    interval_cases y <;> first
      | omega
      | exact absurd hyp (by norm_num)
  by_cases hu : 37 ≤ u
  · exact row4 (U := 37) (V := 37) (W := 37) (Y := 37) (b := 1) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_qg37 _ rfl).1 (cert_qg37 _ rfl).2
  · rcases smallP u up (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hv : 67 ≤ v
      · exact row4 (U := 5) (V := 67) (W := 67) (Y := 67) (b := 5) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5g67 _ rfl).1 (cert_q5g67 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · by_cases hw : 37 ≤ w
          · exact row4 (U := 5) (V := 7) (W := 37) (Y := 37) (b := 5) (c := 7) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_7g37 _ rfl).1 (cert_q5_7g37 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · exact absurd ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ hex
            · by_cases hx : 17 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 13) (Y := 17) (b := 5) (c := 7) (d := 13) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_7_13g17 _ rfl).1 (cert_q5_7_13g17 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 17) (Y := 29) (b := 5) (c := 7) (d := 17) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_7_17g29 _ rfl).1 (cert_q5_7_17g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 7) (W := 17) (Y := 19) (b := 5) (c := 7) (d := 17) (e := 19) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_7_17_19 _ rfl).1 (cert_q5_7_17_19 _ rfl).2
                · exact row4 (U := 5) (V := 7) (W := 17) (Y := 23) (b := 5) (c := 7) (d := 17) (e := 23) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_7_17_23 _ rfl).1 (cert_q5_7_17_23 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 23 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 19) (Y := 23) (b := 5) (c := 7) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_7_19g23 _ rfl).1 (cert_q5_7_19g23 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 23) (Y := 29) (b := 5) (c := 7) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_7_23g29 _ rfl).1 (cert_q5_7_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 31 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 29) (Y := 31) (b := 5) (c := 7) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_7_29g31 _ rfl).1 (cert_q5_7_29g31 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 7) (W := 31) (Y := 37) (b := 5) (c := 7) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_7_31g37 _ rfl).1 (cert_q5_7_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · exact absurd ⟨rfl, Or.inl rfl⟩ hex
        · by_cases hw : 61 ≤ w
          · exact row4 (U := 5) (V := 13) (W := 61) (Y := 61) (b := 5) (c := 13) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_13g61 _ rfl).1 (cert_q5_13g61 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 67 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 17) (Y := 67) (b := 5) (c := 13) (d := 17) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 514 (cert_q5_13_17g67 _ rfl).1 (cert_q5_13_17g67 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 19) (b := 5) (c := 13) (d := 17) (e := 19) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_19 _ rfl).1 (cert_q5_13_17_19 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 23) (b := 5) (c := 13) (d := 17) (e := 23) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_17_23 _ rfl).1 (cert_q5_13_17_23 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 29) (b := 5) (c := 13) (d := 17) (e := 29) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_17_29 _ rfl).1 (cert_q5_13_17_29 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 31) (b := 5) (c := 13) (d := 17) (e := 31) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_31 _ rfl).1 (cert_q5_13_17_31 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 37) (b := 5) (c := 13) (d := 17) (e := 37) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_13_17_37 _ rfl).1 (cert_q5_13_17_37 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 41) (b := 5) (c := 13) (d := 17) (e := 41) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_17_41 _ rfl).1 (cert_q5_13_17_41 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 43) (b := 5) (c := 13) (d := 17) (e := 43) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_43 _ rfl).1 (cert_q5_13_17_43 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 47) (b := 5) (c := 13) (d := 17) (e := 47) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_47 _ rfl).1 (cert_q5_13_17_47 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 53) (b := 5) (c := 13) (d := 17) (e := 53) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_17_53 _ rfl).1 (cert_q5_13_17_53 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 59) (b := 5) (c := 13) (d := 17) (e := 59) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_59 _ rfl).1 (cert_q5_13_17_59 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 17) (Y := 61) (b := 5) (c := 13) (d := 17) (e := 61) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_17_61 _ rfl).1 (cert_q5_13_17_61 _ rfl).2
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 19) (Y := 29) (b := 5) (c := 13) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_19g29 _ rfl).1 (cert_q5_13_19g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 13) (W := 19) (Y := 23) (b := 5) (c := 13) (d := 19) (e := 23) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_19_23 _ rfl).1 (cert_q5_13_19_23 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 23) (Y := 41) (b := 5) (c := 13) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_13_23g41 _ rfl).1 (cert_q5_13_23g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 13) (W := 23) (Y := 29) (b := 5) (c := 13) (d := 23) (e := 29) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_23_29 _ rfl).1 (cert_q5_13_23_29 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 23) (Y := 31) (b := 5) (c := 13) (d := 23) (e := 31) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_13_23_31 _ rfl).1 (cert_q5_13_23_31 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 23) (Y := 37) (b := 5) (c := 13) (d := 23) (e := 37) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_23_37 _ rfl).1 (cert_q5_13_23_37 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 29) (Y := 37) (b := 5) (c := 13) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_29g37 _ rfl).1 (cert_q5_13_29g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 13) (W := 29) (Y := 31) (b := 5) (c := 13) (d := 29) (e := 31) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_13_29_31 _ rfl).1 (cert_q5_13_29_31 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 31) (Y := 37) (b := 5) (c := 13) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_31g37 _ rfl).1 (cert_q5_13_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 37) (Y := 47) (b := 5) (c := 13) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_13_37g47 _ rfl).1 (cert_q5_13_37g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 13) (W := 37) (Y := 41) (b := 5) (c := 13) (d := 37) (e := 41) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_37_41 _ rfl).1 (cert_q5_13_37_41 _ rfl).2
                · exact row4 (U := 5) (V := 13) (W := 37) (Y := 43) (b := 5) (c := 13) (d := 37) (e := 43) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_37_43 _ rfl).1 (cert_q5_13_37_43 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 43 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 41) (Y := 43) (b := 5) (c := 13) (d := 41) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_13_41g43 _ rfl).1 (cert_q5_13_41g43 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 43) (Y := 47) (b := 5) (c := 13) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_43g47 _ rfl).1 (cert_q5_13_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 53 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 47) (Y := 53) (b := 5) (c := 13) (d := 47) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_47g53 _ rfl).1 (cert_q5_13_47g53 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 59 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 53) (Y := 59) (b := 5) (c := 13) (d := 53) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_53g59 _ rfl).1 (cert_q5_13_53g59 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 61 ≤ x
              · exact row4 (U := 5) (V := 13) (W := 59) (Y := 61) (b := 5) (c := 13) (d := 59) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_13_59g61 _ rfl).1 (cert_q5_13_59g61 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
        · by_cases hw : 71 ≤ w
          · exact row4 (U := 5) (V := 17) (W := 71) (Y := 71) (b := 5) (c := 17) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_17g71 _ rfl).1 (cert_q5_17g71 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 31 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 19) (Y := 31) (b := 5) (c := 17) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_17_19g31 _ rfl).1 (cert_q5_17_19g31 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 17) (W := 19) (Y := 23) (b := 5) (c := 17) (d := 19) (e := 23) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_19_23 _ rfl).1 (cert_q5_17_19_23 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 19) (Y := 29) (b := 5) (c := 17) (d := 19) (e := 29) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_17_19_29 _ rfl).1 (cert_q5_17_19_29 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 23) (Y := 47) (b := 5) (c := 17) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 514 (cert_q5_17_23g47 _ rfl).1 (cert_q5_17_23g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 17) (W := 23) (Y := 29) (b := 5) (c := 17) (d := 23) (e := 29) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_23_29 _ rfl).1 (cert_q5_17_23_29 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 23) (Y := 31) (b := 5) (c := 17) (d := 23) (e := 31) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_17_23_31 _ rfl).1 (cert_q5_17_23_31 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 23) (Y := 37) (b := 5) (c := 17) (d := 23) (e := 37) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_17_23_37 _ rfl).1 (cert_q5_17_23_37 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 23) (Y := 41) (b := 5) (c := 17) (d := 23) (e := 41) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_23_41 _ rfl).1 (cert_q5_17_23_41 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 23) (Y := 43) (b := 5) (c := 17) (d := 23) (e := 43) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_23_43 _ rfl).1 (cert_q5_17_23_43 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 29) (Y := 41) (b := 5) (c := 17) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_17_29g41 _ rfl).1 (cert_q5_17_29g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 17) (W := 29) (Y := 31) (b := 5) (c := 17) (d := 29) (e := 31) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_17_29_31 _ rfl).1 (cert_q5_17_29_31 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 29) (Y := 37) (b := 5) (c := 17) (d := 29) (e := 37) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_29_37 _ rfl).1 (cert_q5_17_29_37 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 31) (Y := 37) (b := 5) (c := 17) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_31g37 _ rfl).1 (cert_q5_17_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 59 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 37) (Y := 59) (b := 5) (c := 17) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_17_37g59 _ rfl).1 (cert_q5_17_37g59 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 17) (W := 37) (Y := 41) (b := 5) (c := 17) (d := 37) (e := 41) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_37_41 _ rfl).1 (cert_q5_17_37_41 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 37) (Y := 43) (b := 5) (c := 17) (d := 37) (e := 43) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_37_43 _ rfl).1 (cert_q5_17_37_43 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 37) (Y := 47) (b := 5) (c := 17) (d := 37) (e := 47) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_37_47 _ rfl).1 (cert_q5_17_37_47 _ rfl).2
                · exact row4 (U := 5) (V := 17) (W := 37) (Y := 53) (b := 5) (c := 17) (d := 37) (e := 53) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_37_53 _ rfl).1 (cert_q5_17_37_53 _ rfl).2
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 41) (Y := 47) (b := 5) (c := 17) (d := 41) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q5_17_41g47 _ rfl).1 (cert_q5_17_41g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · exact row4 (U := 5) (V := 17) (W := 41) (Y := 43) (b := 5) (c := 17) (d := 41) (e := 43) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_41_43 _ rfl).1 (cert_q5_17_41_43 _ rfl).2
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 43) (Y := 47) (b := 5) (c := 17) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_17_43g47 _ rfl).1 (cert_q5_17_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 53 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 47) (Y := 53) (b := 5) (c := 17) (d := 47) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_47g53 _ rfl).1 (cert_q5_17_47g53 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 59 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 53) (Y := 59) (b := 5) (c := 17) (d := 53) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_53g59 _ rfl).1 (cert_q5_17_53g59 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 61 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 59) (Y := 61) (b := 5) (c := 17) (d := 59) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_59g61 _ rfl).1 (cert_q5_17_59g61 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 67 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 61) (Y := 67) (b := 5) (c := 17) (d := 61) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_17_61g67 _ rfl).1 (cert_q5_17_61g67 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 71 ≤ x
              · exact row4 (U := 5) (V := 17) (W := 67) (Y := 71) (b := 5) (c := 17) (d := 67) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_17_67g71 _ rfl).1 (cert_q5_17_67g71 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
        · by_cases hw : 41 ≤ w
          · exact row4 (U := 5) (V := 19) (W := 41) (Y := 41) (b := 5) (c := 19) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_19g41 _ rfl).1 (cert_q5_19g41 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 5) (V := 19) (W := 23) (Y := 29) (b := 5) (c := 19) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_19_23g29 _ rfl).1 (cert_q5_19_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 31 ≤ x
              · exact row4 (U := 5) (V := 19) (W := 29) (Y := 31) (b := 5) (c := 19) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_19_29g31 _ rfl).1 (cert_q5_19_29g31 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 19) (W := 31) (Y := 37) (b := 5) (c := 19) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_19_31g37 _ rfl).1 (cert_q5_19_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 19) (W := 37) (Y := 41) (b := 5) (c := 19) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_19_37g41 _ rfl).1 (cert_q5_19_37g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 53 ≤ w
          · exact row4 (U := 5) (V := 23) (W := 53) (Y := 53) (b := 5) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_23g53 _ rfl).1 (cert_q5_23g53 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 31 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 29) (Y := 31) (b := 5) (c := 23) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_23_29g31 _ rfl).1 (cert_q5_23_29g31 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 31) (Y := 37) (b := 5) (c := 23) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_23_31g37 _ rfl).1 (cert_q5_23_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 37) (Y := 41) (b := 5) (c := 23) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_23_37g41 _ rfl).1 (cert_q5_23_37g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 43 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 41) (Y := 43) (b := 5) (c := 23) (d := 41) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_23_41g43 _ rfl).1 (cert_q5_23_41g43 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 43) (Y := 47) (b := 5) (c := 23) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_23_43g47 _ rfl).1 (cert_q5_23_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 53 ≤ x
              · exact row4 (U := 5) (V := 23) (W := 47) (Y := 53) (b := 5) (c := 23) (d := 47) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_23_47g53 _ rfl).1 (cert_q5_23_47g53 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 47 ≤ w
          · exact row4 (U := 5) (V := 29) (W := 47) (Y := 47) (b := 5) (c := 29) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_29g47 _ rfl).1 (cert_q5_29g47 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 37 ≤ x
              · exact row4 (U := 5) (V := 29) (W := 31) (Y := 37) (b := 5) (c := 29) (d := 31) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_29_31g37 _ rfl).1 (cert_q5_29_31g37 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 29) (W := 37) (Y := 41) (b := 5) (c := 29) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_29_37g41 _ rfl).1 (cert_q5_29_37g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 43 ≤ x
              · exact row4 (U := 5) (V := 29) (W := 41) (Y := 43) (b := 5) (c := 29) (d := 41) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_29_41g43 _ rfl).1 (cert_q5_29_41g43 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 29) (W := 43) (Y := 47) (b := 5) (c := 29) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_29_43g47 _ rfl).1 (cert_q5_29_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 41 ≤ w
          · exact row4 (U := 5) (V := 31) (W := 41) (Y := 41) (b := 5) (c := 31) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_31g41 _ rfl).1 (cert_q5_31g41 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 41 ≤ x
              · exact row4 (U := 5) (V := 31) (W := 37) (Y := 41) (b := 5) (c := 31) (d := 37) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_31_37g41 _ rfl).1 (cert_q5_31_37g41 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 59 ≤ w
          · exact row4 (U := 5) (V := 37) (W := 59) (Y := 59) (b := 5) (c := 37) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_37g59 _ rfl).1 (cert_q5_37g59 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 43 ≤ x
              · exact row4 (U := 5) (V := 37) (W := 41) (Y := 43) (b := 5) (c := 37) (d := 41) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_37_41g43 _ rfl).1 (cert_q5_37_41g43 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 37) (W := 43) (Y := 47) (b := 5) (c := 37) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_37_43g47 _ rfl).1 (cert_q5_37_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 53 ≤ x
              · exact row4 (U := 5) (V := 37) (W := 47) (Y := 53) (b := 5) (c := 37) (d := 47) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_37_47g53 _ rfl).1 (cert_q5_37_47g53 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 59 ≤ x
              · exact row4 (U := 5) (V := 37) (W := 53) (Y := 59) (b := 5) (c := 37) (d := 53) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_37_53g59 _ rfl).1 (cert_q5_37_53g59 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 53 ≤ w
          · exact row4 (U := 5) (V := 41) (W := 53) (Y := 53) (b := 5) (c := 41) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_41g53 _ rfl).1 (cert_q5_41g53 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 47 ≤ x
              · exact row4 (U := 5) (V := 41) (W := 43) (Y := 47) (b := 5) (c := 41) (d := 43) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_41_43g47 _ rfl).1 (cert_q5_41_43g47 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 53 ≤ x
              · exact row4 (U := 5) (V := 41) (W := 47) (Y := 53) (b := 5) (c := 41) (d := 47) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_41_47g53 _ rfl).1 (cert_q5_41_47g53 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 47 ≤ w
          · exact row4 (U := 5) (V := 43) (W := 47) (Y := 47) (b := 5) (c := 43) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q5_43g47 _ rfl).1 (cert_q5_43g47 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 53 ≤ w
          · exact row4 (U := 5) (V := 47) (W := 53) (Y := 53) (b := 5) (c := 47) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_47g53 _ rfl).1 (cert_q5_47g53 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 59 ≤ w
          · exact row4 (U := 5) (V := 53) (W := 59) (Y := 59) (b := 5) (c := 53) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q5_53g59 _ rfl).1 (cert_q5_53g59 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 61 ≤ w
          · exact row4 (U := 5) (V := 59) (W := 61) (Y := 61) (b := 5) (c := 59) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_59g61 _ rfl).1 (cert_q5_59g61 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 67 ≤ w
          · exact row4 (U := 5) (V := 61) (W := 67) (Y := 67) (b := 5) (c := 61) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q5_61g67 _ rfl).1 (cert_q5_61g67 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
    · by_cases hv : 29 ≤ v
      · exact row4 (U := 7) (V := 29) (W := 29) (Y := 29) (b := 7) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7g29 _ rfl).1 (cert_q7g29 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · by_cases hw : 23 ≤ w
          · exact row4 (U := 7) (V := 11) (W := 23) (Y := 23) (b := 7) (c := 11) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_11g23 _ rfl).1 (cert_q7_11g23 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · by_cases hx : 17 ≤ x
              · exact row4 (U := 7) (V := 11) (W := 13) (Y := 17) (b := 7) (c := 11) (d := 13) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_11_13g17 _ rfl).1 (cert_q7_11_13g17 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 19 ≤ x
              · exact row4 (U := 7) (V := 11) (W := 17) (Y := 19) (b := 7) (c := 11) (d := 17) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_11_17g19 _ rfl).1 (cert_q7_11_17g19 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 23 ≤ x
              · exact row4 (U := 7) (V := 11) (W := 19) (Y := 23) (b := 7) (c := 11) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_11_19g23 _ rfl).1 (cert_q7_11_19g23 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 17 ≤ w
          · exact row4 (U := 7) (V := 13) (W := 17) (Y := 17) (b := 7) (c := 13) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_13g17 _ rfl).1 (cert_q7_13g17 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 19 ≤ w
          · exact row4 (U := 7) (V := 17) (W := 19) (Y := 19) (b := 7) (c := 17) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q7_17g19 _ rfl).1 (cert_q7_17g19 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 23 ≤ w
          · exact row4 (U := 7) (V := 19) (W := 23) (Y := 23) (b := 7) (c := 19) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_19g23 _ rfl).1 (cert_q7_19g23 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 7) (V := 23) (W := 29) (Y := 29) (b := 7) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q7_23g29 _ rfl).1 (cert_q7_23g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 37 ≤ v
      · exact row4 (U := 11) (V := 37) (W := 37) (Y := 37) (b := 11) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11g37 _ rfl).1 (cert_q11g37 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 11) (V := 13) (W := 29) (Y := 29) (b := 11) (c := 13) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q11_13g29 _ rfl).1 (cert_q11_13g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 19 ≤ x
              · exact row4 (U := 11) (V := 13) (W := 17) (Y := 19) (b := 11) (c := 13) (d := 17) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q11_13_17g19 _ rfl).1 (cert_q11_13_17g19 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 23 ≤ x
              · exact row4 (U := 11) (V := 13) (W := 19) (Y := 23) (b := 11) (c := 13) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q11_13_19g23 _ rfl).1 (cert_q11_13_19g23 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 11) (V := 13) (W := 23) (Y := 29) (b := 11) (c := 13) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_13_23g29 _ rfl).1 (cert_q11_13_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 11) (V := 17) (W := 29) (Y := 29) (b := 11) (c := 17) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q11_17g29 _ rfl).1 (cert_q11_17g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 23 ≤ x
              · exact row4 (U := 11) (V := 17) (W := 19) (Y := 23) (b := 11) (c := 17) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q11_17_19g23 _ rfl).1 (cert_q11_17_19g23 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 11) (V := 17) (W := 23) (Y := 29) (b := 11) (c := 17) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_17_23g29 _ rfl).1 (cert_q11_17_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 31 ≤ w
          · exact row4 (U := 11) (V := 19) (W := 31) (Y := 31) (b := 11) (c := 19) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q11_19g31 _ rfl).1 (cert_q11_19g31 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 11) (V := 19) (W := 23) (Y := 29) (b := 11) (c := 19) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_19_23g29 _ rfl).1 (cert_q11_19_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 31 ≤ x
              · exact row4 (U := 11) (V := 19) (W := 29) (Y := 31) (b := 11) (c := 19) (d := 29) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_19_29g31 _ rfl).1 (cert_q11_19_29g31 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 11) (V := 23) (W := 29) (Y := 29) (b := 11) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_23g29 _ rfl).1 (cert_q11_23g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 31 ≤ w
          · exact row4 (U := 11) (V := 29) (W := 31) (Y := 31) (b := 11) (c := 29) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_29g31 _ rfl).1 (cert_q11_29g31 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 37 ≤ w
          · exact row4 (U := 11) (V := 31) (W := 37) (Y := 37) (b := 11) (c := 31) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q11_31g37 _ rfl).1 (cert_q11_31g37 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 29 ≤ v
      · exact row4 (U := 13) (V := 29) (W := 29) (Y := 29) (b := 13) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q13g29 _ rfl).1 (cert_q13g29 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 13) (V := 17) (W := 29) (Y := 29) (b := 13) (c := 17) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q13_17g29 _ rfl).1 (cert_q13_17g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 23 ≤ x
              · exact row4 (U := 13) (V := 17) (W := 19) (Y := 23) (b := 13) (c := 17) (d := 19) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q13_17_19g23 _ rfl).1 (cert_q13_17_19g23 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 13) (V := 17) (W := 23) (Y := 29) (b := 13) (c := 17) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q13_17_23g29 _ rfl).1 (cert_q13_17_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 13) (V := 19) (W := 29) (Y := 29) (b := 13) (c := 19) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q13_19g29 _ rfl).1 (cert_q13_19g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 13) (V := 19) (W := 23) (Y := 29) (b := 13) (c := 19) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q13_19_23g29 _ rfl).1 (cert_q13_19_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 13) (V := 23) (W := 29) (Y := 29) (b := 13) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q13_23g29 _ rfl).1 (cert_q13_23g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 29 ≤ v
      · exact row4 (U := 17) (V := 29) (W := 29) (Y := 29) (b := 17) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 92 (cert_q17g29 _ rfl).1 (cert_q17g29 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 17) (V := 19) (W := 29) (Y := 29) (b := 17) (c := 19) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 47 (cert_q17_19g29 _ rfl).1 (cert_q17_19g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hx : 29 ≤ x
              · exact row4 (U := 17) (V := 19) (W := 23) (Y := 29) (b := 17) (c := 19) (d := 23) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q17_19_23g29 _ rfl).1 (cert_q17_19_23g29 _ rfl).2
              · rcases smallP x xp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
                · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 17) (V := 23) (W := 29) (Y := 29) (b := 17) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q17_23g29 _ rfl).1 (cert_q17_23g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 31 ≤ v
      · exact row4 (U := 19) (V := 31) (W := 31) (Y := 31) (b := 19) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 258 (cert_q19g31 _ rfl).1 (cert_q19g31 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · by_cases hw : 29 ≤ w
          · exact row4 (U := 19) (V := 23) (W := 29) (Y := 29) (b := 19) (c := 23) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q19_23g29 _ rfl).1 (cert_q19_23g29 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · by_cases hw : 31 ≤ w
          · exact row4 (U := 19) (V := 29) (W := 31) (Y := 31) (b := 19) (c := 29) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q19_29g31 _ rfl).1 (cert_q19_29g31 _ rfl).2
          · rcases smallP w wp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 29 ≤ v
      · exact row4 (U := 23) (V := 29) (W := 29) (Y := 29) (b := 23) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q23g29 _ rfl).1 (cert_q23g29 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 31 ≤ v
      · exact row4 (U := 29) (V := 31) (W := 31) (Y := 31) (b := 29) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q29g31 _ rfl).1 (cert_q29g31 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · by_cases hv : 37 ≤ v
      · exact row4 (U := 31) (V := 37) (W := 37) (Y := 37) (b := 31) (c := 1) (d := 1) (e := 1) hn h3 hS uv vw wx (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ 24 (cert_q31g37 _ rfl).1 (cert_q31g37 _ rfl).2
      · rcases smallP v vp (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Three repeated odd primes in any order: the exponent of 2 is at most 9, unless the set is
5, 11, 17 and each of the eight primes divides n. -/
theorem triple_any {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hc3 : S.card = 3)
    (hE : ¬ (S = ({5, 11, 17} : Finset ℕ) ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n ∧ 79 ∣ n ∧ 109 ∣ n ∧ 127 ∣ n)) :
    padicValNat 2 n ≤ 9 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc3
  have key : ∀ a b c : ℕ, a < b → b < c → ({a, b, c} : Finset ℕ) = {x, y, z} →
      padicValNat 2 n ≤ 9 := by
    intro a b c hab hbc e
    have hS' : ∀ t, t ∈ ({a, b, c} : Finset ℕ) ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n := by
      rw [e]
      exact hS
    have hne : ¬ (a = 5 ∧ b = 11 ∧ c = 17 ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n ∧ 79 ∣ n ∧ 109 ∣ n ∧ 127 ∣ n) := by
      rintro ⟨rfl, rfl, rfl, hd⟩
      exact hE ⟨e.symm, hd⟩
    exact ternary_bound hn h3 hab hbc hne hS'
  clear hE
  rcases lt_or_gt_of_ne hxy with o1 | o1 <;> rcases lt_or_gt_of_ne hxz with o2 | o2 <;>
    rcases lt_or_gt_of_ne hyz with o3 | o3
  · exact key x y z o1 o3 rfl
  · exact key x z y o2 o3 (by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto)
  · omega
  · exact key z x y o2 o1 (by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto)
  · exact key y x z o1 o2 (by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto)
  · omega
  · exact key y z x o3 o2 (by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto)
  · exact key z y x o3 o1 (by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto)

set_option maxRecDepth 100000 in
theorem cert_y3 : ∀ K : Finset ℕ, K = ({2, 4, 8, 10, 16, 20, 22, 32, 34, 40, 44, 50, 64, 68, 80, 88, 100, 110, 128, 136, 160, 170, 176, 200, 220, 242, 250, 256, 272, 320, 340, 352, 374, 400, 440, 484, 500, 512, 544, 550, 578, 640, 680, 704, 748, 800, 850, 880, 968, 1000, 1024, 1088, 1100, 1156, 1210, 1250, 1280, 1360, 1408, 1496, 1600, 1700, 1760, 1870, 1936, 2000, 2048, 2176, 2200, 2312, 2420, 2500, 2560, 2662, 2720, 2750, 2816, 2890, 2992, 3200, 3400, 3520, 3740, 3872, 4000, 4096, 4114, 4250, 4352, 4400, 4624, 4840, 5000, 5120, 5324, 5440, 5500, 5632, 5780, 5984, 6050, 6250, 6358, 6400, 6800, 7040, 7480, 7744, 8000, 8192, 8228, 8500, 8704, 8800, 9248, 9350, 9680, 9826, 10000, 10240, 10648, 10880, 11000, 11264, 11560, 11968, 12100, 12500, 12716, 12800, 13310, 13600, 13750, 14080, 14450, 14960, 15488, 16000, 16384} : Finset ℕ) →
    (∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t / 2) ∣ 2 ^ 20 * 5 ^ 9 * 11 ^ 9 * 17 ^ 9 * 1 ^ 9) ∧
    1025 / 1024 * (891576 / 874225) * ∏ t ∈ K.filter (fun t => (t - 1) % 3 = 1 ∧ 2 ≤ t - 1 ∧ t - 1 ≠ 5 ∧
        t - 1 ≠ 11 ∧ t - 1 ≠ 17 ∧ t - 1 ≠ 1 ∧ ∀ f ∈ Finset.range 130, 2 ≤ f → f < t - 1 → ¬ f ∣ t - 1),
        ((t : ℚ) / ((t : ℚ) - 2)) <
      2 * (1 - 2 * ((187 / 128) - ∑ t ∈ K, 1 / (t : ℚ))) := by
  intro K hK
  subst hK
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- If 19, 79 and 109 are simple primes of a unitary perfect n, then 5^3 divides n: the factors
20, 80 and 110 of the unitary divisor sum carry three factors 5. -/
theorem five_cubed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (d19 : 19 ∣ n) (d79 : 79 ∣ n) (d109 : 109 ∣ n)
    (s19 : ¬ 19 ^ 2 ∣ n) (s79 : ¬ 79 ^ 2 ∣ n) (s109 : ¬ 109 ^ 2 ∣ n) : 5 ^ 3 ∣ n := by
  have one (q : ℕ) (qp : q.Prime) (dq : q ∣ n) (sq : ¬ q ^ 2 ∣ n) : n.factorization q = 1 := by
    have pos := qp.factorization_pos_of_dvd hn.2.ne' dq
    by_contra other
    exact sq ((qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega))
  have sub : ({19, 79, 109} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, d19, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, d79, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, d109, hn.2.ne'⟩
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1 + z ^ n.factorization z) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,
    prod_insert (by decide), prod_insert (by decide), prod_singleton,
    one 19 (by norm_num) d19 s19, one 79 (by norm_num) d79 s79, one 109 (by norm_num) d109 s109] at dv
  norm_num at dv
  clear one sub d19 d79 d109 s19 s79 s109
  have h : 125 ∣ n := by omega
  exact h

/-- The set 5, 11, 17 when 19, 79 and 109 divide n: then 5^3 divides n, the coefficient of 5 drops
to 1 + 1/125, and the row closes. -/
theorem special_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ z, z ∈ ({5, 11, 17} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (d19 : 19 ∣ n) (d79 : 79 ∣ n) (d109 : 109 ∣ n) : padicValNat 2 n ≤ 9 := by
  have simple (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (hq : q ∉ ({5, 11, 17} : Finset ℕ)) :
      ¬ q ^ 2 ∣ n := fun h => hq ((hS q).mpr ⟨qp, q2, h⟩)
  have h125 := five_cubed hn d19 d79 d109 (simple 19 (by norm_num) (by decide) (by decide))
    (simple 79 (by norm_num) (by decide) (by decide)) (simple 109 (by norm_num) (by decide) (by decide))
  have e5 : 3 ≤ n.factorization 5 := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp h125
  have e11 : 2 ≤ n.factorization 11 :=
    (((hS 11).mp (by simp)).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 11).mp (by simp)).2.2
  have e17 : 2 ≤ n.factorization 17 :=
    (((hS 17).mp (by simp)).1.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 17).mp (by simp)).2.2
  have hM : ∏ z ∈ ({5, 11, 17} : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) ≤ (187 / 128) := by
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    norm_num
  have hC : ((∏ p ∈ ({5, 11, 17} : Finset ℕ), (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ ({5, 11, 17} : Finset ℕ), p ^ n.factorization p : ℕ) : ℚ) ≤ (891576 / 874225) := by
    push_cast
    rw [← Finset.prod_div_distrib, prod_insert (by decide), prod_insert (by decide), prod_singleton]
    have p5 := power_le ((5 : ℕ) : ℚ) _ 3 (by norm_num) e5
    have p11 := power_le ((11 : ℕ) : ℚ) _ 2 (by norm_num) e11
    have p17 := power_le ((17 : ℕ) : ℚ) _ 2 (by norm_num) e17
    calc _ ≤ (1 + 1 / ((5 : ℕ) : ℚ) ^ 3) * ((1 + 1 / ((11 : ℕ) : ℚ) ^ 2) * (1 + 1 / ((17 : ℕ) : ℚ) ^ 2)) :=
          mul_le_mul p5 (mul_le_mul p11 p17 (by positivity) (by positivity)) (by positivity)
            (by positivity)
      _ ≤ (891576 / 874225) := by norm_num
  exact row_core hn h3 {5, 11, 17} hS _ 130 5 11 17 1 (187 / 128) (891576 / 874225) (Or.inr (by simp))
    (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl) hM hC (cert_y3 _ rfl).1 (cert_y3 _ rfl).2

/-- Three repeated odd primes, 3 not dividing n: the exponent of 2 is at most 9. -/
theorem triple_all {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) (S : Finset ℕ)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hc3 : S.card = 3) :
    padicValNat 2 n ≤ 9 := by
  by_cases hE : S = ({5, 11, 17} : Finset ℕ) ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n ∧ 67 ∣ n ∧ 79 ∣ n ∧ 109 ∣ n ∧ 127 ∣ n
  · obtain ⟨hE0, q7, q19, q31, q43, q67, q79, q109, q127⟩ := hE
    rw [hE0] at hS
    exact special_bound hn h3 hS q19 q79 q109
  · exact triple_any hn h3 S hS hc3 hE

-- Exactly four repeated odd primes, 5 and 11 among them.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    S.card = 4 → 5 ∈ S → 11 ∈ S →
    padicValNat 2 n ≤ A

-- Exactly five repeated odd primes.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    S.card = 5 →
    padicValNat 2 n ≤ A

-- Exactly six repeated odd primes.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    S.card = 6 →
    padicValNat 2 n ≤ A

-- At least seven repeated odd primes, and the product of z / (z - 1) over them is large: above
-- 7/6 when 7 divides n exactly once (above 6/5 if in addition 31 is not a simple prime of n), and
-- above 13/10 when 7 is not a simple prime of n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    7 ≤ S.card →
    7 / 6 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) →
    (7 ∣ n → ¬ 7 ^ 2 ∣ n → (31 ∣ n → 31 ^ 2 ∣ n) → 6 / 5 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) →
    ((7 ∣ n → 7 ^ 2 ∣ n) → 13 / 10 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2.H1 := by
  intro h1 h2 h3' h4'
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3'
  obtain ⟨A4, hA4⟩ := h4'
  refine ⟨max (max (max (max A1 A2) A3) A4) 9, ?_⟩
  intro n hn h3 S hS hcard hadm
  have b1 : A1 ≤ max (max (max (max A1 A2) A3) A4) 9 :=
    (((le_max_left A1 A2).trans (le_max_left _ A3)).trans (le_max_left _ A4)).trans (le_max_left _ 9)
  have b2 : A2 ≤ max (max (max (max A1 A2) A3) A4) 9 :=
    (((le_max_right A1 A2).trans (le_max_left _ A3)).trans (le_max_left _ A4)).trans (le_max_left _ 9)
  have b3 : A3 ≤ max (max (max (max A1 A2) A3) A4) 9 :=
    ((le_max_right _ A3).trans (le_max_left _ A4)).trans (le_max_left _ 9)
  have b4 : A4 ≤ max (max (max (max A1 A2) A3) A4) 9 :=
    (le_max_right _ A4).trans (le_max_left _ 9)
  by_cases h7c : 7 ≤ S.card
  · by_cases hM : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 7 / 6
    · exact (mass_bound hn h3 S hS hM).trans (le_max_right _ _)
    by_cases h31 : (31 ∣ n → 31 ^ 2 ∣ n) ∧ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 6 / 5
    · exact (mass_bound31 hn h3 S hS h31.1 h31.2).trans (le_max_right _ _)
    by_cases h7 : (7 ∣ n → 7 ^ 2 ∣ n) ∧ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 13 / 10
    · exact (mass_bound7 hn h3 S hS h7.1 h7.2).trans (le_max_right _ _)
    exact (hA4 n hn h3 S hS h7c (not_le.mp hM)
      (fun _ _ hs => not_le.mp fun hle => h31 ⟨hs, hle⟩)
      (fun hs => not_le.mp fun hle => h7 ⟨hs, hle⟩)).trans b4
  by_cases h6 : S.card = 6
  · exact (hA3 n hn h3 S hS h6).trans b3
  by_cases h5 : S.card = 5
  · exact (hA2 n hn h3 S hS h5).trans b2
  by_cases h4 : S.card = 4
  · obtain ⟨u, v, w, x, uv, vw, wx, rfl⟩ := sorted4 S h4
    by_cases hE4 : u = 5 ∧ (v = 11 ∨ (v = 7 ∧ w = 11))
    · refine (hA1 n hn h3 _ hS h4 ?_ ?_).trans b1
      · rw [hE4.1]
        simp
      · rcases hE4.2 with e | e
        · rw [e]
          simp
        · rw [e.2]
          simp
    · exact (quad_bound hn h3 uv vw wx hE4 hS).trans (le_max_right _ _)
  · exact (triple_all hn h3 S hS (by omega)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2
