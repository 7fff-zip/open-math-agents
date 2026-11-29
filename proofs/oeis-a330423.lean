import OMAStatements.S_oeis_a330423

/-!
The limit follows from the bound for the least nontrivial reduced quadratic
residue in Soundararajan and Vargas, *The least quadratic residue and integers
represented by quadratic forms*, Theorem 1.1 and equation (2):
https://arxiv.org/html/2607.29566v1 .

The proof below needs only a polynomial bound for the supply of primes.
It uses the elementary prime-count argument from the A077128 development,
adapted from Mathlib's proof of Bertrand's postulate. Hensel lifting and
the Chinese remainder theorem turn matching signatures into a coprime
nonsquare product that is a square modulo the given modulus.
-/

namespace SmallQuadraticResidue

open Polynomial

private theorem square_of_hensel {p : ℕ} [Fact p.Prime] (r : ℕ) (x : ℤ_[p])
    (h : ‖x ^ 2 - (r : ℤ_[p])‖ < ‖2 * x‖ ^ 2)
    (e : ℕ) : IsSquare (r : ZMod (p ^ e)) := by
  let F : Polynomial ℤ_[p] := X ^ 2 - C (r : ℤ_[p])
  have heval (z : ℤ_[p]) : F.aeval z = z ^ 2 - (r : ℤ_[p]) := by simp [F]
  have hder (z : ℤ_[p]) : F.derivative.aeval z = 2 * z := by
    simp only [F, derivative_sub, derivative_X_sq, derivative_C, sub_zero, map_mul,
      aeval_X, map_ofNat]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := x) (by
    simpa only [heval, hder] using h)
  refine (isSquare_iff_exists_sq _).2 ⟨PadicInt.toZModPow e z, ?_⟩
  have hz' := sub_eq_zero.mp ((heval z).symm.trans hz)
  simpa only [map_pow, map_natCast] using congrArg (PadicInt.toZModPow e) hz'.symm

set_option maxHeartbeats 800000 in
theorem square_odd_prime_power {p r : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hcop : p.Coprime r)
    (hr : IsSquare (r : ZMod p)) (e : ℕ) : IsSquare (r : ZMod (p ^ e)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).1 hr
  have hx' : (x.val : ZMod p) ^ 2 = (r : ZMod p) := by simpa using hx.symm
  have hxunit : p.Coprime x.val := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hbad
    have hx0 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).2 hbad
    have hr0 : (r : ZMod p) = 0 := by simpa [hx0] using hx'.symm
    exact (hp.coprime_iff_not_dvd.mp hcop) ((ZMod.natCast_eq_zero_iff r p).1 hr0)
  have htwo : p.Coprime 2 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact h₂ (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have hdvd : (p : ℤ) ∣ (x.val : ℤ)^2 - (r : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [hx', sub_self])
  have hsmall := (PadicInt.norm_int_lt_one_iff_dvd _).2 hdvd
  have hunit : ‖((2 * x.val : ℕ) : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (htwo.mul_right hxunit)
  apply square_of_hensel r (x.val : ℤ_[p]) _ e
  have he : (2 : ℤ_[p]) * (x.val : ℤ_[p]) = ((2 * x.val : ℕ) : ℤ_[p]) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [he, hunit, one_pow]
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using hsmall

set_option maxHeartbeats 800000 in
theorem square_two_power {r : ℕ} (h : r % 8 = 1) (e : ℕ) : IsSquare (r : ZMod (2 ^ e)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ (1 : ℤ) ^ 2 - (r : ℤ) := by
    norm_num
    exact Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hsmall := (PadicInt.norm_int_le_pow_iff_dvd (p := 2)).2 hd
  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  apply square_of_hensel r 1 _ e
  rw [mul_one, htwo]
  have hfrac : (2 : ℝ) ^ (-3 : ℤ) < ((2 : ℝ)⁻¹)^2 := by norm_num
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] using hsmall.trans_lt hfrac

private theorem square_mod_mul {m n r : ℕ} (hcop : m.Coprime n)
    (hm : IsSquare (r : ZMod m)) (hn : IsSquare (r : ZMod n)) :
    IsSquare (r : ZMod (m*n)) := by
  let E := ZMod.chineseRemainder hcop
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).1 hm
  obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).1 hn
  refine (isSquare_iff_exists_sq _).2 ⟨E.symm (x,y), E.injective ?_⟩
  rw [map_pow, RingEquiv.apply_symm_apply, map_natCast]
  exact Prod.ext hx hy

end SmallQuadraticResidue

namespace SmallQuadraticResidue

private theorem square_of_prime_powers {n r : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, IsSquare (r : ZMod (p ^ n.factorization p))) :
    IsSquare (r : ZMod n) := by
  have hprod (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
      IsSquare (r : ZMod (∏ p ∈ S, p ^ n.factorization p)) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact ⟨0, Subsingleton.elim _ _⟩
    | @insert p S hpS ih =>
      rw [Finset.prod_insert hpS]
      have hp := hS (Finset.mem_insert_self p S)
      have hsub : S ⊆ n.primeFactors := fun q hq => hS (Finset.mem_insert_of_mem hq)
      have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ S, q ^ n.factorization q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors (hsub hq)) fun he => hpS (he ▸ hq)
      exact square_mod_mul hcop (h p hp) (ih hsub)
  have hh := hprod n.primeFactors (fun _ hq => hq)
  exact Eq.mpr (congrArg (fun m : ℕ => IsSquare (r : ZMod m))
    (Nat.prod_primeFactors_pow_factorization hn)) hh

noncomputable def signature (n q : ℕ) : Fin 8 × (↥n.primeFactors → Bool) :=
  (⟨q % 8, Nat.mod_lt q (by decide)⟩,
    fun p => @decide (IsSquare (q : ZMod p.val)) (Classical.propDecidable _))

private theorem square_product_of_same_square_status {p u v : ℕ} (hp : p.Prime)
    (hu : p.Coprime u) (hv : p.Coprime v)
    (h : IsSquare (u : ZMod p) ↔ IsSquare (v : ZMod p)) :
    IsSquare ((u*v : ℕ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hs : IsSquare (u : ZMod p)
  · simpa only [Nat.cast_mul] using hs.mul (h.mp hs)
  · have hsn : ¬ IsSquare (v : ZMod p) := fun h' => hs (h.mpr h')
    have hu' : legendreSym p (u : ℤ) = -1 := (legendreSym.eq_neg_one_iff' (p := p)).2 hs
    have hv' : legendreSym p (v : ℤ) = -1 := (legendreSym.eq_neg_one_iff' (p := p)).2 hsn
    have ha : legendreSym p ((u*v : ℕ) : ℤ) = 1 := by
      rw [Int.natCast_mul, legendreSym.mul, hu', hv']
      decide
    have hz : (((u*v : ℕ) : ℤ) : ZMod p) ≠ 0 := by
      intro hzero
      have hzero' : ((u*v : ℕ) : ZMod p) = 0 := by simpa only [Int.cast_natCast] using hzero
      exact (hp.coprime_iff_not_dvd.mp (hu.mul_right hv)) ((ZMod.natCast_eq_zero_iff (u*v) p).1 hzero')
    simpa only [Int.cast_natCast] using (legendreSym.eq_one_iff (p := p) hz).1 ha

theorem square_of_matching_signature {n u v : ℕ} (hn : n ≠ 0)
    (huodd : Odd u) (hu : n.Coprime u) (hv : n.Coprime v)
    (hs : signature n u = signature n v) : IsSquare ((u*v : ℕ) : ZMod n) := by
  have h8 : u % 8 = v % 8 := congrArg (fun s : Fin 8 × (↥n.primeFactors → Bool) => s.1.val) hs
  have hmul8 : (u*v) % 8 = 1 := by
    have hc : ∀ r : Fin 8, r.val % 2 = 1 → (r.val*r.val) % 8 = 1 := by decide +kernel
    rw [Nat.mul_mod, ← h8]
    apply hc ⟨u % 8, Nat.mod_lt u (by decide)⟩
    obtain ⟨a, ha⟩ := huodd
    change (u % 8) % 2 = 1
    omega
  apply square_of_prime_powers hn
  intro p hp
  by_cases h₂ : p = 2
  · subst p
    exact square_two_power hmul8 _
  · have hprime := Nat.prime_of_mem_primeFactors hp
    have hpu : p.Coprime u := hu.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hpv : p.Coprime v := hv.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hb := congrFun (congrArg Prod.snd hs) (⟨p,hp⟩ : ↥n.primeFactors)
    change @decide (IsSquare (u : ZMod p)) (Classical.propDecidable _) =
      @decide (IsSquare (v : ZMod p)) (Classical.propDecidable _) at hb
    have hsquare : IsSquare (u : ZMod p) ↔ IsSquare (v : ZMod p) := by
      simp only [decide_eq_decide] at hb
      exact hb
    exact square_odd_prime_power hprime h₂ (hpu.mul_right hpv)
      (square_product_of_same_square_status hprime hpu hpv hsquare) _

end SmallQuadraticResidue

namespace OMA.GreedyPrime
open Nat Finset
def candidates (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

-- The small-prime and primorial estimates follow Mathlib.NumberTheory.Bertrand
-- (Patrick Stevens and Bolton Bailey, Apache 2.0).
theorem binom_bound (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n) ^ (sqrt (2*n) + (candidates n).card) * 4^(2*n/3) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2*n := by omega
  let S := {p ∈ Finset.range (2*n/3+1) | Prime p}
  let f := fun x => x ^ n.centralBinom.factorization x
  have hsplit : n.centralBinom = (∏ x ∈ S, f x) * ∏ x ∈ candidates n, f x := by
    have hd : Disjoint S (candidates n) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h₁ := mem_range.mp (mem_filter.mp hx).1
      have h₂ := (mem_Ioc.mp (mem_filter.mp hx').1).1
      omega
    rw [← prod_union hd, ← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset
    · intro p hp
      rcases mem_union.mp hp with h | h
      · have := mem_range.mp (mem_filter.mp h).1
        exact mem_range.mpr (by omega)
      · exact mem_range.mpr (by have := (mem_Ioc.mp (mem_filter.mp h).1).2; omega)
    · intro p hp hout
      have hp2 := mem_range.mp hp
      dsimp [f]
      by_cases hprime : p.Prime
      · have hp3 : 2*n/3 < p := by
          by_contra! hh
          exact hout (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩))
        have hpn : p ≤ n := by
          by_contra! hh
          exact hout (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh,by omega⟩,hprime⟩))
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega), pow_zero]
      · rw [factorization_eq_zero_of_not_prime _ hprime, pow_zero]
  have hsmall : ∏ x ∈ S, f x ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      rw [prod_const]
      apply pow_right_mono₀ n2_pos
      have hc : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by simp
      refine (Finset.card_le_card (t := Icc 1 (sqrt (2*n))) ?_).trans hc.le
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h₁).2.one_lt.le,h₂⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp h₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h₂))
      exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le)
  have hbig : ∏ p ∈ candidates n, f p ≤ (2*n)^(candidates n).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos n_pos)
  rw [hsplit, pow_add, mul_right_comm]
  exact Nat.mul_le_mul hsmall hbig
private theorem two_pow_dom (m : ℕ) (hm : 13 ≤ m) : (6*(m+1))^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    calc
      (6*(m+1+1))^2 ≤ (6*(m+1))^2 * 2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

theorem prime_count_large (n : ℕ) (hn : 78 ≤ n) :
    n ≤ (candidates (n*(n+1)/2)).card := by
  let x := n*(n+1)/2
  have hx : 2*x = n*(n+1) := by
    have h : 2 ∣ n*(n+1) := Nat.even_mul_succ_self n |>.two_dvd
    dsimp [x]
    omega
  have hx4 : 4 ≤ x := by nlinarith
  by_contra! hk
  change (candidates x).card < n at hk
  have hb := (Nat.four_pow_lt_mul_centralBinom x hx4).trans_le
    (Nat.mul_le_mul_left x (binom_bound x (by omega)))
  let m := n/6
  have hm : 13 ≤ m := by dsimp [m]; omega
  have hn' : n+1 ≤ 6*(m+1) := by dsimp [m]; omega
  have hxbound : 2*x ≤ 2^m := calc
    2*x ≤ (n+1)^2 := by nlinarith
    _ ≤ (6*(m+1))^2 := Nat.pow_le_pow_left hn' _
    _ ≤ 2^m := two_pow_dom m hm
  have hs : Nat.sqrt (2*x) ≤ n+1 := Nat.sqrt_le_sqrt (by nlinarith : 2*x ≤ (n+1)^2) |>.trans (by simp)
  let e := Nat.sqrt (2*x) + (candidates x).card
  have he : e ≤ 2*n := by dsimp [e]; omega
  have hpow : (2:ℕ)^(2*x) < 2^(m*(2*n+1)+2*(2*x/3)) := calc
    (2:ℕ)^(2*x) = 4^x := by rw [pow_mul]; norm_num
    _ < x*((2*x)^e*4^(2*x/3)) := hb
    _ ≤ 2^m*((2^m)^(2*n)*4^(2*x/3)) := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left hxbound e).trans (Nat.pow_le_pow_right (by positivity) he)))
    _ = 2^(m*(2*n+1)+2*(2*x/3)) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
      congr 1
      ring
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hm6 : 6*m ≤ n := by dsimp [m]; omega
  have hdiv : 3*(2*x/3) ≤ 2*x := by omega
  nlinarith [Nat.mul_le_mul_right (2*n+1) hm6]

end OMA.GreedyPrime

namespace SmallQuadraticResidue

open Filter Topology
open OMA.S_oeis_a330423 (a)

private theorem not_square_distinct_primes {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hne : u ≠ v) : ¬ IsSquare (u*v) := by
  intro hs
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).1 hs
  have hdux : u ∣ x := hu.dvd_of_dvd_pow (hx ▸ dvd_mul_right u v)
  have hd : u * u ∣ u * v := hx.symm ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul hdux hdux)
  exact hne ((Nat.prime_dvd_prime_iff_eq hu hv).1 (Nat.dvd_of_mul_dvd_mul_left hu.pos hd))

theorem bound {n : ℕ} (hn : n ≠ 0) :
    a n ≤ (83 : ℕ)^4 * 16^n.primeFactors.card := by
  classical
  let k := n.primeFactors.card
  let w := (2:ℕ)^k
  let m := 80*w + k + 1
  let x := m*(m+1)/2
  let P := OMA.GreedyPrime.candidates x
  let S := P \ n.primeFactors
  have hw : 0 < w := by dsimp [w]; positivity
  have hkm : k < w := Nat.lt_two_pow_self
  have hm : 78 ≤ m := by dsimp [m]; omega
  have hx : 2*x = m*(m+1) := by
    have he : 2 ∣ m*(m+1) := Nat.even_mul_succ_self m |>.two_dvd
    dsimp [x]
    omega
  have hx2 : 2 ≤ x := by nlinarith
  have hsize : 8*w < S.card := by
    have hlarge : m ≤ P.card := OMA.GreedyPrime.prime_count_large m hm
    have hc : P.card ≤ S.card + k := Finset.card_le_card_sdiff_add_card
    dsimp [m] at hlarge
    omega
  have hcard : (Finset.univ : Finset (Fin 8 × (↥n.primeFactors → Bool))).card = 8*w := by
    simp [w,k,Fintype.card_prod]
  obtain ⟨u, hu, v, hv, huv, hs⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := signature n) (hcard ▸ hsize)
      (fun _ _ => Finset.mem_univ _)
  have selected (q : ℕ) (hq : q ∈ S) : q.Prime ∧ n.Coprime q ∧ x < q ∧ q ≤ 2*x := by
    obtain ⟨hP, hnP⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hinterval, hprime⟩ := Finset.mem_filter.mp hP
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hinterval
    have hcop : n.Coprime q := (hprime.coprime_iff_not_dvd.mpr fun h =>
      hnP ((Nat.mem_primeFactors).2 ⟨hprime, h, hn⟩)).symm
    exact ⟨hprime,hcop,hlo,hhi⟩
  obtain ⟨hup, huc, hul, huu⟩ := selected u hu
  obtain ⟨hvp, hvc, -, hvu⟩ := selected v hv
  have hsq : IsSquare ((u*v : ℕ) : ZMod n) :=
    square_of_matching_signature hn (hup.odd_of_ne_two (by omega)) huc hvc hs
  have : NeZero n := ⟨hn⟩
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).1 hsq
  have hmod : z.val^2 ≡ u*v [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    simpa only [Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id] using hz.symm)
  have hmem : u*v ∈ {r : ℕ | ¬ IsSquare r ∧ n.Coprime r ∧ ∃ z : ℕ, z^2 ≡ r [MOD n]} :=
    ⟨not_square_distinct_primes hup hvp huv, huc.mul_right hvc, z.val, hmod⟩
  have hle : a n ≤ u*v := by
    apply Nat.sInf_le
    exact ⟨hmem.1, hmem.2.1.symm, hmem.2.2⟩
  have hm1 : m+1 ≤ 83*w := by dsimp [m]; omega
  have hlim : 2*x ≤ (83*w)^2 := by
    rw [hx, pow_two]
    exact Nat.mul_le_mul (by omega) hm1
  refine hle.trans ((Nat.mul_le_mul huu hvu).trans ?_)
  calc
    (2*x)*(2*x) ≤ ((83*w)^2) * ((83*w)^2) := Nat.mul_le_mul hlim hlim
    _ = 83^4 * 16^k := by
      have hexp : w^4 = 16^k := by
        dsimp [w]
        rw [← pow_mul, mul_comm k 4, pow_mul]
        norm_num
      calc
        _ = 83^4 * w^4 := by ring
        _ = _ := by rw [hexp]

private theorem prime_card_power {n : ℕ} (hn : n ≠ 0) :
    256^n.primeFactors.card ≤ 256^256 * n := by
  let S := n.primeFactors
  have hcount : (S.filter (· < 256)).card ≤ 256 := by
    have hsub : S.filter (· < 256) ⊆ Finset.range 256 :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hp : ∏ p ∈ S, p ≤ n := by
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  calc
    256^n.primeFactors.card = ∏ _ ∈ S, (256:ℕ) := by simp [S]
    _ ≤ ∏ p ∈ S, (if p < 256 then 256 else 1) * p := by
      apply Finset.prod_le_prod'
      intro p hp
      split_ifs with h
      · have := (Nat.prime_of_mem_primeFactors hp).one_le
        omega
      · simpa using Nat.le_of_not_gt h
    _ = 256^(S.filter (· < 256)).card * ∏ p ∈ S, p := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ 256^256 * n := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hcount) hp

theorem bound_squared {n : ℕ} (hn : n ≠ 0) :
    (a n)^2 ≤ ((83 : ℕ)^8 * 256^256) * n := by
  calc
    (a n)^2 ≤ ((83 : ℕ)^4 * 16^n.primeFactors.card)^2 := Nat.pow_le_pow_left (bound hn) _
    _ = 83^8 * 256^n.primeFactors.card := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n.primeFactors.card 2, pow_mul 16 2]
      norm_num
    _ ≤ 83^8 * (256^256 * n) := Nat.mul_le_mul_left _ (prime_card_power hn)
    _ = _ := by rw [mul_assoc]

theorem limit : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  let C := ((83 : ℕ)^8 * 256^256)
  have hdiv : Tendsto (fun n : ℕ => (C : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => Real.sqrt ((C : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (a n : ℝ)^2 ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast (bound_squared (by omega : n ≠ 0))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hn')).2
  calc
    _ ≤ (C : ℝ) * (n : ℝ) := hsq
    _ = _ := by field_simp

end SmallQuadraticResidue

theorem OMA.solution : type_of% @OMA.S_oeis_a330423.main := SmallQuadraticResidue.limit
