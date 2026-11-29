import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1
import Mathlib

/-!
# Sorting simple receivers by the cyclotomic order at a repeated prime

For a repeated odd prime q^e of a unitary perfect n, the simple odd
prime receivers of 1+q^e are distributed among the factors Φⱼ(q) for
j dividing 2e but not e. Each such receiver occurs only to the first
power in the balance, hence does not divide e. It therefore divides
exactly its primitive-order factor, with j dividing r−1.

The parent PR 65832 counts the prime divisors of a single gcd. Here the
two residual estimates concern how many cyclotomic indices occur and
how many unramified primitive receivers one index can carry. No uniform
bound for either residual estimate is assumed proved.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1

open Finset Polynomial
open scoped Classical

/-- Uniform bound on the occupied cyclotomic indices. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ r ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1), r
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let e := n.factorization q
      (((2*e).divisors \ e.divisors).filter fun j =>
        1 < Nat.gcd s ((eval (q : ℤ) (cyclotomic j ℤ)).natAbs)).card ≤ K

/-- Uniform bound for the primitive, unramified receivers of a *single*
cyclotomic value. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ r ∈ n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1), r
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let e := n.factorization q
      ∀ j ∈ (2*e).divisors \ e.divisors,
        ((Nat.gcd s ((eval (q : ℤ) (cyclotomic j ℤ)).natAbs)).primeFactors.filter
          (fun r => ¬ r ∣ e ∧ orderOf (q : ZMod r) = j ∧ j ∣ r-1)).card ≤ B

theorem cyclo_product (q e : ℕ) (hq : 1 < q) (he : 0 < e) :
    ∏ j ∈ (2*e).divisors \ e.divisors,
      (eval (q : ℤ) (cyclotomic j ℤ)).natAbs = 1 + q^e := by
  let J := (2*e).divisors \ e.divisors
  have hd : e ∣ 2*e := dvd_mul_left e 2
  have poly := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ hd
    (by positivity : 2*e ≠ 0)
  have evaled := congrArg (evalRingHom (q : ℤ)) poly
  simp only [map_mul,map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at evaled
  have hqp : (1 : ℤ) < (q : ℤ)^e := one_lt_pow₀ (by exact_mod_cast hq) he.ne'
  have target : ((q : ℤ)^e-1) * (∏ j ∈ J, eval (q : ℤ) (cyclotomic j ℤ)) =
      ((q : ℤ)^e-1)*((q : ℤ)^e+1) := by
    change _ = _ at evaled
    calc
      _ = (q : ℤ)^(2*e)-1 := evaled
      _ = _ := by rw [Nat.mul_comm 2 e,pow_mul];ring
  have h := mul_left_cancel₀ (show (q : ℤ)^e-1 ≠ 0 by omega) target
  have hnat := congrArg Int.natAbs h
  change (∏ j ∈ J, (eval (q : ℤ) (cyclotomic j ℤ)).natAbs) = _
  have natProd (A : Finset ℕ) : (∏ j ∈ A, eval (q : ℤ) (cyclotomic j ℤ)).natAbs =
      ∏ j ∈ A, (eval (q : ℤ) (cyclotomic j ℤ)).natAbs := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih => simp [hi,Int.natAbs_mul,ih]
  rw [natProd J] at hnat
  refine hnat.trans ?_
  rw [show (q : ℤ)^e+1 = ((q^e+1 : ℕ) : ℤ) by push_cast; rfl]
  change q^e+1 = 1+q^e
  omega

private theorem valuation_one {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrs : n.factorization r = 1) (hdiv : r ∣ 1+q^n.factorization q) :
    (1+q^n.factorization q).factorization r = 1 := by
  have hd : 1+q^n.factorization q ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hq
  have hle := (Nat.factorization_le_iff_dvd (by omega : 1+q^n.factorization q ≠ 0)
    (by have := hn.2; omega : 2*n ≠ 0)).mpr hd r
  have hnr : ¬r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnr, hrs] at hle
  have hpos := hr.factorization_pos_of_dvd (by omega : 1+q^n.factorization q ≠ 0) hdiv
  omega

private theorem receiver_unramified {q r e : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hdiv : r ∣ 1+q^e) (hval : (1+q^e).factorization r = 1) : ¬r ∣ e := by
  let _ : Fact r.Prime := ⟨hr⟩
  rintro ⟨k,hk⟩
  have eq : e=k*r := by simpa [Nat.mul_comm] using hk
  have hz : (1+(q : ZMod r)^e) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (1+q^e) r).2 hdiv
  rw [eq,pow_mul,ZMod.pow_card] at hz
  have hd1 : r ∣ q^k+1 := (ZMod.natCast_eq_zero_iff (q^k+1) r).mp (by simpa [add_comm] using hz)
  have hnot : ¬ r ∣ q^k := by
    intro h
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd1)
  have odd := hr.odd_of_ne_two hr2
  have lift := padicValNat.pow_add_pow (p:=r) odd hd1 hnot (n:=r) odd
  rw [one_pow,←pow_mul,←eq,Nat.add_comm (q^e) 1] at lift
  have hpos := hr.factorization_pos_of_dvd (by omega : q^k+1 ≠ 0) hd1
  rw [Nat.factorization_def _ hr] at hpos hval
  have hself : padicValNat r r = 1 := by rw [← Nat.factorization_def _ hr,hr.factorization_self]
  omega

private theorem fiber_order {r q j : ℕ} (hr : r.Prime) (hrj : ¬r ∣ j)
    (hcycl : r ∣ (eval (q : ℤ) (cyclotomic j ℤ)).natAbs) :
    orderOf (q : ZMod r) = j ∧ j ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : NeZero (j : ZMod r) := ⟨fun h => hrj ((ZMod.natCast_eq_zero_iff j r).mp h)⟩
  have hd : (r : ℤ) ∣ eval (q : ℤ) (cyclotomic j ℤ) := by
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hcycl)
  have hz : (eval ((q : ℕ) : ZMod r) (cyclotomic j (ZMod r)))=0 := by
    calc
      _ = (Int.castRingHom (ZMod r)) (eval (q : ℤ) (cyclotomic j ℤ)) := by
        simpa using cyclotomic.eval_apply (q : ℤ) j (Int.castRingHom (ZMod r))
      _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hp := (Polynomial.isRoot_cyclotomic_iff (R:=ZMod r) (μ:=(q:ZMod r))).mp hz
  have hj : j ≠ 0 := fun h => hrj (h ▸ dvd_zero _)
  exact ⟨hp.eq_orderOf.symm, hp.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one (hp.ne_zero hj)⟩

private theorem simple_of_product {n r : ℕ} (hr : r.Prime)
    (hs : r ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) :
    r ∈ n.primeFactors ∧ r ≠ 2 ∧ n.factorization r = 1 := by
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hs
  have h := mem_filter.mp hp
  have eq := (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors h.1)).mp hdiv
  simpa [eq] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨K*B, ?_⟩
  intro n hn
  dsimp only
  intro q hq hq2 he
  let e := n.factorization q
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let J := (2*e).divisors \ e.divisors
  let val (j : ℕ) := (eval (q : ℤ) (cyclotomic j ℤ)).natAbs
  let D := J.filter fun j => 1 < Nat.gcd s (val j)
  let C (j : ℕ) := (Nat.gcd s (val j)).primeFactors.filter
    (fun r => ¬r ∣ e ∧ orderOf (q : ZMod r) = j ∧ j ∣ r-1)
  have hcp := cyclo_product q e (Nat.prime_of_mem_primeFactors hq).one_lt (by dsimp [e]; omega)
  have cover : (Nat.gcd s (1+q^e)).primeFactors ⊆ D.biUnion C := by
    intro r hrg
    have hr := Nat.prime_of_mem_primeFactors hrg
    have hd := Nat.dvd_of_mem_primeFactors hrg
    have hrs := hd.trans (Nat.gcd_dvd_left _ _)
    have hrq := hd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨_, hr2, hsimp⟩ := simple_of_product hr hrs
    have hun := receiver_unramified hr hr2 hrq (valuation_one hn hq hr hr2 hsimp hrq)
    rw [← hcp] at hrq
    obtain ⟨j,hj,hdj⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrq
    have hje := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hj).1).1
    have hrj : ¬r ∣ j := fun h => (hr.dvd_mul.mp (h.trans hje)).elim
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)) hun
    obtain ⟨hord,hfer⟩ := fiber_order hr hrj hdj
    have hsvg := Nat.dvd_gcd hrs hdj
    have hpos : 0 < Nat.gcd s (val j) := by
      apply Nat.gcd_pos_of_pos_left
      exact Finset.prod_pos fun t ht => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1).pos
    have rmem : r ∈ (Nat.gcd s (val j)).primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hsvg,hpos.ne'⟩
    have hjgood : j ∈ D := mem_filter.mpr ⟨hj,hr.one_lt.trans_le (Nat.le_of_dvd hpos hsvg)⟩
    exact mem_biUnion.mpr ⟨j, hjgood, mem_filter.mpr ⟨rmem,hun,hord,hfer⟩⟩
  exact (card_le_card cover).trans <|
    (card_biUnion_le_card_mul D C B fun j hj =>
      hB n hn q hq hq2 he j (mem_filter.mp hj).1).trans
      (Nat.mul_le_mul_right B (hK n hn q hq hq2 he))

/-- Both uniform estimates are necessary as well: choose a receiver from each
occupied cyclotomic factor. Its multiplicative order recovers the index,
so receivers belonging to different indices cannot be confused. -/
theorem converse (whole : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1.H2) : H1 ∧ H2 := by
  classical
  obtain ⟨L, hL⟩ := whole
  have facts (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (q : ℕ) (hq : q ∈ n.primeFactors)
      (he : 2 ≤ n.factorization q) :
      let e := n.factorization q
      let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
      let J := (2*e).divisors \ e.divisors
      let val (j : ℕ) := (eval (q : ℤ) (cyclotomic j ℤ)).natAbs
      let G := (Nat.gcd s (1+q^e)).primeFactors
      (J.filter fun j => 1 < Nat.gcd s (val j)) ⊆ G.image (fun r : ℕ => orderOf (q : ZMod r)) ∧
      ∀ j ∈ J, (Nat.gcd s (val j)).primeFactors ⊆ G := by
    dsimp only
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let J := (2*e).divisors \ e.divisors
    let val (j : ℕ) := (eval (q : ℤ) (cyclotomic j ℤ)).natAbs
    let G := (Nat.gcd s (1+q^e)).primeFactors
    have product := cyclo_product q e (Nat.prime_of_mem_primeFactors hq).one_lt (by dsimp [e];omega)
    have back (j) (hj : j ∈ J) : (Nat.gcd s (val j)).primeFactors ⊆ G := by
      have hval : val j ∣ 1+q^e := by rw [←product];exact dvd_prod_of_mem val hj
      apply Nat.primeFactors_mono (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hval))
      exact (Nat.gcd_pos_of_pos_right _ (by positivity : 0 < 1+q^e)).ne'
    refine ⟨?_,back⟩
    intro j hjgood
    obtain ⟨hj,hbig⟩ := Finset.mem_filter.mp hjgood
    let g := Nat.gcd s (val j)
    have hg : 1 < g := hbig
    let r := g.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrg : r ∣ g := Nat.minFac_dvd _
    have hrjmem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrg, by omega⟩
    have hrG := back j hj hrjmem
    have hrdiv := Nat.dvd_of_mem_primeFactors hrG
    have hrs := hrdiv.trans (Nat.gcd_dvd_left _ _)
    have hrq := hrdiv.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨_, hr2, hsimp⟩ := simple_of_product hr hrs
    have hun := receiver_unramified hr hr2 hrq (valuation_one hn hq hr hr2 hsimp hrq)
    have hje := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hj).1).1
    have hrj : ¬r ∣ j := fun hd => (hr.dvd_mul.mp (hd.trans hje)).elim
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)) hun
    exact Finset.mem_image.mpr ⟨r,hrG,(fiber_order hr hrj (hrg.trans (Nat.gcd_dvd_right _ _))).1⟩
  constructor
  · refine ⟨L,?_⟩
    intro n hn
    dsimp only
    intro q hq hq2 he
    exact (card_le_card (facts n hn q hq he).1).trans
      (card_image_le.trans (hL n hn q hq hq2 he))
  · refine ⟨L,?_⟩
    intro n hn
    dsimp only
    intro q hq hq2 he j hj
    exact (card_filter_le _ _).trans ((card_le_card ((facts n hn q hq he).2 j hj)).trans
      (hL n hn q hq hq2 he))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R1
