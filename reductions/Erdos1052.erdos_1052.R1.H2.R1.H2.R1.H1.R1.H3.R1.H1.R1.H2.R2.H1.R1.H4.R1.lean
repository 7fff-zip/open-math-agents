import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

/-!
# Narrowing the repeated-7933 branch (`H4.R1`)

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK)
extending @proxical's #55068 (`H4`) with:
- Codex's finite supplier bounds (`supplier_ge_16000`, `seed_supplier_ge_344321`),
  building on KimiK's even-order divisibility observation;
- Codex's joint forest-weight inequalities (`two_fibers_joint`, `missing_first_joint`);
- Refined 2-step/1-step forest-starts packing with the `31`-used-once sharpening,
  `524287 -> 1048573` chain peeling, factor-4 telescoping, and smooth Euler bounds.

Eliminates `q_8191 ≠ 16381`, `|S| = 2`, `|S| = 4`, two `2 mod 3` members in `|S| = 3`,
composite `2*w - 1` when the `2 mod 3` seed supplies `7933`, and `w ≥ 31238` in that
subcase, reducing `H4` cleanly to two mixed-support `|S| = 3` cases (`H1` and `H2`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R1.H4
-- Credit: @KevinBigham

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1

/- ### 0. Codex's Small7933Supplier and ForestWeight lemmas -/

section Small7933SupplierSec

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

private lemma cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private lemma transfer {p e d q : ℕ} (hd : 0<d) (div : 2*d ∣ 7932)
    (first : (p : ZMod 7933)^d = -1) (last : (p : ZMod q)^d = -1)
    (primes : ∀ r ∈ ([3,661] : List ℕ), r ∣ 2*d → (p : ZMod 7933)^(2*d/r)≠1)
    (src : 7933 ∣ 1+p^e) : q ∣ 1+p^e := by
  have top : (p : ZMod 7933)^(2*d)=1 := by rw [mul_comm, pow_mul,first]; norm_num
  have ord : orderOf (p : ZMod 7933)=2*d := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) top
    intro r hr dr
    have h : r∣2*(2*(3*661)) := dr.trans div
    have which : r=2 ∨ r=3 ∨ r=661 := by
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
      rcases hr.dvd_mul.mp h with h|h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h))
    rcases which with rfl|rfl|rfl
    · simp [first]
      decide
    · exact primes 3 (by simp) dr
    · exact primes 661 (by simp) dr
  have finite : IsOfFinOrder (p : ZMod 7933) := orderOf_pos_iff.mp (by omega)
  have mod := finite.pow_eq_pow_iff_modEq.mp ((cast_minus_one.mp src).trans first.symm)
  rw [ord] at mod
  have rem : e%(2*d)=d := Eq.trans mod (Nat.mod_eq_of_lt (by omega))
  have topq : (p : ZMod q)^(2*d)=1 := by rw [mul_comm,pow_mul,last]; ring
  apply cast_minus_one.mpr
  calc
    _ = (p : ZMod q)^(e%(2*d) + (2*d)*(e/(2*d))) := by rw [Nat.mod_add_div]
    _ = -1 := by rw [rem,pow_add,pow_mul,topq,one_pow,mul_one,last]

private lemma odd_order {p e : ℕ} (cycle : (p : ZMod 7933)^1983=1)
    (src : 7933 ∣ 1+p^e) : False := by
  have h : (1 : ZMod 7933)=(-1)^1983 := by
    rw [← cast_minus_one.mp src, pow_right_comm, cycle,one_pow]
  rw [show (-1 : ZMod 7933)^1983 = -1 by norm_num] at h
  exact (by decide : ¬(1 : ZMod 7933) = -1) h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

private lemma mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

private lemma mpow_neg {p m d : ℕ} (hm : 0 < m) (bound : d<8192) (val : mpow m 13 p d=m-1) :
    (p : ZMod m)^d = -1 := by
  rw [←mpow_cast 13 p d bound,val,Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]

private def trial : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

private lemma passes {p : ℕ} (hp : p.Prime) (lo : 7756≤p) : ∀ q ∈ trial, p%q≠0 := by
  have small : ∀ q ∈ trial, 2≤q ∧ q≤127 := by decide
  intro q hq zero
  obtain ⟨_,_⟩ := small q hq
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero) with h|h <;> omega

private def rows : List (ℕ × ℕ × ℕ) :=
  [(7841,3966,13), (7937,1983,3), (8513,3966,13), (8609,1983,41), (9281,0,0), (9377,0,0),
    (9473,0,0), (9857,3966,5), (10337,1983,3), (10433,1983,37), (10529,3966,457), (11393,3966,13),
    (11489,1322,41), (11681,3966,13), (11777,661,13), (11969,0,0), (12161,1983,97), (12641,1983,43),
    (13121,3966,37), (13217,3966,37), (13313,661,3), (13697,1983,127), (14081,0,0), (14177,661,17),
    (14369,3966,17), (14561,3966,2677), (14657,1983,43), (14753,1983,37), (15137,661,29), (15233,1983,13),
    (15299,661,17), (15307,1983,43), (15313,3966,17), (15319,1983,5), (15329,1983,37), (15331,1983,13),
    (15349,1322,37), (15359,0,0), (15361,0,0), (15373,3966,13), (15377,3966,13), (15383,1322,61),
    (15391,1322,149), (15401,1322,97), (15413,0,0), (15427,3966,73), (15439,0,0), (15443,0,0),
    (15451,3966,13), (15461,3966,769), (15467,1322,5), (15473,1322,5), (15493,1983,13), (15497,661,41),
    (15511,0,0), (15527,3966,13), (15541,0,0), (15551,3966,17), (15559,3966,13), (15569,3966,13),
    (15581,1983,53), (15583,1983,487), (15601,3966,97), (15607,3966,13), (15619,3966,13), (15629,3966,3137),
    (15641,0,0), (15643,1983,13), (15647,661,3), (15649,0,0), (15661,3966,17), (15667,0,0),
    (15671,3966,13), (15679,1983,97), (15683,661,3), (15727,1322,61), (15731,1322,37), (15733,3966,37),
    (15737,0,0), (15739,3966,37), (15749,661,3), (15761,1322,13), (15767,1322,433), (15773,661,11),
    (15787,1322,13), (15791,1983,47), (15797,3966,13), (15803,1983,3), (15809,3966,2969), (15817,1983,11),
    (15823,661,23), (15859,1983,13), (15877,3966,53), (15881,3966,13), (15887,661,3), (15889,1322,6581),
    (15901,3966,13), (15907,0,0), (15913,1983,73), (15919,1983,103), (15923,3966,13), (15937,1322,5),
    (15959,0,0), (15971,1322,61), (15973,3966,5), (15991,1322,29)]

private def absent (q : ℕ) : Prop :=
  (q.Prime ∧ q<152 ∧ q∉([2,3,5,7,19,31] : List ℕ)) ∨
    q∈([433,457,487,769,2677,2969,3137,6581] : List ℕ)

private instance (q : ℕ) : Decidable (absent q) := by unfold absent; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma small_cases {p e : ℕ} (hp : p.Prime) (upper : p<16000)
    (range : 15292≤p ∨ (7756≤p ∧ p%32=1 ∧ p%3=2))
    (src : 7933 ∣ 1+p^e) : ∃ q, (q=3 ∨ q=5 ∨ absent q) ∧ q.Prime ∧ q≠2 ∧ q ∣ 1+p^e := by
  have high : ∀ i : Fin 708, (∀ q ∈ trial, (15292+i.val)%q≠0) → 15292+i.val ∈ rows.map Prod.fst := by decide +kernel
  have low : ∀ i : Fin 167, let x:=96*i.val+65
    7756≤x → x<16000 → (∀ q ∈ trial, x%q≠0) → x ∈ rows.map Prod.fst := by decide +kernel
  have member : p ∈ rows.map Prod.fst := by
    rcases range with le|⟨le,hm,h3⟩
    · let i : Fin 708 := ⟨p-15292,by omega⟩
      have eq : p=15292+i.val := by dsimp [i]; omega
      rw [eq]
      exact high i (passes (eq ▸ hp) (by omega))
    · let i : Fin 167 := ⟨p/96,by omega⟩
      have eq : p=96*i.val+65 := by dsimp [i]; omega
      rw [eq]
      exact low i (by omega) (by omega) (passes (eq ▸ hp) (by omega))
  have cert : ∀ t ∈ rows, let p:=t.1; let d:=t.2.1; let q:=t.2.2
      if d=0 then mpow 7933 13 p 1983=1 else
        (q=3 ∨ q=5 ∨ absent q) ∧ q.Prime ∧ q≠2 ∧ d<3967 ∧ 2*d ∣ 7932 ∧
        mpow 7933 13 p d = 7932 ∧ mpow q 13 p d = q-1 ∧
        ∀ r ∈ ([3,661] : List ℕ), r ∣ 2*d → mpow 7933 13 p (2*d/r) % 7933 ≠ 1 := by decide +kernel
  obtain ⟨⟨x,d,q⟩,inside,eq⟩ := List.mem_map.mp member
  change x=p at eq
  subst x
  have row := cert (p,d,q) inside
  dsimp only at row
  split_ifs at row with zero
  · have cast := mpow_cast (m:=7933) 13 p 1983 (by decide)
    rw [row] at cast
    exact (odd_order (by simpa using cast.symm) src).elim
  · obtain ⟨bad,prime,q2,bound,div,first,last,rest⟩ := row
    refine ⟨q,bad,prime,q2,transfer (by omega) div (mpow_neg (m:=7933) (p:=p) (d:=d) (by decide) (by omega) first)
      (mpow_neg (p:=p) (d:=d) prime.pos (by omega) last) ?_ src⟩
    intro r hr rd eq
    have lim := Nat.div_le_self (2*d) r
    have cast := mpow_cast (m:=7933) 13 p (2*d/r) (by omega)
    rw [eq] at cast
    apply rest r hr rd
    simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val cast


/-- Pairing p with the mandatory member 3967 in the packing product. -/
private lemma packing {S : Finset ℕ} {p : ℕ} (base : 3967 ∈ S) (mem : p ∈ S)
    (ne : p≠3967) (size : S.card≤4)
    (adm : ∀ z ∈ S, 128≤z ∧ S.card+3≤z)
    (weight : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))) ≤ 2101/2097) :
    7756≤p ∧ (S.card=3 → 15292≤p) ∧ (S.card=4 → 50003≤p) := by
  have sub : ({3967,p} : Finset ℕ) ⊆ S := Finset.insert_subset base (Finset.singleton_subset_iff.mpr mem)
  have low := Finset.card_le_card sub
  rw [Finset.card_pair (Ne.symm ne)] at low
  have denom (z : ℕ) (hz : z∈S) : 0 < (z:ℚ)-2-S.card := by
    have h : (S.card:ℚ)+3≤z := by exact_mod_cast (adm z hz).2
    linarith
  have one (z : ℕ) (hz : z∈S) : 1 ≤ ((z:ℚ)+1)/((z:ℚ)-2-S.card) := by
    rw [one_le_div (denom z hz)]
    linarith [Nat.cast_nonneg (α:=ℚ) S.card]
  have pair := (Finset.prod_le_prod_of_subset_of_one_le sub (fun z hz => (by norm_num : (0:ℚ) ≤ 1).trans (one z (sub hz))) (fun z hz _ => one z hz)).trans weight
  rw [Finset.prod_pair (Ne.symm ne),div_mul_div_comm,div_le_div_iff₀
    (mul_pos (denom _ base) (denom _ mem)) (by norm_num)] at pair
  have a : S.card=2 → 7756≤p := by
    intro eq
    rw [eq] at pair
    exact Nat.succ_le_of_lt (show 7755<p by exact_mod_cast (show (7755:ℚ)<p by norm_num at pair; linarith only [pair]))
  have b : S.card=3 → 15292≤p := by
    intro eq
    rw [eq] at pair
    exact Nat.succ_le_of_lt (show 15291<p by exact_mod_cast (show (15291:ℚ)<p by norm_num at pair; linarith only [pair]))
  have c : S.card=4 → 50003≤p := by
    intro eq
    rw [eq] at pair
    exact Nat.succ_le_of_lt (show 50002<p by exact_mod_cast (show (50002:ℚ)<p by norm_num at pair; linarith only [pair]))
  exact ⟨by omega,b,c⟩

-- Special case s=4 of KimiK's EvenSupplierOrder.supplier_order_dvd.
private lemma thirty_two {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 16∣a)
    (seed : p∣2^a+1) : 32 ∣ p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^16 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(16*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^32=1 := by rw [show 32=16*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<32) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^5 from dr))
    subst r
    change x^16 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)

private lemma component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

private lemma distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega

/-- In H4 of proxical's #55068, every repeated prime supplying 7933 is at least
16000. This applies to both odd and even exponents. -/
private theorem supplier_ge_16000 {n a p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (adm : ∀ z ∈ S, 128≤z ∧ S.card+3≤z)
    (weight : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))) ≤ 2101/2097)
    (seed : ∃ z ∈ S, z∣2^a+1 ∧ z%3=2) (ha : 16∣a) (base : 3967∈S) (size : S.card≤4)
    (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (no433 : ¬433∣n) (mem : p∈S) (ne : p≠3967) (src : 7933∣1+p^n.factorization p) :
    16000≤p := by
  by_contra! upper
  obtain ⟨lo,threeCut,fourCut⟩ := packing base mem ne size adm weight
  obtain ⟨hp,p2,sq⟩ := (hs p).mp mem
  have range : 15292≤p ∨ (7756≤p ∧ p%32=1 ∧ p%3=2) := by
    by_cases big : 15292≤p
    · exact Or.inl big
    · have eq : S={3967,p} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset base (Finset.singleton_subset_iff.mpr mem))
        rw [Finset.card_pair (Ne.symm ne)]
        omega
      obtain ⟨z,hz,div,zm⟩ := seed
      rw [eq] at hz
      rcases Finset.mem_insert.mp hz with rfl|single
      · norm_num at zm
      obtain rfl := Finset.mem_singleton.mp single
      have d := thirty_two hp p2 ha div
      exact Or.inr ⟨lo,by omega,zm⟩
  have simple {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (lt : r<7756) (rb : r≠3967) :
      n.factorization r=1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have ins := (hs r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have := (packing base ins rb size adm weight).1
    omega
  have small {q : ℕ} (hq : q.Prime) (lt : q<152) (out : q∉([2,3,5,7,19,31] : List ℕ)) : ¬q∣n := by
    intro d
    rcases low q hq d lt with h|h|h|h|h|h <;> simp [h] at out
  have absent_parent {q r : ℕ} (hq : q.Prime) (q2 : q≠2) (lt : q<7756) (qb : q≠3967)
      (hr : r.Prime) (r2 : r≠2) (div : r∣1+q) (notR : ¬r∣n) : ¬q∣n := by
    intro qn
    have h := component hn (Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩)
    rw [simple hq q2 qn lt qb,pow_one] at h
    exact notR (((Nat.coprime_primes hr Nat.prime_two).mpr r2).dvd_of_dvd_mul_left (div.trans h))
  have unpaid {q r : ℕ} (hq : q.Prime) (q2 : q≠2) (qn : q∣n) (hr : r.Prime)
      (r2 : r≠2) (rn : r∣n) (qr : q∣1+r) (rSmall : r<152) (qSmall : q<152) : ¬q∣1+p^n.factorization p := by
    apply distinct_source hn hq q2 (simple hq q2 qn (by omega) (by omega)) (by omega : p≠r)
      (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨hr,rn,hn.2.ne'⟩)
    rw [simple hr r2 rn (by omega) (by omega),pow_one]
    exact qr
  obtain ⟨q,bad,hq,q2,div⟩ := small_cases hp upper range src
  have inN : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (div.trans (component hn (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩)))
  rcases bad with rfl|rfl|bad
  · exact unpaid Nat.prime_three (by decide) three (by norm_num) (by decide) five (by decide) (by decide) (by decide) div
  · exact unpaid (by norm_num) (by decide) five (by norm_num) (by decide) nineteen (by decide) (by decide) (by decide) div
  rcases bad with ⟨prime,lt,out⟩|bad
  · exact small prime lt out inN
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bad
  rcases bad with h|h|h|h|h|h|h|h <;> subst q
  · exact no433 inN
  · apply absent_parent (q:=457) (r:=229) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    apply absent_parent (q:=229) (r:=23) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=487) (r:=61) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=769) (r:=11) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=2677) (r:=13) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=2969) (r:=11) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=3137) (r:=523) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    apply absent_parent (q:=523) (r:=131) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact small (by norm_num) (by decide) (by decide)
  · apply absent_parent (q:=6581) (r:=1097) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) _ inN
    apply absent_parent (q:=1097) (r:=61) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
    exact small (by norm_num) (by decide) (by decide)

private def seedTrial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577]

private def seedTargets : List ℕ := [5,13,17,41,233,401,1949]

private def seedCase (p : ℕ) : Prop :=
  (∃ f ∈ seedTrial, p%f=0) ∨ mpow 7933 13 p 3966=1 ∨
  (∃ j ∈ ([7,8,9,10,11,12,13,14,15,16,17,18] : List ℕ),
    let k := (p-1)/2^j
    k%2=1 ∧ 64*k<524288 ∧ mpow p 19 2 (64*k)=1) ∨
  (∃ d ∈ ([2,6,1322,3966] : List ℕ), ∃ q ∈ seedTargets,
    d<3967 ∧ 2*d ∣ 7932 ∧ mpow 7933 13 p d=7932 ∧ mpow q 13 p d=q-1 ∧
    ∀ r ∈ ([3,661] : List ℕ), r ∣ 2*d → mpow 7933 13 p (2*d/r)%7933≠1)

private instance (p : ℕ) : Decidable (seedCase p) := by unfold seedCase; infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private lemma seed_cases : ∀ i : Fin 876, seedCase (7937+384*i.val) := by decide +kernel

private lemma seed_divisor_128 {p a : ℕ} (hp : p.Prime) (p2 : p≠2) (ha : 64∣a)
    (seed : p∣2^a+1) : 128∣p-1 := by
  obtain ⟨j,rfl⟩ := ha
  let : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^j
  have half : x^64 = -1 := by
    have eq := cast_minus_one.mp (show p∣1+2^(64*j) by simpa [Nat.add_comm] using seed)
    simpa [x,←pow_mul,Nat.mul_comm] using eq
  have nz : (2 : ZMod p) ≠ 0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have top : x^128=1 := by rw [show 128=64*2 by decide,pow_mul,half]; ring
  have ord := orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<128) top (by
    intro r hr dr
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow (show r∣2^7 from dr))
    subst r
    change x^64 ≠ 1
    rw [half]
    intro h
    exact nz (by linear_combination -h))
  rw [←ord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nz)

private lemma seed_range_excluded {p a e : ℕ} (hp : p.Prime) (lower : 7756≤p)
    (upper : p<344321) (p3 : p%3=2) (ha : 64∣a) (seed : p∣2^a+1)
    (even : Even e) (src : 7933∣1+p^e) : ∃ q ∈ seedTargets, q∣1+p^e := by
  have cut := seed_divisor_128 hp (by omega) ha seed
  let i : Fin 876 := ⟨(p-7937)/384,by omega⟩
  have form : p=7937+384*i.val := by dsimp [i]; omega
  have cases : seedCase p := form ▸ seed_cases i
  rcases cases with ⟨q,inside,div⟩ | cycle | ⟨j,_,odd,lim,cycle⟩ | ⟨d,hd,q,hq,bound,div,first,last,rest⟩
  · have small : ∀ r ∈ seedTrial, 2≤r ∧ r<587 := by decide
    obtain ⟨_,_⟩ := small q inside
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero div) with h|h <;> omega
  · obtain ⟨j,hj⟩ := even
    have c := mpow_cast (m:=7933) 13 p 3966 (by decide)
    rw [cycle] at c
    have pow1 : (p : ZMod 7933)^3966=1 := by simpa using c.symm
    have power : (p : ZMod 7933)^(e*1983)=1 := by
      rw [show e*1983=3966*j by omega,pow_mul,pow1,one_pow]
    rw [pow_mul,cast_minus_one.mp src,show (-1 : ZMod 7933)^1983 = -1 by norm_num] at power
    exact False.elim ((by decide : (-1 : ZMod 7933) ≠ 1) power)
  · let k := (p-1)/2^j
    have parity : Odd k := Nat.odd_iff.mpr odd
    obtain ⟨t,ha'⟩ := ha
    have c := mpow_cast (m:=p) 19 2 (64*k) lim
    rw [cycle] at c
    have pow1 : (2 : ZMod p)^(64*k)=1 := by simpa using c.symm
    have val : (2 : ZMod p)^a = -1 := cast_minus_one.mp (by simpa [Nat.add_comm] using seed)
    have power : (2 : ZMod p)^(a*k)=1 := by
      rw [show a*k=64*k*t by rw [ha']; ring,pow_mul,pow1,one_pow]
    rw [pow_mul,val,parity.neg_one_pow] at power
    have nz : (2 : ZMod p) ≠ 0 := fun eq => (by omega : p≠2)
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
    exact False.elim (nz (by linear_combination -power))
  · have goodD : ∀ r ∈ ([2,6,1322,3966] : List ℕ), 0<r := by decide
    have goodQ : ∀ r ∈ seedTargets, 0<r := by decide
    refine ⟨q,hq,transfer (goodD d hd) div
      (mpow_neg (m:=7933) (p:=p) (d:=d) (by decide) (by omega) first)
      (mpow_neg (p:=p) (d:=d) (goodQ q hq) (by omega) last) ?_ src⟩
    intro r hr rd eq
    have lim := Nat.div_le_self (2*d) r
    have cast := mpow_cast (m:=7933) 13 p (2*d/r) (by omega)
    rw [eq] at cast
    apply rest r hr rd
    simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val cast

/-- Under the H4 packing and the mixed-support hypotheses, if the unique
2-mod-3 seed supplies 7933 then it is at least 344321. -/
private theorem seed_supplier_ge_344321 {n a p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (adm : ∀ z ∈ S, 128≤z ∧ S.card+3≤z)
    (weight : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))) ≤ 2101/2097)
    (base : 3967∈S) (size : S.card≤4) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (mem : p∈S) (p3 : p%3=2) (seed : p∣2^a+1)
    (unique : ∀ z ∈ S, z%3=2 → z=p)
    (branch : 64∣a ∨ (0<n.factorization 65537 ∧ 128∣n.factorization 65537))
    (even : Even (n.factorization p)) (notFour : ¬4∣n.factorization p)
    (src : 7933∣1+p^n.factorization p) : 344321≤p := by
  have bigA : 64∣a := by
    rcases branch with h|⟨pos,div⟩
    · exact h
    have h := (hs 65537).mpr ⟨by norm_num,by decide,
      ((show Nat.Prime 65537 by norm_num).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have eq := unique 65537 h (by decide)
    exact (notFour (eq ▸ dvd_trans (by decide : 4∣128) div)).elim
  have ne : p≠3967 := by omega
  have lower := (packing base mem ne size adm weight).1
  obtain ⟨hp,p2,sq⟩ := (hs p).mp mem
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans sq
  have fact {r : ℕ} (hr : r.Prime) (r2 : r≠2) (rd : r∣n) (lt : r<3967) :
      n.factorization r=1 := by
    have pos := hr.factorization_pos_of_dvd hn.2.ne' rd
    by_contra h
    have ins := (hs r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    have := (packing base ins (by omega) size adm weight).1
    omega
  have h5 : n.factorization 5 = 1 := fact (by norm_num) (by decide) five (by decide)
  have h19 : n.factorization 19 = 1 := fact (by norm_num) (by decide) nineteen (by decide)
  have h3 : n.factorization 3 = 1 := fact (by norm_num) (by decide) three (by decide)
  by_contra! upper
  obtain ⟨q,hq,pays⟩ := seed_range_excluded hp lower upper p3 bigA seed even src
  have stats : ∀ r ∈ seedTargets, r.Prime ∧ r≠2 ∧ r<3967 := by
    intro r hr
    simp only [seedTargets,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨prime,q2,lt⟩ := stats q hq
  have qn : q∣n := ((Nat.coprime_primes prime Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (pays.trans (component hn (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)))
  have types : ∀ r ∈ seedTargets, r=5 ∨
      (r<152 ∧ r≠3 ∧ r≠5 ∧ r≠7 ∧ r≠19 ∧ r≠31) ∨ (r≠5 ∧ 3∣1+r) := by decide
  rcases types q hq with rfl|small|⟨q5,d⟩
  · apply distinct_source hn (by norm_num : Nat.Prime 5) (by decide) h5 (by omega : p≠19)
      (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨by norm_num,nineteen,hn.2.ne'⟩) _ pays
    rw [h19,pow_one]
    decide
  · rcases low q prime qn small.1 with h|h|h|h|h|h <;> omega
  · apply distinct_source hn Nat.prime_three (by decide) h3 q5
      (Nat.mem_primeFactors.mpr ⟨prime,qn,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩)
    · rw [h5,pow_one]; decide
    · rw [fact prime q2 qn lt,pow_one]; exact d


end Small7933SupplierSec

private lemma fw_missing_first_joint {w z : ℚ} (hw : 5 < w) (hz : 16000 ≤ z)
    (pack : ((w + 1) / (w - 5)) * ((z + 1) / (z - 5)) ≤ 4162081 / 4160448) :
    (3 * w / (3 * w - 1)) * (3 * z / (3 * z - 2)) ≤ 1197885666203 / 1197834583680 := by
  let u := 1 / (w - 5)
  let v := 1 / (z - 5)
  have wp : 0 < w - 5 := by linarith
  have zp : 0 < z - 5 := by linarith
  have hu : 0 ≤ u := (one_div_pos.mpr wp).le
  have hv : 0 ≤ v := (one_div_pos.mpr zp).le
  have vs : v ≤ 1 / 15995 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have transform (x : ℚ) (h : 0 < x - 5) : (x + 1) / (x - 5) = 1 + 6 * (1 / (x - 5)) := by
    field_simp [h.ne']
    ring
  rw [transform w wp, transform z zp] at pack
  change (1 + 6 * u) * (1 + 6 * v) ≤ _ at pack
  have pw : 0 < 3 * w - 1 := by linarith
  have pz : 0 < 3 * z - 2 := by linarith
  have first : 3 * w / (3 * w - 1) ≤ 1 + u / 3 := by
    dsimp [u]
    field_simp
    nlinarith
  have second : 3 * z / (3 * z - 2) ≤ 1 + 2 * v / 3 := by
    dsimp [v]
    field_simp
    nlinarith
  apply (mul_le_mul first second (by positivity) (by positivity)).trans
  nlinarith only [pack, vs, mul_nonneg hu hv]

private lemma fw_two_fibers_joint {w z : ℚ} (hw : 5 < w) (hz : 5 < z)
    (pack : ((w + 1) / (w - 5)) * ((z + 1) / (z - 5)) ≤ 4162081 / 4160448) :
    (3 * w / (3 * w - 2)) * (3 * z / (3 * z - 2)) ≤ 1 + (4162081 / 4160448 - 1) / 9 := by
  let u (x : ℚ) := 1 / (x - 5)
  have transform (x : ℚ) (h : 5 < x) : (x + 1) / (x - 5) = 1 + 6 * u x := by
    dsimp [u]
    field_simp [(sub_pos.mpr h).ne']
    ring
  have fiber (x : ℚ) (h : 5 < x) : 3 * x / (3 * x - 2) ≤ 1 + 2 * u x / 3 := by
    have : 0 < 3 * x - 2 := by linarith
    have := sub_pos.mpr h
    dsimp [u]
    field_simp
    nlinarith
  have hu : 0 ≤ u w := (one_div_pos.mpr (sub_pos.mpr hw)).le
  have hv : 0 ≤ u z := (one_div_pos.mpr (sub_pos.mpr hz)).le
  rw [transform w hw, transform z hz] at pack
  have den : 0 < 3 * z - 2 := by linarith
  have zn : 0 < z := by linarith
  apply (mul_le_mul (fiber w hw) (fiber z hz) (by positivity) (by positivity)).trans
  nlinarith only [pack, mul_nonneg hu hv]

/- ### 1. Pre-proved primes and elementary arithmetic helpers -/

private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_5 : Nat.Prime 5 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_607 : Nat.Prime 607 := by norm_num
private lemma prime_3967 : Nat.Prime 3967 := by norm_num
private lemma prime_7933 : Nat.Prime 7933 := by norm_num
private lemma prime_8191 : Nat.Prime 8191 := by norm_num
private lemma prime_19423 : Nat.Prime 19423 := by norm_num
private lemma prime_63487 : Nat.Prime 63487 := by norm_num
private lemma prime_126943 : Nat.Prime 126943 := by norm_num
private lemma prime_63463 : Nat.Prime 63463 := by norm_num
private lemma prime_131071 : Nat.Prime 131071 := by norm_num
private lemma prime_155383 : Nat.Prime 155383 := by norm_num

private lemma not_prime_of_mul {n a b : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a * b = n) :
    ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt ⟨b, h.symm⟩ ha (by nlinarith)

private lemma nat_cases_2 (t : ℕ) : t = 0 ∨ 1 ≤ t := by omega
private lemma nat_cases_3 (t : ℕ) : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
private lemma nat_cases_4 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
private lemma nat_cases_5 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
private lemma nat_cases_6 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t := by omega
private lemma nat_cases_7 (t : ℕ) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t := by omega
private lemma nat_cases_9 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ 8 ≤ t := by omega
private lemma nat_cases_16 (t : ℕ) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
    t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ 15 ≤ t := by omega

private lemma mod_three_eq_one_of_not_dvd {p : ℕ} (h0 : ¬ 3 ∣ p) (h1 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  omega

private lemma solve_prod_eq {P D c k : ℚ} (hD : D ≠ 0) (hc : c ≠ 0)
    (h : P * (D * c) = k) : P = (k / c) / D := by
  field_simp [hD, hc]
  linarith

private lemma mul_inv_le_div {c D M : ℚ} (hc : 0 ≤ c) (hD0 : 0 < D) (_hM0 : 0 < M)
    (hDM : D ≤ M) : c / M ≤ c / D :=
  div_le_div_of_nonneg_left hc hD0 hDM

private lemma pow9_wt_bound {w : ℚ} (hw : 100 ≤ w) :
    ((3 * w) / (3 * w - 4)) ^ 9 ≤ ((w + 1) / (w - 5)) ^ 2 := by
  have h1 : (0 : ℚ) < 3 * w - 4 := by linarith
  have h2 : (0 : ℚ) < w - 5 := by linarith
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  set t : ℚ := w - 100
  have ht : 0 ≤ t := by linarith
  have hw' : w = t + 100 := by linarith
  rw [hw']
  have hdiff : ((t + 100) + 1) ^ 2 * (3 * (t + 100) - 4) ^ 9 -
      (3 * (t + 100)) ^ 9 * ((t + 100) - 5) ^ 2 =
      298696480110911776096256 + 27043713690397249961984 * t +
      1088202733501816438784 * t ^ 2 + 25542296183093280768 * t ^ 3 +
      385402431991044096 * t ^ 4 + 3876749063566848 * t ^ 5 +
      25996789824768 * t ^ 6 + 112066638912 * t ^ 7 +
      281799324 * t ^ 8 + 314928 * t ^ 9 := by ring
  have hpos : (0 : ℚ) ≤ 298696480110911776096256 + 27043713690397249961984 * t +
      1088202733501816438784 * t ^ 2 + 25542296183093280768 * t ^ 3 +
      385402431991044096 * t ^ 4 + 3876749063566848 * t ^ 5 +
      25996789824768 * t ^ 6 + 112066638912 * t ^ 7 +
      281799324 * t ^ 8 + 314928 * t ^ 9 := by positivity
  linarith

private lemma pow5_wt_bound {w : ℚ} (hw : 100 ≤ w) :
    ((3 * w) / (3 * w - 4)) ^ 5 ≤ (w + 1) / (w - 6) := by
  have h1 : (0 : ℚ) < 3 * w - 4 := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  set t : ℚ := w - 100
  have ht : 0 ≤ t := by linarith
  have hw' : w = t + 100 := by linarith
  rw [hw']
  have hdiff : ((t + 100) + 1) * (3 * (t + 100) - 4) ^ 5 -
      (3 * (t + 100)) ^ 5 * ((t + 100) - 6) =
      1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by ring
  have hpos : (0 : ℚ) ≤ 1078541080576 + 51256418816 * t + 971566080 * t ^ 2 +
      9178560 * t ^ 3 + 43200 * t ^ 4 + 81 * t ^ 5 := by positivity
  linarith

private lemma le_of_pow_le_pow_rat {a b : ℚ} {k : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hgt : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith


private lemma prime_16381 : Nat.Prime 16381 := by norm_num
private lemma prime_524287 : Nat.Prime 524287 := by norm_num
private lemma prime_1048573 : Nat.Prime 1048573 := by norm_num

private lemma chunkA_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)) *
      ((63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)) ≤ (100007378 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)) ≤
      (100006246 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_m_both :
    ((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
      (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
        (3221225472 / 3221225468 : ℚ)) ≤ (100001100 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_2 :
    (100006246 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007348 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_3 :
    ((126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000900 / 100000000 : ℚ) := by
  norm_num

private lemma chunkA_base :
    (100007378 / 100000000 : ℚ) * (100007348 / 100000000 : ℚ) *
      (100000900 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) * (1 : ℚ) ≤
      (100005820 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_2a :
    (1769282 / 1769280 : ℚ) * ((16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)) ≤
      (100006420 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_2 :
    (100006420 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100007521 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_3 :
    ((126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)) *
      ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ)) ≤
      (100000915 / 100000000 : ℚ) := by
  norm_num

private lemma chunkB_base :
    (100005820 / 100000000 : ℚ) * (100007521 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) ≤ (100015630 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_base_hi :
    (100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ) ≤ (100015685 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_1 :
    ((19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)) *
      ((63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)) ≤ (100007440 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_2a :
    (1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ) ≤ (100000880 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_2 :
    (100000880 / 100000000 : ℚ) * (100001100 / 100000000 : ℚ) ≤ (100001981 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_4 :
    (100008722 / 100000000 : ℚ) * (100000100 / 100000000 : ℚ) ≤ (100008825 / 100000000 : ℚ) := by
  norm_num

private lemma chunkQ_grand :
    (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) *
      (100000915 / 100000000 : ℚ) * (100008825 / 100000000 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_card2_contra :
    (100015685 / 100000000 : ℚ) * ((3 * 344321 : ℚ) / (3 * 344321 - 2)) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_card4_contra :
    (100015685 / 100000000 : ℚ) * (100002805 / 100000000 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_two2_contra :
    (100015685 / 100000000 : ℚ) * (1 + (4162081 / 4160448 - 1) / 9 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_miss_contra :
    (100015685 / 100000000 : ℚ) * (1197885666203 / 1197834583680 : ℚ) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

private lemma chunk_bigw_contra :
    (100015685 / 100000000 : ℚ) *
      (((3 * 31238 : ℚ) / (3 * 31238 - 4)) * ((3 * 344321 : ℚ) / (3 * 344321 - 2))) <
      (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) := by
  norm_num

/- ### 2. Factor-2 and factor-4 telescoping bounds and elementary `∏ (1 + x)` inequality -/

private lemma ratio_anti {a b : ℚ} (hb : 0 < b) (hab : b ≤ a) :
    (a + 2) / (a + 1) ≤ (b + 2) / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma prod_ratio_le_aux (n : ℕ) {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤
      (2 : ℚ) ^ n * (y0 + 2) / ((2 : ℚ) ^ n * y0 + 2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_mul]
    rw [div_self (by linarith)]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn : (2 : ℚ) ^ n * y0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 := by positivity
    have hstep : (f n + 2) / (f n + 1) ≤ ((2 : ℚ) ^ n * y0 + 2) / ((2 : ℚ) ^ n * y0 + 1) :=
      ratio_anti hpos2 hfn
    have hnonneg : (0 : ℚ) ≤ (f n + 2) / (f n + 1) := by
      have : (0 : ℚ) < f n := lt_of_lt_of_le hpos2 hfn
      positivity
    have hmul := mul_le_mul hih hstep hnonneg (by positivity)
    refine hmul.trans ?_
    have h1 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 2 := by linarith
    have h2 : (0 : ℚ) < (2 : ℚ) ^ n * y0 + 1 := by linarith
    have h3 : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 + 2 := by
      have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) * y0 := by positivity
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) h3]
    apply le_of_eq
    rw [pow_succ]
    ring

private lemma prod_ratio_le_of_doubling {n : ℕ} {f : ℕ → ℚ} {y0 : ℚ}
    (hy0 : 0 < y0) (hf : ∀ i < n, (2 : ℚ) ^ i * y0 ≤ f i) :
    ∏ i ∈ Finset.range n, (f i + 2) / (f i + 1) ≤ (y0 + 2) / y0 := by
  refine (prod_ratio_le_aux n hy0 hf).trans ?_
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [div_le_div_iff₀ (by nlinarith) hy0]
  nlinarith

private lemma prod_four_aux (m : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) =
      (3 * (4 : ℚ) ^ m * z - 1) / ((4 : ℚ) ^ m * (3 * z - 4)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h4m : (1 : ℚ) ≤ (4 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have h4m1 : (1 : ℚ) ≤ (4 : ℚ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    have h1 : (0 : ℚ) < (4 : ℚ) ^ m * (3 * z - 4) := by nlinarith
    have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ (m + 1) * z - 4 := by nlinarith
    have h3 : (0 : ℚ) < (4 : ℚ) ^ (m + 1) * (3 * z - 4) := by nlinarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos h1 h2).ne' h3.ne']
    rw [pow_succ]
    ring

private lemma prod_four_le (n : ℕ) {z : ℚ} (hz : 2 ≤ z) :
    ∏ j ∈ Finset.range n, ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
      (3 * z) / (3 * z - 4) := by
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [one_le_div (by linarith)]
    linarith
  | succ m =>
    have hle1 : ∏ j ∈ Finset.range (m + 1), ((4 : ℚ) ^ j * z) / ((4 : ℚ) ^ j * z - 1) ≤
        ∏ j ∈ Finset.range (m + 1), (3 * (4 : ℚ) ^ j * z - 1) / (3 * (4 : ℚ) ^ j * z - 4) := by
      refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        positivity
      · have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
        have h1 : (0 : ℚ) < (4 : ℚ) ^ j * z - 1 := by nlinarith
        have h2 : (0 : ℚ) < 3 * (4 : ℚ) ^ j * z - 4 := by nlinarith
        rw [div_le_div_iff₀ h1 h2]
        nlinarith
    refine hle1.trans ?_
    rw [prod_four_aux m hz]
    have h4m : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have h3z : (0 : ℚ) < 3 * z - 4 := by linarith
    rw [div_le_div_iff₀ (mul_pos h4m h3z) h3z]
    nlinarith

private lemma one_le_prod_rat {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} (h1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht1 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_ge_one {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_rat (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  have hnn : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [h1 x (hst hx)])
  nlinarith

private lemma prod_le_prod_range_of_inj {α : Type*} [DecidableEq α]
    {s : Finset α} {N : ℕ} {g : α → ℕ} {u : α → ℚ} {v : ℕ → ℚ}
    (hg_lt : ∀ x ∈ s, g x < N)
    (hg_inj : Set.InjOn g s)
    (huv : ∀ x ∈ s, u x ≤ v (g x))
    (hu0 : ∀ x ∈ s, 0 ≤ u x)
    (hv1 : ∀ i < N, 1 ≤ v i) :
    ∏ x ∈ s, u x ≤ ∏ i ∈ Finset.range N, v i := by
  calc ∏ x ∈ s, u x
      ≤ ∏ x ∈ s, v (g x) := Finset.prod_le_prod hu0 huv
    _ = ∏ i ∈ s.image g, v i := (Finset.prod_image (by simpa [Set.InjOn] using hg_inj)).symm
    _ ≤ ∏ i ∈ Finset.range N, v i :=
        prod_le_prod_of_subset_ge_one
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            exact Finset.mem_range.mpr (hg_lt x hx))
          (fun i hi => hv1 i (Finset.mem_range.mp hi))

private lemma prod_one_add_le_inv_one_sub_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have htsum_nn : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hsum_ins : x a + ∑ i ∈ t, x i < 1 := by rwa [Finset.sum_insert ha] at hsum
    have htsum : ∑ i ∈ t, x i < 1 := by linarith
    have hih := ih ht0 htsum
    have hmul : (1 + x a) * ∏ i ∈ t, (1 + x i) ≤ (1 + x a) * (1 / (1 - ∑ i ∈ t, x i)) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    refine hmul.trans ?_
    have hd1 : 0 < 1 - ∑ i ∈ t, x i := by linarith
    have hd2 : 0 < 1 - (x a + ∑ i ∈ t, x i) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hd1 hd2]
    nlinarith

/- ### 3. Refined 1-step forest-to-starts peeling -/

private lemma two_mul_le_succ_of_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private noncomputable def buildChain (A : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x =>
    if h : ∃ p ∈ A, x ∣ p + 1 then
      x :: buildChain A k (Classical.choose h)
    else [x]

private lemma buildChain_spec (A : Finset ℕ)
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p) :
    ∀ k x, x ∈ A → (A.filter (· > x)).card ≤ k →
      let L := buildChain A k x
      ∃ hL : L ≠ [],
        L[0]'(List.length_pos_of_ne_nil hL) = x ∧
        (∀ y ∈ L, y ∈ A) ∧
        (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) ∧
        (∀ p ∈ A, ¬ L.getLast hL ∣ p + 1) := by
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hno : ∀ p ∈ A, ¬ x ∣ p + 1 := by
      intro p hp hd
      have h2 := two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
        (hA_prime p hp).1 (hA_prime p hp).2 hd
      have hgt : p > x := by have := (hA_prime x hx).2; omega
      have hmem : p ∈ A.filter (· > x) := Finset.mem_filter.mpr ⟨hp, hgt⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    refine ⟨by simp [buildChain], rfl, ?_, ?_, ?_⟩
    · intro y hy
      simp only [buildChain, List.mem_singleton] at hy
      exact hy ▸ hx
    · intro i hi
      simp [buildChain] at hi
    · simpa [buildChain] using hno
  | succ k ih =>
    intro x hx hcard
    by_cases h : ∃ p ∈ A, x ∣ p + 1
    · set y := Classical.choose h
      have hyA : y ∈ A := (Classical.choose_spec h).1
      have hxy : x ∣ y + 1 := (Classical.choose_spec h).2
      have h2xy : 2 * x ≤ y + 1 :=
        two_mul_le_succ_of_dvd (hA_prime x hx).1 (hA_prime x hx).2
          (hA_prime y hyA).1 (hA_prime y hyA).2 hxy
      have hlt : x < y := by have := (hA_prime x hx).2; omega
      have hsub : A.filter (· > y) ⊂ A.filter (· > x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyA, hlt⟩, by simp⟩
        · intro z hz
          have ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzA, lt_trans hlt hzy⟩
      have hcard' : (A.filter (· > y)).card ≤ k := by
        have := Finset.card_lt_card hsub
        omega
      obtain ⟨hL', hhead', hmem', hstep', hlast'⟩ := ih y hyA hcard'
      have hdef : buildChain A (k + 1) x = x :: buildChain A k y := by
        simp [buildChain, h, y]
      refine ⟨by rw [hdef]; simp, ?_, ?_, ?_, ?_⟩
      · simp [hdef]
      · intro z hz
        rw [hdef] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hmem' z hz'
      · intro i hi
        cases i with
        | zero =>
          simp only [hdef, List.getElem_cons_zero, List.getElem_cons_succ, hhead']
          exact ⟨hxy, h2xy⟩
        | succ j =>
          simp only [hdef, List.getElem_cons_succ]
          exact hstep' j (by simpa [hdef] using hi)
      · intro p hp
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) =
            (buildChain A k y).getLast hL' := by
          simp [hdef, List.getLast_cons hL']
        rw [hgl]
        exact hlast' p hp
    · have hdef : buildChain A (k + 1) x = [x] := by simp [buildChain, h]
      refine ⟨by rw [hdef]; simp, by simp [hdef], ?_, ?_, ?_⟩
      · intro z hz
        rw [hdef, List.mem_singleton] at hz
        exact hz ▸ hx
      · intro i hi
        simp [hdef] at hi
      · intro p hp hd
        have hgl : (buildChain A (k + 1) x).getLast (by rw [hdef]; simp) = x := by
          simp [hdef]
        rw [hgl] at hd
        exact h ⟨p, hp, hd⟩

private lemma chain_doubling {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i, (hi : i < L.length) →
      2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1) ≤ L[i] - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hprev := ih hi'
    have hs := hstep i hi
    have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi')
    have hli1 : 3 ≤ L[i + 1] := hge3 _ (List.getElem_mem hi)
    have h2 : 2 * (L[i] - 1) ≤ L[i + 1] - 1 := by omega
    calc 2 ^ (i + 1) * (L[0]'(List.length_pos_of_ne_nil hL) - 1)
        = 2 * (2 ^ i * (L[0]'(List.length_pos_of_ne_nil hL) - 1)) := by ring
      _ ≤ 2 * (L[i] - 1) := Nat.mul_le_mul_left 2 hprev
      _ ≤ L[i + 1] - 1 := h2

private lemma chain_strictMono {L : List ℕ}
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < L.length := Nat.lt_of_succ_lt hj
    have hs := hstep j hj
    have hlj : 3 ≤ L[j] := hge3 _ (List.getElem_mem hj')
    have hlt1 : L[j] < L[j + 1] := by omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih hj' hlt) hlt1
    · exact hlt1

private lemma chain_prod_le {L : List ℕ} (hL : L ≠ [])
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) /
        ((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) - 1) := by
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (chain_strictMono hge3 hstep i j hi hj hlt) heq
    · exact ne_of_gt (chain_strictMono hge3 hstep j i hj hi hgt) heq
  have hfin_eq : ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p =
      ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) := by
    rw [List.prod_toFinset _ hnodup]
    clear hnodup hge3 hstep hL hLpos
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, mul_comm]
      rw [ih]
  rw [hfin_eq]
  have hx0_ge3 : 3 ≤ L[0]'hLpos := hge3 _ (List.getElem_mem hLpos)
  have hy0 : (0 : ℚ) < (L[0]'hLpos : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (L[0]'hLpos : ℚ) := by exact_mod_cast hx0_ge3
    linarith
  have hcongr : ∏ i ∈ Finset.range L.length, ((L.getD i 0 : ℚ) + 1) / (L.getD i 0 : ℚ) =
      ∏ i ∈ Finset.range L.length, (((L.getD i 0 : ℚ) - 1) + 2) / (((L.getD i 0 : ℚ) - 1) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hcongr]
  have hdbl := chain_doubling hL hge3 hstep
  have hle := prod_ratio_le_of_doubling (n := L.length)
    (f := fun i => (L.getD i 0 : ℚ) - 1) (y0 := (L[0]'hLpos : ℚ) - 1) hy0 (fun i hi => by
      have hget : L.getD i 0 = L[i] := List.getD_eq_getElem _ _ hi
      rw [hget]
      have h1 := hdbl i hi
      have hli : 3 ≤ L[i] := hge3 _ (List.getElem_mem hi)
      have h1q : ((2 ^ i * (L[0]'hLpos - 1) : ℕ) : ℚ) ≤ ((L[i] - 1 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ L[0]'hLpos), Nat.cast_sub (by omega : 1 ≤ L[i]),
        Nat.cast_one] at h1q
      exact h1q)
  refine hle.trans_eq ?_
  ring

private lemma chain_prod_le_refined {L : List ℕ} (hL : L ≠ []) {c_lb : ℕ} (hc3 : 3 ≤ c_lb)
    (hge3 : ∀ y ∈ L, 3 ≤ y)
    (hstep : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1)
    (hnext : ∀ (h1 : 1 < L.length), c_lb ≤ L[1]'h1) :
    ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤
      (((L[0]'(List.length_pos_of_ne_nil hL) : ℚ) + 1) / (L[0]'(List.length_pos_of_ne_nil hL) : ℚ)) *
        (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
        Finset.prod_empty, mul_one, List.getElem_cons_zero]
      have hx3 : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
      have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
      have hge1 : (1 : ℚ) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        rw [one_le_div (by linarith)]; linarith
      have hnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by positivity
      calc ((x : ℚ) + 1) / (x : ℚ)
          = (((x : ℚ) + 1) / (x : ℚ)) * 1 := (mul_one _).symm
        _ ≤ (((x : ℚ) + 1) / (x : ℚ)) * (((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
    | cons y rest' =>
      have hy_ge : c_lb ≤ y := by
        have h1 : 1 < (x :: y :: rest').length := by simp
        have := hnext h1
        simpa using this
      set R := y :: rest'
      have hRne : R ≠ [] := List.cons_ne_nil _ _
      have hx_not_R : x ∉ R.toFinset := by
        intro hxR
        have hxR' : x ∈ R := List.mem_toFinset.mp hxR
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hxR'
        have hj' : j + 1 < (x :: y :: rest').length := by
          dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
        have hlt := chain_strictMono hge3 hstep 0 (j + 1) (by simp) hj' (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact ne_of_lt hlt hj_eq.symm
      rw [List.toFinset_cons, Finset.prod_insert hx_not_R]
      have hR_prod : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤ ((y : ℚ) + 1) / ((y : ℚ) - 1) := by
        have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem x hu))
          (fun i hi => by
            have := hstep (i + 1) (by simp [R] at hi ⊢; omega)
            simpa [R] using this)
        simpa [R] using hcp
      have hy_le : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((c_lb : ℚ) + 1) / ((c_lb : ℚ) - 1) := by
        have hc3q : (3 : ℚ) ≤ (c_lb : ℚ) := by exact_mod_cast hc3
        have hyq : (c_lb : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_ge
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hxnn : (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := by
        have : (3 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge3 x (by simp)
        positivity
      simp only [List.getElem_cons_zero]
      exact mul_le_mul_of_nonneg_left (hR_prod.trans hy_le) hxnn

private lemma forest_prod_le_refined {A : Finset ℕ} {cap : ℕ → ℚ}
    (hA_prime : ∀ p ∈ A, p.Prime ∧ 3 ≤ p)
    (hA_uniq : ∀ q ∈ A, ∀ p₁ ∈ A, ∀ p₂ ∈ A, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hcap1 : ∀ s ∈ A, 1 ≤ cap s)
    (hcap_chain : ∀ L : List ℕ, (hL : L ≠ []) → (∀ y ∈ L, y ∈ A) →
      (∀ i, (hi : i + 1 < L.length) → L[i] ∣ L[i + 1] + 1 ∧ 2 * L[i] ≤ L[i + 1] + 1) →
      ∏ p ∈ L.toFinset, ((p : ℚ) + 1) / p ≤ cap (L[0]'(List.length_pos_of_ne_nil hL))) :
    ∏ p ∈ A, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ A.filter (fun s => ∀ r ∈ A, ¬ r ∣ s + 1), cap s := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · set s := A.min' hne
      have hsA : s ∈ A := Finset.min'_mem A hne
      have hsStart : s ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1) := by
        refine Finset.mem_filter.mpr ⟨hsA, fun r hr hd => ?_⟩
        have h2 := two_mul_le_succ_of_dvd (hA_prime r hr).1 (hA_prime r hr).2
          (hA_prime s hsA).1 (hA_prime s hsA).2 hd
        have hle := Finset.min'_le A r hr
        have hr3 := (hA_prime r hr).2
        omega
      obtain ⟨hL, hhead, hmemL, hstepL, hlastL⟩ :=
        buildChain_spec A hA_prime (A.filter (· > s)).card s hsA le_rfl
      set L := buildChain A (A.filter (· > s)).card s
      set C := L.toFinset
      have hCA : C ⊆ A := fun y hy => hmemL y (List.mem_toFinset.mp hy)
      have hsC : s ∈ C := by
        rw [List.mem_toFinset, ← hhead]
        exact List.getElem_mem (List.length_pos_of_ne_nil hL)
      set A' := A \ C
      have hA'sub : A' ⊆ A := Finset.sdiff_subset
      have hcard' : A'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hCA ⟨s, hsC⟩)
      have hIH := ih A'.card hcard'
        (fun p hp => hA_prime p (hA'sub hp))
        (fun q hq p₁ hp₁ p₂ hp₂ => hA_uniq q (hA'sub hq) p₁ (hA'sub hp₁) p₂ (hA'sub hp₂))
        (fun u hu => hcap1 u (hA'sub hu))
        (fun L' hL' hmem' hstep' => hcap_chain L' hL' (fun y hy => hA'sub (hmem' y hy)) hstep')
        rfl
      have hchain : ∏ p ∈ C, ((p : ℚ) + 1) / p ≤ cap s := by
        have := hcap_chain L hL hmemL hstepL
        rwa [hhead] at this
      have hstarts_sub : A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1) ⊆
          (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s := by
        intro u hu
        have ⟨huA', huNo⟩ := Finset.mem_filter.mp hu
        have ⟨huA, huNC⟩ := Finset.mem_sdiff.mp huA'
        refine Finset.mem_erase.mpr ⟨fun h => huNC (h ▸ hsC), Finset.mem_filter.mpr ⟨huA, ?_⟩⟩
        intro r hrA hdru
        by_cases hrC : r ∈ C
        · have hrL : r ∈ L := List.mem_toFinset.mp hrC
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
          by_cases hi1 : i + 1 < L.length
          · have hd1 : L[i] ∣ L[i + 1] + 1 := (hstepL i hi1).1
            have hLi1A : L[i + 1] ∈ A := hmemL _ (List.getElem_mem hi1)
            have heq := hA_uniq L[i] hrA u huA L[i + 1] hLi1A hdru hd1
            exact huNC (List.mem_toFinset.mpr (heq ▸ List.getElem_mem hi1))
          · have hilast : i = L.length - 1 := by omega
            have hgl : L[i] = L.getLast hL := by
              rw [List.getLast_eq_getElem]
              congr 1
            exact hlastL u huA (hgl ▸ hdru)
        · exact huNo r (Finset.mem_sdiff.mpr ⟨hrA, hrC⟩) hdru
      have hst_ge1 : ∀ t ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, 1 ≤ cap t := by
        intro t ht
        exact hcap1 t (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).1
      have hprod_st := prod_le_prod_of_subset_ge_one hstarts_sub hst_ge1
      have hprod_split : ∏ p ∈ A, ((p : ℚ) + 1) / p =
          (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p) := by
        rw [mul_comm, Finset.prod_sdiff hCA]
      rw [hprod_split]
      have hnnA' : 0 ≤ ∏ p ∈ A', ((p : ℚ) + 1) / p :=
        Finset.prod_nonneg (fun p _ => by positivity)
      have hnnS : 0 ≤ cap s := le_trans zero_le_one (hcap1 s hsA)
      calc (∏ p ∈ C, ((p : ℚ) + 1) / p) * (∏ p ∈ A', ((p : ℚ) + 1) / p)
          ≤ cap s * (∏ u ∈ A'.filter (fun u => ∀ r ∈ A', ¬ r ∣ u + 1), cap u) :=
            mul_le_mul hchain hIH hnnA' hnnS
        _ ≤ cap s * (∏ u ∈ (A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1)).erase s, cap u) :=
            mul_le_mul_of_nonneg_left hprod_st hnnS
        _ = ∏ u ∈ A.filter (fun u => ∀ r ∈ A, ¬ r ∣ u + 1), cap u :=
            Finset.mul_prod_erase _ cap hsStart

/- ### 4. Factor-4 fiber bounds, `S`-weight bounds, and finite smooth Euler sum -/

private lemma odd_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 1)
    (heq : x + 1 = 2 ^ e * m) : Odd e := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (t + t) % 3 = 1 := by
    have : 2 ^ (t + t) = 4 ^ t := by rw [← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (t + t) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma even_exp_of_mod_three {e m x : ℕ} (hx : x % 3 = 1) (hm : m % 3 = 2)
    (heq : x + 1 = 2 ^ e * m) : Even e := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  obtain ⟨t, rfl⟩ := hnot
  have h2t : 2 ^ (2 * t + 1) % 3 = 2 := by
    have : 2 ^ (2 * t + 1) = 4 ^ t * 2 := by rw [pow_succ, pow_mul]; norm_num
    rw [this, Nat.mul_mod, Nat.pow_mod]; simp
  have hl : (x + 1) % 3 = 2 := by omega
  have hr : (2 ^ (2 * t + 1) * m) % 3 = 1 := by rw [Nat.mul_mod, h2t, hm]
  omega

private lemma factor4_fiber_bound {F : Finset ℕ} {z0 : ℕ} (hz0 : 2 ≤ z0)
    (hF : ∀ s ∈ F, ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 4) := by
  classical
  let idx : ℕ → ℕ := fun s => if h : ∃ j : ℕ, s + 1 = 2 * 4 ^ j * z0 then Classical.choose h else 0
  have hidx_spec : ∀ s ∈ F, s + 1 = 2 * 4 ^ (idx s) * z0 := fun s hs => by
    have hex := hF s hs
    simpa [idx, hex] using Classical.choose_spec hex
  let N := F.sup idx + 1
  let v : ℕ → ℚ := fun j => ((4 : ℚ) ^ j * (z0 : ℚ)) / ((4 : ℚ) ^ j * (z0 : ℚ) - 1)
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ j ∈ Finset.range N, v j := by
    refine prod_le_prod_range_of_inj (g := idx) (u := fun s => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : idx s ≤ F.sup idx := Finset.le_sup (f := idx) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := hidx_spec s₁ hs₁
      have h2 := hidx_spec s₂ hs₂
      rw [heq] at h1
      omega
    · intro s hs
      have hnat := hidx_spec s hs
      have hq : (s : ℚ) + 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ)) := by
        have : ((s + 1 : ℕ) : ℚ) = ((2 * 4 ^ (idx s) * z0 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hsub : (s : ℚ) - 1 = 2 * ((4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [hq, hsub]
      apply le_of_eq
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ (idx s) := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      have hpos : (0 : ℚ) < (4 : ℚ) ^ (idx s) * (z0 : ℚ) - 1 := by nlinarith
      rw [div_eq_div_iff (by linarith) hpos.ne']
      ring
    · intro s hs
      have hnat := hidx_spec s hs
      have h4j : 1 ≤ 4 ^ (idx s) := Nat.one_le_pow _ _ (by norm_num)
      have hs3 : 3 ≤ s := by nlinarith
      have : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro j _
      dsimp only [v]
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hz0q : (2 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0
      rw [one_le_div (by nlinarith)]
      linarith
  refine hle_range.trans ?_
  exact prod_four_le N (by exact_mod_cast hz0)

private lemma qr_fiber_bound {F : Finset ℕ} {M : ℕ} (hM : 8 ≤ M)
    (hF : ∀ s ∈ F, s + 1 = 2 ^ ((s + 1).factorization 2) * M ∧ 1 ≤ (s + 1).factorization 2) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (M : ℚ) / ((M : ℚ) - 2) := by
  let N := F.sup (fun s : ℕ => (s + 1).factorization 2) + 1
  let v : ℕ → ℚ := fun i => (((2 ^ i * M - 2 : ℕ) : ℚ) + 2) / (((2 ^ i * M - 2 : ℕ) : ℚ) + 1)
  have hge8 : ∀ i : ℕ, 8 ≤ 2 ^ i * M := fun i => by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    nlinarith
  have hle_range : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ i ∈ Finset.range N, v i := by
    refine prod_le_prod_range_of_inj
      (g := fun s : ℕ => (s + 1).factorization 2 - 1)
      (u := fun s : ℕ => ((s : ℚ) + 1) / ((s : ℚ) - 1))
      (v := v) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hsup : (s + 1).factorization 2 ≤ F.sup (fun x : ℕ => (x + 1).factorization 2) :=
        Finset.le_sup (f := fun x : ℕ => (x + 1).factorization 2) hs
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 := hF s₁ hs₁
      have h2 := hF s₂ hs₂
      have hf : (s₁ + 1).factorization 2 = (s₂ + 1).factorization 2 := by omega
      have : s₁ + 1 = s₂ + 1 := by rw [h1.1, h2.1, hf]
      omega
    · intro s hs
      obtain ⟨hpow, hge1⟩ := hF s hs
      set i := (s + 1).factorization 2 - 1
      have hs_eq : (s : ℚ) + 1 = 2 * ((2 ^ i * M : ℕ) : ℚ) := by
        have hnat : s + 1 = 2 * (2 ^ i * M) := by
          rw [hpow, ← mul_assoc, ← pow_succ']
          congr 2; omega
        exact_mod_cast hnat
      have hs_sub : (s : ℚ) - 1 = 2 * (((2 ^ i * M : ℕ) : ℚ) - 1) := by linarith
      dsimp only [v]
      rw [Nat.cast_sub (by have := hge8 i; omega : 2 ≤ 2 ^ i * M), Nat.cast_ofNat]
      rw [hs_eq, hs_sub]
      apply le_of_eq
      have h8q : (8 : ℚ) ≤ ((2 ^ i * M : ℕ) : ℚ) := by exact_mod_cast hge8 i
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · intro s hs
      obtain ⟨hpow, _⟩ := hF s hs
      have h8s : 8 ≤ s + 1 := by
        rw [hpow]
        have : 1 ≤ 2 ^ (s + 1).factorization 2 := Nat.one_le_two_pow
        nlinarith
      have hs7 : (7 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (show 7 ≤ s by omega)
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · intro i _
      dsimp only [v]
      have : (0 : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by positivity
      rw [one_le_div (by linarith)]
      linarith
  refine hle_range.trans ?_
  have hy0 : (0 : ℚ) < (M : ℚ) - 2 := by
    have : (8 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    linarith
  have hres := prod_ratio_le_of_doubling (n := N)
    (f := fun i => ((2 ^ i * M - 2 : ℕ) : ℚ))
    (y0 := (M : ℚ) - 2) hy0 (fun i _ => by
      have hnat : 2 ^ i * (M - 2) ≤ 2 ^ i * M - 2 := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        have hmul : 2 ^ i * (M - 2) + 2 ^ i * 2 = 2 ^ i * M := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]
        omega
      have hq : ((2 ^ i * (M - 2) : ℕ) : ℚ) ≤ ((2 ^ i * M - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at hq
      exact hq)
  refine hres.trans_eq ?_
  ring

private lemma geom_sum_inv_le (w N : ℕ) (hw : 2 ≤ w) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) ≤ (w : ℚ) / ((w : ℚ) - 1) := by
  have hwq : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hne : (1 / (w : ℚ)) ≠ 1 := by
    intro h
    have : (1 : ℚ) = (w : ℚ) := by
      have := (div_eq_iff (by linarith : (w : ℚ) ≠ 0)).mp h
      linarith
    linarith
  have hcongr : ∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k) =
      ∑ k ∈ Finset.range N, (1 / (w : ℚ)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_div_pow]
  rw [hcongr, geom_sum_eq hne]
  have hnn : (0 : ℚ) ≤ (1 / (w : ℚ)) ^ N := by positivity
  have hden : 1 / (w : ℚ) - 1 = -(((w : ℚ) - 1) / (w : ℚ)) := by
    field_simp [show (w : ℚ) ≠ 0 by linarith]
    ring
  have hnum : (1 / (w : ℚ)) ^ N - 1 ≥ -1 := by linarith
  have hpos : (0 : ℚ) < ((w : ℚ) - 1) / (w : ℚ) := by
    apply div_pos <;> linarith
  rw [hden, div_neg]
  have hle : (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) ≤
      1 / (((w : ℚ) - 1) / (w : ℚ)) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hneg : -(((1 / (w : ℚ)) ^ N - 1) / (((w : ℚ) - 1) / (w : ℚ))) =
      (1 - (1 / (w : ℚ)) ^ N) / (((w : ℚ) - 1) / (w : ℚ)) := by ring
  rw [hneg]
  refine hle.trans_eq ?_
  rw [one_div_div]

private lemma smooth_sum_le (T : Finset ℕ) (hT : ∀ w ∈ T, w.Prime) (N : ℕ) :
    ∀ K : Finset ℕ,
      (∀ M ∈ K, 0 < M ∧ (∀ r, r.Prime → r ∣ M → r ∈ T) ∧ ∀ w ∈ T, M.factorization w < N) →
      ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ T, ((w : ℚ) / ((w : ℚ) - 1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro K hK
    have hKsub : K ⊆ ({1} : Finset ℕ) := by
      intro M hM
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne
      have := (hK M hM).2.1 r hrp hrdvd
      simp at this
    calc ∑ M ∈ K, (1 : ℚ) / (M : ℚ)
        ≤ ∑ M ∈ ({1} : Finset ℕ), (1 : ℚ) / (M : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ w ∈ (∅ : Finset ℕ), ((w : ℚ) / ((w : ℚ) - 1)) := by simp
  | insert w T hw ih =>
    intro K hK
    have hwp : w.Prime := hT w (Finset.mem_insert_self w T)
    have hT' : ∀ u ∈ T, u.Prime := fun u hu => hT u (Finset.mem_insert_of_mem hu)
    have hmaps : ∀ M ∈ K, M.factorization w ∈ Finset.range N := fun M hM =>
      Finset.mem_range.mpr ((hK M hM).2.2 w (Finset.mem_insert_self w T))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.prod_insert hw]
    have hstep : ∀ k ∈ Finset.range N,
        ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ) ≤
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
      intro k _
      set Fk := K.filter (fun M => M.factorization w = k)
      set Kk := Fk.image (fun M => M / w ^ k)
      have hinj : Set.InjOn (fun M => M / w ^ k) Fk := by
        intro M₁ hM₁ M₂ hM₂ heq
        dsimp only at heq
        have ⟨_, h1f⟩ := Finset.mem_filter.mp hM₁
        have ⟨_, h2f⟩ := Finset.mem_filter.mp hM₂
        have hd1 : w ^ k ∣ M₁ := h1f ▸ Nat.ordProj_dvd M₁ w
        have hd2 : w ^ k ∣ M₂ := h2f ▸ Nat.ordProj_dvd M₂ w
        calc M₁ = w ^ k * (M₁ / w ^ k) := (Nat.mul_div_cancel' hd1).symm
          _ = w ^ k * (M₂ / w ^ k) := by rw [heq]
          _ = M₂ := Nat.mul_div_cancel' hd2
      have hsum_eq : ∑ M ∈ Fk, (1 : ℚ) / (M : ℚ) =
          ((1 : ℚ) / ((w : ℚ) ^ k)) * ∑ M' ∈ Kk, (1 : ℚ) / (M' : ℚ) := by
        rw [Finset.mul_sum, Finset.sum_image (by simpa [Set.InjOn] using hinj)]
        refine Finset.sum_congr rfl fun M hM => ?_
        have ⟨_, hMf⟩ := Finset.mem_filter.mp hM
        have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        have hq : ((w : ℚ) ^ k) * ((M / w ^ k : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast hnat
        rw [← hq]
        ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left (ih hT' Kk ?_) (by positivity)
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hMF, rfl⟩
      have ⟨hMK, hMf⟩ := Finset.mem_filter.mp hMF
      have hMI := hK M hMK
      have hd : w ^ k ∣ M := hMf ▸ Nat.ordProj_dvd M w
      have hM'dvd : M / w ^ k ∣ M := Nat.div_dvd_of_dvd hd
      have hM'pos : 0 < M / w ^ k := by
        have hnat : w ^ k * (M / w ^ k) = M := Nat.mul_div_cancel' hd
        by_contra h0
        have : M / w ^ k = 0 := Nat.eq_zero_of_not_pos h0
        rw [this, mul_zero] at hnat
        linarith only [hnat, hMI.1]
      refine ⟨hM'pos, ?_, ?_⟩
      · intro r hrp hrdvd
        have hrM : r ∣ M := hrdvd.trans hM'dvd
        have hrIn := hMI.2.1 r hrp hrM
        rcases Finset.mem_insert.mp hrIn with hrw | hrT
        · exfalso
          have hord : M / w ^ k = ordCompl[w] M := by rw [← hMf]
          rw [hrw, hord] at hrdvd
          exact Nat.not_dvd_ordCompl hwp (by omega) hrdvd
        · exact hrT
      · intro u hu
        have hle := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hM'dvd u
        exact lt_of_le_of_lt hle (hMI.2.2 u (Finset.mem_insert_of_mem hu))
    calc ∑ k ∈ Finset.range N, ∑ M ∈ K.filter (fun M => M.factorization w = k), (1 : ℚ) / (M : ℚ)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range N, (1 : ℚ) / ((w : ℚ) ^ k)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((w : ℚ) / ((w : ℚ) - 1)) * ∏ u ∈ T, ((u : ℚ) / ((u : ℚ) - 1)) := by
          refine mul_le_mul_of_nonneg_right (geom_sum_inv_le w N hwp.two_le) ?_
          refine Finset.prod_nonneg fun u hu => ?_
          have hu2 : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (hT' u hu).two_le
          have : (0 : ℚ) < (u : ℚ) - 1 := by linarith
          positivity

private lemma prod_one_add_sub_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℚ) (c : ℚ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbc : ∀ i ∈ s, b i ≤ c) :
    (∏ i ∈ s, (1 + b i)) - 1 - ∑ i ∈ s, b i ≤ (1 + c) ^ s.card - 1 - (s.card : ℚ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha0 : 0 ≤ b a := hb0 a (Finset.mem_insert_self a t)
    have hac : b a ≤ c := hbc a (Finset.mem_insert_self a t)
    have hc0 : 0 ≤ c := le_trans ha0 hac
    have ht0 : ∀ i ∈ t, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
    have htc : ∀ i ∈ t, b i ≤ c := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 htc
    have hPge1 : 1 ≤ ∏ i ∈ t, (1 + b i) := one_le_prod_rat (fun i hi => by linarith [ht0 i hi])
    have hP_le : ∏ i ∈ t, (1 + b i) ≤ (1 + c) ^ t.card := by
      calc ∏ i ∈ t, (1 + b i)
          ≤ ∏ _i ∈ t, (1 + c) := Finset.prod_le_prod (fun i hi => by linarith [ht0 i hi]) (fun i hi => by linarith [htc i hi])
        _ = (1 + c) ^ t.card := by simp
    have hCge1 : (1 : ℚ) ≤ (1 + c) ^ t.card := one_le_pow₀ (by linarith)
    have h1 : b a * ((∏ i ∈ t, (1 + b i)) - 1) ≤ c * ((1 + c) ^ t.card - 1) :=
      mul_le_mul hac (by linarith) (by linarith) hc0
    push_cast [pow_succ']
    linarith


private lemma higher_S_bound_gen {S F : Finset ℕ} {wlb : ℕ} {eps B : ℚ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4) (hwlb : 3967 ≤ wlb)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, wlb ≤ w)
    (heps : ∀ k : ℕ, k ≤ 3 →
      (3967 / 3966 : ℚ) * ((1 + 1 / ((wlb : ℚ) - 1)) ^ k - 1 - (k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      (1 / 3966 : ℚ) * ((k : ℚ) * (1 / ((wlb : ℚ) - 1))) +
      ((3967 / 3966 : ℚ) - 1 - (1 / 3967 : ℚ)) +
      (k : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) ≤ eps)
    (heps3 : 3 * eps < 1) (hB : 1 / (1 - 3 * eps) ≤ B)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ B := by
  classical
  let key : ℕ → ℕ := fun s => ordCompl[2] (s + 1)
  let K : Finset ℕ := F.image key
  have hfib : ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
      ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
    (Finset.prod_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem key hs) _).symm
  rw [hfib]
  have hK_info : ∀ M ∈ K, 3967 * 3967 ≤ M ∧ 0 < M ∧ M ≠ 1 ∧ (∀ w ∈ S, M ≠ w) ∧
      (∀ r : ℕ, r.Prime → r ∣ M → r ∈ S) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨s, hs, rfl⟩
    have hsI := hF s hs
    have hpos : 0 < key s := Nat.ordCompl_pos 2 (by omega)
    have hne1 : key s ≠ 1 := hsI.2.2.2.1
    have hnew : ∀ w ∈ S, key s ≠ w := hsI.2.2.2.2
    have hdivS : ∀ r : ℕ, r.Prime → r ∣ key s → r ∈ S := by
      intro r hrp hrdvd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hrdvd
      exact hsI.2.2.1 r hrp hr2 (hrdvd.trans (Nat.ordCompl_dvd (s + 1) 2))
    obtain ⟨r₁, hr₁p, hr₁d⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨m, hm⟩ := hr₁d
    have hr₁S : r₁ ∈ S := hdivS r₁ hr₁p ⟨m, hm⟩
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1, mul_one] at hm
      exact hnew r₁ hr₁S hm
    obtain ⟨r₂, hr₂p, hr₂m⟩ := Nat.exists_prime_and_dvd hm1
    have hr₂S : r₂ ∈ S := hdivS r₂ hr₂p (hr₂m.trans ⟨r₁, by rw [mul_comm]; exact hm⟩)
    have hr₁ge : 3967 ≤ r₁ := (hS_prime r₁ hr₁S).2
    have hr₂ge : 3967 ≤ r₂ := (hS_prime r₂ hr₂S).2
    have hm_ge : r₂ ≤ m := Nat.le_of_dvd (by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      linarith only [hm, hpos]) hr₂m
    have hbig : 3967 * 3967 ≤ key s := by
      rw [hm]
      exact Nat.mul_le_mul hr₁ge (le_trans hr₂ge hm_ge)
    exact ⟨hbig, hpos, hne1, hnew, hdivS⟩
  have hstep1 : ∏ M ∈ K, ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
      ∏ M ∈ K, (1 + (3 : ℚ) / (M : ℚ)) := by
    refine Finset.prod_le_prod (fun M _ => Finset.prod_nonneg (fun s hs => ?_)) (fun M hM => ?_)
    · have hs3 : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hF s (Finset.mem_filter.mp hs).1).2.1
      have : (0 : ℚ) < (s : ℚ) - 1 := by linarith
      positivity
    · have hMI := hK_info M hM
      have hqr : ∏ s ∈ F.filter (fun s => key s = M), ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤
          (M : ℚ) / ((M : ℚ) - 2) := by
        refine qr_fiber_bound (by omega) (fun s hs => ?_)
        have ⟨hsF, hks⟩ := Finset.mem_filter.mp hs
        have hsI := hF s hsF
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * M := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          dsimp only [key] at hks
          rw [hks] at this
          exact this.symm
        exact ⟨hpow, Nat.prime_two.factorization_pos_of_dvd (by omega) h2s⟩
      refine hqr.trans ?_
      have hM6 : (6 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 6 ≤ M by omega)
      have h1 : (0 : ℚ) < (M : ℚ) - 2 := by linarith
      have h2 : (0 : ℚ) < (M : ℚ) := by linarith
      rw [show (1 : ℚ) + 3 / (M : ℚ) = ((M : ℚ) + 3) / (M : ℚ) by field_simp [h2.ne']]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith
  refine hstep1.trans ?_
  let N := K.sup (fun M => S.sup (fun w => M.factorization w)) + 2
  let K' := K ∪ insert 1 S
  have hdisj : Disjoint K (insert 1 S) := by
    rw [Finset.disjoint_left]
    intro M hMK hM1S
    have hMI := hK_info M hMK
    rcases Finset.mem_insert.mp hM1S with rfl | hMS
    · exact hMI.2.2.1 rfl
    · exact hMI.2.2.2.1 M hMS rfl
  have h1notS : (1 : ℕ) ∉ S := fun h1 => (hS_prime 1 h1).1.ne_one rfl
  have hK'_sum : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) ≤ ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) := by
    refine smooth_sum_le S (fun w hw => (hS_prime w hw).1) N K' ?_
    intro M hM
    rcases Finset.mem_union.mp hM with hMK | hM1S
    · have hMI := hK_info M hMK
      refine ⟨hMI.2.1, hMI.2.2.2.2, fun w hw => ?_⟩
      have h1 : M.factorization w ≤ S.sup (fun u => M.factorization u) := Finset.le_sup hw
      have h2 : S.sup (fun u => M.factorization u) ≤ K.sup (fun x => S.sup (fun u => x.factorization u)) :=
        Finset.le_sup (f := fun x => S.sup (fun u => x.factorization u)) hMK
      omega
    · rcases Finset.mem_insert.mp hM1S with rfl | hMS
      · refine ⟨by norm_num, fun r hrp hrdvd => (hrp.not_dvd_one hrdvd).elim, fun w _ => ?_⟩
        simp; omega
      · have hMp := (hS_prime M hMS).1
        refine ⟨hMp.pos, fun r hrp hrdvd => ?_, fun w hw => ?_⟩
        · rw [(Nat.prime_dvd_prime_iff_eq hrp hMp).mp hrdvd]; exact hMS
        · by_cases hwM : w = M
          · rw [hwM, hMp.factorization_self]; omega
          · rw [hMp.factorization, Finsupp.single_eq_of_ne hwM]; omega
  have hsum_split : ∑ M ∈ K', (1 : ℚ) / (M : ℚ) =
      (∑ M ∈ K, (1 : ℚ) / (M : ℚ)) + 1 + ∑ w ∈ S, (1 : ℚ) / (w : ℚ) := by
    dsimp only [K']
    rw [Finset.sum_union hdisj, Finset.sum_insert h1notS]
    simp; ring
  have hsum_K : ∑ M ∈ K, (1 : ℚ) / (M : ℚ) ≤ eps := by
    set S' := S.erase 3967
    let b : ℕ → ℚ := fun w => 1 / ((w : ℚ) - 1)
    have hwlb_q : (3967 : ℚ) ≤ (wlb : ℚ) := by exact_mod_cast hwlb
    have hprod_split : ∏ w ∈ S, ((w : ℚ) / ((w : ℚ) - 1)) =
        (3967 / 3966 : ℚ) * ∏ w ∈ S', (1 + b w) := by
      have h1 := Finset.mul_prod_erase S (fun w : ℕ => (w : ℚ) / ((w : ℚ) - 1)) h3967
      rw [← h1]
      have h3967v : ((3967 : ℕ) : ℚ) / (((3967 : ℕ) : ℚ) - 1) = (3967 / 3966 : ℚ) := by norm_num
      rw [h3967v]
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
      dsimp only [b]
      field_simp [show (w : ℚ) - 1 ≠ 0 by linarith]
      ring
    have hsum_S_split : ∑ w ∈ S, (1 : ℚ) / (w : ℚ) =
        (1 / 3967 : ℚ) + ∑ w ∈ S', (1 : ℚ) / (w : ℚ) := by
      have h1 := Finset.add_sum_erase S (fun w : ℕ => (1 : ℚ) / (w : ℚ)) h3967
      rw [← h1]
      dsimp only [S']
      norm_num
    have hcardS' : S'.card ≤ 3 := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3967
      omega
    have hmono := prod_one_add_sub_sum_le S' b (1 / ((wlb : ℚ) - 1))
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have : (0 : ℚ) < (w : ℚ) - 1 := by linarith
        dsimp only [b]; positivity)
      (fun w hw => by
        have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        dsimp only [b]
        exact one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_b_le : ∑ w ∈ S', b w ≤ (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by
      calc ∑ w ∈ S', b w ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) - 1)) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) - 1)) := by simp
    have hdiff_sum : ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ)) ≤
        (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
      calc ∑ w ∈ S', (b w - (1 : ℚ) / (w : ℚ))
          ≤ ∑ _w ∈ S', (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hwq : (wlb : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
            dsimp only [b]
            have h1 : (0 : ℚ) < (w : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (w : ℚ) := by linarith
            have heq : 1 / ((w : ℚ) - 1) - 1 / (w : ℚ) = 1 / ((w : ℚ) * ((w : ℚ) - 1)) := by
              field_simp [h1.ne', h2.ne']; ring
            rw [heq]
            have hpos_d : (0 : ℚ) < (wlb : ℚ) * ((wlb : ℚ) - 1) := by nlinarith
            exact one_div_le_one_div_of_le hpos_d (by nlinarith)
        _ = (S'.card : ℚ) * (1 / ((wlb : ℚ) * ((wlb : ℚ) - 1))) := by simp
    have hcard_bound := heps S'.card hcardS'
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith [hK'_sum, hsum_split, hprod_split, hsum_S_split, hmono, hsum_b_le, hdiff_sum, hcard_bound]
  have hsum3 : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) ≤ 3 * eps := by
    have heq : ∑ M ∈ K, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ K, (1 : ℚ) / (M : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => by ring
    rw [heq]
    linarith
  have hprod_inv := prod_one_add_le_inv_one_sub_sum K (fun M => (3 : ℚ) / (M : ℚ))
    (fun M _ => by positivity) (by linarith)
  refine hprod_inv.trans ?_
  have hden : 1 - 3 * eps ≤ 1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ) := by linarith
  have h1 : 1 / (1 - ∑ M ∈ K, (3 : ℚ) / (M : ℚ)) ≤ 1 / (1 - 3 * eps) :=
    one_div_le_one_div_of_le (by linarith) hden
  exact h1.trans hB

private lemma higher_S_bound_15292 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000050 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 15292) (eps := 15 / 10 ^ 8) (B := 100000050 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

private lemma higher_S_bound_7756 {S F : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hF : ∀ s ∈ F, s.Prime ∧ 3 ≤ s ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
      ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) :
    ∏ s ∈ F, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (100000100 / 100000000 : ℚ) :=
  higher_S_bound_gen (wlb := 7756) (eps := 30 / 10 ^ 8) (B := 100000100 / 100000000)
    h3967 hcard4 (by norm_num) hS_prime hother
    (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) hF

/- ### 5. `S`-weight lower bounds and single-`S` product bound -/

private lemma S_other_ge_7756 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 7756 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have hcard2 : 2 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (Ne.symm hwne)] at this
  have h3967_le : (3968 / 3963 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc2 : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard2
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 4) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 4 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3963 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 4)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 4) ≤ (2101 / 2097 : ℚ) / (3968 / 3963 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3963)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 4)] at hw_div
  norm_num at hw_div
  have hwq : (7755 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

private lemma S_other_ge_15292 {S : Finset ℕ} (h3967 : 3967 ∈ S) (hcard3 : 3 ≤ S.card)
    (hcard4 : S.card ≤ 4) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {w : ℕ} (hw : w ∈ S.erase 3967) : 15292 ≤ w := by
  have ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
  have hsub : ({3967, w} : Finset ℕ) ⊆ S :=
    Finset.insert_subset h3967 (Finset.singleton_subset_iff.mpr hwS)
  have hge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hadm z hz).2
    rw [one_le_div (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hpair := (prod_le_prod_of_subset_ge_one hsub hge1).trans hwt
  rw [Finset.prod_pair (Ne.symm hwne)] at hpair
  have h3967_le : (3968 / 3962 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hc4 : (S.card : ℚ) ≤ 4 := by exact_mod_cast hcard4
    have hcast : ((3967 : ℕ) : ℚ) = 3967 := by norm_num
    rw [hcast, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hw_le : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    have hc3 : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard3
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have hwc : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).2
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hnn : (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 5) := by
    have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
    have : (0 : ℚ) < (w : ℚ) - 5 := by linarith
    positivity
  have hnn3967 : (0 : ℚ) ≤ (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) :=
    le_trans (by norm_num) h3967_le
  have hprod_le : (3968 / 3962 : ℚ) * (((w : ℚ) + 1) / ((w : ℚ) - 5)) ≤ 2101 / 2097 :=
    (mul_le_mul h3967_le hw_le hnn hnn3967).trans hpair
  have hw_div : ((w : ℚ) + 1) / ((w : ℚ) - 5) ≤ (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) :=
    (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hprod_le
  have hw128 : (128 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hadm w hwS).1
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < (w : ℚ) - 5)] at hw_div
  norm_num at hw_div
  have hwq : (15291 : ℚ) < (w : ℚ) := by linarith only [hw_div]
  exact Nat.succ_le_of_lt (by exact_mod_cast hwq)

private lemma single_S_product_bound {S : Finset ℕ} (h3967 : 3967 ∈ S)
    (hcard2 : 2 ≤ S.card) (hcard4 : S.card ≤ 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hz2 : ∃ z ∈ S, z % 3 = 2) :
    ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (100008722 / 100000000 : ℚ) := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 hcard4 hadm hwt hw
  have hsplit_wt : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    have h1 := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967
    have h3967cast : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) =
        ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by norm_num
    rw [h3967cast] at h1
    rwa [h1]
  have hterm_le : ∀ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) := by
    intro w hw
    have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
    split_ifs
    · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · exact le_rfl
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with hc | hc | hc
  · obtain ⟨z, hzS, hzmod⟩ := hz2
    have hzne : z ≠ 3967 := by rintro rfl; norm_num at hzmod
    have hzE : z ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hzne, hzS⟩
    have hcardE : (S.erase 3967).card = 1 := by rw [Finset.card_erase_of_mem h3967, hc]
    have hEq : S.erase 3967 = {z} := by
      have hsub : ({z} : Finset ℕ) ⊆ S.erase 3967 := Finset.singleton_subset_iff.mpr hzE
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardE]; simp)).symm
    rw [hEq, Finset.prod_singleton, if_pos hzmod]
    have hz7756 : (7756 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hother z hzE
    have h1 : (3 * (z : ℚ)) / (3 * (z : ℚ) - 2) ≤ (3 * 7756 : ℚ) / (3 * 7756 - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    refine h1.trans ?_
    norm_num
  · have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) ≤
        (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) := by
      rw [hc] at hsplit_wt
      have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((3 : ℕ) : ℚ)) = 3968 / 3962 := by norm_num
      have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((3 : ℕ) : ℚ))) =
          ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) := by
        refine Finset.prod_congr rfl fun w _ => by norm_num; ring
      rw [h3967v, hcongr] at hsplit_wt
      exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hsplit_wt
    have hstep1 : ∏ w ∈ S.erase 3967,
        (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
         else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
        ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) hterm_le
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    refine hstep1.trans ?_
    have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity)
    refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 9) ?_
    rw [← Finset.prod_pow]
    have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 9 ≤
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) ^ 2 := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
      · exact pow9_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
    have hnnW : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < (w : ℚ) - 5 := by linarith
        positivity)
    have hsq : (∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 5))) ^ 2 ≤
        ((2101 / 2097 : ℚ) / (3968 / 3962 : ℚ)) ^ 2 :=
      pow_le_pow_left₀ hnnW hrem_wt 2
    rw [← Finset.prod_pow] at hsq
    refine (hpow_le.trans hsq).trans ?_
    norm_num
  · have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) ≤
        (2101 / 2097 : ℚ) / (3968 / 3961 : ℚ) := by
      rw [hc] at hsplit_wt
      have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((4 : ℕ) : ℚ)) = 3968 / 3961 := by norm_num
      have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((4 : ℕ) : ℚ))) =
          ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
        refine Finset.prod_congr rfl fun w _ => by norm_num; ring
      rw [h3967v, hcongr] at hsplit_wt
      exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3961)).mpr hsplit_wt
    have hstep1 : ∏ w ∈ S.erase 3967,
        (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
         else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
        ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) hterm_le
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    refine hstep1.trans ?_
    have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
      Finset.prod_nonneg (fun w hw => by
        have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity)
    refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 5) ?_
    rw [← Finset.prod_pow]
    have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 5 ≤
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
        have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
      · exact pow5_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
    refine (hpow_le.trans hrem_wt).trans ?_
    norm_num


private lemma single_S_card4_bound {S : Finset ℕ} (h3967 : 3967 ∈ S)
    (hcard4 : S.card = 4)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤ (100002805 / 100000000 : ℚ) := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 (le_of_eq hcard4) hadm hwt hw
  have hsplit_wt : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ))) *
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
    have h1 := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967
    have h3967cast : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - (S.card : ℚ)) =
        ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - (S.card : ℚ)) := by norm_num
    rw [h3967cast] at h1
    rwa [h1]
  have hrem_wt : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) ≤
      (2101 / 2097 : ℚ) / (3968 / 3961 : ℚ) := by
    rw [hcard4] at hsplit_wt
    have h3967v : ((3967 : ℚ) + 1) / ((3967 : ℚ) - 2 - ((4 : ℕ) : ℚ)) = 3968 / 3961 := by norm_num
    have hcongr : ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 2 - ((4 : ℕ) : ℚ))) =
        ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
      refine Finset.prod_congr rfl fun w _ => by norm_num; ring
    rw [h3967v, hcongr] at hsplit_wt
    exact (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3961)).mpr hsplit_wt
  have hstep1 : ∏ w ∈ S.erase 3967,
      (if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
       else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ≤
      ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · have : (0 : ℚ) < 3 * (w : ℚ) - 2 := by linarith
        positivity
      · have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
        positivity
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      split_ifs
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      · exact le_rfl
  refine hstep1.trans ?_
  have hnnP : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) :=
    Finset.prod_nonneg (fun w hw => by
      have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity)
  refine le_of_pow_le_pow_rat hnnP (by norm_num) (by norm_num : 0 < 5) ?_
  rw [← Finset.prod_pow]
  have hpow_le : ∏ w ∈ S.erase 3967, ((3 * (w : ℚ)) / (3 * (w : ℚ) - 4)) ^ 5 ≤
      ∏ w ∈ S.erase 3967, (((w : ℚ) + 1) / ((w : ℚ) - 6)) := by
    refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
    · have hwq : (100 : ℚ) ≤ (w : ℚ) := by exact_mod_cast le_trans (by norm_num) (hother w hw)
      have : (0 : ℚ) < 3 * (w : ℚ) - 4 := by linarith
      positivity
    · exact pow5_wt_bound (by exact_mod_cast le_trans (by norm_num) (hother w hw))
  refine (hpow_le.trans hrem_wt).trans ?_
  norm_num

/- ### 6. Arithmetic helpers and refined child/start lower bounds -/

private lemma odd_pow_mul_ge {s q : ℕ} (hs_mod3 : s % 3 = 1) (hq_mod3 : q % 3 = 1)
    (hpure : ordCompl[2] (s + 1) = q) :
    ∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * q := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * q := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hpure] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hq_mod3 hpow
  exact ⟨t, by rw [← ht]; exact hpow⟩

private lemma two_mul_three_primes_le {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hq_p : q.Prime) (hq3 : 3 ≤ q) (hr_p : r.Prime) (hr2 : r ≠ 2) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1) : 2 * q * r ≤ s + 1 := by
  have h2s : 2 ∣ s + 1 := by
    obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr hr2.symm
  have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
  have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
  exact Nat.le_of_dvd (by omega) ((hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd)

private lemma exists_other_odd_prime {s q : ℕ} (hq_p : q.Prime) (hq3 : 3 ≤ q)
    (hq_dvd : q ∣ s + 1) (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hne : ordCompl[2] (s + 1) ≠ q) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ s + 1 := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  obtain ⟨m, hm⟩ := hqoc
  have hm1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hne hm
  obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hroc : r ∣ oc := hrm.trans (hm ▸ dvd_mul_left m q)
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hroc
  have hrdvd : r ∣ s + 1 := hroc.trans (Nat.ordCompl_dvd (s + 1) 2)
  have hrneq : r ≠ q := by
    intro hrq
    have hq2 : q ^ 2 ∣ oc := by rw [hm, pow_two]; exact mul_dvd_mul_left q (hrq ▸ hrm)
    exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
  exact ⟨r, hrp, hr2, hrneq, hrdvd⟩

private lemma two_prime_odd_pow_or_third {s q r : ℕ} (hs_p : s.Prime) (hs3 : 3 ≤ s)
    (hs_mod3 : s % 3 = 1) (hq_p : q.Prime) (_hq3 : 3 ≤ q) (hq_mod3 : q % 3 = 1)
    (hr_p : r.Prime) (_hr3 : 3 ≤ r) (hr_mod3 : r % 3 = 1) (hqr : r ≠ q)
    (hq_dvd : q ∣ s + 1) (hr_dvd : r ∣ s + 1)
    (hq_sqf : ¬ q ^ 2 ∣ s + 1) (hr_sqf : ¬ r ^ 2 ∣ s + 1) :
    (∃ t : ℕ, s + 1 = 2 ^ (2 * t + 1) * (q * r)) ∨
    (∃ w : ℕ, w.Prime ∧ w ≠ 2 ∧ w ≠ q ∧ w ≠ r ∧ w ∣ s + 1 ∧ 2 * q * r * w ≤ s + 1) := by
  set oc := ordCompl[2] (s + 1)
  have hoc_eq : 2 ^ (s + 1).factorization 2 * oc = s + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
  have hqoc : q ∣ oc :=
    ((Nat.coprime_primes hq_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hq_dvd)
  have hroc : r ∣ oc :=
    ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).pow_right _ |>.dvd_of_dvd_mul_left
      (hoc_eq.symm ▸ hr_dvd)
  have hqroc : q * r ∣ oc :=
    ((Nat.coprime_primes hq_p hr_p).mpr hqr.symm).mul_dvd_of_dvd_of_dvd hqoc hroc
  obtain ⟨m, hm⟩ := hqroc
  by_cases hm1 : m = 1
  · left
    have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * (q * r) := by
      conv_lhs => rw [← hoc_eq]
      rw [hm, hm1, mul_one]
    have hqrm3 : (q * r) % 3 = 1 := by rw [Nat.mul_mod, hq_mod3, hr_mod3]
    obtain ⟨t, ht⟩ := odd_exp_of_mod_three hs_mod3 hqrm3 hpow
    exact ⟨t, by rw [← ht]; exact hpow⟩
  · right
    obtain ⟨w, hwp, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hwoc : w ∣ oc := hwm.trans (hm ▸ dvd_mul_left m (q * r))
    have hw2 : w ≠ 2 := by
      intro h2; subst h2
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : s + 1 ≠ 0) hwoc
    have hwdvd : w ∣ s + 1 := hwoc.trans (Nat.ordCompl_dvd (s + 1) 2)
    have hwq : w ≠ q := by
      intro hwq'
      have hq2 : q ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc q * q ∣ q * m := mul_dvd_mul_left q (hwq' ▸ hwm)
          _ ∣ (q * m) * r := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hq_sqf (hq2.trans (Nat.ordCompl_dvd (s + 1) 2))
    have hwr : w ≠ r := by
      intro hwr'
      have hr2' : r ^ 2 ∣ oc := by
        rw [hm, pow_two]
        calc r * r ∣ r * m := mul_dvd_mul_left r (hwr' ▸ hwm)
          _ ∣ (r * m) * q := dvd_mul_right _ _
          _ = q * r * m := by ring
      exact hr_sqf (hr2'.trans (Nat.ordCompl_dvd (s + 1) 2))
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hs_p.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_p).mpr (by omega)
    have hcop2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_p).mpr (by omega)
    have hcop2w : Nat.Coprime 2 w := (Nat.coprime_primes Nat.prime_two hwp).mpr hw2.symm
    have hcopqr : Nat.Coprime q r := (Nat.coprime_primes hq_p hr_p).mpr hqr.symm
    have hcopqw : Nat.Coprime q w := (Nat.coprime_primes hq_p hwp).mpr hwq.symm
    have hcoprw : Nat.Coprime r w := (Nat.coprime_primes hr_p hwp).mpr hwr.symm
    have h2q : 2 * q ∣ s + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2s hq_dvd
    have h2qr : 2 * q * r ∣ s + 1 := (hcop2r.mul_left hcopqr).mul_dvd_of_dvd_of_dvd h2q hr_dvd
    have h2qrw : 2 * q * r * w ∣ s + 1 :=
      ((hcop2w.mul_left hcopqw).mul_left hcoprw).mul_dvd_of_dvd_of_dvd h2qr hwdvd
    exact ⟨w, hwp, hw2, hwq, hwr, hwdvd, Nat.le_of_dvd (by omega) h2qrw⟩

private lemma child_cases_19423 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 19423 ∣ c + 1) (hsqf : ¬ 19423 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 155383 ∨ 1204225 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 19423
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 7769) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 124307) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 19423 h128
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_19423 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_19423 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 19423) hr31
    linarith only [h2qr, hm]


private lemma child_lb_16381 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 1015621 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 16381 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr31
    linarith only [h2qr, hm]

private lemma child_lb_16381_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 16381 ∣ c + 1) (hsqf : ¬ 16381 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 7305925 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 16381
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_6 t with rfl | rfl | rfl | rfl | rfl | ht5
    · norm_num at ht
      exact (not_prime_of_mul (a := 181) (b := 181) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18721) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 19) (b := 27589) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 233) (b := 8999) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h2048 : 2048 ≤ 2 ^ (2 * t + 1) := by
        calc 2048 = 2 ^ 11 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht5])
      have hm := Nat.mul_le_mul_right 16381 h2048
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_16381 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_16381 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 16381) hr223
    linarith only [h2qr, hm]

private lemma child_lb_155383 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 9633745 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 155383 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr31
    linarith only [h2qr, hm]

private lemma child_lb_155383_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 155383 ∣ c + 1) (hsqf : ¬ 155383 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 69300817 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 155383
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 62153) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 89) (b := 13967) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 994451) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 2841289) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 155383 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_155383 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_155383 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 155383) hr223
    linarith only [h2qr, hm]

private lemma child_lb_63487 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 3936193 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 63487 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr31
    linarith only [h2qr, hm]

private lemma child_lb_63487_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 63487 ∣ c + 1) (hsqf : ¬ 63487 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 28315201 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 63487
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 18139) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 101579) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 1051) (b := 1933) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 1625267) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
      have hm := Nat.mul_le_mul_right 63487 h512
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_63487 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_63487 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 63487) hr223
    linarith only [h2qr, hm]

private lemma child_lb_126943 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 7870465 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr31
    linarith only [h2qr, hm]

private lemma child_lb_126943_no31 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 126943 ∣ c + 1) (hsqf : ¬ 126943 ^ 2 ∣ c + 1)
    (hodd_ge223 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r) : 16248703 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 126943
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 50777) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 211) (b := 4813) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 812435) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 126943 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_126943 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_126943 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr223 := hodd_ge223 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 126943) hr223
    linarith only [h2qr, hm]

private lemma child_lb_131071 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 131071 ∣ c + 1) (hsqf : ¬ 131071 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 4194271 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 131071
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · norm_num at ht
      exact (not_prime_of_mul (a := 11) (b := 23831) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 13) (b := 80659) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 131071 h32
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_131071 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_131071 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 131071) hr31
    linarith only [h2qr, hm]

private lemma child_cases_524287 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 524287 ∣ c + 1) (hsqf : ¬ 524287 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) :
    c = 1048573 ∨ 16777183 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 524287
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_3 t with rfl | rfl | ht2
    · left; norm_num at ht; linarith only [ht]
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 838859) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · right
      have h32 : 32 ≤ 2 ^ (2 * t + 1) := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht2])
      have hm := Nat.mul_le_mul_right 524287 h32
      linarith only [ht, hm]
  · right
    obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_524287 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_524287 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 524287) hr31
    linarith only [h2qr, hm]

private lemma child_lb_1048573 {c : ℕ} (hc_p : c.Prime) (hc3 : 3 ≤ c) (hc_mod3 : c % 3 = 1)
    (hdvd : 1048573 ∣ c + 1) (hsqf : ¬ 1048573 ^ 2 ∣ c + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 31 ≤ r) : 65011525 ≤ c := by
  by_cases hoc : ordCompl[2] (c + 1) = 1048573
  · obtain ⟨t, ht⟩ := odd_pow_mul_ge hc_mod3 (by norm_num) hoc
    rcases nat_cases_4 t with rfl | rfl | rfl | ht3
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 419429) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 7) (b := 1198369) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · norm_num at ht
      exact (not_prime_of_mul (a := 5) (b := 6710867) (by norm_num) (by norm_num) (by linarith only [ht]) hc_p).elim
    · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
      have hm := Nat.mul_le_mul_right 1048573 h128
      linarith only [ht, hm]
  · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_1048573 (by norm_num) hdvd hsqf hoc
    have h2qr := two_mul_three_primes_le hc_p hc3 prime_1048573 (by norm_num) hrp hr2 hrne hdvd hrdvd
    have hr31 := hodd_ge31 r hrp hr2 hrdvd
    have hm := Nat.mul_le_mul_left (2 * 1048573) hr31
    linarith only [h2qr, hm]

private def capFn (no31 : Bool) (s : ℕ) : ℚ :=
  if s = 16381 then
    if no31 then (16382 / 16381 : ℚ) * (7305926 / 7305924 : ℚ)
    else (16382 / 16381 : ℚ) * (1015622 / 1015620 : ℚ)
  else if s = 19423 then
    if no31 then (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ)
    else (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ)
  else if s = 63487 then
    if no31 then (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ)
    else (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ)
  else if s = 126943 then
    if no31 then (126944 / 126943 : ℚ) * (16248704 / 16248702 : ℚ)
    else (126944 / 126943 : ℚ) * (7870466 / 7870464 : ℚ)
  else if s = 131071 then (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)
  else if s = 524287 then (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)
  else ((s : ℚ) + 1) / ((s : ℚ) - 1)

private lemma capFn_ge_one (no31 : Bool) {s : ℕ} (hs3 : 3 ≤ s) : (1 : ℚ) ≤ capFn no31 s := by
  dsimp only [capFn]
  split_ifs <;> try norm_num
  have hsq : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs3
  rw [one_le_div (by linarith)]; linarith

private lemma capFn_eq_std (no31 : Bool) {s : ℕ}
    (h0 : s ≠ 16381) (h1 : s ≠ 19423) (h2 : s ≠ 63487) (h3 : s ≠ 126943)
    (h4 : s ≠ 131071) (h5 : s ≠ 524287) : capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
  simp [capFn, h0, h1, h2, h3, h4, h5]

private lemma capFn_le_of_ge (no31 : Bool) {s B : ℕ} (hB : 524288 ≤ B) (hsB : B ≤ s) :
    capFn no31 s ≤ ((B : ℚ) + 1) / ((B : ℚ) - 1) := by
  rw [capFn_eq_std no31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hBq : (524288 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB
  have hsq : (B : ℚ) ≤ (s : ℚ) := by exact_mod_cast hsB
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma start_607_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 607 ∣ s + 1) (hsqf : ¬ 607 ^ 2 ∣ s + 1)
    (hodd_ge31 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → 31 ≤ r) :
    capFn no31 s ≤ capFn no31 19423 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h19 : s = 19423
  · rw [h19]
  · have h37633 : 37633 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 607
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_5 t with rfl | rfl | rfl | rfl | ht4
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; exact (h19 (by linarith only [ht])).elim
        · norm_num at ht
          exact (not_prime_of_mul (a := 5) (b := 15539) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · have h512 : 512 ≤ 2 ^ (2 * t + 1) := by
            calc 512 = 2 ^ 9 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht4])
          have hm := Nat.mul_le_mul_right 607 h512
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hrne, hrdvd⟩ := exists_other_odd_prime prime_607 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_607 (by norm_num) hrp hr2 hrne hdvd hrdvd
        have hr31 := hodd_ge31 r hrp hr2 hrdvd
        have hm := Nat.mul_le_mul_left (2 * 607) hr31
        linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    by_cases h63 : s = 63487
    · rw [h63]; cases no31 <;> (simp [capFn]; norm_num)
    · by_cases h126 : s = 126943
      · rw [h126]; cases no31 <;> (simp [capFn]; norm_num)
      · by_cases h131 : s = 131071
        · rw [h131]; cases no31 <;> (simp [capFn]; norm_num)
        · by_cases h524 : s = 524287
          · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
          · rw [capFn_eq_std no31 hne16 h19 h63 h126 h131 h524]
            have hsq : (37633 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h37633
            have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (37634 / 37632 : ℚ) := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
            cases no31
            · have hcap19 : capFn false 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)
            · have hcap19 : capFn true 19423 =
                  (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by simp [capFn]
              rw [hcap19]; exact h1.trans (by norm_num)

private lemma start_31_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 31 ∣ s + 1) (hsqf : ¬ 31 ^ 2 ∣ s + 1) (hsqf223 : ¬ 223 ^ 2 ∣ s + 1)
    (_hno607 : ¬ 607 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 31 ∨ r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ capFn no31 63487 := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  by_cases h63 : s = 63487
  · rw [h63]
  · have h245 : 245953 ≤ s := by
      by_cases hoc : ordCompl[2] (s + 1) = 31
      · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
        rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht; linarith only [ht, hs_lo]
        · norm_num at ht
          exact (not_prime_of_mul (a := 59) (b := 269) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
        · norm_num at ht; exact (h63 (by linarith only [ht])).elim
        · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
            calc 8192 = 2 ^ 13 := by norm_num
              _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
          have hm := Nat.mul_le_mul_right 31 h8192
          linarith only [ht, hm]
      · obtain ⟨r, hrp, hr2, hr31, hrdvd⟩ := exists_other_odd_prime prime_31 (by norm_num) hdvd hsqf hoc
        have h2qr := two_mul_three_primes_le hs_p hs3 prime_31 (by norm_num) hrp hr2 hr31 hdvd hrdvd
        rcases hdiv r hrp hr2 hrdvd with rfl | rfl | hr3967
        · exact (hr31 rfl).elim
        · rcases two_prime_odd_pow_or_third hs_p hs3 hs_mod3
              prime_31 (by norm_num) (by norm_num) prime_223 (by norm_num) (by norm_num)
              (by norm_num : (223 : ℕ) ≠ 31) hdvd hrdvd hsqf hsqf223 with
            ⟨t, ht⟩ | ⟨w, hwp, hw2, hw31, hw223, hwdvd, hwle⟩
          · rcases nat_cases_4 t with rfl | rfl | rfl | ht3
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 2765) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 29) (b := 1907) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · norm_num at ht
              exact (not_prime_of_mul (a := 5) (b := 44243) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
            · have h128 : 128 ≤ 2 ^ (2 * t + 1) := by
                calc 128 = 2 ^ 7 := by norm_num
                  _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht3])
              have hm := Nat.mul_le_mul_right (31 * 223) h128
              linarith only [ht, hm]
          · have hw3967 : 3967 ≤ w := by
              rcases hdiv w hwp hw2 hwdvd with rfl | rfl | hge
              · exact (hw31 rfl).elim
              · exact (hw223 rfl).elim
              · exact hge
            have hm := Nat.mul_le_mul_left (2 * 31 * 223) hw3967
            linarith only [hwle, hm]
        · have hm := Nat.mul_le_mul_left (2 * 31) hr3967
          linarith only [h2qr, hm]
    have hne16 : s ≠ 16381 := by omega
    have hne19 : s ≠ 19423 := by omega
    have hne126 : s ≠ 126943 := by omega
    have hne131 : s ≠ 131071 := by omega
    by_cases h524 : s = 524287
    · rw [h524]; cases no31 <;> (simp [capFn]; norm_num)
    · rw [capFn_eq_std no31 hne16 hne19 h63 hne126 hne131 h524]
      have hsq : (245953 : ℚ) ≤ (s : ℚ) := by exact_mod_cast h245
      have h1 : ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (245954 / 245952 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hsq]
      cases no31
      · have hcap63 : capFn false 63487 = (63488 / 63487 : ℚ) * (3936194 / 3936192 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)
      · have hcap63 : capFn true 63487 = (63488 / 63487 : ℚ) * (28315202 / 28315200 : ℚ) := by simp [capFn]
        rw [hcap63]; exact h1.trans (by norm_num)

private lemma start_223_cap (no31 : Bool) {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hdvd : 223 ∣ s + 1) (hsqf : ¬ 223 ^ 2 ∣ s + 1)
    (hdiv : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r = 223 ∨ 3967 ≤ r) :
    capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
  have hs3 : 3 ≤ s := le_trans (by norm_num) hs_lo
  have h1769 : 1769281 ≤ s := by
    by_cases hoc : ordCompl[2] (s + 1) = 223
    · obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
      rcases nat_cases_7 t with rfl | rfl | rfl | rfl | rfl | rfl | ht6
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht; linarith only [ht, hs_lo]
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 1427) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 17) (b := 1679) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 5) (b := 22835) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · norm_num at ht
        exact (not_prime_of_mul (a := 13) (b := 35131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
      · have h8192 : 8192 ≤ 2 ^ (2 * t + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith only [ht6])
        have hm := Nat.mul_le_mul_right 223 h8192
        linarith only [ht, hm]
    · obtain ⟨r, hrp, hr2, hr223, hrdvd⟩ := exists_other_odd_prime prime_223 (by norm_num) hdvd hsqf hoc
      have h2qr := two_mul_three_primes_le hs_p hs3 prime_223 (by norm_num) hrp hr2 hr223 hdvd hrdvd
      rcases hdiv r hrp hr2 hrdvd with rfl | hr3967
      · exact (hr223 rfl).elim
      · have hm := Nat.mul_le_mul_left (2 * 223) hr3967
        linarith only [h2qr, hm]
  exact (capFn_le_of_ge no31 (by norm_num : 524288 ≤ 1769281) h1769).trans_eq (by norm_num)

private lemma mersenne_cases {s : ℕ} (hs_p : s.Prime) (hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne8191 : s ≠ 8191) (hoc1 : ordCompl[2] (s + 1) = 1) :
    s = 131071 ∨ s = 524287 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (2 ^ 30) := by
  have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
    rw [hoc1, mul_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := odd_exp_of_mod_three (m := 1) hs_mod3 (by norm_num) (by rw [mul_one]; exact hpow)
  rcases nat_cases_16 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht15
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; linarith only [hpow, hs_lo]
  · norm_num [ht] at hpow; exact (hs_ne8191 (by linarith only [hpow])).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 4681) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · left; norm_num [ht] at hpow; linarith only [hpow]
  · right; left; norm_num [ht] at hpow; linarith only [hpow]
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 299593) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 47) (b := 178481) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 31) (b := 1082401) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 7) (b := 19173961) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · norm_num [ht] at hpow
    exact (not_prime_of_mul (a := 233) (b := 2304167) (by norm_num) (by norm_num) (by linarith only [hpow]) hs_p).elim
  · right; right
    refine ⟨t - 15, ?_⟩
    rw [hpow, ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 15) + 30 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num

private lemma pure_3967_cases {s : ℕ} (hs_p : s.Prime) (_hs_lo : 4959 ≤ s) (hs_mod3 : s % 3 = 1)
    (hs_ne7933 : s ≠ 7933) (hoc : ordCompl[2] (s + 1) = 3967) :
    s = 126943 ∨ s = 2031103 ∨ ∃ j : ℕ, s + 1 = 2 * 4 ^ j * (65536 * 3967) := by
  obtain ⟨t, ht⟩ := odd_pow_mul_ge hs_mod3 (by norm_num) hoc
  rcases nat_cases_9 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht8
  · norm_num at ht; exact (hs_ne7933 (by linarith only [ht])).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 6347) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 101555) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; left; norm_num at ht; linarith only [ht]
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 1624883) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 11) (b := 2954333) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · norm_num at ht
    exact (not_prime_of_mul (a := 5) (b := 25998131) (by norm_num) (by norm_num) (by linarith only [ht]) hs_p).elim
  · right; right
    refine ⟨t - 8, ?_⟩
    rw [ht]
    have hexp : 2 * t + 1 = 1 + 2 * (t - 8) + 16 := by omega
    rw [hexp, pow_add, pow_add, pow_one, pow_mul]
    norm_num; ring

/- ### 7. Unitary-perfect balance and supplier lemmas -/

private lemma up_balance_nat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  exact ⟨hpos, hsum⟩

private lemma up_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p = 2 := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hden_ne : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Finset.prod_div_distrib]
  have hnum_eq : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = (2 * n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast hbal
    simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_mul] using hq
  have hden_eq : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    have hq : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hn_prod
    simpa [Nat.cast_prod, Nat.cast_pow] using hq
  rw [hnum_eq, hden_eq]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp [hn0]

private lemma simple_unique_supplier {n q p₁ p₂ : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hd₁ : q ∣ 1 + p₁ ^ n.factorization p₁) (hd₂ : q ∣ 1 + p₂ ^ n.factorization p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
  have hprod_dvd : (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd : q ^ 2 ∣ 2 * n :=
    (pow_two q ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma simple_sqf_supplier {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) : ¬ q ^ 2 ∣ 1 + p ^ n.factorization p := by
  intro hd
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2_dvd : q ^ 2 ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) (by omega)).mpr hq2_dvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add, hq1] at hle
  omega

private lemma dvd_n_of_dvd_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  obtain ⟨hpos, hbal⟩ := up_balance_nat hn
  have hq2n : q ∣ 2 * n := by
    rw [← hbal]
    exact hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hq2n, hpos.ne'⟩

private lemma prod_singleton_cap_le (no31 : Bool) {F : Finset ℕ} {x : ℕ} {B : ℚ}
    (h1 : 1 ≤ B) (hF : ∀ s ∈ F, s = x ∧ capFn no31 s ≤ B) :
    ∏ s ∈ F, capFn no31 s ≤ B := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using h1
  · have hEq : F = {x} := by
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs; exact (hF s hs).1
      · rintro rfl; rw [← (hF y hy).1]; exact hy
    rw [hEq, Finset.prod_singleton]
    exact (hF x (hEq ▸ Finset.mem_singleton_self x)).2

private lemma denom_bound {a : ℕ} {S : Finset ℕ} {v : ℕ → ℕ}
    (ha64 : 64 ≤ a) (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hother : ∀ w ∈ S.erase 3967, 7756 ≤ w)
    (hv2 : ∀ w ∈ S, 2 ≤ v w) :
    ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ (100000012 / 100000000 : ℚ) := by
  have h2le : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    rw [add_div, div_self (by positivity), add_comm]
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha64
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 64) hpow
    linarith
  have hw_bound : ∀ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤ 1 + 1 / (w : ℚ) ^ 2 := by
    intro w hw
    have hwpos : (1 : ℚ) ≤ (w : ℚ) := by
      by_cases h : w = 3967
      · rw [h]; norm_num
      · exact_mod_cast le_trans (by norm_num) (hother w (Finset.mem_erase.mpr ⟨h, hw⟩))
    have hpos : (0 : ℚ) < (w : ℚ) ^ v w := by positivity
    rw [add_div, div_self hpos.ne', add_comm]
    have hpow : (w : ℚ) ^ 2 ≤ (w : ℚ) ^ v w := pow_le_pow_right₀ hwpos (hv2 w hw)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (w : ℚ) ^ 2) hpow
    linarith
  have hS_split : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) =
      ((1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967) *
      ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    have h1 := Finset.mul_prod_erase S (fun w : ℕ => (1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) h3967
    simpa using h1.symm
  have h3967_le : (1 + (3967 : ℚ) ^ v 3967) / (3967 : ℚ) ^ v 3967 ≤ 1 + 1 / (3967 : ℚ) ^ 2 := by
    simpa using hw_bound 3967 h3967
  have hrest_le : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    have h1 : ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
        ∏ _w ∈ S.erase 3967, (1 + 1 / (7756 : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun w hw => ?_) (fun w hw => ?_)
      · have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
        positivity
      · refine (hw_bound w (Finset.mem_erase.mp hw).2).trans ?_
        have hwq : (7756 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hother w hw
        have hsq : (7756 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by nlinarith
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (7756 : ℚ) ^ 2) hsq
        linarith
    rw [Finset.prod_const] at h1
    refine h1.trans ?_
    have hcardE : (S.erase 3967).card ≤ 3 := by
      have := Finset.card_erase_of_mem h3967
      omega
    exact pow_le_pow_right₀ (by norm_num) hcardE
  have hnn_rest : (0 : ℚ) ≤ ∏ w ∈ S.erase 3967, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) :=
    Finset.prod_nonneg (fun w hw => by
      have : (0 : ℚ) < (w : ℚ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hother w hw)
      positivity)
  have hS_le : ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) ≤
      (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 := by
    rw [hS_split]
    exact mul_le_mul h3967_le hrest_le hnn_rest (by norm_num)
  have hnn_S : (0 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ v w) / (w : ℚ) ^ v w) := by
    rw [hS_split]
    exact mul_nonneg (by positivity) hnn_rest
  have hmul := mul_le_mul h2le hS_le hnn_S (by positivity)
  refine hmul.trans ?_
  have h2_64 : 1 + 1 / (2 : ℚ) ^ 64 ≤ 1000000001 / 1000000000 := by
    have : (10 ^ 12 : ℚ) ≤ (2 : ℚ) ^ 64 := by norm_num
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 10 ^ 12) this
    linarith
  have h3967_num : 1 + 1 / (3967 : ℚ) ^ 2 ≤ 1000000064 / 1000000000 := by norm_num
  have h7756_one : 1 + 1 / (7756 : ℚ) ^ 2 ≤ 1000000017 / 1000000000 := by norm_num
  have h7756_num : (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤ (1000000017 / 1000000000 : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h7756_one 3
  have hS_num : (1 + 1 / (3967 : ℚ) ^ 2) * (1 + 1 / (7756 : ℚ) ^ 2) ^ 3 ≤
      (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 :=
    mul_le_mul h3967_num h7756_num (by positivity) (by norm_num)
  have hS_num2 : (1000000064 / 1000000000 : ℚ) * (1000000017 / 1000000000 : ℚ) ^ 3 ≤
      1000000116 / 1000000000 := by norm_num
  have hmul2 := mul_le_mul h2_64 (hS_num.trans hS_num2) (by positivity) (by norm_num)
  refine hmul2.trans ?_
  norm_num


/- ### 8. Parameterized forest-starts packing engine for `H4.R1` -/

private lemma forest_cap_bound (no31 : Bool) {P : Finset ℕ}
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_uniq : ∀ q ∈ P, ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q ∈ P, ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      ∏ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), capFn no31 s := by
  classical
  refine forest_prod_le_refined
    (fun p hp => let h := hP_prop p hp; ⟨h.1, le_trans (by norm_num) h.2.1⟩)
    hP_uniq
    (fun s hs => capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s hs).2.1)) ?_
  intro L hL hmemL hstepL
  set x := L[0]'(List.length_pos_of_ne_nil hL)
  have hxP : x ∈ P := hmemL x (List.getElem_mem (List.length_pos_of_ne_nil hL))
  have hge3 : ∀ y ∈ L, 3 ≤ y := fun y hy => le_trans (by norm_num) (hP_prop y (hmemL y hy)).2.1
  have hdbl : ∀ i, (hi : i + 1 < L.length) → 2 * L[i] ≤ L[i + 1] + 1 := fun i hi => (hstepL i hi).2
  by_cases h0 : x = 16381
  · cases no31 with
    | true =>
      have href := chain_prod_le_refined hL (c_lb := 7305925) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
        exact child_lb_16381_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((7305925 : ℚ) + 1) / ((7305925 : ℚ) - 1)) = capFn true x
      rw [h0]; simp [capFn]; norm_num
    | false =>
      have href := chain_prod_le_refined hL (c_lb := 1015621) (by norm_num) hge3 hdbl (fun hlen => by
        have hcP := hmemL _ (List.getElem_mem hlen)
        have hcI := hP_prop _ hcP
        have hd : 16381 ∣ L[1]'hlen + 1 := h0 ▸ (hstepL 0 hlen).1
        have hsq : ¬ 16381 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 16381 (h0 ▸ hxP) _ hcP
        exact child_lb_16381 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
      refine href.trans_eq ?_
      change (((x : ℚ) + 1) / (x : ℚ)) * (((1015621 : ℚ) + 1) / ((1015621 : ℚ) - 1)) = capFn false x
      rw [h0]; simp [capFn]; norm_num
  · by_cases h1 : x = 19423
    · cases L with
      | nil => exact (hL rfl).elim
      | cons a rest =>
        have ha19 : a = 19423 := by simpa [x] using h1
        cases rest with
        | nil =>
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
            Finset.prod_empty, mul_one, ha19]
          cases no31 <;> (rw [h1]; simp [capFn]; norm_num)
        | cons y rest' =>
          have hyP : y ∈ P := hmemL y (by simp)
          have hyI := hP_prop y hyP
          have h19dvd : 19423 ∣ y + 1 := by
            have := (hstepL 0 (by simp)).1
            simpa [ha19] using this
          have h19sqf : ¬ 19423 ^ 2 ∣ y + 1 := hP_sqf 19423 (h1 ▸ hxP) y hyP
          have hcases := child_cases_19423 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h19dvd h19sqf (hP_odd31 y hyP)
          set R := y :: rest'
          have hRne : R ≠ [] := List.cons_ne_nil _ _
          have ha_not_R : a ∉ R.toFinset := by
            intro haR
            have haR' : a ∈ R := List.mem_toFinset.mp haR
            obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
            have hj' : j + 1 < (a :: y :: rest').length := by
              dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
            have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
            exact ne_of_lt hlt hj_eq.symm
          rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha19]
          have hcast19 : (((19423 : ℕ) : ℚ) + 1) / ((19423 : ℕ) : ℚ) = (19424 / 19423 : ℚ) := by norm_num
          cases no31 with
          | true =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 69300817) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    have h223 := hP_no31_child rfl _ hzP ⟨y, hyP, by simpa [R] using (hstepL 1 hlen2).1⟩
                    exact child_lb_155383_no31 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq h223)
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn true x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (69300818 / 69300816 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
          | false =>
            have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rcases hcases with hy155 | hy1204
              · have href := chain_prod_le_refined (L := R) hRne (c_lb := 9633745) (by norm_num)
                  (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                  (fun hlen => by
                    have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                    have hzP := hmemL _ (List.getElem_mem hlen2)
                    have hzI := hP_prop _ hzP
                    have hd : 155383 ∣ R[1]'hlen + 1 := by
                      have := (hstepL 1 hlen2).1
                      simpa [R, hy155] using this
                    have hsq : ¬ 155383 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 155383 (hy155 ▸ hyP) _ hzP
                    exact child_lb_155383 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                refine href.trans_eq ?_
                simp only [R, List.getElem_cons_zero, hy155]; norm_num
              · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                  (fun i hi => by
                    have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                    simpa [R] using this)
                simp only [R, List.getElem_cons_zero] at hcp
                have hyq : (1204225 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy1204
                have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (1204226 / 1204224 : ℚ) := by
                  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                exact (hcp.trans h1').trans (by norm_num)
            have hcap19 : capFn false x = (19424 / 19423 : ℚ) * (155384 / 155383 : ℚ) * (9633746 / 9633744 : ℚ) := by
              rw [h1]; simp [capFn]
            rw [hcap19, hcast19, mul_assoc]
            exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
    · by_cases h2 : x = 63487
      · cases no31 with
        | true =>
          have href := chain_prod_le_refined hL (c_lb := 28315201) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
            exact child_lb_63487_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((28315201 : ℚ) + 1) / ((28315201 : ℚ) - 1)) = capFn true x
          rw [h2]; simp [capFn]; norm_num
        | false =>
          have href := chain_prod_le_refined hL (c_lb := 3936193) (by norm_num) hge3 hdbl (fun hlen => by
            have hcP := hmemL _ (List.getElem_mem hlen)
            have hcI := hP_prop _ hcP
            have hd : 63487 ∣ L[1]'hlen + 1 := h2 ▸ (hstepL 0 hlen).1
            have hsq : ¬ 63487 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 63487 (h2 ▸ hxP) _ hcP
            exact child_lb_63487 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
          refine href.trans_eq ?_
          change (((x : ℚ) + 1) / (x : ℚ)) * (((3936193 : ℚ) + 1) / ((3936193 : ℚ) - 1)) = capFn false x
          rw [h2]; simp [capFn]; norm_num
      · by_cases h3 : x = 126943
        · cases no31 with
          | true =>
            have href := chain_prod_le_refined hL (c_lb := 16248703) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              have h223 := hP_no31_child rfl _ hcP ⟨x, hxP, (hstepL 0 hlen).1⟩
              exact child_lb_126943_no31 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq h223)
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((16248703 : ℚ) + 1) / ((16248703 : ℚ) - 1)) = capFn true x
            rw [h3]; simp [capFn]; norm_num
          | false =>
            have href := chain_prod_le_refined hL (c_lb := 7870465) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 126943 ∣ L[1]'hlen + 1 := h3 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 126943 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 126943 (h3 ▸ hxP) _ hcP
              exact child_lb_126943 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((7870465 : ℚ) + 1) / ((7870465 : ℚ) - 1)) = capFn false x
            rw [h3]; simp [capFn]; norm_num
        · by_cases h4 : x = 131071
          · have href := chain_prod_le_refined hL (c_lb := 4194271) (by norm_num) hge3 hdbl (fun hlen => by
              have hcP := hmemL _ (List.getElem_mem hlen)
              have hcI := hP_prop _ hcP
              have hd : 131071 ∣ L[1]'hlen + 1 := h4 ▸ (hstepL 0 hlen).1
              have hsq : ¬ 131071 ^ 2 ∣ L[1]'hlen + 1 := hP_sqf 131071 (h4 ▸ hxP) _ hcP
              exact child_lb_131071 hcI.1 (le_trans (by norm_num) hcI.2.1) hcI.2.2.1 hd hsq (hP_odd31 _ hcP))
            refine href.trans_eq ?_
            change (((x : ℚ) + 1) / (x : ℚ)) * (((4194271 : ℚ) + 1) / ((4194271 : ℚ) - 1)) = capFn no31 x
            rw [h4]; simp [capFn]; norm_num
          · by_cases h5 : x = 524287
            · cases L with
              | nil => exact (hL rfl).elim
              | cons a rest =>
                have ha524 : a = 524287 := by simpa [x] using h5
                cases rest with
                | nil =>
                  simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty _),
                    Finset.prod_empty, mul_one, ha524]
                  rw [h5]; simp [capFn]; norm_num
                | cons y rest' =>
                  have hyP : y ∈ P := hmemL y (by simp)
                  have hyI := hP_prop y hyP
                  have h524dvd : 524287 ∣ y + 1 := by
                    have := (hstepL 0 (by simp)).1
                    simpa [ha524] using this
                  have h524sqf : ¬ 524287 ^ 2 ∣ y + 1 := hP_sqf 524287 (h5 ▸ hxP) y hyP
                  have hcases := child_cases_524287 hyI.1 (le_trans (by norm_num) hyI.2.1) hyI.2.2.1 h524dvd h524sqf (hP_odd31 y hyP)
                  set R := y :: rest'
                  have hRne : R ≠ [] := List.cons_ne_nil _ _
                  have ha_not_R : a ∉ R.toFinset := by
                    intro haR
                    have haR' : a ∈ R := List.mem_toFinset.mp haR
                    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem haR'
                    have hj' : j + 1 < (a :: y :: rest').length := by
                      dsimp only [R] at hj; simp only [List.length_cons] at hj ⊢; omega
                    have hlt := chain_strictMono hge3 hdbl 0 (j + 1) (by simp) hj' (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
                    exact ne_of_lt hlt hj_eq.symm
                  rw [List.toFinset_cons, Finset.prod_insert ha_not_R, ha524]
                  have hR_bound : ∏ p ∈ R.toFinset, ((p : ℚ) + 1) / p ≤
                      (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rcases hcases with hy104 | hy167
                    · have href := chain_prod_le_refined (L := R) hRne (c_lb := 65011525) (by norm_num)
                        (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                        (fun hlen => by
                          have hlen2 : 2 < (a :: y :: rest').length := by simp [R] at hlen ⊢; omega
                          have hzP := hmemL _ (List.getElem_mem hlen2)
                          have hzI := hP_prop _ hzP
                          have hd : 1048573 ∣ R[1]'hlen + 1 := by
                            have := (hstepL 1 hlen2).1
                            simpa [R, hy104] using this
                          have hsq : ¬ 1048573 ^ 2 ∣ R[1]'hlen + 1 := hP_sqf 1048573 (hy104 ▸ hyP) _ hzP
                          exact child_lb_1048573 hzI.1 (le_trans (by norm_num) hzI.2.1) hzI.2.2.1 hd hsq (hP_odd31 _ hzP))
                      refine href.trans_eq ?_
                      simp only [R, List.getElem_cons_zero, hy104]; norm_num
                    · have hcp := chain_prod_le (L := R) hRne (fun u hu => hge3 u (List.mem_cons_of_mem a hu))
                        (fun i hi => by
                          have := hdbl (i + 1) (by simp [R] at hi ⊢; omega)
                          simpa [R] using this)
                      simp only [R, List.getElem_cons_zero] at hcp
                      have hyq : (16777183 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy167
                      have h1' : ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ (16777184 / 16777182 : ℚ) := by
                        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hyq]
                      exact (hcp.trans h1').trans (by norm_num)
                  have hcap524 : capFn no31 x =
                      (524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ) := by
                    rw [h5]; simp [capFn]
                  have hcast524 : (((524287 : ℕ) : ℚ) + 1) / ((524287 : ℕ) : ℚ) = (524288 / 524287 : ℚ) := by norm_num
                  rw [hcap524, hcast524, mul_assoc]
                  exact mul_le_mul_of_nonneg_left hR_bound (by norm_num)
            · rw [capFn_eq_std no31 h0 h1 h2 h3 h4 h5]
              exact chain_prod_le hL hge3 hdbl

private lemma packing_non_single_split (no31 : Bool) {S P : Finset ℕ} {q81 : ℕ}
    (_h3967 : 3967 ∈ S)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_no31_child : no31 = true → ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1)
    {B31 B8191 Bbase Bhi : ℚ}
    (hB31_nn : 0 ≤ B31) (hB8191_nn : 0 ≤ B8191) (hBbase_nn : 0 ≤ Bbase) (_hBhi_nn : 0 ≤ Bhi)
    (hB31_cond : (∃ s ∈ P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1), 31 ∣ s + 1) → capFn no31 63487 ≤ B31)
    (hB31_one : 1 ≤ B31)
    (hB8191_cond : capFn no31 q81 ≤ B8191) (hB8191_one : 1 ≤ B8191)
    (hBbase_cond :
      (capFn no31 19423 * B31) *
      (((1769282 / 1769280 : ℚ) * B8191) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn no31 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn no31 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤ Bbase)
    (hBhi_cond : ∀ Fhigh : Finset ℕ,
      (∀ s ∈ Fhigh, s.Prime ∧ 3 ≤ s ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S) ∧
        ordCompl[2] (s + 1) ≠ 1 ∧ ∀ w ∈ S, ordCompl[2] (s + 1) ≠ w) →
      ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bhi)
    {Bsingle : ℚ}
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ Bbase * (Bsingle * Bhi) := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hforest := forest_cap_bound no31 hP_prop hP_odd31 hP_no31_child
    (fun q hq => hP_uniq q (Or.inl hq)) (fun q hq => hP_sqf q (Or.inl hq))
  set F607 := Starts.filter (fun s => 607 ∣ s + 1)
  set R1 := Starts \ F607
  set F31 := R1.filter (fun s => 31 ∣ s + 1)
  set R2 := R1 \ F31
  set F223 := R2.filter (fun s => 223 ∣ s + 1)
  set R3 := R2 \ F223
  set F8191 := R3.filter (fun s => 8191 ∣ s + 1)
  set R4 := R3 \ F8191
  set Fm17 := R4.filter (fun s => s = 131071)
  set R5 := R4 \ Fm17
  set Fm19 := R5.filter (fun s => ordCompl[2] (s + 1) = 1)
  set R6 := R5 \ Fm19
  set Fc5 := R6.filter (fun s => s = 126943)
  set R7 := R6 \ Fc5
  set Fc9 := R7.filter (fun s => ordCompl[2] (s + 1) = 3967)
  set R8 := R7 \ Fc9
  set Fsingle := R8.filter (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
  set Fhigh := R8 \ Fsingle
  have hpart : ∏ s ∈ Starts, capFn no31 s =
      ((∏ s ∈ F607, capFn no31 s) * (∏ s ∈ F31, capFn no31 s)) *
      (((∏ s ∈ F223, capFn no31 s) * (∏ s ∈ F8191, capFn no31 s)) *
       ((∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ Fm19, capFn no31 s))) *
      ((∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ Fc9, capFn no31 s)) *
      ((∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s)) := by
    have hsplit_aux : ∀ (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],
        ∏ s ∈ U, capFn no31 s = (∏ s ∈ U.filter p, capFn no31 s) * (∏ s ∈ U \ U.filter p, capFn no31 s) := by
      intro U p _
      have h1 : U = U.filter p ∪ (U \ U.filter p) := (Finset.union_sdiff_of_subset (Finset.filter_subset p U)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    have e1 := hsplit_aux Starts (fun s => 607 ∣ s + 1)
    have e2 := hsplit_aux R1 (fun s => 31 ∣ s + 1)
    have e3 := hsplit_aux R2 (fun s => 223 ∣ s + 1)
    have e4 := hsplit_aux R3 (fun s => 8191 ∣ s + 1)
    have e5 := hsplit_aux R4 (fun s => s = 131071)
    have e6 := hsplit_aux R5 (fun s => ordCompl[2] (s + 1) = 1)
    have e7 := hsplit_aux R6 (fun s => s = 126943)
    have e8 := hsplit_aux R7 (fun s => ordCompl[2] (s + 1) = 3967)
    have e9 := hsplit_aux R8 (fun s => ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    change ∏ s ∈ Starts, capFn no31 s = (∏ s ∈ F607, capFn no31 s) * (∏ s ∈ R1, capFn no31 s) at e1
    change ∏ s ∈ R1, capFn no31 s = (∏ s ∈ F31, capFn no31 s) * (∏ s ∈ R2, capFn no31 s) at e2
    change ∏ s ∈ R2, capFn no31 s = (∏ s ∈ F223, capFn no31 s) * (∏ s ∈ R3, capFn no31 s) at e3
    change ∏ s ∈ R3, capFn no31 s = (∏ s ∈ F8191, capFn no31 s) * (∏ s ∈ R4, capFn no31 s) at e4
    change ∏ s ∈ R4, capFn no31 s = (∏ s ∈ Fm17, capFn no31 s) * (∏ s ∈ R5, capFn no31 s) at e5
    change ∏ s ∈ R5, capFn no31 s = (∏ s ∈ Fm19, capFn no31 s) * (∏ s ∈ R6, capFn no31 s) at e6
    change ∏ s ∈ R6, capFn no31 s = (∏ s ∈ Fc5, capFn no31 s) * (∏ s ∈ R7, capFn no31 s) at e7
    change ∏ s ∈ R7, capFn no31 s = (∏ s ∈ Fc9, capFn no31 s) * (∏ s ∈ R8, capFn no31 s) at e8
    change ∏ s ∈ R8, capFn no31 s = (∏ s ∈ Fsingle, capFn no31 s) * (∏ s ∈ Fhigh, capFn no31 s) at e9
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have hcap_nn : ∀ U : Finset ℕ, U ⊆ P → 0 ≤ ∏ s ∈ U, capFn no31 s := fun U hU =>
    Finset.prod_nonneg (fun s hs => le_trans zero_le_one (capFn_ge_one no31 (le_trans (by norm_num) (hP_prop s (hU hs)).2.1)))
  have hStP : Starts ⊆ P := Finset.filter_subset _ _
  have hR1St : R1 ⊆ Starts := Finset.sdiff_subset
  have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR3R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR4R3 : R4 ⊆ R3 := Finset.sdiff_subset
  have hR5R4 : R5 ⊆ R4 := Finset.sdiff_subset
  have hR6R5 : R6 ⊆ R5 := Finset.sdiff_subset
  have hR7R6 : R7 ⊆ R6 := Finset.sdiff_subset
  have hR8R7 : R8 ⊆ R7 := Finset.sdiff_subset
  have hB_607 : ∏ s ∈ F607, capFn no31 s ≤ capFn no31 19423 := by
    rcases F607.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact capFn_ge_one no31 (by norm_num)
    · refine prod_singleton_cap_le no31 (x := s0) (capFn_ge_one no31 (by norm_num)) (fun s hs => ?_)
      have ⟨hsSt, hd607⟩ := Finset.mem_filter.mp hs
      have ⟨hs0St, hd0607⟩ := Finset.mem_filter.mp hs0
      have hsP := hStP hsSt
      have heq := hP_uniq 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP s0 (hStP hs0St) hd607 hd0607
      have hsI := hP_prop s hsP
      exact ⟨heq, start_607_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd607
        (hP_sqf 607 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) s hsP) (hP_odd31 s hsP)⟩
  have hB_31 : ∏ s ∈ F31, capFn no31 s ≤ B31 := by
    rcases F31.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; exact hB31_one
    · have hex31 : ∃ s ∈ Starts, 31 ∣ s + 1 :=
        ⟨s0, hR1St (Finset.mem_filter.mp hs0).1, (Finset.mem_filter.mp hs0).2⟩
      refine prod_singleton_cap_le no31 (x := s0) hB31_one (fun s hs => ?_)
      have ⟨hsR1, hd31⟩ := Finset.mem_filter.mp hs
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R1, hd031⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St hs0R1)
      have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) s hsP s0 hs0P hd31 hd031
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hsI := hP_prop s hsP
      have hcap := start_31_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd31
        (hP_sqf 31 (Or.inr (Or.inl rfl)) s hsP)
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) hno607 (fun r hrp hr2 hrdvd => by
          rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
          · exact (hsNoP r hrP hrdvd).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hno607 hrdvd).elim
          · exact Or.inr (Or.inr (by norm_num))
          · exact Or.inr (Or.inr (hS_prime r hrS).2))
      exact ⟨heq, hcap.trans (hB31_cond hex31)⟩
  have hB_223 : ∏ s ∈ F223, capFn no31 s ≤ (1769282 / 1769280 : ℚ) := by
    rcases F223.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
    · rw [hE, Finset.prod_empty]; norm_num
    · refine prod_singleton_cap_le no31 (x := s0) (by norm_num) (fun s hs => ?_)
      have ⟨hsR2, hd223⟩ := Finset.mem_filter.mp hs
      have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
      have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
      have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
      have ⟨hs0R2, hd0223⟩ := Finset.mem_filter.mp hs0
      have hs0P := hStP (hR1St (hR2R1 hs0R2))
      have heq := hP_uniq 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP s0 hs0P hd223 hd0223
      have hno607 : ¬ 607 ∣ s + 1 := fun hd => hsN607 (Finset.mem_filter.mpr ⟨hsSt, hd⟩)
      have hno31 : ¬ 31 ∣ s + 1 := fun hd => hsN31 (Finset.mem_filter.mpr ⟨hsR1, hd⟩)
      have hsI := hP_prop s hsP
      refine ⟨heq, start_223_cap no31 hsI.1 hsI.2.1 hsI.2.2.1 hd223
        (hP_sqf 223 (Or.inr (Or.inr (Or.inl rfl))) s hsP) (fun r hrp hr2 hrdvd => ?_)⟩
      rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
      · exact (hsNoP r hrP hrdvd).elim
      · exact (hno31 hrdvd).elim
      · exact Or.inl rfl
      · exact (hno607 hrdvd).elim
      · exact Or.inr (by norm_num)
      · exact Or.inr (hS_prime r hrS).2
  have hB_8191 : ∏ s ∈ F8191, capFn no31 s ≤ B8191 := by
    refine prod_singleton_cap_le no31 (x := q81) hB8191_one (fun s hs => ?_)
    have ⟨hsR3, hd8191⟩ := Finset.mem_filter.mp hs
    have hsP := hStP (hR1St (hR2R1 (hR3R2 hsR3)))
    have heq := hP_uniq 8191 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) s hsP q81 hq81P hd8191 hq81_dvd
    exact ⟨heq, heq ▸ hB8191_cond⟩
  have hR4_divS : ∀ s ∈ R4, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ s + 1 → r ∈ S := by
    intro s hsR4 r hrp hr2 hrdvd
    have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
    have ⟨hsR2, hsN223⟩ := Finset.mem_sdiff.mp hsR3
    have ⟨hsR1, hsN31⟩ := Finset.mem_sdiff.mp hsR2
    have ⟨hsSt, hsN607⟩ := Finset.mem_sdiff.mp hsR1
    have ⟨hsP, hsNoP⟩ := Finset.mem_filter.mp hsSt
    rcases hP_div s hsP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
    · exact (hsNoP r hrP hrdvd).elim
    · exact (hsN31 (Finset.mem_filter.mpr ⟨hsR1, hrdvd⟩)).elim
    · exact (hsN223 (Finset.mem_filter.mpr ⟨hsR2, hrdvd⟩)).elim
    · exact (hsN607 (Finset.mem_filter.mpr ⟨hsSt, hrdvd⟩)).elim
    · exact (hsN8191 (Finset.mem_filter.mpr ⟨hsR3, hrdvd⟩)).elim
    · exact hrS
  have hR4_ne_spec : ∀ s ∈ R4, s ≠ 16381 ∧ s ≠ 19423 ∧ s ≠ 63487 := fun s hsR4 =>
    ⟨fun h => by
      have ⟨hsR3, hsN8191⟩ := Finset.mem_sdiff.mp hsR4
      exact hsN8191 (Finset.mem_filter.mpr ⟨hsR3, h ▸ (by norm_num : 8191 ∣ 16381 + 1)⟩),
     fun h => by
      have h607S := hR4_divS s hsR4 607 prime_607 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 607 h607S).2; omega,
     fun h => by
      have h31S := hR4_divS s hsR4 31 prime_31 (by norm_num) (h ▸ by norm_num)
      have := (hS_prime 31 h31S).2; omega⟩
  have hB_m17 : ∏ s ∈ Fm17, capFn no31 s ≤ (131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ) := by
    refine prod_singleton_cap_le no31 (x := 131071) (by norm_num) (fun s hs => ?_)
    have h131 := (Finset.mem_filter.mp hs).2
    refine ⟨h131, ?_⟩
    rw [h131]; simp [capFn]
  have hB_m19 : ∏ s ∈ Fm19, capFn no31 s ≤ capFn no31 524287 * (3221225472 / 3221225468 : ℚ) := by
    set Fm19a := Fm19.filter (fun s => s = 524287)
    set Fm31 := Fm19 \ Fm19a
    have hsplit : ∏ s ∈ Fm19, capFn no31 s =
        (∏ s ∈ Fm19a, capFn no31 s) * (∏ s ∈ Fm31, capFn no31 s) := by
      have h1 : Fm19 = Fm19a ∪ Fm31 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fm19a, capFn no31 s ≤ capFn no31 524287 :=
      prod_singleton_cap_le no31 (x := 524287) (capFn_ge_one no31 (by norm_num))
        (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
    have hcongr : ∏ s ∈ Fm31, capFn no31 s = ∏ s ∈ Fm31, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
      have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      have hne126 : s ≠ 126943 := fun h => by
        have hd : 3967 ∣ s + 1 := h ▸ by norm_num
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc1, mul_one] at this; exact this.symm
        rw [hpow] at hd
        have := prime_3967.dvd_of_dvd_pow hd
        norm_num at this
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 hne524
    have hB : ∏ s ∈ Fm31, capFn no31 s ≤ (3221225472 / 3221225468 : ℚ) := by
      rw [hcongr]
      have hfac := factor4_fiber_bound (F := Fm31) (z0 := 2 ^ 30) (by norm_num) (fun s hs => by
        have ⟨hsM19, hsN524⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR5, hoc1⟩ := Finset.mem_filter.mp hsM19
        have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
        have hsI := hP_prop s hsP
        have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
        have hne524 : s ≠ 524287 := fun h => hsN524 (Finset.mem_filter.mpr ⟨hsM19, h⟩)
        rcases mersenne_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.2 hoc1 with h131 | h524 | hex
        · exact (hne131 h131).elim
        · exact (hne524 h524).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fm31, capFn no31 s :=
      hcap_nn Fm31 (Finset.sdiff_subset.trans (((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans (hR2R1.trans (hR1St.trans hStP))))
    exact mul_le_mul hA hB hnnB (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hR6_ne524 : ∀ s ∈ R6, s ≠ 524287 := fun s hsR6 h524 => by
    have ⟨hsR5, hsNm19⟩ := Finset.mem_sdiff.mp hsR6
    have hoc524 : ordCompl[2] (524287 + 1) = 1 := by
      have : (524287 + 1 : ℕ) = 2 ^ 19 := by norm_num
      rw [this, Nat.ordCompl_self_pow]
      exact Nat.prime_two
    exact hsNm19 (Finset.mem_filter.mpr ⟨hsR5, h524 ▸ hoc524⟩)
  have hB_c5 : ∏ s ∈ Fc5, capFn no31 s ≤ capFn no31 126943 :=
    prod_singleton_cap_le no31 (x := 126943) (capFn_ge_one no31 (by norm_num))
      (fun s hs => ⟨(Finset.mem_filter.mp hs).2, by rw [(Finset.mem_filter.mp hs).2]⟩)
  have hB_c9 : ∏ s ∈ Fc9, capFn no31 s ≤ (2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ) := by
    have hcongr : ∏ s ∈ Fc9, capFn no31 s = ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have ⟨hsR7, _hoc⟩ := Finset.mem_filter.mp hs
      have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
      have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
      have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
      have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
      have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
      have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
      exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
    rw [hcongr]
    set Fc9a := Fc9.filter (fun s => s = 2031103)
    set Fc17 := Fc9 \ Fc9a
    have hsplit : ∏ s ∈ Fc9, ((s : ℚ) + 1) / ((s : ℚ) - 1) =
        (∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1)) * (∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1)) := by
      have h1 : Fc9 = Fc9a ∪ Fc17 := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
      conv_lhs => rw [h1]
      exact Finset.prod_union Finset.disjoint_sdiff
    rw [hsplit]
    have hA : ∏ s ∈ Fc9a, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (2031104 / 2031102 : ℚ) := by
      rcases Fc9a.eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · rw [hE, Finset.prod_empty]; norm_num
      · have hEq : Fc9a = {2031103} := by
          ext s; simp only [Finset.mem_singleton]
          exact ⟨fun hs => (Finset.mem_filter.mp hs).2, fun h => h ▸ (Finset.mem_filter.mp hy).2 ▸ hy⟩
        rw [hEq, Finset.prod_singleton]; norm_num
    have hB : ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ (779943936 / 779943932 : ℚ) := by
      have hfac := factor4_fiber_bound (F := Fc17) (z0 := 65536 * 3967) (by norm_num) (fun s hs => by
        have ⟨hsC9, hsN203⟩ := Finset.mem_sdiff.mp hs
        have ⟨hsR7, hoc⟩ := Finset.mem_filter.mp hsC9
        have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 hsR6))))))
        have hsI := hP_prop s hsP
        have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
        have hne203 : s ≠ 2031103 := fun h => hsN203 (Finset.mem_filter.mpr ⟨hsC9, h⟩)
        rcases pure_3967_cases hsI.1 hsI.2.1 hsI.2.2.1 hsI.2.2.2.1 hoc with h126 | h203 | hex
        · exact (hne126 h126).elim
        · exact (hne203 h203).elim
        · exact hex)
      refine hfac.trans_eq ?_; norm_num
    have hnnB : (0 : ℚ) ≤ ∏ s ∈ Fc17, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_nonneg (fun s hs => by
        have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).1)))))))
        have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
        have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
        positivity)
    exact mul_le_mul hA hB hnnB (by norm_num)
  have hR8_std : ∀ s ∈ R8, capFn no31 s = ((s : ℚ) + 1) / ((s : ℚ) - 1) := by
    intro s hsR8
    have ⟨hsR7, _⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, hsN126⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, _⟩ := Finset.mem_sdiff.mp hsR6
    have ⟨hsR4, hsN131⟩ := Finset.mem_sdiff.mp hsR5
    have ⟨hne16, hne19, hne63⟩ := hR4_ne_spec s hsR4
    have hne126 : s ≠ 126943 := fun h => hsN126 (Finset.mem_filter.mpr ⟨hsR6, h⟩)
    have hne131 : s ≠ 131071 := fun h => hsN131 (Finset.mem_filter.mpr ⟨hsR4, h⟩)
    exact capFn_eq_std no31 hne16 hne19 hne63 hne126 hne131 (hR6_ne524 s hsR6)
  have hB_single : ∏ s ∈ Fsingle, capFn no31 s ≤ Bsingle := by
    have hcongr : ∏ s ∈ Fsingle, capFn no31 s = ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_filter.mp hs).1
    rw [hcongr]
    exact hBsingle_cond Fsingle (fun s hs => by
      have ⟨hsR8, hex⟩ := Finset.mem_filter.mp hs
      exact ⟨hStP (hR1St (hR2R1 (hR3R2 (hR4R3 (hR5R4 (hR6R5 (hR7R6 (hR8R7 hsR8)))))))), hex⟩)
  have hB_high : ∏ s ∈ Fhigh, capFn no31 s ≤ Bhi := by
    have hcongr : ∏ s ∈ Fhigh, capFn no31 s = ∏ s ∈ Fhigh, ((s : ℚ) + 1) / ((s : ℚ) - 1) :=
      Finset.prod_congr rfl fun s hs => hR8_std s (Finset.mem_sdiff.mp hs).1
    rw [hcongr]
    refine hBhi_cond Fhigh (fun s hs => ?_)
    have ⟨hsR8, hsNsin⟩ := Finset.mem_sdiff.mp hs
    have ⟨hsR7, hsN3967⟩ := Finset.mem_sdiff.mp hsR8
    have ⟨hsR6, _⟩ := Finset.mem_sdiff.mp hsR7
    have ⟨hsR5, hsN1⟩ := Finset.mem_sdiff.mp hsR6
    have hsR4 := hR5R4 hsR5
    have hsP := hStP (hR1St (hR2R1 (hR3R2 (hR4R3 hsR4))))
    have hsI := hP_prop s hsP
    refine ⟨hsI.1, le_trans (by norm_num) hsI.2.1, hR4_divS s hsR4,
      fun h1 => hsN1 (Finset.mem_filter.mpr ⟨hsR5, h1⟩), fun w hw heq => ?_⟩
    by_cases hw3967 : w = 3967
    · exact hsN3967 (Finset.mem_filter.mpr ⟨hsR7, hw3967 ▸ heq⟩)
    · exact hsNsin (Finset.mem_filter.mpr ⟨hsR8, ⟨w, Finset.mem_erase.mpr ⟨hw3967, hw⟩, heq⟩⟩)
  have hnn_F607 := hcap_nn F607 ((Finset.filter_subset _ _).trans hStP)
  have hnn_F31 := hcap_nn F31 (((Finset.filter_subset _ _).trans hR1St).trans hStP)
  have hnn_F223 := hcap_nn F223 ((((Finset.filter_subset _ _).trans hR2R1).trans hR1St).trans hStP)
  have hnn_F8191 := hcap_nn F8191 (((((Finset.filter_subset _ _).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm17 := hcap_nn Fm17 ((((((Finset.filter_subset _ _).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fm19 := hcap_nn Fm19 (((((((Finset.filter_subset _ _).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc5 := hcap_nn Fc5 ((((((((Finset.filter_subset _ _).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fc9 := hcap_nn Fc9 (((((((((Finset.filter_subset _ _).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fsin := hcap_nn Fsingle ((((((((((Finset.filter_subset _ _).trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hnn_Fhi := hcap_nn Fhigh (((((((((Finset.sdiff_subset.trans hR8R7).trans hR7R6).trans hR6R5).trans hR5R4).trans hR4R3).trans hR3R2).trans hR2R1).trans hR1St).trans hStP)
  have hC1 := mul_le_mul hB_607 hB_31 hnn_F31 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC2a := mul_le_mul hB_223 hB_8191 hnn_F8191 (by norm_num)
  have hC2b := mul_le_mul hB_m17 hB_m19 hnn_Fm19 (by norm_num)
  have hC2 := mul_le_mul hC2a hC2b (mul_nonneg hnn_Fm17 hnn_Fm19) (mul_nonneg (by norm_num) hB8191_nn)
  have hC3 := mul_le_mul hB_c5 hB_c9 hnn_Fc9 (le_trans zero_le_one (capFn_ge_one no31 (by norm_num)))
  have hC12 := mul_le_mul hC1 hC2 (mul_nonneg (mul_nonneg hnn_F223 hnn_F8191) (mul_nonneg hnn_Fm17 hnn_Fm19))
    (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
  have hC123 := (mul_le_mul hC12 hC3 (mul_nonneg hnn_Fc5 hnn_Fc9)
    (mul_nonneg (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) hB31_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hB8191_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (capFn_ge_one no31 (by norm_num))) (by norm_num)))))).trans hBbase_cond
  have hC4 := mul_le_mul hB_single hB_high hnn_Fhi (le_trans hnn_Fsin hB_single)
  have htot : ∏ s ∈ Starts, capFn no31 s ≤ Bbase * (Bsingle * Bhi) := by
    rw [hpart]
    exact mul_le_mul hC123 hC4 (mul_nonneg hnn_Fsin hnn_Fhi) hBbase_nn
  exact hforest.trans htot

private lemma single_S_fiber_bound {S P Fsingle : Finset ℕ}
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hFsin : ∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w)
    {fBound : ℕ → ℚ}
    (hf : ∀ w ∈ S.erase 3967,
      (w % 3 = 2 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) ≤ fBound w) ∧
      (w % 3 = 1 → (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) ≤ fBound w ∨
        (¬ (2 * w - 1).Prime ∧ (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) ≤ fBound w))) :
    ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ ∏ w ∈ S.erase 3967, fBound w := by
  classical
  have hmaps : ∀ s ∈ Fsingle, ordCompl[2] (s + 1) ∈ S.erase 3967 := fun s hs => by
    obtain ⟨w, hw, heq⟩ := (hFsin s hs).2
    rwa [heq]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_le_prod (fun w _ => Finset.prod_nonneg (fun s hs => ?_)) (fun w hw => ?_)
  · have hsP := (hFsin s (Finset.mem_filter.mp hs).1).1
    have hsq : (4959 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (hP_prop s hsP).2.1
    have : (0 : ℚ) < (s : ℚ) - 1 := by linarith only [hsq]
    positivity
  · have hwS := (Finset.mem_erase.mp hw).2
    have hwI := hS_prime w hwS
    have hw3 : w % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq prime_3 hwI.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hwm2 : w % 3 = 2
    · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
        (z0 := 2 * w) (by omega) (fun s hs => by
        have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
        have hsI := hP_prop s (hFsin s hsF).1
        have hpow : s + 1 = 2 ^ (s + 1).factorization 2 * w := by
          have := Nat.ordProj_mul_ordCompl_eq_self (s + 1) 2
          rw [hoc] at this; exact this.symm
        have heven := even_exp_of_mod_three hsI.2.2.1 hwm2 hpow
        have h2s : 2 ∣ s + 1 := by
          obtain ⟨k, hk⟩ := hsI.1.odd_of_ne_two (by omega)
          exact ⟨k + 1, by omega⟩
        have he1 : 1 ≤ (s + 1).factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd (by omega) h2s
        obtain ⟨t, ht⟩ := heven
        refine ⟨t - 1, ?_⟩
        rw [hpow, ht]
        have hexp : t + t = 2 * (t - 1) + 2 := by omega
        rw [hexp, pow_add, pow_mul]; norm_num; ring)
      have heq : (3 * ((2 * w : ℕ) : ℚ)) / (3 * ((2 * w : ℕ) : ℚ) - 4) =
          (3 * (w : ℚ)) / (3 * (w : ℚ) - 2) := by
        push_cast
        have hpos : (0 : ℚ) < 3 * (w : ℚ) - 2 := by
          have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
          linarith only [hw3967]
        rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
      exact (hfac.trans_eq heq).trans ((hf w hw).1 hwm2)
    · have hwm1 : w % 3 = 1 := by omega
      rcases (hf w hw).2 hwm1 with hstd | ⟨hcomp, hmiss⟩
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hwm1 hoc
          refine ⟨t, ?_⟩
          rw [ht, pow_succ', pow_mul]; norm_num)
        exact hfac.trans hstd
      · have hfac := factor4_fiber_bound (F := Fsingle.filter (fun s => ordCompl[2] (s + 1) = w))
          (z0 := 4 * w) (by omega) (fun s hs => by
          have ⟨hsF, hoc⟩ := Finset.mem_filter.mp hs
          have hsI := hP_prop s (hFsin s hsF).1
          obtain ⟨t, ht⟩ := odd_pow_mul_ge hsI.2.2.1 hwm1 hoc
          have ht1 : 1 ≤ t := by
            by_contra ht0
            have ht_eq : t = 0 := by omega
            rw [ht_eq] at ht; norm_num at ht
            have hs_eq : s = 2 * w - 1 := by omega
            exact hcomp (hs_eq ▸ hsI.1)
          refine ⟨t - 1, ?_⟩
          rw [ht]
          have hexp : 2 * t + 1 = 1 + 2 * (t - 1) + 2 := by omega
          rw [hexp, pow_add, pow_add, pow_one, pow_mul]; norm_num; ring)
        have heq : (3 * ((4 * w : ℕ) : ℚ)) / (3 * ((4 * w : ℕ) : ℚ) - 4) =
            (3 * (w : ℚ)) / (3 * (w : ℚ) - 1) := by
          push_cast
          have hpos : (0 : ℚ) < 3 * (w : ℚ) - 1 := by
            have hw3967 : (3967 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwI.2
            linarith only [hw3967]
          rw [div_eq_div_iff (by linarith only [hpos]) hpos.ne']; ring
        exact (hfac.trans_eq heq).trans hmiss

private lemma packing_q81_ne_16381_false {S P : Finset ℕ} {q81 : ℕ}
    (h3967 : 3967 ∈ S) (hcard2 : 2 ≤ S.card) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hwt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hz2 : ∃ z ∈ S, z % 3 = 2)
    (hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (hq81P : q81 ∈ P) (hq81_dvd : 8191 ∣ q81 + 1) (hq81_ge : 262111 ≤ q81) : False := by
  have hother : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967 hcard4 hadm hwt hw
  have hcap_q81 : capFn false q81 ≤ (262112 / 262110 : ℚ) := by
    have hne16 : q81 ≠ 16381 := by omega
    have hne19 : q81 ≠ 19423 := by omega
    have hne63 : q81 ≠ 63487 := by omega
    have hne126 : q81 ≠ 126943 := by omega
    have hne131 : q81 ≠ 131071 := by omega
    dsimp only [capFn]
    simp only [hne16, hne19, hne63, hne126, hne131, if_false]
    split_ifs
    · norm_num
    · have hq : (262111 : ℚ) ≤ (q81 : ℚ) := by exact_mod_cast hq81_ge
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith only [hq]
  have hbase_le :
      (capFn false 19423 * capFn false 63487) *
      (((1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ)) *
       (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
        (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
      (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
      (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ) := by
    simp only [capFn, if_true]
    have h2 : ((1769282 / 1769280 : ℚ) * (262112 / 262110 : ℚ)) *
        (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
         (((524288 / 524287 : ℚ) * (1048574 / 1048573 : ℚ) * (65011526 / 65011524 : ℚ)) *
          (3221225472 / 3221225468 : ℚ))) ≤ (100001981 / 100000000 : ℚ) :=
      (mul_le_mul chunkQ_2a chunk_m_both (by positivity) (by norm_num)).trans chunkQ_2
    have h12 := mul_le_mul chunkQ_1 h2 (by positivity) (by norm_num)
    exact mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)
  have hmain := packing_non_single_split false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
    hP_div hP_uniq hP_sqf hq81P hq81_dvd
    (B31 := capFn false 63487) (B8191 := 262112 / 262110)
    (Bbase := (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ))
    (Bhi := 100000100 / 100000000) (Bsingle := 100008722 / 100000000)
    (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => le_rfl) (capFn_ge_one false (by norm_num)) hcap_q81 (by norm_num) hbase_le
    (fun Fhigh hF => higher_S_bound_7756 h3967 hcard4 hS_prime hother hF)
    (fun Fsingle hFsin =>
      (single_S_fiber_bound hS_prime hP_prop hFsin
        (fBound := fun w => if w % 3 = 2 then (3 * (w : ℚ)) / (3 * (w : ℚ) - 2)
          else (3 * (w : ℚ)) / (3 * (w : ℚ) - 4))
        (fun w _ => ⟨fun h2 => by rw [if_pos h2], fun h1 => Or.inl (by rw [if_neg (by omega)])⟩)).trans
        (single_S_product_bound h3967 hcard2 hcard4 hadm hwt hz2))
  have hprod_le :
      ((100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) * (100000915 / 100000000 : ℚ)) *
        ((100008722 / 100000000 : ℚ) * (100000100 / 100000000 : ℚ)) ≤
      (100007440 / 100000000 : ℚ) * (100001981 / 100000000 : ℚ) *
        (100000915 / 100000000 : ℚ) * (100008825 / 100000000 : ℚ) :=
    mul_le_mul_of_nonneg_left chunkQ_4 (by norm_num)
  linarith only [hP_lo, hmain, hprod_le, chunkQ_grand]

private lemma packing_base_and_high_bound {S P : Finset ℕ}
    (h3967 : 3967 ∈ S) (hcard4 : S.card ≤ 4)
    (hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w)
    (hother : ∀ w ∈ S.erase 3967, 15292 ≤ w)
    (hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191)
    (hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r)
    (hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S)
    (hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂)
    (hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1)
    (h16381P : 16381 ∈ P)
    {Bsingle : ℚ} (hBsingle_nn : 0 ≤ Bsingle)
    (hBsingle_cond : ∀ Fsingle : Finset ℕ,
      (∀ s ∈ Fsingle, s ∈ P ∧ ∃ w ∈ S.erase 3967, ordCompl[2] (s + 1) = w) →
      ∏ s ∈ Fsingle, ((s : ℚ) + 1) / ((s : ℚ) - 1) ≤ Bsingle) :
    ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (100015685 / 100000000 : ℚ) * Bsingle := by
  classical
  set Starts := P.filter (fun s => ∀ r ∈ P, ¬ r ∣ s + 1)
  have hbase_step : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤
      (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) := by
    by_cases h31 : ∃ s ∈ Starts, 31 ∣ s + 1
    · obtain ⟨s31, hs31St, hd31⟩ := h31
      have ⟨hs31P, hs31NoP⟩ := Finset.mem_filter.mp hs31St
      have hno31_child : ∀ c ∈ P, (∃ x ∈ P, x ∣ c + 1) →
          ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ c + 1 → 223 ≤ r := by
        intro c hcP ⟨x, hxP, hxc⟩ r hrp hr2 hrdvd
        rcases hP_div c hcP r hrp hr2 hrdvd with hrP | rfl | rfl | rfl | rfl | hrS
        · exact le_trans (by norm_num) (hP_prop r hrP).2.1
        · have heq := hP_uniq 31 (Or.inr (Or.inl rfl)) c hcP s31 hs31P hrdvd hd31
          exact (hs31NoP x hxP (heq ▸ hxc)).elim
        · exact le_rfl
        · norm_num
        · norm_num
        · exact le_trans (by norm_num) (hS_prime r hrS).2
      have hbaseA :
          (capFn true 19423 * capFn true 63487) *
          (((1769282 / 1769280 : ℚ) * capFn true 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn true 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn true 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkA_2a chunk_m_both (by positivity) (by norm_num)).trans chunkA_2
        have h12 := mul_le_mul chunkA_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkA_3 (by positivity) (by norm_num)).trans chunkA_base
      exact packing_non_single_split true h3967 hS_prime hP_prop hP_odd31 (fun _ => hno31_child)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := capFn true 63487) (B8191 := capFn true 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (le_trans zero_le_one (capFn_ge_one true (by norm_num)))
        (le_trans zero_le_one (capFn_ge_one true (by norm_num))) (by norm_num) (by norm_num)
        (fun _ => le_rfl) (capFn_ge_one true (by norm_num)) le_rfl (capFn_ge_one true (by norm_num))
        hbaseA (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
    · have hbaseB :
          (capFn false 19423 * (1 : ℚ)) *
          (((1769282 / 1769280 : ℚ) * capFn false 16381) *
           (((131072 / 131071 : ℚ) * (4194272 / 4194270 : ℚ)) *
            (capFn false 524287 * (3221225472 / 3221225468 : ℚ)))) *
          (capFn false 126943 * ((2031104 / 2031102 : ℚ) * (779943936 / 779943932 : ℚ))) ≤
          (100015630 / 100000000 : ℚ) := by
        simp only [capFn, if_true]
        have h2 := (mul_le_mul chunkB_2a chunk_m_both (by positivity) (by norm_num)).trans chunkB_2
        have h12 := mul_le_mul chunkB_1 h2 (by positivity) (by norm_num)
        exact (mul_le_mul h12 chunkB_3 (by positivity) (by norm_num)).trans chunkB_base
      exact packing_non_single_split false h3967 hS_prime hP_prop hP_odd31 (fun h => by cases h)
        hP_div hP_uniq hP_sqf h16381P (by norm_num)
        (B31 := 1) (B8191 := capFn false 16381)
        (Bbase := 100015630 / 100000000) (Bhi := 100000050 / 100000000) (Bsingle := Bsingle)
        (by norm_num) (le_trans zero_le_one (capFn_ge_one false (by norm_num))) (by norm_num) (by norm_num)
        (fun hex => (h31 hex).elim) le_rfl le_rfl (capFn_ge_one false (by norm_num))
        hbaseB (fun Fhigh hF => higher_S_bound_15292 h3967 hcard4 hS_prime hother hF) hBsingle_cond
  refine hbase_step.trans ?_
  have hre : (100015630 / 100000000 : ℚ) * (Bsingle * (100000050 / 100000000 : ℚ)) =
      ((100015630 / 100000000 : ℚ) * (100000050 / 100000000 : ℚ)) * Bsingle := by ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right chunk_base_hi hBsingle_nn


/- ### 9. Reduction hypotheses `H1`, `H2` and main theorem -/

/-- Mixed three-member repeated support `S = {3967, z0, w}` where the `1 mod 3` member `w ≥ 16000`
supplies `7933`, and `16381` supplies `8191`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 15292 ≤ z0 ∧
      w % 3 = 1 ∧ 16000 ≤ w ∧ ¬4 ∣ v w ∧ 7933 ∣ 1 + w^(v w)) →
    a ≤ A

/-- Mixed three-member repeated support `S = {3967, z0, w}` where the unique `2 mod 3` seed
`z0 ≥ 344321` supplies `7933`, `64 ∣ a`, `16381` supplies `8191`, and `w` satisfies
`15292 ≤ w ≤ 31237` with `2*w - 1` prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) →
    S.card = 3 → 64 ∣ a → v 16381 = 1 → 16381 ∣ n →
    (∃ z0 w, S = {3967, z0, w} ∧ z0 ≠ 3967 ∧ w ≠ 3967 ∧ z0 ≠ w ∧
      z0 % 3 = 2 ∧ z0 ∣ 2^a + 1 ∧ Even (v z0) ∧ 344321 ≤ z0 ∧ ¬4 ∣ v z0 ∧ 7933 ∣ 1 + z0^(v z0) ∧
      w % 3 = 1 ∧ 15292 ≤ w ∧ w ≤ 31237 ∧ (2 * w - 1).Prime) →
    a ≤ A

section MainProof

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1.H4 := by
  classical
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 64 (max A1 A2), ?_⟩
  intro n
  dsimp only
  intro hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
    n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
    hcard2 hprod3967 hlarge3967 hrep7933 hsimp8191
  by_cases ha_le : padicValNat 2 n ≤ 64
  · exact le_trans ha_le (le_max_left 64 _)
  push Not at ha_le
  obtain ⟨hpos, _hbal⟩ := up_balance_nat hn
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha64 : 64 ≤ n.factorization 2 := by rw [← hfa]; exact Nat.le_of_lt ha_le
  have hother7756 : ∀ w ∈ S.erase 3967, 7756 ≤ w := fun w hw => S_other_ge_7756 h3967S hcard4 hadm hwt hw
  have hS_prime : ∀ w ∈ S, w.Prime ∧ 3967 ≤ w := by
    intro w hw
    have hp := ((hS w).mp hw).1
    by_cases h : w = 3967
    · exact ⟨hp, h ▸ le_rfl⟩
    · exact ⟨hp, le_trans (by norm_num) (hother7756 w (Finset.mem_erase.mpr ⟨h, hw⟩))⟩
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨(hS_prime z hz).1, hadm z hz⟩
  obtain ⟨⟨z0, hz0S, hz0dvd, hz0m3⟩, heven⟩ := hN S subset_rfl hNS hwt
  have hsimple_of_notS : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hpNS
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : n.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hpNS ((hS p).mpr ⟨hpp, hp2, (pow_dvd_pow p hge2).trans (Nat.ordProj_dvd n p)⟩)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hge1
  have hsmall_notS : ∀ p : ℕ, p < 3967 → p ∉ S := fun p hp hpS =>
    Nat.not_le_of_gt hp (hS_prime p hpS).2
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (lt_of_lt_of_le (by norm_num : 0 < 64) ha64).ne', hpos.ne'⟩
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_3, h3, hpos.ne'⟩
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_5, h5, hpos.ne'⟩
  have h7pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_7, h7, hpos.ne'⟩
  have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_19, h19, hpos.ne'⟩
  have h31pf : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_31, h31, hpos.ne'⟩
  have h223pf : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_223, h223, hpos.ne'⟩
  have h607pf : 607 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_607, h607, hpos.ne'⟩
  have h7933pf : 7933 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_7933, Nat.dvd_of_factorization_pos (by rw [e7933]; exact one_ne_zero), hpos.ne'⟩
  have h8191pf : 8191 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_8191, Nat.dvd_of_factorization_pos (by rw [e8191]; exact one_ne_zero), hpos.ne'⟩
  have hf3 : n.factorization 3 = 1 := hsimple_of_notS 3 h3pf (by norm_num) (hsmall_notS 3 (by norm_num))
  have hf5 : n.factorization 5 = 1 := hsimple_of_notS 5 h5pf (by norm_num) (hsmall_notS 5 (by norm_num))
  have hf7 : n.factorization 7 = 1 := hsimple_of_notS 7 h7pf (by norm_num) (hsmall_notS 7 (by norm_num))
  have hf19 : n.factorization 19 = 1 := hsimple_of_notS 19 h19pf (by norm_num) (hsmall_notS 19 (by norm_num))
  have hf31 : n.factorization 31 = 1 := hsimple_of_notS 31 h31pf (by norm_num) (hsmall_notS 31 (by norm_num))
  have hf223 : n.factorization 223 = 1 := hsimple_of_notS 223 h223pf (by norm_num) (hsmall_notS 223 (by norm_num))
  have hf607 : n.factorization 607 = 1 := hsimple_of_notS 607 h607pf (by norm_num) (hsmall_notS 607 (by norm_num))
  have h7933NS : 7933 ∉ S := fun h => by
    have hle := (prime_7933.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 7933).mp h).2.2
    rw [e7933] at hle; exact Nat.not_succ_le_self 1 hle
  have h8191NS : 8191 ∉ S := fun h => by
    have hle := (prime_8191.pow_dvd_iff_le_factorization hpos.ne').mp ((hS 8191).mp h).2.2
    rw [e8191] at hle; exact Nat.not_succ_le_self 1 hle
  have h2NS : 2 ∉ S := fun h => ((hS 2).mp h).2.1 rfl
  let K0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 7933, 8191}
  let Base : Finset ℕ := insert 2 (K0 ∪ S)
  let P : Finset ℕ := n.primeFactors \ Base
  have hS_sub_pf : S ⊆ n.primeFactors := fun w hw => by
    obtain ⟨hwp, _, hw2⟩ := (hS w).mp hw
    exact Nat.mem_primeFactors.mpr ⟨hwp, (dvd_pow_self w (by norm_num)).trans hw2, hpos.ne'⟩
  have hBase_sub : Base ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h2pf
    · rcases Finset.mem_union.mp hx' with hxK | hxS
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h3pf
        · exact h5pf
        · exact h7pf
        · exact h19pf
        · exact h31pf
        · exact h223pf
        · exact h607pf
        · exact h7933pf
        · exact h8191pf
      · exact hS_sub_pf hxS
  have hdisj_K0S : Disjoint K0 S := by
    rw [Finset.disjoint_left]
    intro x hxK hxS
    simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsmall_notS 3 (by norm_num) hxS
    · exact hsmall_notS 5 (by norm_num) hxS
    · exact hsmall_notS 7 (by norm_num) hxS
    · exact hsmall_notS 19 (by norm_num) hxS
    · exact hsmall_notS 31 (by norm_num) hxS
    · exact hsmall_notS 223 (by norm_num) hxS
    · exact hsmall_notS 607 (by norm_num) hxS
    · exact h7933NS hxS
    · exact h8191NS hxS
  have h2not_K0S : 2 ∉ K0 ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hK | hS'
    · simp [K0] at hK
    · exact h2NS hS'
  let D : ℚ := ((1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2) *
      ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w)
  have hD_gt1 : 1 < D := by
    have h2gt : (1 : ℚ) < (1 + (2 : ℚ) ^ n.factorization 2) / (2 : ℚ) ^ n.factorization 2 := by
      rw [one_lt_div (pow_pos (by norm_num : (0 : ℚ) < 2) _)]; linarith only []
    have hSge1 : (1 : ℚ) ≤ ∏ w ∈ S, ((1 + (w : ℚ) ^ n.factorization w) / (w : ℚ) ^ n.factorization w) :=
      one_le_prod_rat (fun w hw => by
        have hwpos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (hS_prime w hw).1.pos
        rw [one_le_div (pow_pos hwpos _)]; linarith only [])
    dsimp only [D]
    exact one_lt_mul_of_lt_of_le h2gt hSge1
  have hD_le : D ≤ (100000012 / 100000000 : ℚ) :=
    denom_bound ha64 h3967S hcard4 hother7756 (fun w hw =>
      ((hS_prime w hw).1.pow_dvd_iff_le_factorization hpos.ne').mp ((hS w).mp hw).2.2)
  have hP_prod : ∏ p ∈ P, ((p : ℚ) + 1) / p = (272665146815773 / 272610164211712 : ℚ) / D := by
    have hfull := up_prod_rat hn
    rw [← Finset.prod_sdiff hBase_sub] at hfull
    have hP_eq : ∏ p ∈ P, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        ∏ p ∈ P, ((p : ℚ) + 1) / p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
      have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
      have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
      rw [hf1, pow_one, add_comm]
    have hK0_prod : ∏ p ∈ K0, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [K0]
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]
      rw [hf3, hf5, hf7, hf19, hf31, hf223, hf607, e7933, e8191]
      norm_num
    have hBase_prod : ∏ p ∈ Base, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
        D * (545220328423424 / 272665146815773 : ℚ) := by
      dsimp only [Base]
      rw [Finset.prod_insert h2not_K0S, Finset.prod_union hdisj_K0S, hK0_prod]
      dsimp only [D]
      have h2cast : (((2 : ℕ) : ℚ)) = 2 := by norm_num
      rw [h2cast, mul_assoc, mul_comm (545220328423424 / 272665146815773 : ℚ), ← mul_assoc]
    rw [hP_eq, hBase_prod] at hfull
    have hDne : D ≠ 0 := ne_of_gt (lt_trans zero_lt_one hD_gt1)
    have hres := solve_prod_eq hDne (by norm_num : (545220328423424 / 272665146815773 : ℚ) ≠ 0) hfull
    have hdiv : (2 : ℚ) / (545220328423424 / 272665146815773 : ℚ) =
        (272665146815773 / 272610164211712 : ℚ) := by norm_num
    rw [hdiv] at hres
    exact hres
  have hP_lo : (272665146815773 / 272610164211712 : ℚ) / (100000012 / 100000000 : ℚ) ≤
      ∏ p ∈ P, ((p : ℚ) + 1) / p := by
    rw [hP_prod]
    exact mul_inv_le_div (by norm_num) (lt_trans zero_lt_one hD_gt1) (by norm_num) hD_le
  have hP_hi : ∏ p ∈ P, ((p : ℚ) + 1) / p ≤ (272665146815773 / 272610164211712 : ℚ) := by
    rw [hP_prod]
    exact div_le_self (by norm_num) hD_gt1.le
  obtain ⟨p79, hp79S, hp79ne, hp79n4, hp79dvd⟩ := hrep7933
  have hp79_pf : p79 ∈ n.primeFactors := hS_sub_pf hp79S
  obtain ⟨q81, hq81_v1, hq81_dvd, hq81_cases⟩ := hsimp8191
  have hq81_pf : q81 ∈ n.primeFactors := by
    rw [← Nat.support_factorization n, Finsupp.mem_support_iff, hq81_v1]
    exact one_ne_zero
  have hq81_ge16 : 16381 ≤ q81 := by
    rcases hq81_cases with rfl | rfl | hge
    · exact le_rfl
    · norm_num
    · exact le_trans (by norm_num) hge
  have hq81_notS : q81 ∉ S := fun h => by
    have hqp := Nat.prime_of_mem_primeFactors hq81_pf
    have hle := (hqp.pow_dvd_iff_le_factorization hpos.ne').mp ((hS q81).mp h).2.2
    rw [hq81_v1] at hle; exact Nat.not_succ_le_self 1 hle
  have hq81_notB : q81 ∉ Base := by
    intro hB
    rcases Finset.mem_insert.mp hB with rfl | hU
    · exact Nat.not_le_of_gt (by norm_num : 2 < 16381) hq81_ge16
    · rcases Finset.mem_union.mp hU with hK | hS'
      · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Nat.not_le_of_gt (by norm_num) hq81_ge16
      · exact hq81_notS hS'
  have hq81P : q81 ∈ P := Finset.mem_sdiff.mpr ⟨hq81_pf, hq81_notB⟩
  have hP_full : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
      ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 19 ∣ p + 1 ∧ ¬ 7933 ∣ p + 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := by
    intro p hp
    have ⟨hp_pf, hp_nb⟩ := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ Finset.mem_insert_self 2 _)
    have hpNS : p ∉ S := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hpNK0 : p ∉ K0 := fun h => hp_nb (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    simp only [K0, Finset.mem_insert, Finset.mem_singleton, not_or] at hpNK0
    have hf1 := hsimple_of_notS p hp_pf hp2 hpNS
    have hno3 : ¬ 3 ∣ p + 1 := fun hd => hpNK0.2.1
      (simple_unique_supplier hn prime_3 (by norm_num) hf3 hp_pf h5pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf5]; norm_num))
    have hno5 : ¬ 5 ∣ p + 1 := fun hd => hpNK0.2.2.2.1
      (simple_unique_supplier hn prime_5 (by norm_num) hf5 hp_pf h19pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf19]; norm_num))
    have hno7 : ¬ 7 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.1
      (simple_unique_supplier hn prime_7 (by norm_num) hf7 hp_pf h223pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf223]; norm_num))
    have hno19 : ¬ 19 ∣ p + 1 := fun hd => hpNK0.2.2.2.2.2.2.1
      (simple_unique_supplier hn prime_19 (by norm_num) hf19 hp_pf h607pf
        (by rw [hf1, pow_one, add_comm]; exact hd) (by rw [hf607]; norm_num))
    have hno7933 : ¬ 7933 ∣ p + 1 := fun hd => hpNS
      ((simple_unique_supplier hn prime_7933 (by norm_num) e7933 hp_pf hp79_pf
        (by rw [hf1, pow_one, add_comm]; exact hd) hp79dvd) ▸ hp79S)
    have hmod3 : p % 3 = 1 := by
      have h3nd : ¬ 3 ∣ p := fun h => hpNK0.1 (((Nat.prime_dvd_prime_iff_eq prime_3 hpp).mp h).symm)
      exact mod_three_eq_one_of_not_dvd h3nd hno3
    have hp_le : ((p : ℚ) + 1) / p ≤ 272665146815773 / 272610164211712 := by
      have h1 : ((p : ℚ) + 1) / p = ∏ x ∈ ({p} : Finset ℕ), ((x : ℚ) + 1) / x := by simp
      rw [h1]
      refine (prod_le_prod_of_subset_ge_one (Finset.singleton_subset_iff.mpr hp) (fun x hx => ?_)).trans hP_hi
      have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hx).1
      have : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxp.pos
      rw [one_le_div this]; linarith only []
    have hp_ge4959 : 4959 ≤ p := by
      have hppos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpp.pos
      rw [div_le_div_iff₀ hppos (by norm_num)] at hp_le
      have hq : (4958 : ℚ) < (p : ℚ) := by linarith only [hp_le]
      exact Nat.succ_le_of_lt (by exact_mod_cast hq)
    exact ⟨hpp, hp_ge4959, hmod3, hf1, hno3, hno5, hno7, hno19, hno7933, hpNK0.2.2.2.2.2.2.2.1, hpNK0.2.2.2.2.2.2.2.2⟩
  have hP_prop : ∀ p ∈ P, p.Prime ∧ 4959 ≤ p ∧ p % 3 = 1 ∧ p ≠ 7933 ∧ p ≠ 8191 := fun p hp =>
    let h := hP_full p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  have hP_odd31 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r := by
    intro p hp r hrp hr2 hrdvd
    by_contra hlt
    push Not at hlt
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    rcases hsmall r hrp (Nat.dvd_of_mem_primeFactors hr_pf) (lt_trans hlt (by norm_num)) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr2 rfl
    · exact hpI.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.1 hrdvd
    · exact hpI.2.2.2.2.2.2.2.1 hrdvd
    · exact Nat.lt_irrefl 31 hlt
  have hP_div : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ P ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 8191 ∨ r ∈ S := by
    intro p hp r hrp hr2 hrdvd
    have hpI := hP_full p hp
    have hr_pf := dvd_n_of_dvd_shift hn (Finset.mem_sdiff.mp hp).1 hrp hr2
      (by rw [hpI.2.2.2.1, pow_one, add_comm]; exact hrdvd)
    by_cases hrB : r ∈ Base
    · rcases Finset.mem_insert.mp hrB with rfl | hrU
      · exact (hr2 rfl).elim
      · rcases Finset.mem_union.mp hrU with hrK | hrS
        · simp only [K0, Finset.mem_insert, Finset.mem_singleton] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hpI.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.1 hrdvd).elim
          · exact (hpI.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact (hpI.2.2.2.2.2.2.2.2.1 hrdvd).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrS))))
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hr_pf, hrB⟩)
  have hP_uniq : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hd₁ hd₂
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_unique_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2
      (Finset.mem_sdiff.mp hp₁).1 (Finset.mem_sdiff.mp hp₂).1
      (by rw [(hP_full p₁ hp₁).2.2.2.1, pow_one, add_comm]; exact hd₁)
      (by rw [(hP_full p₂ hp₂).2.2.2.1, pow_one, add_comm]; exact hd₂)
  have hP_sqf : ∀ q : ℕ, (q ∈ P ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 8191) →
      ∀ p ∈ P, ¬ q ^ 2 ∣ p + 1 := by
    intro q hq p hp hd
    have hq_info : q.Prime ∧ q ≠ 2 ∧ n.factorization q = 1 := by
      rcases hq with hqP | rfl | rfl | rfl | rfl
      · have hI := hP_full q hqP
        exact ⟨hI.1, ne_of_gt (lt_of_lt_of_le (by norm_num) hI.2.1), hI.2.2.2.1⟩
      · exact ⟨prime_31, by norm_num, hf31⟩
      · exact ⟨prime_223, by norm_num, hf223⟩
      · exact ⟨prime_607, by norm_num, hf607⟩
      · exact ⟨prime_8191, by norm_num, e8191⟩
    exact simple_sqf_supplier hn hq_info.1 hq_info.2.1 hq_info.2.2 (Finset.mem_sdiff.mp hp).1
      (by rw [(hP_full p hp).2.2.2.1, pow_one, add_comm]; exact hd)
  -- Step 1: Eliminate q81 ≠ 16381
  have hq81_eq : q81 = 16381 := by
    rcases hq81_cases with h16381 | h262 | hbig
    · exact h16381
    · exact (packing_q81_ne_16381_false h3967S hcard2 hcard4 hS_prime hadm hwt ⟨z0, hz0S, hz0m3⟩
        hP_lo hP_prop hP_odd31 hP_div hP_uniq hP_sqf hq81P hq81_dvd (h262 ▸ le_rfl)).elim
    · exact (packing_q81_ne_16381_false h3967S hcard2 hcard4 hS_prime hadm hwt ⟨z0, hz0S, hz0m3⟩
        hP_lo hP_prop hP_odd31 hP_div hP_uniq hP_sqf hq81P hq81_dvd (le_trans (by norm_num) hbig)).elim
  have h16381P : 16381 ∈ P := hq81_eq ▸ hq81P
  have hv16381 : n.factorization 16381 = 1 := hq81_eq ▸ hq81_v1
  have h16381_dvd : 16381 ∣ n := Nat.dvd_of_factorization_pos (by rw [hv16381]; exact one_ne_zero)
  have hbranch_seed : 64 ∣ padicValNat 2 n ∨ (0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537) := by
    rcases hcase with h64d | ⟨_, _, hpos65, hd128⟩
    · exact Or.inl h64d
    · exact Or.inr ⟨hpos65, hd128⟩
  have hz0_ne3967 : z0 ≠ 3967 := by rintro rfl; norm_num at hz0m3
  have hz0E : z0 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hz0_ne3967, hz0S⟩
  -- Step 2: Case split on S.card ∈ {2, 3, 4}
  have hcard_cases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by
    have hge2 := hcard2; have hle4 := hcard4
    rcases Nat.lt_or_eq_of_le hge2 with hgt2 | h2
    · rcases Nat.lt_or_eq_of_le hgt2 with hgt3 | h3'
      · exact Or.inr (Or.inr (Nat.le_antisymm hle4 hgt3))
      · exact Or.inr (Or.inl h3'.symm)
    · exact Or.inl h2.symm
  rcases hcard_cases with hcard_eq2 | hcard_eq3 | hcard_eq4
  · -- Eliminate |S| = 2 via seed_supplier_ge_344321
    have hEqS : S = {3967, z0} := by
      have hsub : ({3967, z0} : Finset ℕ) ⊆ S :=
        Finset.insert_subset h3967S (Finset.singleton_subset_iff.mpr hz0S)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz0_ne3967.symm, hcard_eq2])).symm
    have hEqE : S.erase 3967 = {z0} := by
      have hcardE : (S.erase 3967).card = 1 := by rw [Finset.card_erase_of_mem h3967S, hcard_eq2]
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz0E) (by rw [hcardE]; simp)).symm
    have hp79_eq : p79 = z0 := by
      have hpE : p79 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hp79ne, hp79S⟩
      rw [hEqE, Finset.mem_singleton] at hpE
      exact hpE
    have huniq2 : ∀ z ∈ S, z % 3 = 2 → z = z0 := by
      intro z hzS hzm
      rw [hEqS] at hzS
      rcases Finset.mem_insert.mp hzS with rfl | hz1
      · norm_num at hzm
      · exact Finset.mem_singleton.mp hz1
    have hz0_ge : 344321 ≤ z0 :=
      seed_supplier_ge_344321 hn hS hadm hwt h3967S hcard4 h3 h5 h19 hsmall
        hz0S hz0m3 hz0dvd huniq2 hbranch_seed (heven z0 hz0S hz0m3)
        (hp79_eq ▸ hp79n4) (hp79_eq ▸ hp79dvd)
    have hother15292 : ∀ w ∈ S.erase 3967, 15292 ≤ w := fun w hw => by
      rw [hEqE, Finset.mem_singleton] at hw
      rw [hw]; exact le_trans (by norm_num) hz0_ge
    have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
      hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
      (Bsingle := (3 * 344321 : ℚ) / (3 * 344321 - 2)) (by norm_num)
      (fun Fsingle hFsin => by
        have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
          (fBound := fun w => (3 * (w : ℚ)) / (3 * (w : ℚ) - 2))
          (fun w hw => by
            rw [hEqE, Finset.mem_singleton] at hw; rw [hw]
            exact ⟨fun _ => le_rfl, fun h1 => by rw [hz0m3] at h1; norm_num at h1⟩)
        rw [hEqE, Finset.prod_singleton] at hfb
        refine hfb.trans ?_
        have hz0q : (344321 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0_ge
        rw [div_le_div_iff₀ (by linarith only [hz0q]) (by norm_num)]; linarith only [hz0q])
    exact False.elim (by linarith only [hP_lo, hpack, chunk_card2_contra])
  · -- Now |S| = 3!
    have hother15292 : ∀ w ∈ S.erase 3967, 15292 ≤ w := fun w hw =>
      S_other_ge_15292 h3967S (le_of_eq hcard_eq3.symm) hcard4 hadm hwt hw
    have hcard_rem : ((S.erase 3967).erase z0).card = 1 := by
      rw [Finset.card_erase_of_mem hz0E, Finset.card_erase_of_mem h3967S, hcard_eq3]
    obtain ⟨w, hw_rem⟩ := Finset.card_eq_one.mp hcard_rem
    have hw_in_rem : w ∈ (S.erase 3967).erase z0 := hw_rem ▸ Finset.mem_singleton_self w
    have ⟨hw_nez0, hwE⟩ := Finset.mem_erase.mp hw_in_rem
    have ⟨hw_ne3967, hwS⟩ := Finset.mem_erase.mp hwE
    have hEqE : S.erase 3967 = {z0, w} := by
      have hsub : ({z0, w} : Finset ℕ) ⊆ S.erase 3967 :=
        Finset.insert_subset hz0E (Finset.singleton_subset_iff.mpr hwE)
      have hcardE : (S.erase 3967).card = 2 := by rw [Finset.card_erase_of_mem h3967S, hcard_eq3]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw_nez0.symm, hcardE])).symm
    have hEqS : S = {3967, z0, w} := by
      have h1 := Finset.insert_erase h3967S
      rw [hEqE] at h1
      exact h1.symm
    have hz0_15292 : 15292 ≤ z0 := hother15292 z0 hz0E
    have hw_15292 : 15292 ≤ w := hother15292 w hwE
    have hpack_pair : (((w : ℚ) + 1) / ((w : ℚ) - 5)) * (((z0 : ℚ) + 1) / ((z0 : ℚ) - 5)) ≤
        4162081 / 4160448 := by
      have hsplit := Finset.mul_prod_erase S (fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) h3967S
      rw [hEqE, Finset.prod_pair hw_nez0.symm] at hsplit
      rw [← hsplit, hcard_eq3] at hwt
      have h3967v : (((3967 : ℕ) : ℚ) + 1) / (((3967 : ℕ) : ℚ) - 2 - ((3 : ℕ) : ℚ)) = 3968 / 3962 := by norm_num
      have hsub5 : ∀ x : ℕ, ((x : ℚ) + 1) / ((x : ℚ) - 2 - ((3 : ℕ) : ℚ)) = ((x : ℚ) + 1) / ((x : ℚ) - 5) := by
        intro x; norm_num; ring
      rw [h3967v, hsub5 z0, hsub5 w] at hwt
      have hdiv := (le_div_iff₀' (by norm_num : (0 : ℚ) < 3968 / 3962)).mpr hwt
      have hval : (2101 / 2097 : ℚ) / (3968 / 3962 : ℚ) = 4162081 / 4160448 := by norm_num
      rw [hval, mul_comm] at hdiv
      exact hdiv
    -- Step 3a: Eliminate w % 3 = 2 via fw_two_fibers_joint
    by_cases hwm2 : w % 3 = 2
    · have hjoint := fw_two_fibers_joint
        (by exact_mod_cast lt_of_lt_of_le (by norm_num : 5 < 15292) hw_15292)
        (by exact_mod_cast lt_of_lt_of_le (by norm_num : 5 < 15292) hz0_15292)
        hpack_pair
      have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
        hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
        (Bsingle := 1 + (4162081 / 4160448 - 1) / 9) (by norm_num)
        (fun Fsingle hFsin => by
          have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
            (fBound := fun x => (3 * (x : ℚ)) / (3 * (x : ℚ) - 2))
            (fun x hx => by
              rw [hEqE] at hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact ⟨fun _ => le_rfl, fun h1 => by rw [hz0m3] at h1; norm_num at h1⟩
              · rw [Finset.mem_singleton.mp hx']
                exact ⟨fun _ => le_rfl, fun h1 => by rw [hwm2] at h1; norm_num at h1⟩)
          rw [hEqE, Finset.prod_pair hw_nez0.symm, mul_comm] at hfb
          exact hfb.trans hjoint)
      exact False.elim (by linarith only [hP_lo, hpack, chunk_two2_contra])
    · -- Now w % 3 = 1!
      have hwm0 : w % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq prime_3 (hS_prime w hwS).1).mp (Nat.dvd_of_mod_eq_zero h0)
        have hlt := lt_of_lt_of_le (by norm_num : 3 < 15292) hw_15292
        rw [this] at hlt
        exact Nat.lt_irrefl w hlt
      have hwm1 : w % 3 = 1 := by
        have hmod3 : w % 3 < 3 := Nat.mod_lt w (by norm_num)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmod3) with hlt2 | h2
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | h1
          · exact (hwm0 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt1))).elim
          · exact h1
        · exact (hwm2 h2).elim
      -- Since p79 ∈ S.erase 3967 = {z0, w}, either p79 = z0 or p79 = w
      have hp79E : p79 ∈ S.erase 3967 := Finset.mem_erase.mpr ⟨hp79ne, hp79S⟩
      rw [hEqE] at hp79E
      rcases Finset.mem_insert.mp hp79E with hp79_z0 | hp79_w'
      · -- Case H2: z0 supplies 7933!
        have huniq2 : ∀ z ∈ S, z % 3 = 2 → z = z0 := by
          intro z hzS hzm
          rw [hEqS] at hzS
          rcases Finset.mem_insert.mp hzS with rfl | hz'
          · norm_num at hzm
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · rfl
            · rw [Finset.mem_singleton.mp hz'', hwm1] at hzm; norm_num at hzm
        have hz0_ge : 344321 ≤ z0 :=
          seed_supplier_ge_344321 hn hS hadm hwt h3967S hcard4 h3 h5 h19 hsmall
            hz0S hz0m3 hz0dvd huniq2 hbranch_seed (heven z0 hz0S hz0m3)
            (hp79_z0 ▸ hp79n4) (hp79_z0 ▸ hp79dvd)
        have h64a : 64 ∣ padicValNat 2 n := by
          rcases hcase with h64d | ⟨_, h65d, hpos65, hd128⟩
          · exact h64d
          · have h65p : Nat.Prime 65537 := by norm_num
            have h65_ge2 : 2 ≤ n.factorization 65537 := by
              obtain ⟨k, hk⟩ := hd128
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · rw [mul_zero] at hk; rw [hk] at hpos65; exact (Nat.lt_irrefl 0 hpos65).elim
              · have : 128 ≤ 128 * k := Nat.le_mul_of_pos_right 128 hkpos
                rw [← hk] at this; exact le_trans (by norm_num) this
            have h65S : 65537 ∈ S := (hS 65537).mpr ⟨h65p, by norm_num, (h65p.pow_dvd_iff_le_factorization hpos.ne').mpr h65_ge2⟩
            have h65eq : 65537 = z0 := huniq2 65537 h65S (by norm_num)
            have h4z0 : 4 ∣ n.factorization z0 := h65eq ▸ dvd_trans (by norm_num : 4 ∣ 128) hd128
            exact ((hp79_z0 ▸ hp79n4) h4z0).elim
        -- Subcase: ¬ (2*w - 1).Prime -> contradiction via fw_missing_first_joint!
        by_cases h2w_prime : (2 * w - 1).Prime
        · -- Subcase: 31238 ≤ w -> contradiction!
          by_cases hw_big : 31238 ≤ w
          · have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
              hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
              (Bsingle := ((3 * 31238 : ℚ) / (3 * 31238 - 4)) * ((3 * 344321 : ℚ) / (3 * 344321 - 2))) (by norm_num)
              (fun Fsingle hFsin => by
                have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
                  (fBound := fun x => if x % 3 = 2 then (3 * (x : ℚ)) / (3 * (x : ℚ) - 2)
                    else (3 * (x : ℚ)) / (3 * (x : ℚ) - 4))
                  (fun x _ => ⟨fun h2 => by rw [if_pos h2], fun h1 => Or.inl (by rw [if_neg (by rw [h1]; norm_num)])⟩)
                rw [hEqE, Finset.prod_pair hw_nez0.symm, if_pos hz0m3, if_neg hwm2, mul_comm] at hfb
                refine hfb.trans ?_
                have hwq : (31238 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw_big
                have hz0q : (344321 : ℚ) ≤ (z0 : ℚ) := by exact_mod_cast hz0_ge
                have h1 : (3 * (w : ℚ)) / (3 * (w : ℚ) - 4) ≤ (3 * 31238 : ℚ) / (3 * 31238 - 4) := by
                  rw [div_le_div_iff₀ (by linarith only [hwq]) (by norm_num)]; linarith only [hwq]
                have h2 : (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) ≤ (3 * 344321 : ℚ) / (3 * 344321 - 2) := by
                  rw [div_le_div_iff₀ (by linarith only [hz0q]) (by norm_num)]; linarith only [hz0q]
                have hnnz : (0 : ℚ) ≤ (3 * (z0 : ℚ)) / (3 * (z0 : ℚ) - 2) :=
                  div_nonneg (by linarith only [hz0q]) (by linarith only [hz0q])
                exact mul_le_mul h1 h2 hnnz (by norm_num))
            exact False.elim (by linarith only [hP_lo, hpack, chunk_bigw_contra])
          · -- Surviving H2 branch!
            have hw_le31237 : w ≤ 31237 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hw_big)
            have hres := hA2 n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
              n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
              hcard2 hprod3967 hlarge3967 ⟨p79, hp79S, hp79ne, hp79n4, hp79dvd⟩
              ⟨q81, hq81_v1, hq81_dvd, hq81_cases⟩
              hcard_eq3 h64a hv16381 h16381_dvd
              ⟨z0, w, hEqS, hz0_ne3967, hw_ne3967, hw_nez0.symm, hz0m3, hz0dvd, heven z0 hz0S hz0m3,
                hz0_ge, hp79_z0 ▸ hp79n4, hp79_z0 ▸ hp79dvd, hwm1, hw_15292, hw_le31237, h2w_prime⟩
            exact le_trans hres (le_trans (le_max_right A1 A2) (le_max_right 64 _))
        · -- Composite 2*w - 1 -> missing first factor contradiction!
          have hjoint := fw_missing_first_joint
            (by exact_mod_cast lt_of_lt_of_le (by norm_num : 5 < 15292) hw_15292)
            (by exact_mod_cast le_trans (by norm_num : 16000 ≤ 344321) hz0_ge)
            hpack_pair
          have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
            hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
            (Bsingle := 1197885666203 / 1197834583680) (by norm_num)
            (fun Fsingle hFsin => by
              have hfb := single_S_fiber_bound hS_prime hP_prop hFsin
                (fBound := fun x => if x % 3 = 2 then (3 * (x : ℚ)) / (3 * (x : ℚ) - 2)
                  else (3 * (x : ℚ)) / (3 * (x : ℚ) - 1))
                (fun x hx => by
                  rw [hEqE] at hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact ⟨fun h2 => by rw [if_pos h2], fun h1 => by rw [hz0m3] at h1; norm_num at h1⟩
                  · rw [Finset.mem_singleton.mp hx']
                    exact ⟨fun h2 => (hwm2 h2).elim, fun _ => Or.inr ⟨h2w_prime, by rw [if_neg hwm2]⟩⟩)
              rw [hEqE, Finset.prod_pair hw_nez0.symm, if_pos hz0m3, if_neg hwm2, mul_comm] at hfb
              exact hfb.trans hjoint)
          exact False.elim (by linarith only [hP_lo, hpack, chunk_miss_contra])
      · -- Case H1: w supplies 7933!
        have hp79_w : p79 = w := Finset.mem_singleton.mp hp79_w'
        have hw_ge16 : 16000 ≤ w :=
          supplier_ge_16000 hn hS hadm hwt ⟨z0, hz0S, hz0dvd, hz0m3⟩ h16 h3967S hcard4
            h3 h5 h19 hsmall n433 hwS hw_ne3967 (hp79_w ▸ hp79dvd)
        have hres := hA1 n hn hns S hS hadm hwt h4 h3 h5 h7 h19 hN h16 h64n h31 hsmall h607 h223
          n433 n991 n1213 n1783 h3967 hcase h3967S hcard4 h4096 h8192 e7933 e8191
          hcard2 hprod3967 hlarge3967 ⟨p79, hp79S, hp79ne, hp79n4, hp79dvd⟩
          ⟨q81, hq81_v1, hq81_dvd, hq81_cases⟩
          hcard_eq3 hv16381 h16381_dvd
          ⟨z0, w, hEqS, hz0_ne3967, hw_ne3967, hw_nez0.symm, hz0m3, hz0dvd, heven z0 hz0S hz0m3,
            hz0_15292, hwm1, hw_ge16, hp79_w ▸ hp79n4, hp79_w ▸ hp79dvd⟩
        exact le_trans hres (le_trans (le_max_left A1 A2) (le_max_right 64 _))
  · -- Eliminate |S| = 4 via single_S_card4_bound
    have hother15292 : ∀ w ∈ S.erase 3967, 15292 ≤ w := fun w hw =>
      S_other_ge_15292 h3967S (by rw [hcard_eq4]; norm_num) hcard4 hadm hwt hw
    have hpack := packing_base_and_high_bound h3967S hcard4 hS_prime hother15292
      hP_prop hP_odd31 hP_div hP_uniq hP_sqf h16381P
      (Bsingle := 100002805 / 100000000) (by norm_num)
      (fun Fsingle hFsin =>
        (single_S_fiber_bound hS_prime hP_prop hFsin
          (fBound := fun x => if x % 3 = 2 then (3 * (x : ℚ)) / (3 * (x : ℚ) - 2)
            else (3 * (x : ℚ)) / (3 * (x : ℚ) - 4))
          (fun x _ => ⟨fun h2 => by rw [if_pos h2], fun h1 => Or.inl (by rw [if_neg (by rw [h1]; norm_num)])⟩)).trans
          (single_S_card4_bound h3967S hcard_eq4 hadm hwt))
    exact False.elim (by linarith only [hP_lo, hpack, chunk_card4_contra])

end MainProof

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H4_R1

