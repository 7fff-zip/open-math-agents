import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib.NumberTheory.Fermat

/-! The parent comparison of simple and repeated primes is due to
@cbastean (PR 51685). Desk notes 287844 and 290864 record the upper
valuation bound. Here the truncated seed detects precisely which simple
primes exceed a specified threshold. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R2

theorem truncated_exponent (a p h : ℕ) :
    (p^(min h (a.factorization p)) * ordCompl[p] a) *
      p^(a.factorization p - min h (a.factorization p)) = a := by
  rw [Nat.mul_right_comm, ← pow_add, Nat.add_sub_of_le (min_le_right ..)]
  exact Nat.ordProj_mul_ordCompl_eq_self a p

theorem truncated_order {a d p h : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hd : d ∣ a*2) :
    d ∣ (p^(min h (a.factorization p)) * ordCompl[p] a)*2 ↔ d.factorization p ≤ h := by
  have hd0 := ne_zero_of_dvd_ne_zero (mul_ne_zero ha (by decide : 2 ≠ 0)) hd
  have hb := (Nat.ordCompl_pos p ha).ne'
  have hu := mul_ne_zero (pow_ne_zero (min h (a.factorization p)) hp.ne_zero) hb
  have htwo : (2 : ℕ).factorization p = 0 := by
    simp [Nat.prime_two.factorization, Ne.symm hp2]
  have hall := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero ha (by decide : 2 ≠ 0))).mpr hd
  rw [Nat.factorization_mul ha (by decide : 2 ≠ 0)] at hall
  rw [← Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hu (by decide : 2 ≠ 0)),
    Nat.factorization_mul hu (by decide : 2 ≠ 0),
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb, hp.factorization_pow,
    Nat.factorization_ordCompl]
  constructor
  · intro hh
    have v := hh p
    simp [htwo] at v
    omega
  · intro hh q
    by_cases e : q = p
    · subst q
      have v := hall p
      simp [htwo, hh, show d.factorization p ≤ a.factorization p by simpa [htwo] using v]
    · simpa [Finsupp.single_apply, e, Ne.symm e] using hall q

theorem old_seed_iff {a u m q : ℕ} (H : a = u*m) (hm : Odd m)
    (hy : q ∣ 2^a+1) : q ∣ 2^u+1 ↔ orderOf (2 : ZMod q) ∣ u*2 := by
  refine ⟨seed_order_dvd, fun ho => ?_⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hy
  have hy' : (2 : ZMod q)^a = -1 := by push_cast at hz; linear_combination hz
  have hs := orderOf_dvd_iff_pow_eq_one.mp ho
  rw [pow_mul] at hs
  have hsmall : (2 : ZMod q)^u = -1 := by
    obtain ⟨t, ht⟩ := hm
    rw [H, pow_mul, ht, pow_add, pow_mul, hs, one_pow, pow_one, one_mul] at hy'
    exact hy'
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  rw [hsmall, neg_add_cancel]

/-- The excess factor after an odd prime-power lift is coprime to the
original seed once its ramified p-power is removed. -/
theorem exact_lift {x p e : ℕ} (hx : Even x) (hp : p.Prime) (hpo : Odd p)
    (hpx : p ∣ x+1) :
    ∃ T : ℕ, x^(p^e)+1 = (x+1)*p^e*T ∧ (x+1).Coprime T := by
  have he : Odd (p^e) := hpo.pow
  obtain ⟨M,hM⟩ := (show x+1 ∣ x^(p^e)+1 by simpa using he.nat_add_dvd_pow_add_pow x 1)
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  have val (r : ℕ) (hr : r.Prime) (hrx : r ∣ x+1) :
      M.factorization r = (p^e).factorization r := by
    have hn : ¬ r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hrx)
    have ho := hr.odd_of_ne_two (hx.add_one.ne_two_of_dvd_nat hrx)
    let : Fact r.Prime := ⟨hr⟩
    have v := padicValNat.pow_add_pow (x := x) (y := 1) ho hrx hn he
    simp only [one_pow] at v
    rw [← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr, hM, Nat.factorization_mul (Nat.succ_ne_zero x) hM0, Finsupp.add_apply] at v
    exact Nat.add_left_cancel v
  have v := val p hp hpx
  rw [Nat.factorization_pow_self hp] at v
  obtain ⟨T,hT⟩ := (hp.pow_dvd_iff_le_factorization hM0).mpr v.ge
  refine ⟨T, by rw [hM,hT,Nat.mul_assoc], ?_⟩
  have hT0 : T ≠ 0 := by intro h; simp [h] at hT; contradiction
  apply Nat.coprime_of_dvd
  intro r hr hrx hrt
  have vv := val r hr hrx
  rw [hT,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hT0,Finsupp.add_apply] at vv
  have := (hr.dvd_iff_one_le_factorization hT0).mp hrt
  omega

/-- Exact integer quotient whose prime divisors exceed the cutoff. -/
theorem tail_detection {a p : ℕ} (h : ℕ) (ha : 0 < a) (hp : p.Prime)
    (hf : p ∣ 2^(2^a.factorization 2)+1) :
    let j := min h (a.factorization p)
    let u := p^j * ordCompl[p] a
    let B := 2^u+1
    let m := p^(a.factorization p - j)
    let Y := 2^a+1
    let T := Y/(B*m)
    Y = B*m*T ∧ B.Coprime T ∧ ∀ q : ℕ, q ∈ T.primeFactors ↔
      q ∈ Y.primeFactors ∧ h < (orderOf (2 : ZMod q)).factorization p := by
  dsimp only
  let j := min h (a.factorization p)
  let u := p^j * ordCompl[p] a
  let m := p^(a.factorization p-j)
  let B := 2^u+1
  let Y := 2^a+1
  change Y = B*m*(Y/(B*m)) ∧ B.Coprime (Y/(B*m)) ∧ _
  have hu : 0 < u := Nat.mul_pos (pow_pos hp.pos _) (Nat.ordCompl_pos p ha.ne')
  have hm : 0 < m := pow_pos hp.pos _
  have hB : 0 < B := Nat.succ_pos _
  have hY : 0 < Y := Nat.succ_pos _
  have ham : a = u*m := (truncated_exponent a p h).symm
  have hp2 := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat hf
  have hpo := hp.odd_of_ne_two hp2
  have hmo : Odd m := hpo.pow
  have hpy : p ∣ Y := by
    have val := seed_valuation ha hp hf
    have pos := (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hf
    exact (hp.dvd_iff_one_le_factorization hY.ne').mpr (by
      change 1 ≤ (2^a+1).factorization p
      rw [val]
      exact pos.trans (Nat.le_add_right ..))
  have old {q : ℕ} (hy : q ∣ Y) : q ∣ B ↔ (orderOf (2 : ZMod q)).factorization p ≤ h :=
    (old_seed_iff ham hmo hy).trans (truncated_order ha.ne' hp hp2 (seed_order_dvd hy))
  have hpb : p ∣ B := by
    let : Fact p.Prime := ⟨hp⟩
    have nz : (2 : ZMod p) ≠ 0 := by
      intro e
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have nod : ¬ p ∣ orderOf (2 : ZMod p) := by
      intro e
      have d := e.trans (ZMod.orderOf_dvd_card_sub_one nz)
      exact (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.pos; omega)) d
    exact (old hpy).mpr (by simp [Nat.factorization_eq_zero_of_not_dvd nod])
  obtain ⟨T,hT,hc⟩ := exact_lift (e := a.factorization p-j)
    (even_two.pow_of_ne_zero hu.ne') hp hpo hpb
  have eqY : Y = B*m*T := by
    change 2^a+1 = (2^u+1)*m*T
    calc
      2^a+1 = (2^u)^m+1 := by conv_lhs => rw [ham, pow_mul]
      _ = _ := hT
  have eqT : Y/(B*m) = T := by rw [eqY,Nat.mul_div_cancel_left _ (Nat.mul_pos hB hm)]
  have ht0 : T ≠ 0 := by intro e; rw [e, mul_zero] at eqY; exact hY.ne' eqY
  refine ⟨by simpa [eqT] using eqY, by simpa [eqT] using hc, ?_⟩
  intro q
  change q ∈ (Y/(B*m)).primeFactors ↔ q ∈ Y.primeFactors ∧ _
  rw [eqT]
  constructor
  · intro hqt
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hqt
    have dy : q ∣ Y := eqY ▸ hd.mul_left _
    refine ⟨Nat.mem_primeFactors.mpr ⟨hq,dy,hY.ne'⟩, ?_⟩
    exact lt_of_not_ge (fun hv => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((old dy).mpr hv) hd) hc)
  · rintro ⟨hy,hv⟩
    obtain ⟨hq,dy,_⟩ := Nat.mem_primeFactors.mp hy
    have nb : ¬ q ∣ B := fun d => (not_le.mpr hv) ((old dy).mp d)
    refine Nat.mem_primeFactors.mpr ⟨hq,?_,ht0⟩
    rw [eqY] at dy
    rcases hq.dvd_mul.mp dy with d | d
    · rcases hq.dvd_mul.mp d with b | c
      · exact (nb b).elim
      · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow c)
        exact (nb (eq ▸ hpb)).elim
    · exact d

/-- The odd seed divides a unitary perfect number by its unitary divisor
sum, as in the parent proof. -/
theorem unitary_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) : 2 ^ n.factorization 2 + 1 ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha.ne',hn.2.ne'⟩
  have hdiv := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  have htotal := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn.2.ne'] at htotal
  rw [htotal, add_comm] at hdiv
  have hv := dvd_pow_self 2 ha.ne'
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by rw [Nat.odd_iff]; omega
  exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdiv

theorem radical_square_iff (s : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ r ∈ s, Nat.Prime r) :
    (∏ r ∈ s, r)^2 ∣ n ↔ ∀ r ∈ s, 2 ≤ n.factorization r := by
  constructor
  · intro H r hr
    exact ((hs r hr).pow_dvd_iff_le_factorization hn).mp
      ((pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id hr) 2).trans H)
  · intro H
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have prime := hs a (Finset.mem_insert_self ..)
      rw [Finset.prod_insert ha, mul_pow]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · apply Nat.Coprime.pow
        exact Nat.Coprime.prod_right (fun b hb => (Nat.coprime_primes prime
          (hs b (Finset.mem_insert_of_mem hb))).mpr (fun e => ha (e ▸ hb)))
      · exact (prime.pow_dvd_iff_le_factorization hn).mpr (H a (Finset.mem_insert_self ..))
      · exact ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
          (fun b hb => H b (Finset.mem_insert_of_mem hb))

/-- The square of the tail radical divides n exactly when no simple
seed prime exceeds the given order threshold. -/
theorem square_certificate {n p : ℕ} (h : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hp : p ∈ (2^(2^(n.factorization 2).factorization 2)+1).primeFactors) :
    let a := n.factorization 2
    let j := min h (a.factorization p)
    let u := p^j * ordCompl[p] a
    let T := (2^a+1)/((2^u+1)*p^(a.factorization p-j))
    (∏ r ∈ T.primeFactors, r)^2 ∣ n ↔
      ∀ q ∈ (2^a+1).primeFactors, n.factorization q = 1 →
        (orderOf (2 : ZMod q)).factorization p ≤ h := by
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have det := (tail_detection h ha prime div).2.2
  dsimp only
  rw [radical_square_iff _ hn.2.ne' (fun _ mem => Nat.prime_of_mem_primeFactors mem)]
  constructor
  · intro twice q hq hsimple
    by_contra! hbad
    have := twice q ((det q).mpr ⟨hq,hbad⟩)
    omega
  · intro bound q hq
    obtain ⟨hy,high⟩ := (det q).mp hq
    obtain ⟨primeq,dy,_⟩ := Nat.mem_primeFactors.mp hy
    have hpos := (primeq.dvd_iff_one_le_factorization hn.2.ne').mp (dy.trans (unitary_seed hn ha))
    by_contra! small
    exact (not_le.mpr high) (bound q hy (by omega))

/-- At sufficiently large Fermat indices the full tail has square radical dividing n. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    0 < a → S ≤ a.factorization 2 → ∀ p ∈ (2^(2^a.factorization 2)+1).primeFactors,
      let u := ordCompl[p] a
      let T := (2^a+1)/((2^u+1)*p^(a.factorization p))
      (∏ r ∈ T.primeFactors, r)^2 ∣ n

/-- At each fixed index, a bounded number of initial lifts may be discarded. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ h : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    0 < a → a.factorization 2 = s → ∀ p ∈ (2^(2^s)+1).primeFactors,
      let j := min h (a.factorization p)
      let u := p^j * ordCompl[p] a
      let T := (2^a+1)/((2^u+1)*p^(a.factorization p-j))
      (∏ r ∈ T.primeFactors, r)^2 ∣ n

theorem index_lt_factor {p s : ℕ} (hp : p ∈ (2^(2^s)+1).primeFactors) : s < p := by
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have ne := (even_two.pow_of_ne_zero (pow_ne_zero _ (by decide))).add_one.ne_two_of_dvd_nat div
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt prime ne div
  have kn : 0 < k := by
    by_contra! hk0
    exact prime.ne_one (by simpa [show k=0 by omega] using hk)
  have hmul := Nat.le_mul_of_pos_left (2^(s+1)) kn
  have hpow := Nat.lt_two_pow_self (n := s+1)
  omega

/-- Conversely, the original bound implies both square-divisibility criteria. -/
theorem necessary (HB : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2.H1) :
    H1 ∧ H2 := by
  obtain ⟨C,hC⟩ := HB
  constructor
  · refine ⟨C,?_⟩
    intro n hn a ha hS p hp
    simpa using (square_certificate 0 hn ha hp).mpr (by
      intro q hq simple
      have hbound := hC n hn q hq simple p hp
      have high := index_lt_factor hp
      by_contra! nz
      have := Nat.le_self_pow nz.ne' p
      omega)
  · intro s
    refine ⟨C,?_⟩
    intro n hn a ha hs p hp
    subst s
    apply (square_certificate C hn ha hp).mpr
    intro q hq simple
    have hb := hC n hn q hq simple p hp
    have hlt := Nat.lt_pow_self (n := (orderOf (2 : ZMod q)).factorization p)
      (Nat.prime_of_mem_primeFactors hp).one_lt
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2.H1 := by
  rintro ⟨S,large⟩ fixed
  choose cutoff hcut using fixed
  let H := (Finset.range S).sup cutoff
  let P := 2^(2^S)+1
  have hP : 0 < P := Nat.succ_pos _
  refine ⟨P^H,?_⟩
  intro n hn a q hq he p hp
  change q ∈ (2^a+1).primeFactors at hq
  change p ∈ (2^(2^a.factorization 2)+1).primeFactors at hp
  by_cases zero : a = 0
  · have dq := Nat.dvd_of_mem_primeFactors hq
    rw [zero] at dq
    have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) Nat.prime_two).mp
      (show q ∣ 2 by simpa using dq)
    subst q
    exact False.elim ((show a ≠ 0 by change n.factorization 2 ≠ 0; omega) zero)
  have ha := Nat.pos_of_ne_zero zero
  by_cases high : S ≤ a.factorization 2
  · have h := large n hn ha high p hp
    have val := ((square_certificate 0 hn ha hp).mp (by simpa using h)) q hq he
    rw [Nat.eq_zero_of_le_zero val, pow_zero]
    exact Nat.one_le_pow _ _ hP
  · have low : a.factorization 2 ∈ Finset.range S := Finset.mem_range.mpr (by omega)
    have hs := hcut (a.factorization 2) n hn ha rfl p hp
    have val := ((square_certificate (cutoff (a.factorization 2)) hn ha hp).mp hs) q hq he
    have ex : (orderOf (2 : ZMod q)).factorization p ≤ H :=
      val.trans (Finset.le_sup low)
    have bp := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mem_primeFactors hp)
    have bs : p ≤ P := bp.trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : a.factorization 2 ≤ S))) 1)
    exact (Nat.pow_le_pow_left bs _).trans (Nat.pow_le_pow_right hP ex)
end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
