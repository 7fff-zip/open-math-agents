import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1
import Mathlib
/-! Put P = 65537, Q = 4365089, e = v_P(n), f = v_Q(n). The binary
component contributes at most 121 copies of P and no copies of Q. The P row
contributes exactly 1 + v_Q(e) copies of Q; the Q row contributes at most
1 + v_P(f) copies of P. If outside odd components supply at most two copies of
Q then f ≥ 4 forces 16Q | e. Bounding the two remaining valuations shows those
outside components must supply at least 16Q − 122 = 69,841,302 copies of P.

The binary valuation budget is the result recorded in desk note 314188,
building on the fresh-prime arguments of @Pixelstorm44 and @Rexarrior and the
cardinality estimate of @Rexarrior. The modular powering certificate is from
@Dolcruz's Unitary607Modular. Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H2_R1
open Finset

namespace FermatRepeat
theorem new_prime {r x : ℕ} (rp : r.Prime) (hfive : 5 ≤ r) (htwo : 2 ≤ x)
    (hd : r ∣ x+1) (rr : r % 3 = 2) (xx : x % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ x^r+1 ∧ 2*r ∣ q-1 ∧ ¬ q ∣ x+1 ∧ orderOf (-(x : ZMod q)) = r := by
  have hr : 3 ≤ r := by omega
  have hx : 3 ≤ x := by have := Nat.le_of_dvd (by omega : 0 < x+1) hd; omega
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x+1 ∣ x^r+1 by simpa using ro.nat_add_dvd_pow_add_pow x 1)
  have rx := Nat.le_of_dvd (by omega) hd
  have htbig : r < t := by
    have hl := Nat.pow_le_pow_right (by omega : 0 < x) hr
    by_contra! hc
    have hlt := Nat.mul_le_mul_left (x+1) (le_trans hc rx)
    nlinarith [Nat.mul_le_mul_right (x^2) hx]
  have hv := padicValNat.pow_add_pow ro hd (show ¬ r ∣ x by
    intro h
    have : r ∣ 1 := (Nat.dvd_add_right h).mp hd
    exact rp.not_dvd_one this) ro
  simp only [one_pow, ht, padicValNat.mul (by omega : x+1 ≠ 0) (by omega : t ≠ 0),
    padicValNat.self rp.one_lt, Nat.add_left_cancel_iff] at hv
  have rt : r ∣ t := (dvd_iff_padicValNat_ne_zero (p := r) (by omega : t ≠ 0)).mpr (by omega)
  obtain ⟨s,hs⟩ := rt
  have sgt : 1 < s := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h] at hs <;> omega
  have pow1 : x^r % 3 = 1 := by
    rw [Nat.pow_mod x r 3,xx,one_pow]
    decide
  have modt := congrArg (fun a : ℕ => a%3) ht
  change (x^r+1)%3=((x+1)*t)%3 at modt
  rw [Nat.add_mod (x^r) 1,pow1,Nat.mul_mod,Nat.add_mod x 1,xx] at modt
  change 2 = (2*(t%3))%3 at modt
  have mods := congrArg (fun a : ℕ => a%3) hs
  change t%3=(r*s)%3 at mods
  rw [Nat.mul_mod,rr] at mods
  have sc : s%3=2 := by clear * - modt mods; omega
  obtain ⟨q,qp,qs,qres⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 s sc
  let : Fact q.Prime := ⟨qp⟩
  have qr : q ≠ r := by
    rintro rfl
    have h2 : q^2 ∣ t := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left q qs
    have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp h2
    omega
  have qt : q ∣ t := qs.trans (hs ▸ dvd_mul_left s r)
  have qt0 := (ZMod.natCast_eq_zero_iff t q).mpr qt
  have qbig : q ∣ x^r+1 := qt.trans (ht ▸ dvd_mul_left t (x+1))

  have hgeom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ))^i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [ro.neg_pow] at g
    have eqn : (x : ℤ)^r+1 = (x+1)*t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ)+1 ≠ 0 by positivity)
    linarith only [g,eqn,mul_comm (t : ℤ) (x+1), mul_neg (∑ i ∈ Finset.range r, (-(x : ℤ))^i) ((x:ℤ)+1),
      show -(x:ℤ)-1 = -((x:ℤ)+1) by ring]
  have hne : -(x : ZMod q) ≠ 1 := by
    intro h
    have g := congrArg (Int.castRingHom (ZMod q)) hgeom
    simp [h] at g
    exact qr ((Nat.prime_dvd_prime_iff_eq qp rp).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans qt0)))
  have hpow := (ZMod.natCast_eq_zero_iff _ q).mpr qbig
  push_cast at hpow
  have hp1 : (-(x : ZMod q)) ^ r = 1 := by rw [ro.neg_pow]; linear_combination -hpow
  have ord : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hx0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow rp.ne_zero] at hp1
  have rd : r ∣ q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have q2 : q ≠ 2 := by
    rintro rfl
    exact rp.not_dvd_one rd
  refine ⟨q,qp,qres,qbig, (Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩) rd, ?_, ord⟩
  intro bad
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at hc
  exact hne (by linear_combination -hc)


theorem all_layers {p q e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 2 ≤ q)
    (he : 0 < e) (seed : p ∣ q^e+1) (pr : p%3=2) (qr : q%3=1) :
    ∀ j < padicValNat p e, ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r ∣ q^e+1 ∧
      orderOf (-((q^(e / p^padicValNat p e) : ℕ) : ZMod r)) = p^(j+1) ∧
      2^(padicValNat 2 e + 1) * p^(j+1) ∣ r-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := padicValNat p e
  let b := e / p^k
  have hde : p^k ∣ e := pow_padicValNat_dvd
  have hex : e = b*p^k := (Nat.div_mul_cancel hde).symm
  have hb0 : b ≠ 0 := fun h => (by simpa [h] using hex : e = 0) |>.not_gt he
  have hodd := hp.odd_of_ne_two (by omega)
  intro j hj
  change j < k at hj
  let x := (q^b)^(p^j)
  let rem := k-(j+1)
  have ex : q^e = (x^p)^(p^rem) := by
    have hsplit : j+1+rem = k := by dsimp [rem]; omega
    rw [hex, ← hsplit, pow_add p (j+1) rem, pow_succ p j]
    simp only [x, ← pow_mul, Nat.mul_assoc]
  have dx : p ∣ x+1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    rw [ex] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hz ⊢
    simpa only [ZMod.pow_card_pow, ZMod.pow_card] using hz
  have hx : 2 ≤ x := hq.trans ((Nat.le_self_pow hb0 _).trans (Nat.le_self_pow (pow_ne_zero _ hp.ne_zero) _))

  have xc : x%3=1 := by
    dsimp only [x]
    rw [Nat.pow_mod (q^b) (p^j) 3, Nat.pow_mod q b 3, qr, one_pow]
    norm_num
  obtain ⟨r,hr,rc,hit,twop,_,ord⟩ := new_prime hp hp5 hx dx pr xc
  let : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 2-1) twop
    omega
  have full : r ∣ q^e+1 := by
    rw [ex]
    exact hit.trans (by simpa using (hodd.pow (n := rem)).nat_add_dvd_pow_add_pow (x^p) 1)
  have bridge : (-((q^b : ℕ) : ZMod r))^(p^j) = -(x : ZMod r) := by
    rw [(hodd.pow (n := j)).neg_pow]
    simp [x]
  have rk : orderOf (-((q^b : ℕ) : ZMod r)) = p^(j+1) := by
    apply orderOf_eq_prime_pow
    · rw [bridge]
      intro H
      rw [H, orderOf_one] at ord
      omega
    · rw [pow_succ, pow_mul, bridge, ← ord, pow_orderOf_eq_one]
  have nz : -((q^b : ℕ) : ZMod r) ≠ 0 := by
    intro H
    have hz := pow_orderOf_eq_one (-((q^b : ℕ) : ZMod r))
    rw [rk, H, zero_pow (pow_ne_zero _ hp.ne_zero)] at hz
    exact zero_ne_one hz
  have oddpart : p^(j+1) ∣ r-1 := rk ▸ ZMod.orderOf_dvd_card_sub_one nz
  have binary : 2^(padicValNat 2 e+1) ∣ r-1 := by
    obtain ⟨u,hu⟩ := (pow_padicValNat_dvd : 2^(padicValNat 2 e) ∣ e)
    have h : r ∣ (q^u) ^ (2^padicValNat 2 e)+1 := by
      rwa [← pow_mul, Nat.mul_comm u, ← hu]
    obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 h
    exact ⟨v, by rw [hv, Nat.add_sub_cancel, Nat.mul_comm]⟩
  exact ⟨r,hr,rc,full,rk,(((Nat.coprime_two_left.mpr hodd).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd binary oddpart⟩


theorem count_layers {p q e t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 2 ≤ q)
    (he : 0 < e) (seed : p ∣ q^e+1) (pr : p%3=2) (qr : q%3=1) :
    padicValNat p e - t ≤ ((q^e+1).primeFactors.filter (fun r => r%3=2 ∧
      2^(padicValNat 2 e+1)*p^(t+1) ∣ r-1)).card := by
  classical
  let k := padicValNat p e
  have h := all_layers hp hp5 hq he seed pr qr
  let f (i : ℕ) := if hi : i+t < k then (h (i+t) hi).choose else 0
  have spec (i : ℕ) (hi : i < k-t) :
      (f i).Prime ∧ f i % 3 = 2 ∧ f i ∣ q^e+1 ∧
      orderOf (-((q^(e/p^k) : ℕ) : ZMod (f i))) = p^(i+t+1) ∧
      2^(padicValNat 2 e+1)*p^(i+t+1) ∣ f i-1 := by
    have hik : i+t<k := by omega
    rw [show f i = (h (i+t) hik).choose by exact dif_pos hik]
    exact (h (i+t) hik).choose_spec
  change k-t ≤ _
  rw [← Finset.card_range (k-t)]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hp1,rc,hd,_,cong⟩ := spec i (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp1,hd,by positivity⟩,rc,
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega : t+1 ≤ i+t+1))).trans cong⟩
  · intro i hi j hj fij
    have oi := (spec i (Finset.mem_range.mp hi)).2.2.2.1
    rw [fij] at oi
    have op := Nat.pow_right_injective hp.two_le (oi.symm.trans (spec j (Finset.mem_range.mp hj)).2.2.2.1)
    omega

private theorem card_cap {S : Finset ℕ} (h : 65537 ∈ S)
    (hf : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    S.card ≤ 121 := by
  let f (z : ℕ) := (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))
  have hden {z : ℕ} (hz : z ∈ S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast (hf z hz).2
    linarith
  have hle {z : ℕ} (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    apply (le_div_iff₀ (hden hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hrest : 1 ≤ ∏ z ∈ S.erase 65537, f z :=
    Finset.one_le_prod (fun _ hz => hle (Finset.mem_of_mem_erase hz))
  change (∏ z ∈ S, f z) ≤ _ at hp
  rw [← Finset.mul_prod_erase _ _ h] at hp
  have h1 : f 65537 ≤ 2101/2097 := (le_mul_of_one_le_right (by linarith [hle h]) hrest).trans hp
  have hh := (div_le_iff₀ (hden h)).mp h1
  norm_num at hh
  by_contra! hh'
  have hh'' : (122 : ℚ) ≤ S.card := by exact_mod_cast hh'
  linarith

private theorem odd_component_dvd {n b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hb, hbn, hn.2.ne'⟩
  have hprod : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp hprod).resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)

/-- Every level at height at least t+1 gives a different repeated seed prime in the specified residue classes. -/
theorem budget65537 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 16 ≤ padicValNat 2 n) (hres : padicValNat 2 n % 32 = 16)
    (hsimple : ∀ p∈n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1) (t : ℕ) :
    padicValNat 65537 (padicValNat 2 n) - t ≤
      (S.filter fun r => r ≠ 65537 ∧ r%3=2 ∧ r ∣ 2^(padicValNat 2 n)+1 ∧
        32 * 65537^(t+1) ∣ r-1).card := by
  let a := padicValNat 2 n
  let e := a / 16
  have ap : 16 ≤ a := ha
  have res : a%32=16 := hres
  have ep : 0 < e := by dsimp [e]; omega
  have aeq : a = 16 * e := by dsimp [e]; omega
  have eo : Odd e := by refine ⟨a/32,?_⟩; dsimp [e]; omega
  have prime : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨prime⟩
  have va : padicValNat 65537 a = padicValNat 65537 e := by
    rw [aeq,padicValNat.mul (by decide) ep.ne',show padicValNat 65537 16 = 0 by decide +kernel,
      zero_add]
  have peq : 65536^e = 2^a := by rw [show (65536:ℕ)=2^16 by decide,←pow_mul,←aeq]
  have seed : 65537 ∣ 65536^e+1 := by
    have h := eo.nat_add_dvd_pow_add_pow 65536 1
    simpa using h
  have tower := count_layers (t:=t) prime (by decide) (by decide : 2 ≤ 65536) ep seed (by decide) (by decide)
  change padicValNat 65537 a - t ≤ (S.filter _).card
  rw [va]
  apply tower.trans (Finset.card_le_card ?_)
  intro r hr
  obtain ⟨rf,rc,rmod⟩ := Finset.mem_filter.mp hr
  obtain ⟨rp,div,_⟩ := Nat.mem_primeFactors.mp rf
  have hdiv : r∣2^a+1 := peq ▸ div
  have rbig : 65537 < r := by
    have rd : 65537^(t+1) ∣ r-1 := (dvd_mul_left _ _).trans rmod
    have u := Nat.le_of_dvd (by have := rp.two_le; omega : 0<r-1)
      ((dvd_pow_self 65537 (Nat.succ_ne_zero t)).trans rd)
    omega

  have ht : 2∣n := Nat.dvd_of_factorization_pos (p:=2) (by
    rw [Nat.factorization_def n Nat.prime_two]; omega)
  have rn := odd_component_dvd hn Nat.prime_two ht rp (by omega)
    (by rwa [Nat.factorization_def n Nat.prime_two])
  have member : r∈S := by
    by_contra hh
    have e1 := hsimple r (Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩) (by omega) (by omega) (by omega) hh
    omega
  have rd : 65537^(t+1) ∣ r-1 := (dvd_mul_left _ _).trans rmod
  have bit : 32∣r-1 := by
    have eq : (2^e)^(2^4) = (2:ℕ)^a := by
      rw [← pow_mul, show (2:ℕ)^4=16 by decide, Nat.mul_comm e 16, ← aeq]
    have d : r ∣ (2^e)^(2^4)+1 := eq ▸ hdiv
    obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt rp (by omega) d
    exact ⟨v,by rw [hv,Nat.add_sub_cancel]; omega⟩
  exact Finset.mem_filter.mpr ⟨member,by omega,rc,hdiv,
    ((by decide : Nat.Coprime 32 65537).pow_right _).mul_dvd_of_dvd_of_dvd bit rd⟩

/-- There are at most 120 noninitial layers under the 65537 weight bound. -/
theorem cap65537 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hf : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (ha : 16 ≤ padicValNat 2 n) (hres : padicValNat 2 n % 32 = 16) (hs : 65537∈S)
    (hsimple : ∀ p∈n.primeFactors, p≠2 → p≠3 → p≠5 → p∉S → p%3=1) :
    padicValNat 65537 (padicValNat 2 n) ≤ 120 := by
  have b := budget65537 hn ha hres hsimple 0
  have sub : (S.filter fun r => r ≠ 65537 ∧ r%3=2 ∧ r ∣ 2^(padicValNat 2 n)+1 ∧
      32*65537^(0+1) ∣ r-1) ⊆ S.erase 65537 := by
    intro r hr
    obtain ⟨mem,ne,_⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨ne,mem⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hs] at count
  have := card_cap hs hf hp
  omega

end FermatRepeat

namespace DualSupply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2 (small_not_sq simple_fact dup_layer)
theorem binary_cap {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hf : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (weight : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (d5 : 5∣n) (res : padicValNat 2 n%32=16) (mem : 65537∈S) :
    padicValNat 65537 (padicValNat 2 n)≤120 := by
  apply FermatRepeat.cap65537 hn hf weight (by omega) res mem
  intro p hp ne2 ne3 ne5 outside
  have pr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have no : ¬p^2∣n := fun h => outside ((hs p).mpr ⟨pr,ne2,h⟩)
  have pv := simple_fact hn.2.ne' pr dv no
  have other : ¬3∣p := fun h => ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h).symm
  by_contra bad
  have three : 3∣p^1+1 := by rw [pow_one]; omega
  have v := dup_layer hn hs hf Nat.prime_three (by decide) (by decide)
    Nat.prime_five d5 (small_not_sq hs hf Nat.prime_five (by decide) (by decide))
    (by decide) pr ne5 dv three
  rw [pv] at v
  exact v (by decide)
end DualSupply

namespace DualSupply
theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]


theorem valuation_one {r m : ℕ} (rp : r.Prime) (nz : m≠0) (one : r∣m) (two : ¬r^2∣m) :
    padicValNat r m=1 := by
  rw [←Nat.factorization_def m rp]
  have lo := (rp.pow_dvd_iff_le_factorization nz).mp (show r^1∣m by simpa using one)
  have hi : ¬ (2 ≤ m.factorization r) := fun h => two ((rp.pow_dvd_iff_le_factorization nz).mpr h)
  omega

theorem lift {r b m e : ℕ} (rp : r.Prime) (ro : r≠2) (base : r∣b^m+1)
    (exactly : ¬r^2∣b^m+1) (cop : ¬r∣m) (em : m∣e) (odd : Odd (e/m)) :
    padicValNat r (1+b^e)=1+padicValNat r e := by
  let : Fact r.Prime := ⟨rp⟩
  have mp : m≠0 := by rintro rfl; exact cop (dvd_zero _)
  have up : e/m≠0 := odd.pos.ne'
  have eu : e=m*(e/m) := (Nat.mul_div_cancel' em).symm
  have non : ¬r∣b^m := fun h => rp.not_dvd_one ((Nat.dvd_add_right h).mp base)
  have v := padicValNat.pow_add_pow (rp.odd_of_ne_two ro) base non odd
  rw [one_pow,valuation_one rp (by omega) base exactly] at v
  have ex := padicValNat.mul (p:=r) mp up
  rw [padicValNat.eq_zero_of_not_dvd cop,zero_add,←eu] at ex
  calc
    _ = padicValNat r ((b^m)^(e/m)+1) := by rw [←pow_mul,←eu,Nat.add_comm]
    _ = _ := by rw [v,ex]

theorem transfer_upper {r b j f : ℕ} (rp : r.Prime) (r2 : r≠2)
    (base : r∣b^(2^j)+1) (exactly : ¬r^2∣b^(2^j)+1) :
    padicValNat r (1+b^f) ≤ 1+padicValNat r f := by
  by_cases hd : r∣1+b^f
  · let : Fact r.Prime := ⟨rp⟩
    have negb : (b:ZMod r)^(2^j) = -1 := by
      have h := (ZMod.natCast_eq_zero_iff ..).mpr base
      push_cast at h
      linear_combination h
    have negf : (b:ZMod r)^f = -1 := by
      have h := (ZMod.natCast_eq_zero_iff ..).mpr hd
      push_cast at h
      linear_combination h
    have non : (-1:ZMod r)≠1 := by
      intro eq
      have hz : ((2:ℕ):ZMod r)=0 := by push_cast; linear_combination -eq
      exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp hz))
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ord : orderOf (b:ZMod r)=2^(j+1) := by
      apply orderOf_eq_prime_pow (negb ▸ non)
      rw [pow_succ,pow_mul,negb]; ring
    have dd : 2^(j+1)∣f*2 := by
      rw [←ord]
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul,negf]; ring
    rw [pow_succ] at dd
    have div : 2^j∣f := (Nat.mul_dvd_mul_iff_right (by decide : 0<2)).mp dd
    have odd : Odd (f/(2^j)) := by
      by_contra h
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
      have fe := Nat.mul_div_cancel' div
      rw [hk] at fe
      rw [←fe,pow_mul,negb,Even.neg_one_pow ⟨k,rfl⟩] at negf
      exact non negf.symm
    exact (lift rp r2 base exactly (fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      (rp.dvd_of_dvd_pow d))) div odd).le
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

theorem absent_binary_Q {a : ℕ} (res : a%32=16) : ¬4365089∣1+2^a := by
  intro hd
  have h := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h
  have neg : (2:ZMod 4365089)^a = -1 := by linear_combination h
  have cert : (2:ZMod 4365089)^(16*136409)=1 := power_cert (k:=22) (v:=1) (by decide) (by decide)
  have ae : a=16*(a/16) := by omega
  have v : ((2:ZMod 4365089)^a)^136409=1 := calc
    _ = (2:ZMod 4365089)^(a*136409) := (pow_mul _ a 136409).symm
    _ = (2:ZMod 4365089)^((16*136409)*(a/16)) := congrArg (fun t : ℕ => (2:ZMod 4365089)^t) (by omega)
    _ = ((2:ZMod 4365089)^(16*136409))^(a/16) := pow_mul _ (16*136409) (a/16)
    _ = 1 := by rw [cert,one_pow]
  rw [neg,(show Odd 136409 by decide).neg_one_pow] at v
  exact (by decide : (-1:ZMod 4365089)≠1) v
end DualSupply

namespace DualSupply
theorem twice_val {p m : ℕ} (pr : p.Prime) (mn : 0 < m) : 2*padicValNat p m ≤ m := by
  let k := padicValNat p m
  have low : 2*k≤2^k := by
    cases k with
    | zero => decide
    | succ t => rw [pow_succ]; have := t.lt_two_pow_self; omega
  refine low.trans ((Nat.pow_le_pow_left pr.two_le _).trans (Nat.le_of_dvd mn ?_))
  exact (padicValNat_dvd_iff_le_of_ne_one pr.ne_one mn.ne').mpr (le_refl _)

theorem supply_bound {e f X Y : ℕ} (pe : 0<e) (pf : 4≤f) (e16 : 16∣e)
    (eup : e ≤ X+122+padicValNat 65537 f) (fe : f=Y+1+padicValNat 4365089 e) :
    3≤Y ∨ 69841302≤X := by
  by_contra! h
  obtain ⟨ys,xs⟩ := h
  have pr : Nat.Prime 4365089 := by norm_num
  have pp : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 4365089) := ⟨pr⟩
  have not0 : padicValNat 4365089 e≠0 := by omega
  have ndiv := (dvd_iff_padicValNat_ne_zero (p:=4365089) pe.ne').mpr not0
  have both : 16*4365089∣e := (show Nat.Coprime 16 4365089 by decide).mul_dvd_of_dvd_of_dvd e16 ndiv
  have large := Nat.le_of_dvd pe both
  have vp := twice_val pp (show 0<f by omega)
  have vq := twice_val pr pe
  have small : e<4365089^2 := by omega
  have one : padicValNat 4365089 e≤1 := by
    by_contra! gt
    have dd := (padicValNat_dvd_iff_le_of_ne_one pr.ne_one pe.ne').mpr (show 2≤padicValNat 4365089 e by omega)
    exact small.not_ge (Nat.le_of_dvd pe dd)
  have zero : padicValNat 65537 f=0 := padicValNat.eq_zero_of_not_dvd
    (fun d => (show f<65537 by omega).not_ge (Nat.le_of_dvd (by omega) d))
  omega
end DualSupply

namespace DualSupply
theorem sum_shift {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (r2 : r≠2) :
    (∑ b∈n.primeFactors, padicValNat r (1+b^n.factorization b))=n.factorization r := by
  simp only [← Nat.factorization_def _ rp]
  have h := congrArg (fun m : ℕ => m.factorization r) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ b∈n.primeFactors, (1+b^n.factorization b)).factorization r=(2*n).factorization r at h
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_eq_of_ne r2,zero_add] at h
  exact h

theorem split_rows (P : Finset ℕ) (two : 2∈P) (x : 65537∈P) (y : 4365089∈P) (w : ℕ → ℕ) :
    (∑ b∈P,w b) = (∑ b∈((P.erase 2).erase 65537).erase 4365089,w b)+w 4365089+w 65537+w 2 := by
  have px : 65537∈P.erase 2 := mem_erase.mpr ⟨by decide,x⟩
  have py : 4365089∈(P.erase 2).erase 65537 := mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,y⟩⟩
  rw [sum_erase_add _ _ py,sum_erase_add _ _ px,sum_erase_add _ _ two]

theorem outside_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (res : padicValNat 2 n%32=16)
    (cap : padicValNat 65537 (padicValNat 2 n)≤120) (er : n.factorization 65537%32=16)
    (qd : 4365089∣n) (f4 : 4∣n.factorization 4365089) :
    let D := ((n.primeFactors.erase 2).erase 65537).erase 4365089
    3≤∑ b∈D, padicValNat 4365089 (1+b^n.factorization b) ∨
      69841302≤∑ b∈D, padicValNat 65537 (1+b^n.factorization b) := by
  let a := n.factorization 2
  let e := n.factorization 65537
  let f := n.factorization 4365089
  let D := ((n.primeFactors.erase 2).erase 65537).erase 4365089
  let w (r b : ℕ) := padicValNat r (1+b^n.factorization b)
  have pp : Nat.Prime 65537 := by norm_num
  have qq : Nat.Prime 4365089 := by norm_num
  change e%32=16 at er
  rw [←Nat.factorization_def n Nat.prime_two] at res cap
  change a%32=16 at res
  change padicValNat 65537 a≤120 at cap
  have posA : 0<a := by omega
  have posE : 0<e := by omega
  have posF : 0<f := qq.factorization_pos_of_dvd hn.2.ne' qd
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos posA.ne',hn.2.ne'⟩
  have pm : 65537∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,Nat.dvd_of_factorization_pos posE.ne',hn.2.ne'⟩
  have qm : 4365089∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨qq,qd,hn.2.ne'⟩
  have ledger (r : ℕ) (rp : r.Prime) (r2 : r≠2) :
      n.factorization r=(∑ b∈D,w r b)+w r 4365089+w r 65537+w r 2 :=
    (sum_shift hn rp r2).symm.trans (split_rows _ two pm qm _)
  have self (r : ℕ) (rp : r.Prime) (v : 0<n.factorization r) : w r r=0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have rd := dvd_pow_self r v.ne'
    exact fun h => rp.not_dvd_one ((Nat.dvd_add_left rd).mp h)
  have binaryP : w 65537 2 = 1+padicValNat 65537 a := lift pp (by decide)
    (m:=16) (by decide) (by decide) (by decide) (by omega) (Nat.odd_iff.mpr (by omega))
  have binaryQ : w 4365089 2 = 0 := padicValNat.eq_zero_of_not_dvd (absent_binary_Q res)
  have toQ : w 4365089 65537 = 1+padicValNat 4365089 e := lift qq (by decide)
    (m:=16) (by decide) (by decide) (by decide) (by omega) (Nat.odd_iff.mpr (by omega))
  have toP : w 65537 4365089 ≤ 1+padicValNat 65537 f := by
    apply transfer_upper (j:=15) pp (by decide)
    · exact (ZMod.natCast_eq_zero_iff ..).mp (by
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        have h := power_cert (a:=4365089) (m:=65537) (e:=2^15) (k:=16) (v:=65536) (by decide) (by decide)
        rw [h]; decide)
    · intro h
      have z := (ZMod.natCast_eq_zero_iff ..).mpr h
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at z
      have cert := power_cert (a:=4365089) (m:=65537^2) (e:=2^15) (k:=16) (v:=3028595843) (by decide) (by decide)
      rw [cert] at z
      exact (by decide : (↑(3028595843:ℕ):ZMod (65537^2))+1≠0) z
  have eqP := ledger 65537 pp (by decide)
  have eqQ := ledger 4365089 qq (by decide)
  rw [self 65537 pp posE,binaryP] at eqP
  rw [self 4365089 qq posF,binaryQ,toQ] at eqQ
  change 4∣f at f4
  apply supply_bound posE (Nat.le_of_dvd posF f4) (show 16∣e by omega)
  · change e≤(∑ b∈D,w 65537 b)+122+padicValNat 65537 f
    change e=_ at eqP
    omega
  · change f=(∑ b∈D,w 4365089 b)+1+padicValNat 4365089 e
    change f=_ at eqQ
    omega
end DualSupply

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let v := n.factorization
    let e := v 65537
    let f := v 4365089
    let D := ((n.primeFactors.erase 2).erase 65537).erase 4365089
    ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    a % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ a) →
    65537 ∈ S → 16 ∣ e →
    e % 64 ≠ 32 → e % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ a) →
    e % 32 = 16 →
    2 ∣ f → 4365089 ^ 2 ∣ n → f % 16 ≠ 8 → f % 32 ≠ 16 →
    f % 64 ≠ 32 → f % 256 ≠ 128 → f % 1024 ≠ 512 →
    f % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      e % (2 * (16 * u)) ≠ 16 * u) →
    4 ∣ f →
    3 ≤ (∑ b∈D, padicValNat 4365089 (1+b^(v b))) → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let v := n.factorization
    let e := v 65537
    let f := v 4365089
    let D := ((n.primeFactors.erase 2).erase 65537).erase 4365089
    ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (v z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    a % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ a) →
    65537 ∈ S → 16 ∣ e →
    e % 64 ≠ 32 → e % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ a) →
    e % 32 = 16 →
    2 ∣ f → 4365089 ^ 2 ∣ n → f % 16 ≠ 8 → f % 32 ≠ 16 →
    f % 64 ≠ 32 → f % 256 ≠ 128 → f % 1024 ≠ 512 →
    f % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      e % (2 * (16 * u)) ≠ 16 * u) →
    4 ∣ f →
    69841302 ≤ (∑ b∈D, padicValNat 65537 (1+b^(v b))) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1.H2 := by
  rintro ⟨A,forQ⟩ ⟨B,forP⟩
  refine ⟨max A B,?_⟩
  intro n hn odd S hs hf wt a4 d3 d5 d7 d19 extension a16 m64 d31 small d223
      d607 d3967 a80 w5 floor d8191 s8191 am ax pS e16 e64 e128 ad em f2 qsq f16 f32 f64 f256 f1024 f4096 eu f4
  have cap := DualSupply.binary_cap hn hs hf wt d5 am pS
  have qd : 4365089∣n := (dvd_pow_self 4365089 (by decide : 2≠0)).trans qsq
  have outside := DualSupply.outside_supply hn am cap em qd f4
  obtain q|p := outside
  · exact (forQ n hn odd S hs hf wt a4 d3 d5 d7 d19 extension a16 m64 d31 small d223
      d607 d3967 a80 w5 floor d8191 s8191 am ax pS e16 e64 e128 ad em f2 qsq f16 f32 f64 f256 f1024 f4096 eu f4 q).trans (le_max_left _ _)
  · exact (forP n hn odd S hs hf wt a4 d3 d5 d7 d19 extension a16 m64 d31 small d223
      d607 d3967 a80 w5 floor d8191 s8191 am ax pS e16 e64 e128 ad em f2 qsq f16 f32 f64 f256 f1024 f4096 eu f4 p).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H2_R1
