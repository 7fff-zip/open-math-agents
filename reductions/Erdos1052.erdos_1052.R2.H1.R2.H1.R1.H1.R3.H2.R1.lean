import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3

/-!
For a supplier q with exponent e, a prime p dividing e gives a tower of
distinct divisors of q^e+1. At every height t, at least v_p(e)-t odd prime
factors of n have predecessor divisible by 2^(v_2(e)+1) p^(t+1).
When p does not divide e, the half-order modulo p is already the least
positive exponent producing minus one modulo its square.

The individual new-prime argument is adapted from @Pixelstorm44 via
@Rexarrior (d0f6a48d0f). The prime-level half-order argument is from
@proxical (2f3ebe24e1).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R1



theorem new_prime {r x : ℕ} (rp : r.Prime) (hfive : 5 ≤ r) (htwo : 2 ≤ x)
    (hd : r ∣ x+1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^r+1 ∧ 2*r ∣ q-1 ∧ ¬ q ∣ x+1 ∧ orderOf (-(x : ZMod q)) = r := by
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
  obtain ⟨q, qp, qs⟩ := Nat.exists_prime_and_dvd sgt.ne'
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
  refine ⟨q,qp,qbig, (Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩) rd, ?_, ord⟩
  intro bad
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  push_cast at hc
  exact hne (by linear_combination -hc)


theorem all_layers {p q e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 2 ≤ q)
    (he : 0 < e) (seed : p ∣ q^e+1) :
    ∀ j < padicValNat p e, ∃ r : ℕ, r.Prime ∧ r ∣ q^e+1 ∧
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
  obtain ⟨r,hr,hit,twop,_,ord⟩ := new_prime hp hp5 hx dx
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
  exact ⟨r,hr,full,rk,(((Nat.coprime_two_left.mpr hodd).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd binary oddpart⟩


theorem count_layers {p q e t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : 2 ≤ q)
    (he : 0 < e) (seed : p ∣ q^e+1) :
    padicValNat p e - t ≤ ((q^e+1).primeFactors.filter (fun r =>
      2^(padicValNat 2 e+1)*p^(t+1) ∣ r-1)).card := by
  classical
  let k := padicValNat p e
  have h := all_layers hp hp5 hq he seed
  let f (i : ℕ) := if hi : i+t < k then (h (i+t) hi).choose else 0
  have spec (i : ℕ) (hi : i < k-t) :
      (f i).Prime ∧ f i ∣ q^e+1 ∧
      orderOf (-((q^(e/p^k) : ℕ) : ZMod (f i))) = p^(i+t+1) ∧
      2^(padicValNat 2 e+1)*p^(i+t+1) ∣ f i-1 := by
    have hik : i+t<k := by omega
    rw [show f i = (h (i+t) hik).choose by exact dif_pos hik]
    exact (h (i+t) hik).choose_spec
  change k-t ≤ _
  rw [← Finset.card_range (k-t)]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨pr,hd,_,cong⟩ := spec i (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hd,by positivity⟩,
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega : t+1 ≤ i+t+1))).trans cong⟩
  · intro i hi j hj fij
    have oi := (spec i (Finset.mem_range.mp hi)).2.2.1
    rw [fij] at oi
    have op := Nat.pow_right_injective hp.two_le (oi.symm.trans (spec j (Finset.mem_range.mp hj)).2.2.1)
    omega




lemma half_order {b e q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (he : 0 < e)
    (hd : q ∣ b ^ e + 1) :
    ∃ k : ℕ, 0 < k ∧ k ∣ e ∧ Odd (e / k) ∧
      orderOf (b : ZMod q) = 2 * k ∧ 2 * k ∣ q - 1 ∧ q ∣ b ^ k + 1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := b
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (b : ZMod q) ^ e = -1
    linear_combination h
  have nx : x ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  let k := Nat.gcd (orderOf x) e
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ he
  have kde : k ∣ e := Nat.gcd_dvd_right _ _
  have kdo : k ∣ orderOf x := Nat.gcd_dvd_left _ _
  have quotient : orderOf x / k = 2 := by
    rw [show orderOf x / k = orderOf (x ^ e) from (orderOf_pow' x he.ne').symm]
    exact (CharP.orderOf_eq_two_iff q q2).mpr hneg
  have ord : orderOf x = 2 * k := by
    calc
      _ = orderOf x / k * k := (Nat.div_mul_cancel kdo).symm
      _ = _ := by rw [quotient]
  have lower : x ^ k = -1 := (CharP.orderOf_eq_two_iff q q2).mp
    ((orderOf_pow_of_dvd hk.ne' kdo).trans quotient)
  have hodd : Odd (e / k) := by
    have h := hneg
    rw [← Nat.mul_div_cancel' kde, pow_mul, lower] at h
    have : (-1 : ZMod q) ≠ 1 := by
      let : Fact (2 < q) := ⟨lt_of_le_of_ne qp.two_le (Ne.symm q2)⟩
      exact ZMod.neg_one_ne_one
    exact (neg_one_pow_eq_neg_one_iff_odd this).mp h
  refine ⟨k, hk, kde, hodd, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nx, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x ^ k + 1 = 0
  rw [lower, neg_add_cancel]

/-- Exact half-order at both levels, and the first positive exponent giving minus one. -/
theorem square_half_order {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : e ≠ 0)
    (hpe : ¬ p ∣ e) (hs : p^2 ∣ 1+q^e) :
    let d := orderOf (q : ZMod p) / 2
    0 < d ∧ orderOf (q : ZMod (p^2)) = orderOf (q : ZMod p) ∧
    d ∣ e ∧ Odd (e/d) ∧ d ∣ (p-1)/2 ∧ p^2 ∣ 1+q^d ∧
    ∀ m : ℕ, 0 < m → p^2 ∣ 1+q^m → d ≤ m := by
  let : Fact p.Prime := ⟨hp⟩
  have pd : p ∣ p^2 := dvd_pow_self _ (by decide)
  obtain ⟨k,hk,hke,ho,ord,period,root⟩ := half_order hp hp2 (Nat.pos_of_ne_zero he)
    (show p ∣ q^e+1 by simpa only [Nat.add_comm] using pd.trans hs)
  have hnq : ¬p ∣ q^k := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp root)
  have hnt : ¬p ∣ e/k := fun hh => hpe (hh.trans (Nat.div_dvd_of_dvd hke))
  have lift := padicValNat.pow_add_pow (x:=q^k) (y:=1) (hp.odd_of_ne_two hp2) root hnq ho
  rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hke, padicValNat.eq_zero_of_not_dvd hnt, add_zero] at lift
  have low := (padicValNat_dvd_iff_le (by positivity : 1+q^e ≠ 0)).mp hs
  rw [Nat.add_comm 1, lift] at low
  have sq : p^2 ∣ q^k+1 := (padicValNat_dvd_iff_le (by positivity)).mpr low
  have sign : (q : ZMod (p^2))^k = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr sq
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have up : orderOf (q : ZMod (p^2)) ∣ 2*k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2, pow_mul, sign]
    norm_num
  let f := ZMod.castHom pd (ZMod p)
  have down : orderOf (q : ZMod p) ∣ orderOf (q : ZMod (p^2)) := by
    apply orderOf_dvd_of_pow_eq_one
    have h := congrArg f (pow_orderOf_eq_one (q : ZMod (p^2)))
    simpa only [map_pow, map_natCast, map_one] using h
  have same := Nat.dvd_antisymm (ord ▸ up) down
  dsimp only
  have half : orderOf (q : ZMod p) / 2 = k := by rw [ord, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
  rw [half]
  refine ⟨hk,same,hke,ho,?_,by simpa only [Nat.add_comm] using sq,?_⟩
  · obtain ⟨v,hv⟩ := period
    refine ⟨v, ?_⟩
    rw [hv,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · intro m hm hms
    obtain ⟨j,hj,hmj,_,hjord,_⟩ := half_order hp hp2 hm
      (show p ∣ q^m+1 by simpa only [Nat.add_comm] using pd.trans hms)
    have eq : k = j := by omega
    exact eq ▸ Nat.le_of_dvd hm hmj

/-- The exponent is divisible by p, and each height forces distinct larger prime divisors of n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)).card →
    ∀ p : ℕ, p.Prime → 5 ≤ p → p^2 ∣ n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    p ∣ e → p^2 ∣ 1+q^e →
    (∀ t : ℕ, padicValNat p e - t ≤
      (n.primeFactors.filter (fun r => r ∣ q^e+1 ∧
        2^(padicValNat 2 e+1) * p^(t+1) ∣ r-1)).card) → p ≤ A

/-- The least exponent giving minus one modulo p already gives minus one modulo its square. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)).card →
    ∀ p : ℕ, p.Prime → 5 ≤ p → p^2 ∣ n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let d := orderOf (q : ZMod p) / 2
    ¬ p ∣ e → 0 < d → d ∣ e → Odd (e/d) → d ∣ (p-1)/2 →
    orderOf (q : ZMod (p^2)) = orderOf (q : ZMod p) →
    p^2 ∣ 1+q^d → (∀ m : ℕ, 0 < m → p^2 ∣ 1+q^m → d ≤ m) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 4 (max A B), ?_⟩
  intro n hn hcard p hp hp2 q hq hsq _ _
  by_cases hfive : 5 ≤ p
  · have hqprime := Nat.prime_of_mem_primeFactors hq
    have epos := hqprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨hpos, balance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at balance
    have component : 1+q^n.factorization q ∣ 2*n := by
      rw [←balance]
      exact Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hq
    have pcoprime : p.Coprime 2 := Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)
    have psqn : p^2 ∣ n := (pcoprime.pow_left 2).dvd_of_dvd_mul_left (hsq.trans component)
    by_cases hpe : p ∣ n.factorization q
    · have seed := (show p ∣ p^2 from dvd_pow_self p (by decide)).trans hsq
      rw [Nat.add_comm 1] at seed
      refine (hA n hn hcard p hp hfive psqn q hq hpe hsq (fun t => ?_)).trans
        ((le_max_left A B).trans (le_max_right 4 _))
      apply (count_layers (t:=t) hp hfive hqprime.two_le epos seed).trans
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hpf,cong⟩ := Finset.mem_filter.mp hr
      have rpr := Nat.prime_of_mem_primeFactors hpf
      have rdiv := Nat.dvd_of_mem_primeFactors hpf
      have rne : r ≠ 2 := by
        rintro rfl
        have hd : 2 ∣ 2^(padicValNat 2 (n.factorization q)+1) * p^(t+1) :=
          dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        exact (by decide : ¬2 ∣ 2-1) (hd.trans cong)
      have cop := Nat.coprime_two_right.mpr (rpr.odd_of_ne_two rne)
      have rn := cop.dvd_of_dvd_mul_left (rdiv.trans (by simpa only [Nat.add_comm 1] using component))
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rpr,rn,hpos.ne'⟩,rdiv,cong⟩
    · obtain ⟨pos,ord,dvd,odd,period,minus,minimal⟩ := square_half_order hp hp2 epos.ne' hpe hsq
      exact (hB n hn hcard p hp hfive psqn q hq hpe pos dvd odd period ord minus minimal).trans
        ((le_max_right A B).trans (le_max_right 4 _))
  · exact (show p ≤ 4 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R1
