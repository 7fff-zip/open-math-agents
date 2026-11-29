import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

/-! Assign each base to a primitive prime divisor of its shift. A recipient
with more than J assigned bases absorbs at least J+1 factors in the
unitary divisor product. At such a recipient, group the bases by their
exponents. Within each group all cyclotomic values are supported on E
together with the largest prime divisor of the common index. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1
open Finset Polynomial
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (root_of_factor double_cyclo_dvd cyclo_order indexedSupport)

/-- Count bases at one exponent. All values of the same cyclotomic polynomial
have their prime divisors in one set T, including the possible index prime. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ e : ℕ, (∃ q ∈ e.primeFactors, M + 2 < q) →
    ∀ T W : Finset ℕ, T.card ≤ s →
    (∀ p ∈ W, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = e ∧
      (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆ T) →
    W.card ≤ B

/-- Count realized divisors of r-1 at a single recipient with a large
valuation. Each divisor is counted once, regardless of how many bases
realize its order. Only the primes outside the index must lie in E. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime → r ≠ 2 → r^(J+1) ∣ n →
    ∀ D : Finset ℕ, (∀ e ∈ D, 2*e ∣ r-1 ∧ (∃ q ∈ e.primeFactors, M+2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = e ∧
        orderOf (p : ZMod r) = 2*e ∧
        (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆
          E ∪ (2*e).primeFactors) → D.card ≤ K

-- The odd-base primitive divisor proof is adapted from @jaredsaintaubin
-- in the sibling reduction R4. Its order and divisibility lemmas are
-- already in the imported parent.
lemma odd_factor {z d : ℕ} (hz : 3 ≤ z) (hzodd : Odd z) (hd : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs := by
  let v := (eval (z : ℤ) (cyclotomic (2*d) ℤ)).natAbs
  have hv : 2 < v := by
    have h := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := z) (by omega) (by omega)
    dsimp [v]
    omega
  by_cases ht : 2 ∣ v
  · have evenD : Even d := by
      by_contra h
      have ho : Odd d := Nat.not_even_iff_odd.mp h
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd.ne'
      have hr2 : r ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hrd))
      have hnot {q : ℕ} (hq : q.Prime) (k : ℕ) : q^k ≠ 2*d := by
        intro he
        have h2 : 2 ∣ q^k := he ▸ dvd_mul_right 2 d
        have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)
        have hdr : r ∣ q^k := he ▸ hrd.mul_left 2
        have hqr := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdr)
        omega
      have hroot := root_of_factor Nat.prime_two ht
      have hz1 : (z : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact Nat.odd_iff.mp hzodd
      rw [hz1, IsRoot.def,eval_one_cyclotomic_not_prime_pow hnot] at hroot
      exact one_ne_zero hroot
    obtain ⟨k,hk⟩ := evenD
    have he : z^d % 4 = 1 := by
      have hz2 : z^2 %4=1 := by obtain ⟨j,hj⟩ := hzodd; rw [hj]; ring_nf; omega
      rw [hk, ← two_mul, pow_mul,Nat.pow_mod,hz2,one_pow]; decide
    have hno : ¬4 ∣ v := fun he' => by
      have h4 := he'.trans (double_cyclo_dvd (d := d) (z := z) (by omega) (by omega))
      omega
    obtain ⟨w,hw⟩ := ht
    obtain ⟨p,hp,hdw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
    have hdv : p ∣ v := hw ▸ hdw.mul_left 2
    refine ⟨p,hp,?_,hdv⟩
    rintro rfl
    exact hno (by omega)
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    exact ⟨p,hp,fun h => ht (h ▸ hp'), hp'⟩

lemma other_index_prime {z N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r≠p)
    (hN : N≠0) (hpz : ¬p∣z) (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) (hrN : r∣N) :
    r<p := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.dvd_ordCompl_of_dvd_not_dvd (p:=p) hrN
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  rw [← cyclo_order hp hN hd] at hv
  have hpm : orderOf (z : ZMod p) ∣ p-1 := ZMod.orderOf_dvd_card_sub_one
    (mt (CharP.cast_eq_zero_iff _ _ _).1 hpz)
  have le := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) (hv.trans hpm)
  omega

lemma exceptional_once {z N p : ℕ} (hz : 1<z) (hN : 0<N)
    (hp : p.Prime) (ho : Odd p) (hpN : p∣N)
    (hd : p∣(eval (z:ℤ) (cyclotomic N ℤ)).natAbs) :
    ((eval (z:ℤ) (cyclotomic N ℤ)).natAbs).factorization p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let k := N/p
  have keq : k*p=N := Nat.div_mul_cancel hpN
  have hk : 0<k := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
  have hklt : k<N := by rw [←keq]; exact lt_mul_of_one_lt_right hk hp.one_lt
  have hkdiv : k∣N := keq ▸ dvd_mul_right k p
  let x := z^k
  have hx : 1<x := one_lt_pow₀ hz hk.ne'
  have horder : orderOf (z:ZMod p) ∣ k := by
    rw [cyclo_order hp hN.ne' hd,← Nat.ordCompl_div_of_dvd hp hpN]
    exact Nat.ordCompl_dvd _ _
  have hxg : (x:ZMod p)=1 := by simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp horder)
  have hsub : p∣x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hx.le,Nat.cast_one,hxg,sub_self])
  have hxn : ¬ p∣x := fun h => by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact one_ne_zero (hxg ▸ this)
  have val := padicValNat.pow_sub_pow ho hx hsub hxn (n:=p) hp.ne_zero
  rw [one_pow,padicValNat_self] at val
  have D := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hkdiv,hklt⟩)
  have E := map_dvd (evalRingHom (z:ℤ)) D
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at E
  have ex1 : (z:ℤ)^k-1=((x-1:ℕ):ℤ) := by rw [Nat.cast_sub hx.le]; push_cast; rfl
  have ex2 : (z:ℤ)^N-1=((x^p-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ hx.le),Nat.cast_one,←keq,pow_mul]
    push_cast
    rfl
  rw [ex1,ex2] at E
  have dd := Int.natAbs_dvd_natAbs.mpr E
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at dd
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have vpos : V≠0 := by
    have le := sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) (by omega : 1<N) (by omega)
    change z-1<V at le; omega
  have xn : x^p-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hp.ne_zero)
  have g := (Nat.factorization_le_iff_dvd (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) vpos) xn).mpr dd p
  rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) vpos,Finsupp.add_apply] at g
  rw [Nat.factorization_def _ hp,Nat.factorization_def (x^p-1) hp,val] at g
  change V.factorization p ≤ 1
  omega

/-- Bang's primitive-divisor theorem in the odd-base, even-index range required here. -/
lemma primitive_odd_shift {z e : ℕ} (hz : 3≤z) (ho : Odd z) (he : 2≤e) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣z^e+1 ∧ orderOf (z : ZMod p)=2*e := by
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by dsimp [N]; omega
  have hD : V∣z^e+1 := double_cyclo_dvd (by omega) (by omega)
  have nz (p : ℕ) (hp : p.Prime) (hd : p∣V) : ¬p∣z := by
    intro hpz
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpz (by omega : e≠0))).mpr (hd.trans hD))
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have hp2 : p≠2 := fun eq => hpN (eq ▸ dvd_mul_right 2 e)
    have o := cyclo_order hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp hp2 (hd.trans hD) o
  obtain ⟨r,hr,hr2,hrd⟩ := odd_factor hz ho (by omega : 1<e)
  have rV : r∣V := hrd
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero (nz _ hp hpV) hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero (nz _ hr rV) rV (all p hp hpV)
    omega
  have once := exceptional_once (by omega : 1<z) hN.le hr (hr.odd_of_ne_two hr2) rn rV
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have v0 : V≠0 := by omega
  have dv : V∣r := by
    rw [← Nat.factorization_le_iff_dvd v0 hr.ne_zero]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p∣V
      · rw [uniq p hp h,hr.factorization_self]; exact once
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have A : r ≤ 2^(r-1) := by have := (r-1).lt_two_pow_self; have := hr.pos; omega
  have B : 2^(r-1) ≤ (z-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) t).trans (Nat.pow_le_pow_left (by omega) _)
  have := Nat.le_of_dvd hr.pos dv
  omega

/-- A cyclotomic value can share only the largest prime divisor of its index
with that index. Thus one extra slot in the support suffices for every base
in a fixed-exponent fibre. -/
lemma support_insert_max {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (E : Finset ℕ) (cover : (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆
      E ∪ (2*e).primeFactors) (hidx : (2*e).primeFactors.Nonempty) :
    (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆
      insert ((2*e).primeFactors.max' hidx) E := by
  let t := (2*e).primeFactors.max' hidx
  have ht : t ∈ (2*e).primeFactors := max'_mem _ _
  intro r hr
  rcases mem_union.mp (cover hr) with good | idx
  · exact mem_insert_of_mem good
  · apply mem_insert.mpr
    left
    change r = t
    by_contra h
    obtain ⟨rp, rv, _⟩ := Nat.mem_primeFactors.mp hr
    have dvdShift := rv.trans (double_cyclo_dvd he hp.one_lt)
    have nz : ¬r ∣ p := fun d => rp.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_pow d he.ne')).mpr dvdShift)
    have smaller := other_index_prime rp (Nat.prime_of_mem_primeFactors ht) (Ne.symm h)
      (by positivity : 2*e ≠ 0) nz rv (Nat.dvd_of_mem_primeFactors ht)
    exact (not_lt_of_ge (le_max' _ r idx)) smaller

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H3 := by
  classical
  intro fixed orders J
  obtain ⟨L,B,hB⟩ := fixed (J+1)
  obtain ⟨M,K,hK⟩ := orders J
  refine ⟨max L M, J * (max J (K*B)), ?_⟩
  intro n hn four E P hE hP
  let e (p : ℕ) := n.factorization p
  have fac := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at fac
  have many (p : ℕ) (hp : p ∈ P) : 2 ≤ e p := by
    obtain ⟨pn,_,ne,_,_⟩ := hP p hp
    have pos := (Nat.prime_of_mem_primeFactors pn).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
    dsimp [e]
    omega
  have support (p : ℕ) (hp : p ∈ P) :
      (eval (p : ℤ) (cyclotomic (2*e p) ℤ)).natAbs.primeFactors ⊆ E ∪ (2*e p).primeFactors :=
    indexedSupport hn (hP p hp).1 (many p hp) E (hP p hp).2.2.2.2
  have find (p : ℕ) (hp : p ∈ P) : ∃ r ∈ E, r.Prime ∧ r ≠ 2 ∧
      r ∣ p^(e p)+1 ∧ orderOf (p : ZMod r) = 2*e p := by
    obtain ⟨pn,p2,_,_,cover⟩ := hP p hp
    have pr := Nat.prime_of_mem_primeFactors pn
    obtain ⟨r,rp,r2,d,o⟩ := primitive_odd_shift (by have := pr.two_le; omega)
      (pr.odd_of_ne_two p2) (many p hp)
    have dn := d.trans (show p^(e p)+1 ∣ 2*n by
      have h := dvd_prod_of_mem (fun x => 1+x^n.factorization x) pn
      rwa [fac,add_comm 1] at h)
    have rn := (rp.dvd_mul.mp dn).resolve_left
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
    exact ⟨r, cover r (Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩) r2 d o, rp,r2,d,o⟩
  choose! g gE gprime gne gd go using find
  have fibre (r : ℕ) (hr : r ∈ P.image g) :
      (P.filter (fun p => g p = r)).card ≤ max J (K*B) := by
    let F := P.filter (fun p => g p = r)
    obtain ⟨a,ha,gar⟩ := mem_image.mp hr
    have rp : r.Prime := gar ▸ gprime a ha
    have r2 : r ≠ 2 := gar ▸ gne a ha
    by_cases small : F.card ≤ J
    · exact small.trans (le_max_left ..)
    have sub : F ⊆ n.primeFactors := fun p hp => (hP p (mem_filter.mp hp).1).1
    have div : r^F.card ∣ ∏ p ∈ F, (1+p^(e p)) := by
      rw [←prod_const]
      apply prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨pp, gr⟩ := mem_filter.mp hp
      rw [add_comm 1, ←gr]
      exact gd p pp
    have big := div.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    change r^F.card ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) at big
    rw [fac] at big
    have deep : r^(J+1) ∣ n :=
      (pow_dvd_pow r (by omega : J+1 ≤ F.card)).trans
        ((((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left F.card).dvd_of_dvd_mul_left big)
    have nOrders : (F.image e).card ≤ K := by
      apply hK n hn four E hE r (gar ▸ gE a ha) rp r2 deep
      intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      obtain ⟨pp,gr⟩ := mem_filter.mp hp
      obtain ⟨pn,p2,_,⟨q,hq,hgt⟩,_⟩ := hP p pp
      have full : orderOf (p : ZMod r) = 2*e p := gr ▸ go p pp
      have shift : r ∣ p^(e p)+1 := gr ▸ gd p pp
      have : Fact r.Prime := ⟨rp⟩
      have nz : ¬r ∣ p := fun d => rp.not_dvd_one
        ((Nat.dvd_add_iff_right (dvd_pow d (by have := many p pp; omega : e p ≠ 0))).mpr shift)
      refine ⟨?_, ⟨q,hq,by omega⟩, p,pn,p2,rfl,full,support p pp⟩
      rw [←full]
      exact ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 nz)
    have nBases (k : ℕ) (hk : k ∈ F.image e) :
        (F.filter (fun p => e p = k)).card ≤ B := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      have ap := (mem_filter.mp ha).1
      obtain ⟨q,hq,hgt⟩ := (hP a ap).2.2.2.1
      have pos : 0 < e a := by have := many a ap; omega
      have hi : (2*e a).primeFactors.Nonempty :=
        ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right _ _,by positivity⟩⟩
      apply hB n hn four (e a) ⟨q,hq,by omega⟩ (insert ((2*e a).primeFactors.max' hi) E)
      · exact (card_insert_le ..).trans (by omega)
      · intro p hp
        obtain ⟨pf,eq⟩ := mem_filter.mp hp
        have pp := (mem_filter.mp pf).1
        have pn := (hP p pp).1
        refine ⟨pn,(hP p pp).2.1,eq,?_⟩
        apply support_insert_max (Nat.prime_of_mem_primeFactors pn) pos E _ hi
        simpa only [←eq] using support p pp
    calc F.card = ∑ k ∈ F.image e, (F.filter (fun p => e p = k)).card := card_eq_sum_card_image e F
         _ ≤ ∑ _k ∈ F.image e, B := sum_le_sum nBases
         _ = (F.image e).card * B := by simp
         _ ≤ K*B := Nat.mul_le_mul_right _ nOrders
         _ ≤ _ := le_max_right ..
  have subE : P.image g ⊆ E := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact gE a ha
  calc P.card = ∑ r ∈ P.image g, (P.filter (fun p => g p = r)).card := card_eq_sum_card_image g P
       _ ≤ ∑ _r ∈ P.image g, max J (K*B) := sum_le_sum fibre
       _ = (P.image g).card * max J (K*B) := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card subE).trans hE)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1
