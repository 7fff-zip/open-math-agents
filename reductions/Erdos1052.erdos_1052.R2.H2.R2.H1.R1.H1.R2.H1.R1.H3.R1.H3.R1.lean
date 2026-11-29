import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-!
Three large odd-power factors cannot fit into the two marked primes.
A Sophie Germain factorization rules out twice an odd prime.
For the remaining odd-prime case the order of 2 identifies the first marked factor.
The three-factor argument follows the parent reduction by @strantalis.
The order argument uses the author's earlier work from note #208578.
-/

open Finset Filter Topology

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1Aux

lemma two_untouched {q m A B C : ℕ} (pr : q.Prime) (eq : A*B*C=q*m) : B∣m ∨ C∣m := by
  by_cases d : q ∣ B
  · obtain ⟨v,hv⟩ := d
    have cancel : q*(A*v*C)=q*m := by rw [←eq,hv]; ring
    have same := Nat.eq_of_mul_eq_mul_left pr.pos cancel
    exact Or.inr (same ▸ dvd_mul_left C _)
  · have div : B∣q*m := eq ▸ (dvd_mul_of_dvd_left (dvd_mul_left B A) C)
    exact Or.inl ((pr.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left div)

lemma three_factors {p r m X Y Z : ℕ} (hp : p.Prime) (hr : r.Prime)
    (eq : X*Y*Z=p*r*m) : X∣m ∨ Y∣m ∨ Z∣m := by
  have div : p ∣ X*Y*Z := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right p r) m
  rcases (hp.dvd_mul.mp div).elim (fun h => (hp.dvd_mul.mp h).imp_left Or.inl) (fun h => Or.inl (Or.inr h)) with (d|d)|d
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*Y*Z)=p*(r*m) := by rw [←mul_assoc,←mul_assoc,←hw,eq]; ring
    exact Or.inr (two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel))
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Y)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨w,hw⟩ := d
    have cancel : p*(w*X*Z)=p*(r*m) := by
      calc _ = X*Y*Z := by rw [hw]; ring
           _ = _ := eq.trans (mul_assoc _ _ _)
    rcases two_untouched hr (Nat.eq_of_mul_eq_mul_left hp.pos cancel) with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma big_odd_quotient {x s : ℕ} (hx : 2 ≤ x) (hs : 3 ≤ s) (odd : Odd s) :
    ∃ A : ℕ, x^s+1=(x+1)*A ∧ x+1 ≤ A := by
  obtain ⟨A,hA⟩ := (show x+1 ∣ x^s+1 by simpa using odd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨A,hA,?_⟩
  have mono := Nat.pow_le_pow_right (by omega : 0<x) hs
  have sq : (x+1)*(x+1) ≤ x^3+1 := by
    nlinarith [Nat.mul_le_mul_right (x*x) hx, Nat.mul_le_mul_right x hx]
  have h : (x+1)*(x+1) ≤ (x+1)*A := by omega
  exact Nat.le_of_mul_le_mul_left h (by omega)

lemma seed_cofactor_lower {b s t p r m : ℕ} (hb : 1 ≤ b) (os : Odd s) (ot : Odd t)
    (hs : 3 ≤ s) (ht : 3 ≤ t) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^(b*s*t)+1=p*r*m) : 2^b+1 ≤ m := by
  let x := 2^b
  have bx : 2 ≤ x := Nat.le_pow (by omega : 0<b)
  obtain ⟨Y,hY,lY⟩ := big_odd_quotient bx hs os
  have step : x ≤ x^s := by simpa using (Nat.pow_le_pow_right (by omega : 0<x) (by omega : 1 ≤ s))
  obtain ⟨Z,hZ,lZ⟩ := big_odd_quotient (bx.trans step) ht ot
  have eq : (x+1)*Y*Z=p*r*m := by
    rw [←hY,←hZ]
    simpa only [x,pow_mul] using seed
  have mp : 0 < m := by
    by_contra! h
    have zero : m=0 := by omega
    simp [zero] at seed
  rcases three_factors pp rp eq with h|h|h
  · exact Nat.le_of_dvd mp h
  · exact lY.trans (Nat.le_of_dvd mp h)
  · exact (Nat.succ_le_succ step).trans (lZ.trans (Nat.le_of_dvd mp h))

lemma terminal_order {p b ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hlarge : 2 ^ b + 1 < p) (hseed : p ∣ 2 ^ (b * ℓ) + 1) : ℓ ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hb₂ : 2 ≤ 2 ^ b + 1 := by have := Nat.two_pow_pos b; omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply htwo
    linear_combination -h
  have hzero : (2 : ZMod p) ^ (b * ℓ) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hseed
  have hminus : (2 : ZMod p) ^ (b * ℓ) = -1 := by linear_combination hzero
  have hord : orderOf (2 : ZMod p) ∣ (2 * b) * ℓ := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show (2 * b) * ℓ = (b * ℓ) * 2 by ring, pow_mul, hminus]
    ring
  apply dvd_trans _ (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo))
  by_contra hn
  have ht := ((hℓ.coprime_iff_not_dvd.mpr hn).symm).dvd_of_dvd_mul_right hord
  have hx : ((2 : ZMod p) ^ b) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm b 2]
    exact orderOf_dvd_iff_pow_eq_one.mp ht
  have hx' : ((2 : ZMod p) ^ b - 1) * ((2 : ZMod p) ^ b + 1) = 0 := by
    linear_combination hx
  rcases mul_eq_zero.mp hx' with hp₁ | hpm
  · have he : (2 : ZMod p) ^ b = 1 := sub_eq_zero.mp hp₁
    rw [pow_mul, he, one_pow] at hminus
    exact hne hminus.symm
  · have hd : p ∣ 2 ^ b + 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by exact_mod_cast hpm)
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by positivity) hd)

theorem large_seed_layers_force_denominator {ι : Type*} (I : Finset ι)
    {D b ℓ : ℕ} (hD : 0 < D) (hℓ : ℓ.Prime) (hℓodd : Odd ℓ) (hℓD : D < ℓ)
    (v : ι → ℕ) (hv : ∀ i ∈ I, (v i).Prime ∧ 2 ^ b + 1 < v i)
    (hbalance : D * ∏ i ∈ I, v i = 2 ^ (b * ℓ) + 1) : D = 2 ^ b + 1 := by
  have hcop : (2 ^ b + 1).Coprime (∏ i ∈ I, v i) := by
    apply Nat.coprime_of_dvd
    intro p hp hpbase hpProd
    obtain ⟨i, hi, hd⟩ := (hp.prime.dvd_finsetProd_iff v).mp hpProd
    have hh := (Nat.prime_dvd_prime_iff_eq hp (hv i hi).1).mp hd
    rw [hh] at hpbase
    exact (not_le_of_gt (hv i hi).2) (Nat.le_of_dvd (by positivity) hpbase)
  have hbase : 2 ^ b + 1 ∣ D := by
    apply hcop.dvd_of_dvd_mul_right
    rw [hbalance, pow_mul]
    simpa using hℓodd.nat_add_dvd_pow_add_pow (x := 2 ^ b) (y := 1)
  have hbaselt : 2 ^ b + 1 < ℓ := (Nat.le_of_dvd hD hbase).trans_lt hℓD
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have hmod (i : ι) (hi : i ∈ I) : (v i : ZMod ℓ) = 1 := by
    have hseed : v i ∣ 2 ^ (b * ℓ) + 1 := by
      rw [← hbalance]
      exact (Finset.dvd_prod_of_mem v hi).mul_left D
    have hd := terminal_order (hv i hi).1 hℓ (hv i hi).2 hseed
    have hz : ((v i - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have he : ((v i - 1 : ℕ) : ZMod ℓ) + 1 = v i := by
      have hnat : v i - 1 + 1 = v i := Nat.sub_add_cancel (hv i hi).1.pos
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℕ => (x : ZMod ℓ)) hnat
    simpa [hz] using he.symm
  have hEq : (D : ZMod ℓ) * (∏ i ∈ I, (v i : ZMod ℓ)) =
      (2 : ZMod ℓ) ^ (b * ℓ) + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun x : ℕ => (x : ZMod ℓ)) hbalance
  rw [Finset.prod_eq_one hmod, mul_one, mul_comm b ℓ, pow_mul, ZMod.pow_card] at hEq
  have hcast : (D : ZMod ℓ) = ((2 ^ b + 1 : ℕ) : ZMod ℓ) := by exact_mod_cast hEq
  have hmodEq := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  change D % ℓ = (2 ^ b + 1) % ℓ at hmodEq
  exact (Nat.mod_eq_of_lt hℓD).symm.trans (hmodEq.trans (Nat.mod_eq_of_lt hbaselt))

lemma two_factor_partition {X Y p r D : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hD : 0 < D) (hx : D < X) (hy : D < Y)
    (hseed : X * Y = p * r * D) :
    ∃ U V : ℕ, U * V = D ∧
      ((X = p * U ∧ Y = r * V) ∨ (X = r * U ∧ Y = p * V)) := by
  have aux {X Y p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hy : D < Y)
      (he : X * Y = p * r * D) (hd : p ∣ X) :
      ∃ U V : ℕ, U * V = D ∧ X = p * U ∧ Y = r * V := by
    obtain ⟨U, hU⟩ := hd
    have h₁ : U * Y = r * D := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (U * Y) = X * Y := by rw [hU, mul_assoc]
        _ = p * r * D := he
        _ = p * (r * D) := by ring
    have hnot : ¬ r ∣ U := by
      rintro ⟨u, hu⟩
      rw [hu, mul_assoc] at h₁
      have huD := Nat.eq_of_mul_eq_mul_left hr.pos h₁
      exact (not_le_of_gt hy) (Nat.le_of_dvd hD (huD ▸ dvd_mul_left Y u))
    have hY : r ∣ Y := (hr.dvd_mul.mp (h₁ ▸ dvd_mul_right r D)).resolve_left hnot
    obtain ⟨V, hV⟩ := hY
    refine ⟨U, V, ?_, hU, hV⟩
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    simpa [hV, mul_left_comm] using h₁
  have hdiv : p ∣ X * Y := hseed ▸ (dvd_mul_right p r).mul_right D
  rcases hp.dvd_mul.mp hdiv with hd | hd
  · obtain ⟨U,V,hUV, hX,hY⟩ := aux hp hr hy hseed hd
    exact ⟨U,V,hUV,Or.inl ⟨hX,hY⟩⟩
  · have hrev : Y * X = p * r * D := by simpa [mul_comm Y X] using hseed
    obtain ⟨U,V,hUV,hY,hX⟩ := aux hp hr hx hrev hd
    exact ⟨V,U,by simpa [mul_comm V U] using hUV,Or.inr ⟨hX,hY⟩⟩

lemma cofactor_odd_part_shape {b ℓ p r : ℕ} (hb : 0 < b) (hl : 2 ^ b + 1 < ℓ)
    (hp : p.Prime) (hr : r.Prime)
    (hseed : 2 ^ (b * ℓ) + 1 = p * r * (2 ^ b + 1)) :
    ∃ u q : ℕ, b = 2 ^ u * q ∧ Odd q ∧ (q = 1 ∨ q.Prime) := by
  let u := b.factorization 2
  let q := ordCompl[2] b
  have he : b = 2 ^ u * q := (Nat.ordProj_mul_ordCompl_eq_self b 2).symm
  have hq : Odd q := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hb.ne'
  refine ⟨u,q,he,hq,?_⟩
  by_cases hq1 : q = 1
  · exact Or.inl hq1
  right
  by_contra hqp
  obtain ⟨s,hs,hs1,hsq⟩ := Nat.exists_dvd_of_not_prime (by have := hq.pos; omega) hqp
  obtain ⟨t,ht⟩ := hs
  obtain ⟨hso,hto⟩ := Nat.odd_mul.mp (ht ▸ hq)
  have hs3 : 3 ≤ s := by obtain ⟨w,hw⟩ := hso; omega
  have ht3 : 3 ≤ t := by
    obtain ⟨w,hw⟩ := hto
    by_contra! ht'
    have : t = 1 := by omega
    rw [ht, this, mul_one] at hsq
    exact hsq rfl
  have hEq : b * ℓ = (2 ^ u * ℓ) * s * t := by rw [he,ht]; ring
  have h := seed_cofactor_lower (b := 2 ^ u * ℓ) (Nat.mul_pos (Nat.two_pow_pos _) ((Nat.zero_le _).trans_lt hl)) hso hto hs3 ht3 hp hr
    (by rwa [← hEq])
  have hle : ℓ ≤ 2 ^ u * ℓ := by
    have hd := Nat.mul_le_mul_right ℓ (Nat.two_pow_pos u)
    simpa using hd
  have ht₂ : ℓ < 2 ^ (2 ^ u * ℓ) := (Nat.lt_two_pow_self (n := ℓ)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  omega


lemma not_twice_composite_factor_shape {q ℓ p r : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hℓ : Odd ℓ) (hl : 2 ^ (2 * q) + 1 < ℓ) (hp : p.Prime) (hr : r.Prime)
    (hseed : 2 ^ ((2 * q) * ℓ) + 1 = p * r * (2 ^ (2 * q) + 1)) : False := by
  let D : ℕ := 2 ^ (2 * q) + 1
  let N := q * ℓ
  let t := (N + 1) / 2
  let A : ℕ := 2 ^ N
  let B : ℕ := 2 ^ t
  let U : ℕ := A + B + 1
  let V : ℕ := A + 1 - B
  let W : ℕ := 2 ^ (2 * ℓ) + 1
  have hND : 3 * ℓ ≤ N := Nat.mul_le_mul_right _ hq3
  have hN3 : 3 ≤ N := by
    have hpos : 0 < ℓ := (Nat.zero_le _).trans_lt hl
    omega
  have hNodd : Odd N := hq.mul hℓ
  have ht : 2 * t = N + 1 := by
    obtain ⟨z, hz⟩ := hNodd
    dsimp [t]
    omega
  have hBq : B^2 = 2 * A := by
    dsimp [A, B]
    rw [← pow_mul, mul_comm t 2, ht, pow_succ, mul_comm]
  have hB : B ≤ 2 ^ (N - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hA : A = 2 ^ (N - 1) * 2 := by
    dsimp [A]
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hUV : U * V = 2 ^ (2 * N) + 1 := by
    have hsplit := Nat.sq_sub_sq (A + 1) B
    have hu : A + 1 + B = U := by dsimp [U]; omega
    rw [hu, hBq] at hsplit
    change (A + 1) ^ 2 - 2 * A = U * V at hsplit
    have hsq : (A + 1)^2 = A^2 + 2*A + 1 := by ring
    rw [hsq] at hsplit
    have hsub : A ^ 2 + 2 * A + 1 - 2 * A = A^2+1 := by omega
    rw [hsub] at hsplit
    rw [mul_comm 2 N, pow_mul]
    exact hsplit.symm
  have hDW : D * W < 2 ^ (N - 1) := by
    have hexp : 2*q + 2 ≤ ℓ - 1 := by
      have h := Nat.lt_two_pow_self (n := 2*q)
      omega
    have hpow : 2 ^ (2*q+2) ≤ 2 ^ (ℓ-1) := Nat.pow_le_pow_right (by decide) hexp
    rw [pow_add] at hpow
    have hsmall : 2 * D < 2 ^ (ℓ - 1) := by
      dsimp [D]
      have h0 : (2 : ℕ) < 2 ^ (2*q) := by
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*q by omega)
        norm_num at hp
        omega
      omega
    have h₂ : W ≤ 2 * 2 ^ (2 * ℓ) := by dsimp [W]; have := Nat.two_pow_pos (2*ℓ); omega
    calc
      D * W ≤ D * (2 * 2 ^ (2*ℓ)) := Nat.mul_le_mul_left _ h₂
      _ = 2 * D * 2 ^ (2*ℓ) := by ring
      _ < 2 ^ (ℓ-1) * 2 ^ (2*ℓ) :=
        Nat.mul_lt_mul_of_pos_right hsmall (Nat.two_pow_pos _)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hU : D * W < U := hDW.trans_le (by
    dsimp only [U]
    rw [hA, Nat.mul_two]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hV : D * W < V := hDW.trans_le (by
    dsimp only [V]
    rw [hA, Nat.mul_two]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB _).trans (Nat.le_add_right _ _)))
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hDle : D ≤ D * W := by simpa using Nat.mul_le_mul_left D hW
  have hProd : U * V = p * r * D := by
    rw [hUV]
    simpa [N, D, mul_assoc] using hseed
  obtain ⟨u,v, huv, huv'⟩ := two_factor_partition hp hr hD
    (hDle.trans_lt hU) (hDle.trans_lt hV) hProd
  have hu : u ≤ D := Nat.le_of_dvd hD ⟨v,huv.symm⟩
  have hv : v ≤ D := Nat.le_of_dvd hD ⟨u,by simpa [mul_comm v u] using huv.symm⟩
  have hgt {x y d : ℕ} (h : x = y*d) (hd : d ≤ D) (hx : D*W < x) : W < y := by
    by_contra! hh
    have hlim := Nat.mul_le_mul hh hd
    rw [← h, mul_comm W D] at hlim
    omega
  have ⟨hpW,hrW⟩ : W < p ∧ W < r := by
    rcases huv' with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨hgt h1 hu hU, hgt h2 hv hV⟩
    · exact ⟨hgt h2 hv hV, hgt h1 hu hU⟩
  have hWdvd : W ∣ p*r*D := by
    rw [← hseed, show (2*q)*ℓ = (2*ℓ)*q by ring, pow_mul]
    simpa [W] using hq.nat_add_dvd_pow_add_pow (x := 2 ^ (2*ℓ)) (y := 1)
  have hcp : W.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hpW) (Nat.le_of_dvd hW h))).symm
  have hcr : W.Coprime r := (hr.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hrW) (Nat.le_of_dvd hW h))).symm
  have hwD := hcr.dvd_of_dvd_mul_left (hcp.dvd_of_dvd_mul_left
    (by simpa only [mul_assoc] using hWdvd))
  have hDsmall : D < W := by
    have hND : 2 * q < 2 * ℓ := by
      have h := Nat.lt_two_pow_self (n := 2*q)
      omega
    exact Nat.succ_lt_succ (Nat.pow_lt_pow_right (by decide : 1 < 2) hND)
  exact (not_le_of_gt hDsmall) (Nat.le_of_dvd hD hwD)

lemma marked_parallel_factor {u q ℓ p r : ℕ} (hq : q.Prime) (ho : Odd q)
    (hℓ : ℓ.Prime) (hℓo : Odd ℓ) (hl : 2 ^ (2^u * q) + 1 < ℓ)
    (hp : p.Prime) (hr : r.Prime) (hpD : 2 ^ (2^u * q) + 1 < p)
    (hrD : 2 ^ (2^u * q) + 1 < r)
    (hseed : 2 ^ ((2^u * q) * ℓ) + 1 = p * r * (2 ^ (2^u * q) + 1)) :
    (2 ^ (2^u * ℓ) + 1 = (2 ^ (2^u) + 1) * p) ∨
      (2 ^ (2^u * ℓ) + 1 = (2 ^ (2^u) + 1) * r) := by
  let D : ℕ := 2 ^ (2^u * q) + 1
  let x : ℕ := 2 ^ (2^u * ℓ)
  have hx : 2 ≤ x := Nat.le_pow (Nat.mul_pos (Nat.two_pow_pos u) hℓ.pos)
  have hd : D < x := by
    have hle : ℓ ≤ 2^u*ℓ := by
      simpa using Nat.mul_le_mul_right ℓ (Nat.two_pow_pos u)
    exact hl.trans ((Nat.lt_two_pow_self (n := ℓ)).trans_le (Nat.pow_le_pow_right (by decide) hle))
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨m, hm⟩ := ho
    omega
  obtain ⟨Y,hY,hYlarge⟩ := big_odd_quotient hx hq3 ho
  have he : (x + 1) * Y = p * r * D := by
    rw [← hY]
    dsimp only [x]
    rw [← pow_mul, show (2 ^ u * ℓ) * q = (2^u*q)*ℓ by ring]
    exact hseed
  obtain ⟨c₁,c₂,hcc,hcases⟩ := two_factor_partition hp hr (by dsimp [D]; positivity)
    (by omega) ((by omega : D < x+1).trans_le hYlarge) he
  have hD : 0 < D := by dsimp [D]; positivity
  have hc₁ : 0 < c₁ := Nat.pos_of_ne_zero (fun hc => by simp [hc] at hcc)
  have hc := Nat.le_of_dvd hD (show c₁ ∣ D from ⟨c₂,hcc.symm⟩)
  have hbase : (2 : ℕ) ^ (2^u) + 1 ≤ D :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by
      simpa using Nat.mul_le_mul_left (2^u) hq.pos)) _
  have aux {v : ℕ} (hv : v.Prime) (hvD : D < v) (hEq : x + 1 = v * c₁) :
      x + 1 = (2 ^ (2^u) + 1) * v := by
    have hbaseEq := large_seed_layers_force_denominator
      ({0} : Finset ℕ) hc₁ hℓ hℓo (hc.trans_lt hl) (fun _ => v)
      (fun _ _ => ⟨hv,hbase.trans_lt hvD⟩) (by simpa [x, mul_comm c₁ v] using hEq.symm)
    rwa [hbaseEq, mul_comm v _] at hEq
  rcases hcases with ⟨hX,_⟩ | ⟨hX,_⟩
  · exact Or.inl (aux hp hpD hX)
  · exact Or.inr (aux hr hrD hX)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1Aux


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1Aux

open Classical in
/-- The exponent of the exact cofactor is a power of two. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ u b : ℕ, b = 2^u ∧ 0 < b ∧ ∀ n, 2^(a n)+1=p n*r n*(2^b+1) ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ 2^b+1 < ℓ ∧ a n=b*ℓ) →
    ¬ Tendsto (fun n => min (p n) (r n)) atTop atTop

open Classical in
/-- One marked prime is the quotient of the parallel seed by its fixed cofactor. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ u q b : ℕ, q.Prime ∧ Odd q ∧ u ≠ 1 ∧ b = 2^u*q ∧
      (∀ n, 2^(a n)+1=p n*r n*(2^b+1) ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ 2^b+1 < ℓ ∧ a n=b*ℓ) ∧
      (∀ᶠ n in atTop, ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ 2^b+1 < ℓ ∧ a n=b*ℓ ∧
        (2^(2^u*ℓ)+1=(2^(2^u)+1)*p n ∨ 2^(2^u*ℓ)+1=(2^(2^u)+1)*r n))) →
    ¬ Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 c a S p r L hc hpow hGood hStable hLim hDebt hChains ⟨b,hb,hSeed⟩ hGrow
  have hprimes (n : ℕ) : (p n).Prime ∧ (r n).Prime := by
    obtain ⟨_,_,_,hprime,_,hp,hr,_⟩ := hGood n
    exact ⟨(hprime _ hp).1,(hprime _ hr).1⟩
  obtain ⟨he,ℓ,hℓ,hℓo,hl,ha⟩ := hSeed 0
  rw [ha] at he
  obtain ⟨u,q,hbq,hqo,hq⟩ := cofactor_odd_part_shape hb hl (hprimes 0).1 (hprimes 0).2 he
  rcases hq with rfl | hq
  · exact h1 c a S p r L hc hpow hGood hStable hLim hDebt hChains
      ⟨u,b,by simpa using hbq,hb,hSeed⟩ hGrow
  have hu : u ≠ 1 := by
    intro hu
    have hb2 : b = 2*q := by simpa [hu] using hbq
    rw [hb2] at hl he
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      obtain ⟨v,hv⟩ := hqo
      omega
    exact not_twice_composite_factor_shape hqo hq3 hℓo hl (hprimes 0).1 (hprimes 0).2 he
  apply h2 c a S p r L hc hpow hGood hStable hLim hDebt hChains ?_ hGrow
  refine ⟨u,q,b,hq,hqo,hu,hbq,hSeed,?_⟩
  filter_upwards [hGrow.eventually_ge_atTop (2^b+2)] with n hn
  obtain ⟨he',s,hs,hso,hsD,ha'⟩ := hSeed n
  refine ⟨s,hs,hso,hsD,ha',?_⟩
  have hpD : 2^b+1 < p n := (Nat.lt_succ_self _).trans_le ((le_min_iff.mp hn).1)
  have hrD : 2^b+1 < r n := (Nat.lt_succ_self _).trans_le ((le_min_iff.mp hn).2)
  rw [ha', hbq] at he'
  rw [hbq] at hsD hpD hrD
  exact marked_parallel_factor hq hqo hs hso hsD (hprimes n).1 (hprimes n).2 hpD hrD he'

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1
