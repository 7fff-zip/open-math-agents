import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Original full statement of scored event Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2. Retains unabridged mathematical proofs of all reduction premises. -/

/-! The common multiple of the two component sums has an odd least-common-multiple
cofactor. Accounting for that cofactor and the linear term of the product gives
a stronger quotient bound in both remaining cases. -/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem first_component_bound {g y z : ℕ}
    (hg : 2 ≤ g) (ho : g*y ≤ z) (hdiv : g+y*z ∣ g*y*z+1) :
    y^2+1 < g := by
  have hmul : g+y*z ∣ g*(g+y*z) := dvd_mul_left _ _
  have hsub := Nat.dvd_sub hmul hdiv
  have hdiff : g*(g+y*z)-(g*y*z+1)=g^2-1 := by
    have heq : g*(g+y*z)=g*y*z+g^2 := by ring
    omega
  rw [hdiff] at hsub
  have hsq : 1 < g^2 := by nlinarith
  have hs : g+y*z ≤ g^2-1 := Nat.le_of_dvd (by omega) hsub
  have hs' : g+y*z < g^2 := by omega
  have hb := Nat.mul_le_mul_left y ho
  have hgY : g*(y^2+1) ≤ g+y*z := by nlinarith only [hb]
  by_contra! h
  have hmul' := Nat.mul_le_mul_left g h
  nlinarith only [hs',hgY,hmul']

private theorem scaled_bounds {g y z q k D : ℕ}
    (hg : 2 ≤ g) (hy : 2 ≤ y) (ho : g*y ≤ z)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hk : 0 < k)
    (heq : k*((g+y*z)*(g*y+z))=D*(g*y*z+1))
    (hq : 0 < q) (hquot : (g*y+z)^2=q*((g*y+1)*(z+1))) :
    k*(z+g*y) < g*D ∧ k*y*q < D+2*k*y := by
  have hyp : 0 < y := by omega
  have hgp : 0 < g := by omega
  have hzp : 0 < z := lt_of_lt_of_le (Nat.mul_pos hgp hyp) ho
  have hgz : g ≤ k*(g*z) := by
    calc
      g ≤ g*z := by
        simpa using Nat.mul_le_mul_left g (show 1 ≤ z by omega)
      _ ≤ k*(g*z) := by
        simpa using Nat.mul_le_mul_right (g*z) (show 1 ≤ k by omega)
  have hsmall : D < k*(g*z) := by omega
  have hprod : k*(y*z)*(z+g*y)+k*(g*z)+k*g^2*y =
      D*(g*y*z)+D := by nlinarith only [heq]
  have hless : k*(z+g*y) < g*D := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (y*z) h
    nlinarith only [hh,hprod,hsmall,Nat.zero_le (k*g^2*y)]
  refine ⟨hless, ?_⟩
  have hleft := Nat.mul_lt_mul_of_pos_left hless (Nat.mul_pos hyp hzp)
  have hright := Nat.mul_le_mul_left (k*g*y^2) (show g*y+z ≤ 2*z by omega)
  have hden : g*y*z < (g*y+1)*(z+1) := by nlinarith
  have hqgyz := Nat.mul_lt_mul_of_pos_left hden hq
  rw [← hquot] at hqgyz
  have hscaled := Nat.mul_lt_mul_of_pos_left hqgyz (Nat.mul_pos hk hyp)
  have hout : (k*y*q)*(g*y*z)<(D+2*k*y)*(g*y*z) := by
    nlinarith only [hleft,hright,hscaled]
  exact Nat.lt_of_mul_lt_mul_right hout

private theorem scaled_quotient_lower {g y z q k D r : ℕ}
    (hg : 2 ≤ g) (hy : 4 ≤ y) (hz : 0 < z) (hk : 0 < k)
    (hgY : y^2+1 < g) (hD : D ≤ y^2-1) (hscale : k*(z+g*y) < g*D)
    (hp : k*((g+y*z)*(g*y+z)) = D*(g*y*z+1))
    (hr : (g*y+z)*r = g*y*z+1)
    (hq : (g*y+z)^2 = q*((g*y+1)*(z+1))) : D+k*y < k*y*q := by
  have hsum : 0 < g*y+z := by positivity
  have hden : (g*y+1)*(z+1) = (g*y+z)*(r+1) := by
    nlinarith only [hr]
  have hq' : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    rw [hden] at hq
    nlinarith only [hq]
  have hr' : k*(g+y*z)=D*r := by
    apply Nat.eq_of_mul_eq_mul_left hsum
    nlinarith only [hp, congrArg (D*·) hr]
  have hmatch : q*(k*(g+y*z)+D)=D*(g*y+z) := by
    rw [hr']
    nlinarith only [congrArg (D*·) hq']
  have hDy : D ≤ y^2 := by omega
  have hdkg : D ≤ k*g := by
    have hkg : g ≤ k*g := by
      simpa only [one_mul] using Nat.mul_le_mul_right g (show 1 ≤ k by omega)
    exact le_trans (by omega) hkg
  have hdksq : D ≤ k*y^2 := by
    have hyk : y^2 ≤ k*y^2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (y^2) (show 1 ≤ k by omega)
    exact hDy.trans hyk
  have hyprod := Nat.mul_le_mul_right y (show 2 ≤ y by omega)
  have hycube : 3*y^2 < y^3 := by
    have hk' := Nat.mul_lt_mul_of_pos_right (show 3 < y by omega)
      (show 0 < y^2 by positivity)
    nlinarith only [hk']
  have hsumY : 2*y^2+2*y < y^3 := by
    nlinarith only [hyprod,hycube]
  have hsmall : D*k*g + D^2 + k^2*y*g + k*y*D < k^2*g*y^3 := by
    have hBd := Nat.mul_le_mul_left D hdkg
    have hBy := Nat.mul_le_mul_left (k*y) hdkg
    have hBtwo := Nat.mul_le_mul_left (2*k*g) hdksq
    have hScaledY := Nat.mul_lt_mul_of_pos_left hsumY (show 0 < k^2*g by positivity)
    nlinarith only [hBd,hBy,hBtwo,hScaledY]
  have hzscale := Nat.mul_lt_mul_of_pos_left hscale (show 0 < k*y^2 by positivity)
  have hcross : (D+k*y)*(k*(g+y*z)+D) < (k*y*q)*(k*(g+y*z)+D) := by
    have hqscale := congrArg (fun n => k*y*n) hmatch
    nlinarith only [hzscale,hsmall,hqscale]
  exact Nat.lt_of_mul_lt_mul_right hcross

private theorem quotient_eq_of_interval {D s q : ℕ} (hs : 0 < s)
    (hlo : D+s < s*q) (hhi : s*q < D+2*s) :
    q = D/s+2 := by
  have hlow : s*(D/s) ≤ D := Nat.mul_div_le D s
  have hhigh : D < s*(D/s+1) := by
    nlinarith only [Nat.div_add_mod D s, Nat.mod_lt D hs]
  have hqlo : D/s+2 ≤ q := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show q ≤ D/s+1 by omega)
    nlinarith only [h,hlo,hlow]
  have hqhi : q ≤ D/s+2 := by
    by_contra! hn
    have h := Nat.mul_le_mul_left s (show D/s+3 ≤ q by omega)
    nlinarith only [h,hhi,hhigh]
  omega

private theorem cofactor_gap_bound {g y z q k D : ℕ}
    (hg : 0 < g) (hy : 0 < y) (ho : g*y ≤ z) (hq : 5 ≤ q)
    (he : (g*y+z)^2 = q*((g*y+1)*(z+1)))
    (hscale : k*(z+g*y) < g*D) (hlo : D+k*y < k*y*q) :
    let w := k*y*(q-1)-D
    0 < w ∧ (q-3)*w < k*y := by
  let w := k*y*(q-1)-D
  have ha := Nat.mul_add (k*y) (q-1) 1
  rw [show q-1+1=q by omega, mul_one] at ha
  have hw : w+D=k*y*(q-1) := by
    dsimp [w]
    exact Nat.sub_add_cancel (by omega)
  have hwpos : 0 < w := by omega
  have hz : 0 < z := lt_of_lt_of_le (Nat.mul_pos hg hy) ho
  have hden : (g*y)*z < (g*y+1)*(z+1) := by nlinarith
  have hqcomp := Nat.mul_lt_mul_of_pos_left hden (show 0 < q by omega)
  rw [← he] at hqcomp
  have hgyz := Nat.mul_le_mul_left (g*y) ho
  have hg1 : (q-3)*(g*y)*z < z*z := by
    have hsub := congrArg (fun n => n*(g*y)*z) (show q-3+3=q by omega)
    nlinarith only [hsub,hqcomp,hgyz]
  have hg2 := Nat.lt_of_mul_lt_mul_right hg1
  have hscaledq := Nat.mul_lt_mul_of_pos_left hqcomp (show 0 < k*y by
    have : 0 < k := by
      by_contra! h
      have hk0 : k=0 := by omega
      simp [hk0] at hlo
    positivity)
  have hscaledz := Nat.mul_lt_mul_of_pos_left hscale (Nat.mul_pos hy hz)
  have hbetter : (w*z)*(g*y) < (k*g*y^2)*(g*y) := by
    have hWscaled := congrArg (fun n => n*(g*y*z)) hw
    have hAscaled := congrArg (fun n => n*(g*y*z)) ha
    nlinarith only [hscaledq,hscaledz,hWscaled,hAscaled]
  have hWz := Nat.lt_of_mul_lt_mul_right hbetter
  have hWq := Nat.mul_lt_mul_of_pos_left hg2 hwpos
  have hWend : ((q-3)*w)*(g*y) < (k*y)*(g*y) := by
    nlinarith only [hWz,hWq]
  exact ⟨hwpos, Nat.lt_of_mul_lt_mul_right hWend⟩

private theorem quotient_le_cofactor_product {y q k D m : ℕ} (hy : 2 ≤ y)
    (hq : 5 ≤ q) (hm : 2 ≤ m) (hD : y^2-1=D*m)
    (hWpos : 0 < k*y*(q-1)-D) (hgap : (q-3)*(k*y*(q-1)-D)<k*y) :
    q ≤ m*k+2 := by
  let w := k*y*(q-1)-D
  change 0 < w at hWpos
  change (q-3)*w < k*y at hgap
  have hw : w+D=k*y*(q-1) := Nat.sub_add_cancel (by
    dsimp [w] at hWpos
    omega)
  have hD' : D*m+1=y^2 := by
    have hy2 : 1 ≤ y^2 := by nlinarith
    omega
  have hbalance : m*w+y*y=1+y*(m*k*(q-1)) := by
    nlinarith only [congrArg (m*·) hw,hD']
  have hres := congrArg (fun n => n % y) hbalance
  have hres' : (m*w)%y=1 := by
    have hy1 : 1 % y = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [Nat.add_mul_mod_self_left, hy1] using hres
  have hWlarge : y+1 ≤ m*w := by
    by_contra! hn
    rcases lt_or_eq_of_le (show m*w ≤ y by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hres'
      have hmw := Nat.mul_le_mul_left m (show 1 ≤ w by omega)
      omega
    · rw [heq, Nat.mod_self] at hres'
      omega
  have hl := Nat.mul_le_mul_right (q-3) hWlarge
  have hstrict := Nat.mul_lt_mul_of_pos_left hgap (show 0 < m by omega)
  by_contra! hn
  have hqsub : q-3+3=q := by omega
  have hqbound : m*k ≤ q-3 := by omega
  have hmul := Nat.mul_le_mul_right y hqbound
  nlinarith only [hl,hstrict,hmul,Nat.zero_le (q-3)]

private theorem quotient_square_bound {y q k D m : ℕ} (hq : 2 ≤ q)
    (hm : 0 < m) (hD : D*m < y^2) (hupper : k*y*q < D+2*k*y)
    (hcofactor : q ≤ m*k+2) : (q-2)^2 < y := by
  have hsub : q-2+2=q := by omega
  have hs := congrArg (fun n => k*y*n) hsub
  have hu : k*y*(q-2) < D := by nlinarith only [hupper,hs]
  have hm' := Nat.mul_lt_mul_of_pos_right hu hm
  have hsuble : q-2 ≤ m*k := by omega
  have hscaled := Nat.mul_le_mul_right (y*(q-2)) hsuble
  have hh : (q-2)^2*y < y*y := by nlinarith only [hD,hm',hscaled]
  exact Nat.lt_of_mul_lt_mul_right hh

/-- The product plus one is the least common multiple of the two sums. -/
def H1 : Prop :=
  ∀ g y z d q : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    (g+y*z).lcm (g*y+z) = g*y*z+1 →
    z+g*y < g*D → D+y < y*q → y*q < D+2*y → q = D/y+2 → (q-3)*(y*(q-1)-D) < y →
    q ≤ (y^2-1)/D+2 → (q-2)^2 < y → 2*q ≤ y+3 → False

/-- The product plus one is an odd multiple of the least common multiple,
with cofactor at least three. -/
def H2 : Prop :=
  ∀ g y z d q k : ℕ,
    1 < g → 33 ≤ y → Odd g → Odd y → Odd z → g*y ≤ z →
    (g+1)*(y*z+1) ∣ (g+y*z)^2 →
    0 < d → d < 2*(y-1) → d % 2 = 0 →
    (g+1 ∣ ((y+1)*(d+(y-1)*y*(1+2*y)))^2) →
    (g*y+1 ∣ ((y+1)*(d+(y-1)*(y+2)))^2) →
    5 ≤ q → (g*y+z)^2 = q*((g*y+1)*(z+1)) →
    g.Coprime y → g.Coprime z → y.Coprime z →
    (g+y*z ∣ g*y*z+1) → (g*y+z ∣ g*y*z+1) →
    let D := Nat.gcd (g+y*z) (g*y+z)
    D ∣ y^2-1 → D < y^2-1 →
    Odd k → 3 ≤ k → (g+y*z).lcm (g*y+z)*k = g*y*z+1 →
    k*(z+g*y) < g*D → D+k*y < k*y*q → k*y*q < D+2*k*y →
    q = D/(k*y)+2 → (q-3)*(k*y*(q-1)-D) < k*y →
    q ≤ ((y^2-1)/D)*k+2 → (q-2)^2 < y → 3*k*y < D →
    6*q ≤ y+11 → False

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hOne hMany g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
    hq hquot hgy hgz hyz hfirst hsecond
  let D := Nat.gcd (g+y*z) (g*y+z)
  change D ∣ y^2-1 → D < y^2-1 → z < g*D → y*q < D+3*y → 2*q ≤ y+5 → False
  intro hDd hDl _ _ _
  have hg2 : 2 ≤ g := hg
  have hy2 : 2 ≤ y := by omega
  have hgy2 : 1 < g*y := by nlinarith
  have hz2 : 1 < z := by omega
  obtain ⟨k,hk⟩ := Nat.lcm_dvd hfirst hsecond
  have hkpos : 0 < k := by
    by_contra! hk0
    have he : k=0 := by omega
    simp [he] at hk
  obtain ⟨r,hr,he,_⟩ := CrystalVieta.odd_crystal_factor (hgo.mul hyo) hzo
    hgy2 hz2 (by omega) hquot
  have hkodd : Odd k := by
    obtain ⟨u,hu⟩ := Nat.dvd_lcm_right (g+y*z) (g*y+z)
    have hcancel : (g*y+z)*r=(g*y+z)*(u*k) := by
      calc
        (g*y+z)*r = g*y*z+1 := he
        _ = ((g+y*z).lcm (g*y+z))*k := hk
        _ = (g*y+z)*(u*k) := by rw [hu, mul_assoc]
    have hrk : r=u*k := Nat.eq_of_mul_eq_mul_left (by omega) hcancel
    exact hr.of_dvd_nat ⟨u, by simpa [Nat.mul_comm] using hrk⟩
  have hp : k*((g+y*z)*(g*y+z))=D*(g*y*z+1) := by
    calc
      k*((g+y*z)*(g*y+z))=k*(D*((g+y*z).lcm (g*y+z))) := by
        rw [Nat.gcd_mul_lcm]
      _ = D*((g+y*z).lcm (g*y+z)*k) := by ring
      _ = D*(g*y*z+1) := by rw [← hk]
  have hgY := first_component_bound hg2 ho hfirst
  obtain ⟨hzB,hqB⟩ := scaled_bounds hg2 hy2 ho hgY hDl.le hkpos hp (by omega) hquot
  obtain ⟨m,hm⟩ := hDd
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hqLower := scaled_quotient_lower hg2 (by omega) (by omega) hkpos hgY hDl.le hzB hp he hquot
  have hquotExact := quotient_eq_of_interval (show 0 < k*y by positivity) hqLower (by
    nlinarith only [hqB])
  have hm2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  have hy2sq : 2*D < y^2 := by
    have hm' := Nat.mul_le_mul_left D hm2
    have hsub : y^2-1 < y^2 := by
      have : 1 ≤ y^2 := by nlinarith
      omega
    nlinarith only [hm',hm,hsub]
  obtain ⟨hWpos,hGap⟩ := cofactor_gap_bound (show 0 < g by omega)
    (show 0 < y by omega) ho hq hquot hzB hqLower
  have hcof : (y^2-1)/D=m := by rw [hm, Nat.mul_div_cancel_left _ hDpos]
  have hQm := quotient_le_cofactor_product hy2 hq hm2 hm hWpos hGap
  have hDmul : D*m < y^2 := by omega
  have hqSquare := quotient_square_bound (by omega) (by omega) hDmul hqB hQm
  rw [← hcof] at hQm
  by_cases hko : k=1
  · subst k
    simp only [mul_one,one_mul] at hk hzB hqB hqLower hquotExact hGap hQm
    have hqB' : 2*q ≤ y+3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+4 ≤ 2*q by omega)
      nlinarith only [hh,hy2sq,hqB]
    exact hOne g y z d q hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hqB'
  · have hThree : 3 ≤ k := by
      obtain ⟨j,hj⟩ := hkodd
      omega
    have hqB' : 6*q ≤ y+11 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left y (show y+12 ≤ 6*q by omega)
      have hmul := Nat.mul_le_mul_left (y*(q-2)) hThree
      have hqsub : q-2+2=q := by omega
      have e3 : 3*y*(q-2)+6*y=3*y*q := by
        calc
          _ = 3*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      have ek : k*y*(q-2)+2*k*y=k*y*q := by
        calc
          _ = k*y*(q-2+2) := by ring
          _ = _ := by rw [hqsub]
      nlinarith only [hh,hmul,hy2sq,hqB,e3,ek]
    have hDlarge : 3*k*y < D := by
      have hh := Nat.mul_le_mul_left (k*y) hq
      nlinarith only [hh,hqB]
    exact hMany g y z d q k hg hy hgo hyo hzo ho hcr hd hdb hde hdc hdc'
      hq hquot hgy hgz hyz hfirst hsecond ⟨m,hm⟩ hDl hkodd hThree hk.symm hzB hqLower hqB hquotExact hGap hQm hqSquare hDlarge hqB'

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-!
# Step H1 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) = g y z + 1 we get
A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = y (q - 1) - D, so 1 <= t < y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + q (t y + 1) with E = q m - y - t. If E > 0 the leading term is
too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and y^2 - 1,
so m = 1. All three cases are impossible. The core argument is proved for a general odd
cofactor k (here k = 1).
-/

namespace OMA.Helpers

theorem crystal_lower_g (g y z : ℤ) (hg : 2 ≤ g) (hy : 0 ≤ y) (ho : g*y ≤ z)
    (hdiv : g + y*z ∣ g*y*z+1) : y^2 < g := by
  have h1 : g + y*z ∣ g^2 - 1 := by
    have h2 : g + y*z ∣ g*(g + y*z) - (g*y*z+1) := dvd_sub (dvd_mul_left _ _) hdiv
    have h3 : g*(g + y*z) - (g*y*z+1) = g^2 - 1 := by ring
    rwa [h3] at h2
  have h4 : g + y*z ≤ g^2 - 1 := Int.le_of_dvd (by nlinarith) h1
  have h5 : g*y^2 ≤ y*z := by nlinarith [mul_le_mul_of_nonneg_left ho hy]
  by_contra! h6
  nlinarith [mul_le_mul_of_nonneg_left h6 (by omega : (0:ℤ) ≤ g)]

theorem crystal_basic (y q k t D : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (ht1 : 1 ≤ t) (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t) :
    33 ≤ k*y ∧ k*y*(q-2) < D ∧ D < k*q*y ∧ 3*(k*y) < D ∧ q*t < 4*(k*y) := by
  have hky : 33 ≤ k*y := by nlinarith
  have hDlo : k*y*(q-2) < D := by rw [hD]; linarith
  have hDhi : D < k*q*y := by rw [hD]; linarith
  have hq2 : 3*(k*y) ≤ k*y*(q-2) := by nlinarith
  have hqt : q*t < 4*(k*y) := by linarith
  exact ⟨hky, hDlo, hDhi, by linarith, hqt⟩

theorem crystal_C0_pos (y q k t D : ℤ) (hq : 5 ≤ q) (ht1 : 1 ≤ t) (htk : t < k*y)
    (hky : 33 ≤ k*y) (hD3 : 3*(k*y) < D) : (k*y+t)^2 < k*q^2*y*D := by
  have h1 : (k*y+t)^2 < 4*(k*y)^2 := by nlinarith
  have hq2 : 25 ≤ q^2 := by nlinarith
  have h6 : 25*(k*y) ≤ q^2*D := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℤ) ≤ k*y)
  have h8 : k*q^2*y*D = (k*y)*(q^2*D) := by ring
  nlinarith

theorem crystal_neg_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hneg : E < 0) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hE1 : y^2*D*E ≤ y^2*D*(-1) := mul_le_mul_of_nonneg_left (by omega) hyD.le
  have hsmall : k*q*(t*y+k) < y^2*D := by
    have h1 : k*q*(t*y+k) = (q*t)*(k*y) + k^2*q := by ring
    have h2 : (q*t)*(k*y) < 4*(k*y)*(k*y) := by
      have := mul_lt_mul_of_pos_right hqt (by linarith : (0:ℤ) < k*y)
      linarith
    have h3 : k^2*q ≤ k^2*y := mul_le_mul_of_nonneg_left hqy (by positivity)
    have h4 : k^2*y ≤ (k*y)*(k*y) := by nlinarith
    have h5 : 5*((k*y)*(k*y)) ≤ y^2*(3*(k*y)) := by nlinarith
    have h6 : y^2*(3*(k*y)) < y^2*D := mul_lt_mul_of_pos_left hD3 (by positivity)
    linarith
  have hC2neg : C2 < 0 := by rw [hC2]; linarith
  have hg2 : 0 < g^2 := pow_pos hgpos 2
  have hC1g : C1*g < C0 := by linarith [mul_neg_of_neg_of_pos hC2neg hg2]
  have hsq : 0 < (k*y+t)^2 := pow_pos (by linarith) 2
  have hC0hi : C0 < k*q^2*y*D := by rw [hC0]; linarith
  have hC0hi2 : k*q^2*y*D ≤ k*q^2*y*(k*q*y) :=
    mul_le_mul_of_nonneg_left hDhi.le (by positivity)
  have hinner : k^2*y^3 ≤
      k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t := by
    have h1 : (q-1)*t < 3*(k*y) := by linarith
    have h2 : (q-1)*k*t*y^2 ≤ 3*k^2*y^3 := by
      have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0:ℤ) ≤ k*y^2)
      have e1 : k*y^2*((q-1)*t) = (q-1)*k*t*y^2 := by ring
      have e2 : k*y^2*(3*(k*y)) = 3*k^2*y^3 := by ring
      linarith
    have h3 : (2*q-1)*k^2*y ≤ 2*k^2*y^2 := by
      have h31 : (2*q-1) ≤ 2*y := by linarith
      have := mul_le_mul_of_nonneg_right h31 (by positivity : (0:ℤ) ≤ k^2*y)
      have e1 : 2*y*(k^2*y) = 2*k^2*y^2 := by ring
      linarith
    have h4 : 0 ≤ t^2*y := by positivity
    have h5 : 0 ≤ k*t := by positivity
    have h6 : 3*k^2*y^3 + 2*k^2*y^2 + k^2*y^3 ≤ k^2*q*y^3 := by
      have h61 : 0 ≤ k^2*y^2 := by positivity
      have h62 : k^2*y^2*2 ≤ k^2*y^2*y := mul_le_mul_of_nonneg_left (by linarith) h61
      have h63 : 5*(k^2*y^2*y) ≤ q*(k^2*y^2*y) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have e1 : k^2*y^2*y = k^2*y^3 := by ring
      have e2 : q*(k^2*y^2*y) = k^2*q*y^3 := by ring
      linarith
    linarith
  have hC1lo : q*(k^2*y^3) ≤ C1 := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC1g2 : q*(k^2*y^3)*g ≤ C1*g := mul_le_mul_of_nonneg_right hC1lo hgpos.le
  have hfin : k*q^2*y*(k*q*y) ≤ q*(k^2*y^3)*g := by
    have h1 : q^2 ≤ y*g := by nlinarith
    have h2 : 0 ≤ q*k^2*y^2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    have e1 : q*k^2*y^2*q^2 = k*q^2*y*(k*q*y) := by ring
    have e2 : q*k^2*y^2*(y*g) = q*(k^2*y^3)*g := by ring
    linarith
  linarith

theorem crystal_pos_case (g y q k t D E C0 C1 C2 : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y)
    (hq : 5 ≤ q) (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t)
    (htk : t < k*y) (htq : (q-3)*t < k*y) (hD : D = k*y*(q-1)-t)
    (hC2 : C2 = y^2*D*E + k*q*(t*y+k))
    (hC1 : C1 = q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t))
    (hC0 : C0 = k*q^2*y*D - (k*y+t)^2)
    (hT : C2*g^2 - C1*g + C0 = 0) (hpos : 0 < E) : False := by
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hgpos : 0 < g := by nlinarith
  have hy0 : 0 < y := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hDpos : 0 < D := by linarith
  have hyD : 0 < y^2*D := by positivity
  have hC0pos : 0 < C0 := by
    have := crystal_C0_pos y q k t D hq ht1 htk hky hD3
    rw [hC0]; linarith
  have hC2lo : y^2*D ≤ C2 := by
    rw [hC2]
    have h1 : y^2*D*1 ≤ y^2*D*E := mul_le_mul_of_nonneg_left (by omega) hyD.le
    have h2 : 0 ≤ k*q*(t*y+k) := by
      have : 0 ≤ t*y+k := by positivity
      have : 0 ≤ q := by linarith
      positivity
    linarith
  have hinner : k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t ≤
      (q+2)*k^2*y^3 := by
    have h1 : t^2 ≤ (k*y)^2 := by nlinarith
    have h2 : t^2*y ≤ (k*y)^2*y := mul_le_mul_of_nonneg_right h1 hy0.le
    have h3 : k*t ≤ k*(k*y) := mul_le_mul_of_nonneg_left htk.le hk0
    have h3' : k*(k*y) ≤ k^2*y^3 := by
      have : k^2*y*1 ≤ k^2*y*(y^2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have e1 : k*(k*y) = k^2*y*1 := by ring
      have e2 : k^2*y*(y^2) = k^2*y^3 := by ring
      linarith
    have h4 : 0 ≤ (q-1)*k*t*y^2 := by
      have : 0 ≤ q-1 := by linarith
      positivity
    have h5 : 0 ≤ (2*q-1)*k^2*y := by
      have : 0 ≤ 2*q-1 := by linarith
      positivity
    have e1 : (k*y)^2*y = k^2*y^3 := by ring
    have e2 : (q+2)*k^2*y^3 = k^2*q*y^3 + 2*(k^2*y^3) := by ring
    linarith
  have hC1hi : C1 ≤ q*((q+2)*k^2*y^3) := by
    rw [hC1]; exact mul_le_mul_of_nonneg_left hinner (by linarith)
  have hC2g : C2*g < C1 := by
    have h1 : 0 < g*(C1 - C2*g) := by
      have e : g*(C1 - C2*g) = C0 := by linear_combination -hT
      linarith
    have h2 := pos_of_mul_pos_right h1 hgpos.le
    linarith
  have hyDg : y^2*D*g ≤ C2*g := mul_le_mul_of_nonneg_right hC2lo hgpos.le
  have h5 : (q+7)*k < g := by nlinarith
  have h6 : q*(q+2) ≤ (q-2)*(q+7) := by nlinarith
  have h7 : q*(q+2)*k < (q-2)*g := by
    have h8 := mul_le_mul_of_nonneg_right h6 hk0
    have h9 := mul_lt_mul_of_pos_left h5 (by linarith : (0:ℤ) < q-2)
    have e1 : (q-2)*(q+7)*k = (q-2)*((q+7)*k) := by ring
    linarith
  have hA1 : 0 < y^2*g*(D - k*y*(q-2)) := by
    have : 0 < D - k*y*(q-2) := by linarith
    positivity
  have hA2 : 0 < k*y^3*((q-2)*g - q*(q+2)*k) := by
    have : 0 < (q-2)*g - q*(q+2)*k := by linarith
    have : 0 < k := by linarith
    positivity
  have e1 : y^2*g*(D - k*y*(q-2)) + k*y^3*((q-2)*g - q*(q+2)*k)
      = y^2*D*g - q*((q+2)*k^2*y^3) := by ring
  linarith

theorem crystal_core (g y z q k t m r : ℤ) (hk : 1 ≤ k) (hy : 33 ≤ y) (hq : 5 ≤ q)
    (hg : y^2 < g) (h3k : 3*k < y) (hqy : q ≤ y) (ht1 : 1 ≤ t) (htk : t < k*y)
    (htq : (q-3)*t < k*y) (hm2 : 2 ≤ m)
    (hm : y^2 - 1 = (k*y*(q-1)-t)*m)
    (hkA : k*(g+y*z) = (k*y*(q-1)-t)*r)
    (hB : g*y + z = q*(r+1))
    (hG2 : k*(g+y*z)*(g*y+z) = (k*y*(q-1)-t)*(g*y*z+1)) : False := by
  have hG1 : z*(k*y+t) = g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t) := by
    linear_combination q*hkA - (k*y*(q-1)-t)*hB
  have hPk : k^2*y^2 - k*(q-2)*t*y + t^2 - k^2*q =
      (k*y*(q-1)-t)*(k^2*q*m - k*y - t) := by
    linear_combination k^2*q*hm
  obtain ⟨D, hD⟩ : ∃ D, D = k*y*(q-1)-t := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k^2*q*m - k*y - t := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = y^2*D*E + k*q*(t*y+k) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 =
      q*(k^2*q*y^3 - (q-1)*k*t*y^2 + t^2*y - (2*q-1)*k^2*y + k*t) := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = k*q^2*y*D - (k*y+t)^2 := ⟨_, rfl⟩
  have hDT : D*(C2*g^2 - C1*g + C0) = 0 := by
    rw [hC2, hC1, hC0, hE, hD]
    linear_combination (k*y+t)^2*hG2
      - (k*y*(z*(k*y+t) + (g*((k*y*(q-1)-t)*y - q*k) - q*(k*y*(q-1)-t)))
          + g*(k*y^2+k-(k*y*(q-1)-t)*y)*(k*y+t))*hG1
      - (k*y*(q-1)-t)*y^2*g^2*hPk
  obtain ⟨hky, hDlo, hDhi, hD3, hqt⟩ := crystal_basic y q k t D hk hy hq ht1 htk htq hD
  have hT : C2*g^2 - C1*g + C0 = 0 := by
    rcases mul_eq_zero.mp hDT with h | h
    · linarith
    · exact h
  rcases lt_trichotomy E 0 with hneg | hzero | hpos
  · exact crystal_neg_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hneg
  · have hI1 : k*g*D*m = k*y*q*(r+1) - D*r := by
      rw [hD]; linear_combination (-k*g)*hm + k*y*hB - hkA
    have hgoal0 : k*q*(k*g*(y-k*m)*m - y - k*m*r) = 0 := by
      rw [hE] at hzero
      rw [hD] at hI1
      linear_combination hI1 - (g*k*m + r)*hzero
    have hkq : k*q ≠ 0 := by positivity
    have h0 : k*g*(y-k*m)*m - y - k*m*r = 0 := by
      rcases mul_eq_zero.mp hgoal0 with h | h
      · exact absurd h hkq
      · exact h
    have hmy : m ∣ y := ⟨k*g*(y-k*m) - k*r, by linear_combination -h0⟩
    have hmy2 : m ∣ y^2 - 1 := ⟨D, by rw [hm, hD]; ring⟩
    have hm1 : m ∣ 1 := by
      have h1 : m ∣ y*y := Dvd.dvd.mul_left hmy y
      have h2 := dvd_sub h1 hmy2
      have h3 : y*y - (y^2-1) = 1 := by ring
      rwa [h3] at h2
    have := Int.le_of_dvd one_pos hm1
    omega
  · exact crystal_pos_case g y q k t D E C0 C1 C2 hk hy hq hg h3k hqy ht1 htk htq hD
      hC2 hC1 hC0 hT hpos

end OMA.Helpers

open OMA.Helpers in
theorem OMA.closed_composition_h1 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro g y z d q hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl hlcm _ hlo hhi _ hgap _ _ hqy
  have hgcd : D * (g*y*z+1) = (g+y*z)*(g*y+z) := by
    rw [← hlcm]; exact Nat.gcd_mul_lcm _ _
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : g + y*z = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    rw [← hgcd, hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hyq : y*(q-1) + y = y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((y:ℤ)*((q:ℤ)-1) - D) < y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (g:ℤ) + y*z = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = ((g:ℤ)+y*z)*(g*y+z) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + y < y*q := by exact_mod_cast hlo
  have hhiZ : (y:ℤ)*q < D + 2*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q 1 ((y:ℤ)*((q:ℤ)-1) - D) m r le_rfl (by exact_mod_cast hy)
    (by exact_mod_cast hq) hgy (by push_cast; omega) (by push_cast; omega)
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)


/-!
# Step H2 of the reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1

Write A = g + y z, B = g y + z and D = gcd(A, B). With lcm(A, B) k = g y z + 1 we get
k A = D r and B = q (r + 1) where g y z + 1 = B r. Put t = k y (q - 1) - D, so 1 <= t < k y and
y^2 - 1 = D m with m >= 2. Eliminating z and r gives a quadratic C2 g^2 - C1 g + C0 = 0 whose
leading coefficient is y^2 D E + k q (t y + k) with E = k^2 q m - k y - t. If E > 0 the leading
term is too large, if E < 0 it is negative while C1 g > C0, and if E = 0 then m divides y and
y^2 - 1, so m = 1. All three cases are impossible.
-/


open OMA.Helpers in
theorem OMA.closed_composition_h2 : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro g y z d q k hg hy _ _ _ ho _ _ _ _ _ _ hq hquot _ _ _ hfirst hsecond
  intro D hDd hDl _ hk3 hlcm _ hlo hhi _ hgap _ _ hDlarge hqy
  have hgcd : D * (g*y*z+1) = k*((g+y*z)*(g*y+z)) := by
    rw [← hlcm, ← mul_assoc, Nat.gcd_mul_lcm]; ring
  obtain ⟨r, hr⟩ := hsecond
  have hBpos : 0 < g*y+z := by positivity
  have hA : k*(g + y*z) = D*r := by
    apply Nat.eq_of_mul_eq_mul_right hBpos
    calc k*(g + y*z)*(g*y+z) = k*((g+y*z)*(g*y+z)) := by ring
      _ = D*(g*y*z+1) := hgcd.symm
      _ = D*r*(g*y+z) := by rw [hr]; ring
  have hBq : g*y+z = q*(r+1) := by
    apply Nat.eq_of_mul_eq_mul_left hBpos
    have h1 : (g*y+1)*(z+1) = (g*y*z+1) + (g*y+z) := by ring
    calc (g*y+z)*(g*y+z) = (g*y+z)^2 := by ring
      _ = q*((g*y+1)*(z+1)) := hquot
      _ = (g*y+z)*(q*(r+1)) := by rw [h1, hr]; ring
  obtain ⟨m, hm⟩ := hDd
  have hy2 : 1089 ≤ y^2 := by nlinarith
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rw [mul_zero] at hm; omega
      · rw [mul_one] at hm; omega
    · exact h
  have hq1 : 1 ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have h3k : 3*k < y := by
    have h1 : 3*k*y < y*y := by
      have : y^2 = y*y := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hyq : k*y*(q-1) + k*y = k*y*q := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle : D ≤ k*y*(q-1) := by omega
  have hgapZ : ((q:ℤ)-3)*((k:ℤ)*y*((q:ℤ)-1) - D) < k*y := by
    have h := (Nat.cast_lt (α := ℤ)).mpr hgap
    push_cast [Nat.cast_sub hle, Nat.cast_sub hq1, Nat.cast_sub hq3] at h
    exact h
  have hmZ : (y:ℤ)^2 - 1 = (D:ℤ)*m := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ y^2)] at h
    exact h
  have hAZ : (k:ℤ)*(g + y*z) = (D:ℤ)*r := by exact_mod_cast hA
  have hBZ : (g:ℤ)*y + z = (q:ℤ)*(r+1) := by exact_mod_cast hBq
  have hgcdZ : (D:ℤ)*(g*y*z+1) = (k:ℤ)*(((g:ℤ)+y*z)*(g*y+z)) := by exact_mod_cast hgcd
  have hloZ : (D:ℤ) + k*y < k*y*q := by exact_mod_cast hlo
  have hhiZ : (k:ℤ)*y*q < D + 2*k*y := by exact_mod_cast hhi
  have hfirstZ : (g:ℤ) + y*z ∣ g*y*z+1 := by exact_mod_cast hfirst
  have hgy : (y:ℤ)^2 < g :=
    crystal_lower_g g y z (by exact_mod_cast hg) (by positivity) (by exact_mod_cast ho) hfirstZ
  exact crystal_core g y z q k ((k:ℤ)*y*((q:ℤ)-1) - D) m r (by exact_mod_cast (by omega : 1 ≤ k))
    (by exact_mod_cast hy) (by exact_mod_cast hq) hgy (by exact_mod_cast h3k)
    (by exact_mod_cast (by omega : q ≤ y))
    (by linarith) (by linarith) (by linarith) (by exact_mod_cast hm2)
    (by linear_combination hmZ) (by linear_combination hAZ) hBZ
    (by linear_combination -hgcdZ)

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.main OMA.closed_composition_h1 OMA.closed_composition_h2
