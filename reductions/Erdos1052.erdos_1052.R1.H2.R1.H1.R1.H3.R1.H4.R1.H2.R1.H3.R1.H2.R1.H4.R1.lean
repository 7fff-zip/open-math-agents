import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Pell

/-!
The exceptional supplier of 17 in H4 has a different obstruction according
to the parity of its exponent. For an even exponent its component contains
a prime outside 2, 5, 17, 29 and 354689 to an odd valuation. Otherwise its
squarefree part gives one of eight negative Pell equations. A positive Pell
unit for each discriminant forces the index of the putative solution to be
divisible by 17. The real coefficient of a seventeenth power of a norm
minus one unit cannot be the prescribed prime power.

For an odd exponent, the whole modulus 17^39 divides q+1. If the binary
component supplies q, the 17-free part of its exponent exceeds 644.
Otherwise q has an odd external source, whose exponent can also be stripped
of its factors of 17. The bounds use the exact factorization checks of
#74597 and the modular primality certificates of @PastaPastaPasta and
@aroth01. The valuation identity is from #56441. Pell group generation
uses Mathlib's formalization of the fundamental solution.
-/


namespace Equipo2Pell
open Pell
open Zsqrtd

/-- The reduction of successive powers of a matrix which differs from
the identity by a square-zero multiple of √D. -/
private theorem linear_image {d : ℤ} (b : Solution₁ d)
    (hx : (b.x : ZMod 289) = 1) (hz : (b.y : ZMod 289)^2 = 0) (n : ℕ) :
    (((b^n).x : ℤ) : ZMod 289) = 1 ∧
    (((b^n).y : ℤ) : ZMod 289) = n*(b.y : ZMod 289) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [Solution₁.x_mul, Solution₁.y_mul, Int.cast_add, Int.cast_mul, ih.1,
      ih.2, hx, Nat.cast_succ]
    constructor
    · linear_combination (d : ZMod 289) * (n : ZMod 289) * hz
    · ring

private theorem scalar_pow {d : ℤ} (a : Solution₁ d) (ha : (a.y : ZMod 289) = 0)
    (n : ℕ) : (((a^n).y : ℤ) : ZMod 289) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, Solution₁.y_mul, ih, ha]

/-- A concrete positive unit whose reduction has order 17 forces a
seventeenth-power decomposition of every positive unit scalar modulo 289. -/
theorem seventeenth {d : ℤ} (hd : 0 < d) (ns : ¬IsSquare d)
    (a b : Solution₁ d) (ax : 0 < a.x) (ay : 0 ≤ a.y)
    (bx : 0 < b.x) (by' : 0 ≤ b.y)
    (ha : (a.y : ZMod 289) = 0) (hx : (b.x : ZMod 289) = 1)
    (t : ℕ) (ty : (b.y : ZMod 289) = (t : ZMod 289))
    (ht : 17 ∣ t) (ht' : ¬289 ∣ t) :
    ∃ c : Solution₁ d, a = c^17 := by
  obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare hd ns
  obtain ⟨n,ena⟩ := hg.eq_pow_of_nonneg ax ay
  obtain ⟨m,emb⟩ := hg.eq_pow_of_nonneg bx by'
  have same : b^n = a^m := by rw [ena,emb,← pow_mul,← pow_mul,Nat.mul_comm m n]
  obtain ⟨w,ew⟩ := ht
  have ht2 : 289 ∣ t^2 := ⟨w^2, by rw [ew]; ring⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ht2
  push_cast at hz
  have lin := (linear_image b hx (by rw [ty]; exact hz) n).2
  rw [same, scalar_pow a ha m,ty] at lin
  have htd := (ZMod.natCast_eq_zero_iff (n*t) 289).mp (by push_cast; exact lin.symm)
  have w17 : ¬17 ∣ w := by
    intro hh
    obtain ⟨k,hk⟩ := hh
    exact ht' ⟨k,by rw [ew,hk];ring⟩
  have nin : 17∣n*w := by
    obtain ⟨k,hk⟩ := htd
    exact ⟨k,by rw [ew] at hk; linarith⟩
  obtain ⟨j,hj⟩ := ((show Nat.Prime 17 by decide).dvd_mul.mp nin).resolve_right w17
  exact ⟨g^j,by rw [ena,← pow_mul,hj,Nat.mul_comm 17 j]⟩

private theorem real17 {d : ℤ} (w : ℤ√d) (hn : w.norm = -1) :
    let r := w.re
    (w^17).re = r*(17+r^2*(816 + r^2*(11424 + r^2*(71808 + r^2*(239360 + r^2*(452608 + r^2*(487424 + r^2*(278528+r^2*65536)))))))) := by
  dsimp only
  let r := w.re
  have quad : w^2 = ((2*r : ℤ) : ℤ√d) * w + 1 := by
    ext <;> simp [r,sq,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.norm_def] at hn ⊢ <;> nlinarith
  have stepRe (n : ℕ) : (w^(n+2)).re = 2*r*(w^(n+1)).re+(w^n).re := by
    have e : w^(n+2) = ((2*r : ℤ) : ℤ√d)*w^(n+1)+w^n := by
      calc
        _ = w^n*w^2 := pow_add _ _ _
        _ = _ := by rw [quad,pow_succ];ring
    simp [e,Zsqrtd.re_mul]
  have f0 : (w^0).re = 1 := by simp
  have f1 : (w^1).re = r := by simp [r]
  have f2 : (w^2).re = 1+2*r^2 := by
    rw [stepRe 0,f1,f0]; ring
  have f3 : (w^3).re = 3*r^1+4*r^3 := by
    rw [stepRe 1,f2,f1]; ring
  have f4 : (w^4).re = 1+8*r^2+8*r^4 := by
    rw [stepRe 2,f3,f2]; ring
  have f5 : (w^5).re = 5*r^1+20*r^3+16*r^5 := by
    rw [stepRe 3,f4,f3]; ring
  have f6 : (w^6).re = 1+18*r^2+48*r^4+32*r^6 := by
    rw [stepRe 4,f5,f4]; ring
  have f7 : (w^7).re = 7*r^1+56*r^3+112*r^5+64*r^7 := by
    rw [stepRe 5,f6,f5]; ring
  have f8 : (w^8).re = 1+32*r^2+160*r^4+256*r^6+128*r^8 := by
    rw [stepRe 6,f7,f6]; ring
  have f9 : (w^9).re = 9*r^1+120*r^3+432*r^5+576*r^7+256*r^9 := by
    rw [stepRe 7,f8,f7]; ring
  have f10 : (w^10).re = 1+50*r^2+400*r^4+1120*r^6+1280*r^8+512*r^10 := by
    rw [stepRe 8,f9,f8]; ring
  have f11 : (w^11).re = 11*r^1+220*r^3+1232*r^5+2816*r^7+2816*r^9+1024*r^11 := by
    rw [stepRe 9,f10,f9]; ring
  have f12 : (w^12).re = 1+72*r^2+840*r^4+3584*r^6+6912*r^8+6144*r^10+2048*r^12 := by
    rw [stepRe 10,f11,f10]; ring
  have f13 : (w^13).re = 13*r^1+364*r^3+2912*r^5+9984*r^7+16640*r^9+13312*r^11+4096*r^13 := by
    rw [stepRe 11,f12,f11]; ring
  have f14 : (w^14).re = 1+98*r^2+1568*r^4+9408*r^6+26880*r^8+39424*r^10+28672*r^12+8192*r^14 := by
    rw [stepRe 12,f13,f12]; ring
  have f15 : (w^15).re = 15*r^1+560*r^3+6048*r^5+28800*r^7+70400*r^9+92160*r^11+61440*r^13+16384*r^15 := by
    rw [stepRe 13,f14,f13]; ring
  have f16 : (w^16).re = 1+128*r^2+2688*r^4+21504*r^6+84480*r^8+180224*r^10+212992*r^12+131072*r^14+32768*r^16 := by
    rw [stepRe 14,f15,f14]; ring
  have f17 : (w^17).re = r*(17+r^2*(816 + r^2*(11424 + r^2*(71808 + r^2*(239360 + r^2*(452608 + r^2*(487424 + r^2*(278528+r^2*65536)))))))) := by
    rw [stepRe 15,f16,f15]; ring
  exact f17

/-- Lift a seventeenth power from the positive Pell group to an element
of norm minus one. The inverse used here remains integral. -/
theorem root17 {d : ℤ} (v : ℤ√d) (hv : v.norm = -1) (c : Solution₁ d)
    (hs : v^2 = ((c : ℤ√d)^17)) :
    ∃ w : ℤ√d, w.norm = -1 ∧ w^17 = v := by
  let b : ℤ√d := (↑(c⁻¹) : ℤ√d)
  have hcb : (c : ℤ√d) * b = 1 := by
    change (↑(c * c⁻¹) : ℤ√d) = 1
    simp; rfl
  have hb : b.norm = 1 := Zsqrtd.norm_eq_one_iff_mem_unitary.mpr (c⁻¹).property
  refine ⟨v*b^8,?_,?_⟩
  · rw [Zsqrtd.norm_mul,hv]
    have bn : (b^8).norm = b.norm^8 := map_pow (Zsqrtd.normMonoidHom (d:=d)) b 8
    rw [bn,hb]; norm_num
  · calc
      (v*b^8)^17 = v*((v^2)^8*(b^136)) := by ring
      _ = v*((c : ℤ√d)*b)^136 := by rw [hs];ring
      _ = v := by rw [hcb];simp


private theorem both_dvd {q k a b : ℕ} (pr : q.Prime) (eq : q^k = a*b)
    (ha : 1<a) (hb : 1<b) : q∣a ∧ q∣b := by
  have aux {a : ℕ} (big : 1<a) (da : a∣q^k) : q∣a := by
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow pr).mp da
    cases j with
    | zero => simp at big
    | succ j => exact dvd_pow_self _ (by omega)
  constructor
  · apply aux ha; rw [eq]; exact dvd_mul_right _ _
  · apply aux hb; rw [eq]; exact dvd_mul_left _ _

private theorem prime_power_root {d : ℤ} (w : ℤ√d) (wn : w.norm = -1)
    {q k : ℕ} (pr : q.Prime) (not17 : q ≠ 17)
    (eq : ((q^k : ℕ) : ℤ) = (w^17).re) : q^k = 1607521 := by
  let r := w.re
  let t := 17+r^2*(816 + r^2*(11424 + r^2*(71808 + r^2*(239360 + r^2*(452608 + r^2*(487424 + r^2*(278528+r^2*65536)))))))
  have nn : 0 ≤ (816 + r^2*(11424 + r^2*(71808 + r^2*(239360 + r^2*(452608 + r^2*(487424 + r^2*(278528+r^2*65536))))))) := by positivity
  have tp : 1 < t := by dsimp [t]; nlinarith [mul_nonneg (sq_nonneg r) nn]
  have factor : ((q^k : ℕ) : ℤ) = r*t := eq.trans (real17 w wn)
  have rp : 0 < r := by
    by_contra! z
    have Le := mul_nonpos_of_nonpos_of_nonneg z (by omega : 0 ≤ t)
    have pp : 0 < ((q^k : ℕ) : ℤ) := by exact_mod_cast pow_pos pr.pos _
    omega
  by_cases one : r=1
  · have val : t=1607521 := by norm_num [t,one]
    rw [one,val,one_mul] at factor
    exact_mod_cast factor
  have fr : q^k = r.toNat*t.toNat := by
    have R : (r.toNat : ℤ)=r := Int.toNat_of_nonneg rp.le
    have T : (t.toNat : ℤ)=t := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (show ((q:ℤ)^k) = (r.toNat:ℤ)*(t.toNat:ℤ) by simpa [R,T] using factor)
  obtain ⟨hr,ht⟩ := both_dvd pr fr (by omega) (by omega)
  have rq : (q:ℤ)∣r := by
    have cast : (q:ℤ)∣(r.toNat:ℤ) := by exact_mod_cast hr
    simpa [Int.toNat_of_nonneg rp.le] using cast
  have tq : (q:ℤ)∣t := by
    have cast : (q:ℤ)∣(t.toNat:ℤ) := by exact_mod_cast ht
    simpa [Int.toNat_of_nonneg (by omega : 0≤t)] using cast
  have mult : (q:ℤ)∣ r^2*(816 + r^2*(11424 + r^2*(71808 + r^2*(239360 + r^2*(452608 + r^2*(487424 + r^2*(278528+r^2*65536))))))) :=
    dvd_mul_of_dvd_left (rq.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
  have z : (q:ℤ)∣17 := (dvd_add_left mult).mp tq
  have nat : q∣17 := by exact_mod_cast z
  exact (not17 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp nat)).elim




private theorem liftPow {d : ℤ} (g : Solution₁ d) (k : ℕ) :
    ((g^k : Solution₁ d) : ℤ√d) = (g : ℤ√d)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((g^k : Solution₁ d) : ℤ√d) * (g : ℤ√d) = _
    rw [ih]

theorem rule_out_kernel {D y q k : ℕ} (pr : q.Prime) (not17 : q ≠ 17)
    (dp : 0<D) (ns : ¬IsSquare (D:ℤ)) (cert : (∃ b : Solution₁ (D:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t))
    (high : 17^39 ∣ (q^k)^2+1) (evenY : 289∣y)
    (rep : (q^k)^2+1=D*y^2) : False := by
  let v : ℤ√(D : ℤ) := ⟨(q^k : ℕ), y⟩
  have vi : v.im=(y:ℤ) := rfl
  have vr : v.re=((q^k:ℕ):ℤ) := rfl
  have cast : ((q:ℤ)^k)^2+1=(D:ℤ)*(y:ℤ)^2 := by exact_mod_cast rep
  have vn : v.norm = -1 := by rw [Zsqrtd.norm_def,vr,vi];push_cast;nlinarith
  let a : Solution₁ (D:ℤ) := ⟨v^2, Zsqrtd.norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,Zsqrtd.norm_mul,vn];norm_num)⟩
  have ax : a.x = v.re^2+(D:ℤ)*v.im^2 := by
    change (v^2).re=_;rw [sq,Zsqrtd.re_mul];ring
  have ay : a.y = 2*v.re*v.im := by change (v^2).im=_;rw [sq,Zsqrtd.im_mul];ring
  have vp : 0 < v.re := by rw [vr];exact_mod_cast pow_pos pr.pos k
  have vy : 0 ≤ v.im := by rw [vi];positivity
  have av : (a.y : ZMod 289)=0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr evenY
    rw [ay,vi];push_cast;rw [hz,mul_zero]
  obtain ⟨b,bx,by',hh,t,bt,td,tn⟩ := cert
  obtain ⟨c,ac⟩ := seventeenth (by exact_mod_cast dp) ns a b
    (by rw [ax];positivity) (by rw [ay];positivity) bx by' av hh t bt td tn
  have hc : v^2 = (c : ℤ√(D:ℤ))^17 := by
    change (a : ℤ√(D:ℤ))=_;rw [ac];exact liftPow c 17
  obtain ⟨w,wn,we⟩ := root17 v vn c hc
  have small := prime_power_root w wn pr not17 (by rw [we,vr])
  rw [small] at high
  exact (by decide : ¬17^39 ∣ (1607521 : ℕ)^2+1) high

end Equipo2Pell
namespace Equipo2Pell
open Pell

private theorem power_coordinates {d : ℤ} (b : Solution₁ d) (x y z : ZMod 289)
    (hx : (b.x : ZMod 289)=x) (hy : (b.y : ZMod 289)=y) (hz : (d : ZMod 289)=z) (k : ℕ) :
    ((((b^k).x : ℤ) : ZMod 289),(((b^k).y : ℤ) : ZMod 289)) =
    Nat.rec (motive := fun _ => ZMod 289 × ZMod 289) (1,0)
      (fun _ a => (a.1*x+z*a.2*y,a.1*y+a.2*x)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    simp only [Solution₁.x_mul, Solution₁.y_mul, Int.cast_add, Int.cast_mul, hx, hy, hz]
    rw [← ih]; simp only [mul_assoc]

private theorem from_pair {d : ℤ} (b : Solution₁ d) (bx : 0<b.x) (by' : 0<b.y) (k t : ℕ)
    (h : ((((b^(k+1)).x : ℤ):ZMod 289),(((b^(k+1)).y : ℤ):ZMod 289)) = (1,(t:ZMod 289)))
    (td : 17∣t) (tn : ¬289∣t) : (∃ b : Solution₁ (d), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  exact ⟨b^(k+1),Solution₁.x_pow_pos bx _,(Solution₁.y_pow_succ_pos bx by' k).le,hx,t,hy,td,tn⟩

private theorem cert_2 : (∃ b : Solution₁ (2:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (2:ℤ) := Solution₁.mk 3 2 (by decide +kernel)
  have co := power_coordinates b 3 2 2 (by decide +kernel) (by decide +kernel) (by decide) 8
  have pair : ((((b^8).x : ℤ):ZMod 289),(((b^8).y : ℤ):ZMod 289)) = (1,51) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 7 51 pair (by decide) (by decide)

private theorem cert_170 : (∃ b : Solution₁ (170:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (170:ℤ) := Solution₁.mk 339 26 (by decide +kernel)
  have co := power_coordinates b 50 26 170 (by decide +kernel) (by decide +kernel) (by decide) 34
  have pair : ((((b^34).x : ℤ):ZMod 289),(((b^34).y : ℤ):ZMod 289)) = (1,272) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 33 272 pair (by decide) (by decide)

private theorem cert_290 : (∃ b : Solution₁ (290:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (290:ℤ) := Solution₁.mk 579 34 (by decide +kernel)
  have co := power_coordinates b 1 34 1 (by decide +kernel) (by decide +kernel) (by decide) 1
  have pair : ((((b^1).x : ℤ):ZMod 289),(((b^1).y : ℤ):ZMod 289)) = (1,34) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 0 34 pair (by decide) (by decide)

private theorem cert_3546890 : (∃ b : Solution₁ (3546890:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (3546890:ℤ) := Solution₁.mk 81399867991420483178706057988948164707546078042375448440647308751213862326114333456967876136471825021651020806319695261264829432630228546320929016052193436555160499 43221500564268187066383312444379405944539757972040511365606961522552347012242007911127859968115247027829007067854017155348408387668167334174625593663365455196190 (by decide +kernel)
  have co := power_coordinates b 129 279 282 (by decide +kernel) (by decide +kernel) (by decide) 18
  have pair : ((((b^18).x : ℤ):ZMod 289),(((b^18).y : ℤ):ZMod 289)) = (1,85) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 17 85 pair (by decide) (by decide)

private theorem cert_986 : (∃ b : Solution₁ (986:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (986:ℤ) := Solution₁.mk 49299 1570 (by decide +kernel)
  have co := power_coordinates b 169 125 119 (by decide +kernel) (by decide +kernel) (by decide) 34
  have pair : ((((b^34).x : ℤ):ZMod 289),(((b^34).y : ℤ):ZMod 289)) = (1,85) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 33 85 pair (by decide) (by decide)

private theorem cert_12059426 : (∃ b : Solution₁ (12059426:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (12059426:ℤ) := Solution₁.mk 9818501665398608983032231002934595169715057308198651553090357984413462872754259894207993109102419255962911801171589843136980558950267826016084519786916697555602241630742696313699 2827365143945311080944890676430790550057900913012585533203359821052856166874931998980535269592073608806255947605651537114578051243826774328985079883278468700477195725929456490 (by decide +kernel)
  have co := power_coordinates b 254 232 34 (by decide +kernel) (by decide +kernel) (by decide) 34
  have pair : ((((b^34).x : ℤ):ZMod 289),(((b^34).y : ℤ):ZMod 289)) = (1,204) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 33 204 pair (by decide) (by decide)

private theorem cert_20571962 : (∃ b : Solution₁ (20571962:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (20571962:ℤ) := Solution₁.mk 9141114909528411697089218924718411740880107635411596136846719485863214239479660852796964224276166419053130129247955651170266288404783765126477816316774429751398218458426076294118832030727838566884466452000901741690382052753782324117702687302098003324534652214470174804276110808054084181544502203963193092317402504852522793258212559397743814513843206604186404385023694755075604424880630139530694725546372541226805327101762591416048671105267889405138408528642824974281064824029127762278751955974752635189970607927762100648364827886865485471703167328712290440713221812499 2015400266318177026899202917527235067478574294794807419954083202430281862349612460559252359540844930227660176567720814217910832215929936579028793272479409817919642745079230005593962456491138936946915616215027922802821127439340958672300084427923427146679247061475625427670892441271603303131912362860319563360751658047783658082773600551365300638648458031999175392385966387849291825108701403245255256716529603491479193345031304515685699484507403196574979723168764828567062924232476165296536631954417096199408974761692181946445208317796376528962393833707991044620184750 (by decide +kernel)
  have co := power_coordinates b 111 122 75 (by decide +kernel) (by decide +kernel) (by decide) 6
  have pair : ((((b^6).x : ℤ):ZMod 289),(((b^6).y : ℤ):ZMod 289)) = (1,238) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 5 238 pair (by decide) (by decide)

private theorem cert_1748616770 : (∃ b : Solution₁ (1748616770:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  let b : Solution₁ (1748616770:ℤ) := Solution₁.mk 567770150667916989997150630391431734041363611661061041818081299154926374021903446547370719430676919477913742518856428158789539774071309619946833662038055949105028984873795624499991119390174713723539267379680424348797217462590742321042443237790134690054336432493320403065448110039850228613957447101132620077958619650144903472258186311067775410408189830952927266751739863441015296431312990091942863548427397610777740645256006293930081765392518562251840301152641645690669141423945507473709615847954476449597566011698638662622712183888508828929088461798806006017428616573880053429524531022682441571245529970882509187537135927757438740383061136738300316112598581335927355920935096727842854654103470313886726648017531290479491988148522281824163000215596497134548916509270294645728062283654888800482268990369297950255476039691884496623038899598421304098534618221728419003521847160855018897702442393087350051476630398553489 13577669624269526312879437772006252841443486202699972852091589862198033496729674052880842536627294590329410000755396330583612329374904803032016312967194631345582879326333470492976294658924627058204555830508944057414871107243791838649710836513962474938527877550685726560689704458175274298522334172138188861317102154961621270333801796149298952480958311772773876212947120971361380474790973702151197568273963537815315409470987065047050201001713548139554861564701080054476806807635419950413411042471353366250301689080750219747355655291969154152251588749811295187203993165393378055712402551825641153925320594849855587645972648980967084901500305251070350932568294676158867689902497994352808319228895903663719474596162329011308344256778088078077562377865845822473731408078390735822126886205013503148381370779457332613019793068316993531825935439627875600903433240043403645603984252588827130879921536644287093796139099516 (by decide +kernel)
  have co := power_coordinates b 154 101 17 (by decide +kernel) (by decide +kernel) (by decide) 17
  have pair : ((((b^17).x : ℤ):ZMod 289),(((b^17).y : ℤ):ZMod 289)) = (1,272) := co.trans (by decide +kernel)
  exact from_pair b (by decide +kernel) (by decide +kernel) 16 272 pair (by decide) (by decide)

theorem certified {d : ℕ} (h : d ∈ ({2, 170, 290, 3546890, 986, 12059426, 20571962, 1748616770} : Finset ℕ)) : (∃ b : Solution₁ (d:ℤ), 0 < b.x ∧ 0 ≤ b.y ∧
  (b.x : ZMod 289) = 1 ∧ ∃ t : ℕ, (b.y : ZMod 289) = t ∧ 17 ∣ t ∧ ¬289 ∣ t) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_2
  · exact cert_170
  · exact cert_290
  · exact cert_3546890
  · exact cert_986
  · exact cert_12059426
  · exact cert_20571962
  · exact cert_1748616770

end Equipo2Pell

namespace Equipo2Pell
open Finset



private theorem square_part {N : ℕ} (nz : N ≠ 0) :
    let S := N.primeFactors.filter (fun p => N.factorization p%2=1)
    let y := ∏ p∈N.primeFactors, p^(N.factorization p/2)
    N = (∏ p∈S,p)*y^2 := by
  dsimp only
  rw [Finset.prod_filter,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization nz).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul]
  split_ifs with h
  · rw [← pow_succ']; congr 1;omega
  · rw [one_mul];congr 1;omega

private theorem ns_mod_four {d : ℕ} (h : d%4=2) : ¬ IsSquare (d:ℤ) := by
  rintro ⟨k,hk⟩
  have c : (d:ZMod 4)=2 := by
    rw [← ZMod.natCast_mod d 4,h];rfl
  have g := congrArg (fun x : ℤ => (x : ZMod 4)) hk
  push_cast at g
  rw [c] at g
  exact (by decide : ∀ x : ZMod 4, 2 ≠ x*x) _ g

private theorem residues {x D y : ℕ} (odd : Odd x) (nd : ¬3∣x) (eq : x^2+1=D*y^2) :
    D%4=2 ∧ D%3=2 := by
  have mod4 : (x^2+1)%4=2 := by
    have h := Nat.odd_iff.mp odd
    have cases : x%4=1 ∨ x%4=3 := by omega
    have cc := ((Nat.mod_modEq x 4).pow 2).add_right 1
    change ((x%4)^2+1)%4=(x^2+1)%4 at cc
    rw [← cc]
    rcases cases with hr|hr <;> rw [hr] <;> decide
  have mod3 : (x^2+1)%3=2 := by
    have cases : x%3=1 ∨ x%3=2 := by omega
    have cc := ((Nat.mod_modEq x 3).pow 2).add_right 1
    change ((x%3)^2+1)%3=(x^2+1)%3 at cc
    rw [← cc]
    rcases cases with hr|hr <;> rw [hr] <;> decide
  rw [eq] at mod4 mod3
  have four : ∀ i j : Fin 4, (i.val*j.val^2)%4=2 → i.val=2 := by decide
  have three : ∀ i j : Fin 3, (i.val*j.val^2)%3=2 → i.val=2 := by decide
  have cm (m : ℕ) : (D%m*(y%m)^2)%m=(D*y^2)%m := (Nat.mod_modEq D m).mul ((Nat.mod_modEq y m).pow 2)
  exact ⟨four ⟨_,Nat.mod_lt D (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩ ((cm 4).trans mod4),
    three ⟨_,Nat.mod_lt D (by decide)⟩ ⟨_,Nat.mod_lt y (by decide)⟩ ((cm 3).trans mod3)⟩

theorem new_prime {q k : ℕ} (pr : q.Prime) (h2 : q≠2) (h3 : q≠3) (h17 : q≠17)
    (high : 17^39 ∣ (q^k)^2+1) :
    ∃ p ∈ ((q^k)^2+1).primeFactors, p ∉ ({2,5,17,29,354689} : Finset ℕ) ∧ ((q^k)^2+1).factorization p%2=1 := by
  classical
  let N := (q^k)^2+1
  let S := N.primeFactors.filter (fun p => N.factorization p%2=1)
  let y := ∏ p∈N.primeFactors, p^(N.factorization p/2)
  let D := ∏ p∈S,p
  have nz : N≠0 := by dsimp [N];positivity
  have rep : N=D*y^2 := square_part nz
  by_contra! no
  have sub : S ⊆ ({2,5,17,29,354689} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem,odd⟩ := Finset.mem_filter.mp hp
    by_contra outside
    exact no p mem outside odd
  have odd := (pr.odd_of_ne_two h2).pow (n:=k)
  have nd : ¬3∣q^k := fun dd => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) pr).mp
    ((show Nat.Prime 3 by decide).dvd_of_dvd_pow dd)).symm
  obtain ⟨dm4,dm3⟩ := residues odd nd rep
  have ledger : ∀ s ∈ ({2,5,17,29,354689} : Finset ℕ).powerset,
      ((∏ p∈s,p)%4=2 ∧ (∏ p∈s,p)%3=2) → (∏ p∈s,p)∈({2, 170, 290, 3546890, 986, 12059426, 20571962, 1748616770} : Finset ℕ) := by decide +kernel
  have ok := ledger S (Finset.mem_powerset.mpr sub) ⟨dm4,dm3⟩
  have dp : 0<D := by by_contra! z;have dz : D=0 := Nat.eq_zero_of_le_zero z;rw [dz] at dm4;contradiction
  have yp : y ≠ 0 := by intro h; rw [h] at rep;simp at rep
  have dlow : ¬17^2∣D := (by decide : ∀ u∈({2, 170, 290, 3546890, 986, 12059426, 20571962, 1748616770} : Finset ℕ), ¬17^2∣u) D ok
  have p17 : Nat.Prime 17 := by decide
  have vh := (p17.pow_dvd_iff_le_factorization nz).mp high
  have vd : D.factorization 17 < 2 := by
    by_contra! v;exact dlow ((p17.pow_dvd_iff_le_factorization dp.ne').mpr v)
  rw [rep,Nat.factorization_mul dp.ne' (pow_ne_zero _ yp),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at vh
  have yy : 289∣y := (p17.pow_dvd_iff_le_factorization yp (k:=2)).mpr (by clear * - vh vd;omega)
  exact rule_out_kernel pr h17 dp (ns_mod_four dm4) (certified ok) high yy rep

end Equipo2Pell
namespace Equipo2BinH4
private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    change ((fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) v f b (e / 256) ^ 256 * b ^ (e % 256)) % v = _
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_from (p b fuel : ℕ) (f : List (ℕ × ℕ))
    (hp : 1 < p) (hf : p < 256^fuel) (hfact : p - 1 = (f.map (fun pe => pe.1 ^ pe.2)).prod)
    (hpr : ∀ pe ∈ f, Nat.Prime pe.1)
    (hfull : (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b (p-1) = 1)
    (ht : f.all (fun pe => (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b ((p-1)/pe.1) != 1) = true) :
    Nat.Prime p := by
  have aux (e : ℕ) (he : e < 256^fuel) : ((fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b e : ZMod p) = (b : ZMod p)^e := by
    rw [powMod_eq p fuel b e he, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (b : ZMod p)
  · rw [← aux (p-1) (by omega), hfull, Nat.cast_one]
  · intro q hq hd
    rw [hfact] at hd
    obtain ⟨x,hx,hdx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp hx
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hpr pe hpe)).mp (hq.dvd_of_dvd_pow hdx)
    subst q
    intro hh
    have he := lt_of_le_of_lt (Nat.div_le_self (p-1) pe.1) (show p-1 < 256^fuel by omega)
    rw [← aux _ he] at hh
    have hz := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa only [Nat.cast_one] using hh)
    have hh' := List.all_eq_true.mp ht pe hpe
    simp only [bne_iff_ne] at hh'
    apply hh'
    have cross := powMod_eq p fuel b _ he
    dsimp only at cross
    rw [cross] at hz ⊢
    simpa only [Nat.mod_mod, Nat.mod_eq_of_lt hp] using hz


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_10039 : Nat.Prime 10039 := by
  apply prime_from 10039 3 2 [(2, 1), (3, 1), (7, 1), (239, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_11597 : Nat.Prime 11597 := by
  apply prime_from 11597 3 2 [(2, 2), (13, 1), (223, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_11701 : Nat.Prime 11701 := by
  apply prime_from 11701 6 2 [(2, 2), (3, 2), (5, 2), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12413 : Nat.Prime 12413 := by
  apply prime_from 12413 2 2 [(2, 2), (29, 1), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14759 : Nat.Prime 14759 := by
  apply prime_from 14759 17 2 [(2, 1), (47, 1), (157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14923 : Nat.Prime 14923 := by
  apply prime_from 14923 2 2 [(2, 1), (3, 2), (829, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_17443 : Nat.Prime 17443 := by
  apply prime_from 17443 2 2 [(2, 1), (3, 3), (17, 1), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_17449 : Nat.Prime 17449 := by
  apply prime_from 17449 14 2 [(2, 3), (3, 1), (727, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_17477 : Nat.Prime 17477 := by
  apply prime_from 17477 2 2 [(2, 2), (17, 1), (257, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_21211 : Nat.Prime 21211 := by
  apply prime_from 21211 2 2 [(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_22147 : Nat.Prime 22147 := by
  apply prime_from 22147 5 2 [(2, 1), (3, 1), (3691, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_24197 : Nat.Prime 24197 := by
  apply prime_from 24197 2 2 [(2, 2), (23, 1), (263, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_28751 : Nat.Prime 28751 := by
  apply prime_from 28751 14 2 [(2, 1), (5, 4), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_28949 : Nat.Prime 28949 := by
  apply prime_from 28949 2 2 [(2, 2), (7237, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_29587 : Nat.Prime 29587 := by
  apply prime_from 29587 2 2 [(2, 1), (3, 1), (4931, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_32933 : Nat.Prime 32933 := by
  apply prime_from 32933 2 2 [(2, 2), (8233, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_33037 : Nat.Prime 33037 := by
  apply prime_from 33037 2 2 [(2, 2), (3, 1), (2753, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_36767 : Nat.Prime 36767 := by
  apply prime_from 36767 5 2 [(2, 1), (31, 1), (593, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_37123 : Nat.Prime 37123 := by
  apply prime_from 37123 3 2 [(2, 1), (3, 1), (23, 1), (269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_38737 : Nat.Prime 38737 := by
  apply prime_from 38737 5 2 [(2, 4), (3, 2), (269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_40063 : Nat.Prime 40063 := by
  apply prime_from 40063 3 2 [(2, 1), (3, 1), (11, 1), (607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_41957 : Nat.Prime 41957 := by
  apply prime_from 41957 2 2 [(2, 2), (17, 1), (617, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_45281 : Nat.Prime 45281 := by
  apply prime_from 45281 3 2 [(2, 5), (5, 1), (283, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_53089 : Nat.Prime 53089 := by
  apply prime_from 53089 31 2 [(2, 5), (3, 1), (7, 1), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_56503 : Nat.Prime 56503 := by
  apply prime_from 56503 3 2 [(2, 1), (3, 2), (43, 1), (73, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_58901 : Nat.Prime 58901 := by
  apply prime_from 58901 2 2 [(2, 2), (5, 2), (19, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_62761 : Nat.Prime 62761 := by
  apply prime_from 62761 7 2 [(2, 3), (3, 1), (5, 1), (523, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_63533 : Nat.Prime 63533 := by
  apply prime_from 63533 3 2 [(2, 2), (7, 1), (2269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_65537 : Nat.Prime 65537 := by
  apply prime_from 65537 3 3 [(2, 16)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_65867 : Nat.Prime 65867 := by
  apply prime_from 65867 2 3 [(2, 1), (32933, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_32933
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_71789 : Nat.Prime 71789 := by
  apply prime_from 71789 2 3 [(2, 2), (131, 1), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_73943 : Nat.Prime 73943 := by
  apply prime_from 73943 5 3 [(2, 1), (11, 1), (3361, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_74521 : Nat.Prime 74521 := by
  apply prime_from 74521 13 3 [(2, 3), (3, 4), (5, 1), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_80513 : Nat.Prime 80513 := by
  apply prime_from 80513 3 3 [(2, 7), (17, 1), (37, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_81677 : Nat.Prime 81677 := by
  apply prime_from 81677 3 3 [(2, 2), (7, 1), (2917, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_82561 : Nat.Prime 82561 := by
  apply prime_from 82561 7 3 [(2, 7), (3, 1), (5, 1), (43, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_90901 : Nat.Prime 90901 := by
  apply prime_from 90901 2 3 [(2, 2), (3, 2), (5, 2), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_96497 : Nat.Prime 96497 := by
  apply prime_from 96497 3 3 [(2, 4), (37, 1), (163, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_115903 : Nat.Prime 115903 := by
  apply prime_from 115903 3 3 [(2, 1), (3, 2), (47, 1), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_116131 : Nat.Prime 116131 := by
  apply prime_from 116131 2 3 [(2, 1), (3, 1), (5, 1), (7, 2), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_117709 : Nat.Prime 117709 := by
  apply prime_from 117709 2 3 [(2, 2), (3, 1), (17, 1), (577, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_170179 : Nat.Prime 170179 := by
  apply prime_from 170179 2 3 [(2, 1), (3, 1), (113, 1), (251, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_175633 : Nat.Prime 175633 := by
  apply prime_from 175633 5 3 [(2, 4), (3, 1), (3659, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_216173 : Nat.Prime 216173 := by
  apply prime_from 216173 2 3 [(2, 2), (11, 1), (17, 3)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_226013 : Nat.Prime 226013 := by
  apply prime_from 226013 2 3 [(2, 2), (56503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_56503
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_229153 : Nat.Prime 229153 := by
  apply prime_from 229153 15 3 [(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_291727 : Nat.Prime 291727 := by
  apply prime_from 291727 5 3 [(2, 1), (3, 2), (19, 1), (853, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_321679 : Nat.Prime 321679 := by
  apply prime_from 321679 3 3 [(2, 1), (3, 3), (7, 1), (23, 1), (37, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_424273 : Nat.Prime 424273 := by
  apply prime_from 424273 5 3 [(2, 4), (3, 1), (8839, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_430139 : Nat.Prime 430139 := by
  apply prime_from 430139 2 3 [(2, 1), (431, 1), (499, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_452027 : Nat.Prime 452027 := by
  apply prime_from 452027 2 3 [(2, 1), (226013, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_226013
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_469877 : Nat.Prime 469877 := by
  apply prime_from 469877 2 3 [(2, 2), (11, 1), (59, 1), (181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_470837 : Nat.Prime 470837 := by
  apply prime_from 470837 2 3 [(2, 2), (117709, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_117709
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_546587 : Nat.Prime 546587 := by
  apply prime_from 546587 2 3 [(2, 1), (67, 1), (4079, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_585601 : Nat.Prime 585601 := by
  apply prime_from 585601 19 3 [(2, 7), (3, 1), (5, 2), (61, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_644801 : Nat.Prime 644801 := by
  apply prime_from 644801 3 3 [(2, 6), (5, 2), (13, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_952229 : Nat.Prime 952229 := by
  apply prime_from 952229 2 3 [(2, 2), (101, 1), (2357, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_953431 : Nat.Prime 953431 := by
  apply prime_from 953431 3 3 [(2, 1), (3, 1), (5, 1), (61, 1), (521, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_971851 : Nat.Prime 971851 := by
  apply prime_from 971851 3 3 [(2, 1), (3, 1), (5, 2), (11, 1), (19, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1231721 : Nat.Prime 1231721 := by
  apply prime_from 1231721 3 3 [(2, 3), (5, 1), (7, 1), (53, 1), (83, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1921771 : Nat.Prime 1921771 := by
  apply prime_from 1921771 2 3 [(2, 1), (3, 2), (5, 1), (131, 1), (163, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1922519 : Nat.Prime 1922519 := by
  apply prime_from 1922519 11 3 [(2, 1), (13, 1), (73943, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_73943
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2074753 : Nat.Prime 2074753 := by
  apply prime_from 2074753 5 3 [(2, 7), (3, 2), (1801, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2346977 : Nat.Prime 2346977 := by
  apply prime_from 2346977 3 3 [(2, 5), (71, 1), (1033, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2494069 : Nat.Prime 2494069 := by
  apply prime_from 2494069 10 3 [(2, 2), (3, 1), (307, 1), (677, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2894911 : Nat.Prime 2894911 := by
  apply prime_from 2894911 3 3 [(2, 1), (3, 1), (5, 1), (96497, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_96497
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3028147 : Nat.Prime 3028147 := by
  apply prime_from 3028147 2 3 [(2, 1), (3, 1), (11, 2), (43, 1), (97, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3111223 : Nat.Prime 3111223 := by
  apply prime_from 3111223 3 3 [(2, 1), (3, 1), (31, 1), (43, 1), (389, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3513607 : Nat.Prime 3513607 := by
  apply prime_from 3513607 6 3 [(2, 1), (3, 1), (585601, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_585601
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3720697 : Nat.Prime 3720697 := by
  apply prime_from 3720697 13 3 [(2, 3), (3, 1), (7, 1), (22147, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_22147
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_4647523 : Nat.Prime 4647523 := by
  apply prime_from 4647523 2 3 [(2, 1), (3, 1), (11, 1), (67, 1), (1051, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_4988699 : Nat.Prime 4988699 := by
  apply prime_from 4988699 2 3 [(2, 1), (11, 1), (13, 1), (17443, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_17443
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_5129671 : Nat.Prime 5129671 := by
  apply prime_from 5129671 6 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (1879, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_5304641 : Nat.Prime 5304641 := by
  apply prime_from 5304641 3 3 [(2, 6), (5, 1), (11, 2), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6012089 : Nat.Prime 6012089 := by
  apply prime_from 6012089 3 3 [(2, 3), (43, 1), (17477, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_17477
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6700417 : Nat.Prime 6700417 := by
  apply prime_from 6700417 5 3 [(2, 7), (3, 1), (17449, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_17449
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_8299013 : Nat.Prime 8299013 := by
  apply prime_from 8299013 2 3 [(2, 2), (2074753, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_2074753
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_8475067 : Nat.Prime 8475067 := by
  apply prime_from 8475067 2 3 [(2, 1), (3, 2), (470837, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_470837
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_9397541 : Nat.Prime 9397541 := by
  apply prime_from 9397541 2 3 [(2, 2), (5, 1), (469877, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_469877
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12248783 : Nat.Prime 12248783 := by
  apply prime_from 12248783 5 3 [(2, 1), (7, 1), (13, 2), (31, 1), (167, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12444893 : Nat.Prime 12444893 := by
  apply prime_from 12444893 2 3 [(2, 2), (3111223, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_3111223
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12774233 : Nat.Prime 12774233 := by
  apply prime_from 12774233 3 3 [(2, 3), (19, 1), (31, 1), (2711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12885071 : Nat.Prime 12885071 := by
  apply prime_from 12885071 11 3 [(2, 1), (5, 1), (11, 1), (41, 1), (2857, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12896021 : Nat.Prime 12896021 := by
  apply prime_from 12896021 2 3 [(2, 2), (5, 1), (644801, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_644801
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_13348109 : Nat.Prime 13348109 := by
  apply prime_from 13348109 2 3 [(2, 2), (19, 1), (175633, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_175633
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14267419 : Nat.Prime 14267419 := by
  apply prime_from 14267419 2 3 [(2, 1), (3, 1), (11, 1), (216173, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_216173
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14334031 : Nat.Prime 14334031 := by
  apply prime_from 14334031 6 3 [(2, 1), (3, 3), (5, 1), (53089, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_53089
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14780653 : Nat.Prime 14780653 := by
  apply prime_from 14780653 2 3 [(2, 2), (3, 1), (1231721, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1231721
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_16598027 : Nat.Prime 16598027 := by
  apply prime_from 16598027 2 3 [(2, 1), (8299013, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_8299013
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_17161759 : Nat.Prime 17161759 := by
  apply prime_from 17161759 3 4 [(2, 1), (3, 2), (953431, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_953431
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_19217711 : Nat.Prime 19217711 := by
  apply prime_from 19217711 7 4 [(2, 1), (5, 1), (1921771, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1921771
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_22253377 : Nat.Prime 22253377 := by
  apply prime_from 22253377 5 4 [(2, 6), (3, 1), (115903, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_115903
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_25781083 : Nat.Prime 25781083 := by
  apply prime_from 25781083 5 4 [(2, 1), (3, 1), (37, 1), (116131, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_116131
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_27242021 : Nat.Prime 27242021 := by
  apply prime_from 27242021 14 4 [(2, 2), (5, 1), (13, 1), (29, 1), (3613, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_29515699 : Nat.Prime 29515699 := by
  apply prime_from 29515699 2 4 [(2, 1), (3, 3), (546587, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_546587
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_35859877 : Nat.Prime 35859877 := by
  apply prime_from 35859877 2 4 [(2, 2), (3, 1), (13, 1), (457, 1), (503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_39240293 : Nat.Prime 39240293 := by
  apply prime_from 39240293 2 4 [(2, 2), (7, 1), (13, 1), (67, 1), (1609, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_46519273 : Nat.Prime 46519273 := by
  apply prime_from 46519273 5 4 [(2, 3), (3, 4), (71789, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_71789
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_59675503 : Nat.Prime 59675503 := by
  apply prime_from 59675503 3 4 [(2, 1), (3, 1), (151, 1), (65867, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65867
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_93009629 : Nat.Prime 93009629 := by
  apply prime_from 93009629 2 4 [(2, 2), (61, 1), (89, 1), (4283, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_119782433 : Nat.Prime 119782433 := by
  apply prime_from 119782433 3 4 [(2, 5), (7, 1), (11, 1), (173, 1), (281, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_143439509 : Nat.Prime 143439509 := by
  apply prime_from 143439509 2 4 [(2, 2), (35859877, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_35859877
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_158015783 : Nat.Prime 158015783 := by
  apply prime_from 158015783 5 4 [(2, 1), (17, 1), (4647523, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4647523
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_160850491 : Nat.Prime 160850491 := by
  apply prime_from 160850491 7 4 [(2, 1), (3, 1), (5, 1), (1103, 1), (4861, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_184481113 : Nat.Prime 184481113 := by
  apply prime_from 184481113 15 4 [(2, 3), (3, 1), (37, 1), (83, 1), (2503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_231769777 : Nat.Prime 231769777 := by
  apply prime_from 231769777 5 4 [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1), (181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_258697207 : Nat.Prime 258697207 := by
  apply prime_from 258697207 5 4 [(2, 1), (3, 3), (1381, 1), (3469, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_267034133 : Nat.Prime 267034133 := by
  apply prime_from 267034133 2 4 [(2, 2), (19, 1), (3513607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3513607
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_306705671 : Nat.Prime 306705671 := by
  apply prime_from 306705671 23 4 [(2, 1), (5, 1), (17, 1), (43, 1), (41957, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_41957
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_414570151 : Nat.Prime 414570151 := by
  apply prime_from 414570151 3 4 [(2, 1), (3, 5), (5, 2), (149, 1), (229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_426673421 : Nat.Prime 426673421 := by
  apply prime_from 426673421 2 4 [(2, 2), (5, 1), (67, 1), (149, 1), (2137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_474380017 : Nat.Prime 474380017 := by
  apply prime_from 474380017 5 4 [(2, 4), (3, 1), (11, 2), (81677, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_81677
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_544840421 : Nat.Prime 544840421 := by
  apply prime_from 544840421 2 4 [(2, 2), (5, 1), (27242021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_27242021
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_549364103 : Nat.Prime 549364103 := by
  apply prime_from 549364103 5 4 [(2, 1), (7, 1), (39240293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_39240293
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_616318177 : Nat.Prime 616318177 := by
  apply prime_from 616318177 5 4 [(2, 5), (3, 1), (37, 1), (167, 1), (1039, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_801572501 : Nat.Prime 801572501 := by
  apply prime_from 801572501 2 4 [(2, 2), (5, 4), (83, 1), (3863, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1406926747 : Nat.Prime 1406926747 := by
  apply prime_from 1406926747 2 4 [(2, 1), (3, 5), (2894911, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2894911
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1562147729 : Nat.Prime 1562147729 := by
  apply prime_from 1562147729 3 4 [(2, 4), (4603, 1), (21211, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21211
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1860713119 : Nat.Prime 1860713119 := by
  apply prime_from 1860713119 3 4 [(2, 1), (3, 2), (11, 1), (9397541, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9397541
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2232231097 : Nat.Prime 2232231097 := by
  apply prime_from 2232231097 5 4 [(2, 3), (3, 1), (93009629, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_93009629
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2301477509 : Nat.Prime 2301477509 := by
  apply prime_from 2301477509 2 4 [(2, 2), (11, 1), (1409, 1), (37123, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_37123
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2370148021 : Nat.Prime 2370148021 := by
  apply prime_from 2370148021 2 4 [(2, 2), (3, 3), (5, 1), (1931, 1), (2273, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2491255997 : Nat.Prime 2491255997 := by
  apply prime_from 2491255997 2 4 [(2, 2), (9803, 1), (63533, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_63533
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2931542417 : Nat.Prime 2931542417 := by
  apply prime_from 2931542417 3 4 [(2, 4), (11, 1), (1913, 1), (8707, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3249797293 : Nat.Prime 3249797293 := by
  apply prime_from 3249797293 2 4 [(2, 2), (3, 2), (7, 1), (12896021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12896021
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3269042527 : Nat.Prime 3269042527 := by
  apply prime_from 3269042527 3 4 [(2, 1), (3, 1), (544840421, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_544840421
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_4282290967 : Nat.Prime 4282290967 := by
  apply prime_from 4282290967 3 4 [(2, 1), (3, 1), (43, 1), (16598027, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_16598027
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_4852463129 : Nat.Prime 4852463129 := by
  apply prime_from 4852463129 3 5 [(2, 3), (193, 1), (271, 1), (11597, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11597
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6049320763 : Nat.Prime 6049320763 := by
  apply prime_from 6049320763 2 5 [(2, 1), (3, 1), (137, 1), (1213, 1), (6067, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6325213073 : Nat.Prime 6325213073 := by
  apply prime_from 6325213073 3 5 [(2, 4), (23, 1), (101, 1), (170179, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_170179
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_21119749943 : Nat.Prime 21119749943 := by
  apply prime_from 21119749943 5 5 [(2, 1), (227, 1), (46519273, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_46519273
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_22082808313 : Nat.Prime 22082808313 := by
  apply prime_from 22082808313 7 5 [(2, 3), (3, 2), (306705671, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_306705671
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_32326799521 : Nat.Prime 32326799521 := by
  apply prime_from 32326799521 19 5 [(2, 5), (3, 1), (5, 1), (14923, 1), (4513, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14923
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_43872038849 : Nat.Prime 43872038849 := by
  apply prime_from 43872038849 3 5 [(2, 6), (11, 1), (41, 1), (307, 1), (4951, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_92691626509 : Nat.Prime 92691626509 := by
  apply prime_from 92691626509 6 5 [(2, 2), (3, 4), (13, 1), (31, 1), (131, 1), (5419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_96726041189 : Nat.Prime 96726041189 := by
  apply prime_from 96726041189 2 5 [(2, 2), (7, 1), (241, 1), (14334031, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14334031
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_97756123781 : Nat.Prime 97756123781 := by
  apply prime_from 97756123781 2 5 [(2, 2), (5, 1), (7, 1), (29, 1), (601, 1), (40063, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_40063
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_111147445919 : Nat.Prime 111147445919 := by
  apply prime_from 111147445919 11 5 [(2, 1), (17, 1), (3269042527, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3269042527
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_142585292977 : Nat.Prime 142585292977 := by
  apply prime_from 142585292977 5 5 [(2, 4), (3, 1), (7, 1), (19, 1), (113, 1), (239, 1), (827, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_172186773197 : Nat.Prime 172186773197 := by
  apply prime_from 172186773197 2 5 [(2, 2), (139, 1), (36767, 1), (8423, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_36767
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_224561296787 : Nat.Prime 224561296787 := by
  apply prime_from 224561296787 2 5 [(2, 1), (71, 1), (317, 1), (4988699, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4988699
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_230648449469 : Nat.Prime 230648449469 := by
  apply prime_from 230648449469 2 5 [(2, 2), (89, 1), (337, 1), (1922519, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1922519
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_234750705919 : Nat.Prime 234750705919 := by
  apply prime_from 234750705919 3 5 [(2, 1), (3, 1), (17, 1), (2301477509, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2301477509
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_302158337777 : Nat.Prime 302158337777 := by
  apply prime_from 302158337777 3 5 [(2, 4), (73, 1), (258697207, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_258697207
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_353324933009 : Nat.Prime 353324933009 := by
  apply prime_from 353324933009 3 5 [(2, 4), (22082808313, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_22082808313
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_487824887233 : Nat.Prime 487824887233 := by
  apply prime_from 487824887233 5 5 [(2, 6), (3, 5), (1091, 1), (28751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_28751
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1070572741751 : Nat.Prime 1070572741751 := by
  apply prime_from 1070572741751 7 5 [(2, 1), (5, 3), (4282290967, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4282290967
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1150846739177 : Nat.Prime 1150846739177 := by
  apply prime_from 1150846739177 3 6 [(2, 3), (347, 1), (414570151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_414570151
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1181818467481 : Nat.Prime 1181818467481 := by
  apply prime_from 1181818467481 13 6 [(2, 3), (3, 1), (5, 1), (7, 1), (1406926747, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1406926747
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1983342450029 : Nat.Prime 1983342450029 := by
  apply prime_from 1983342450029 2 6 [(2, 2), (23, 1), (1511, 1), (14267419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14267419
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2543176502813 : Nat.Prime 2543176502813 := by
  apply prime_from 2543176502813 2 6 [(2, 2), (11, 1), (37, 1), (1562147729, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1562147729
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_29603892066761 : Nat.Prime 29603892066761 := by
  apply prime_from 29603892066761 3 6 [(2, 3), (5, 1), (11, 1), (1381, 1), (3301, 1), (14759, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14759
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_52986524538449 : Nat.Prime 52986524538449 := by
  apply prime_from 52986524538449 3 6 [(2, 4), (19, 1), (443, 1), (6269, 1), (62761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_62761
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_62455376674573 : Nat.Prime 62455376674573 := by
  apply prime_from 62455376674573 6 6 [(2, 2), (3, 1), (7, 1), (23, 1), (32326799521, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_32326799521
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_105151101546397 : Nat.Prime 105151101546397 := by
  apply prime_from 105151101546397 2 6 [(2, 2), (3, 1), (29, 1), (302158337777, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_302158337777
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_153531760964941 : Nat.Prime 153531760964941 := by
  apply prime_from 153531760964941 11 6 [(2, 2), (3, 3), (5, 1), (47, 1), (6049320763, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_6049320763
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_249821506698293 : Nat.Prime 249821506698293 := by
  apply prime_from 249821506698293 2 6 [(2, 2), (62455376674573, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_62455376674573
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_270021246450149 : Nat.Prime 270021246450149 := by
  apply prime_from 270021246450149 2 6 [(2, 2), (103, 1), (1193, 1), (549364103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_549364103
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_482977853188087 : Nat.Prime 482977853188087 := by
  apply prime_from 482977853188087 3 7 [(2, 1), (3, 1), (349, 1), (230648449469, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_230648449469
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_494948975616037 : Nat.Prime 494948975616037 := by
  apply prime_from 494948975616037 2 7 [(2, 2), (3, 2), (89, 1), (12413, 1), (12444893, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12413
  · exact p_12444893
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_594166681873927 : Nat.Prime 594166681873927 := by
  apply prime_from 594166681873927 3 7 [(2, 1), (3, 5), (7, 1), (239, 1), (293, 1), (2494069, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2494069
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_654835298849531 : Nat.Prime 654835298849531 := by
  apply prime_from 654835298849531 2 7 [(2, 1), (5, 1), (677, 1), (96726041189, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_96726041189
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_661225890731381 : Nat.Prime 661225890731381 := by
  apply prime_from 661225890731381 2 7 [(2, 2), (5, 1), (13, 1), (2543176502813, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2543176502813
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1515091275310643 : Nat.Prime 1515091275310643 := by
  apply prime_from 1515091275310643 2 7 [(2, 1), (641, 1), (1181818467481, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1181818467481
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1807061953829411 : Nat.Prime 1807061953829411 := by
  apply prime_from 1807061953829411 6 7 [(2, 1), (5, 1), (3028147, 1), (59675503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3028147
  · exact p_59675503
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6483388524044057 : Nat.Prime 6483388524044057 := by
  apply prime_from 6483388524044057 3 7 [(2, 3), (757, 1), (1070572741751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1070572741751
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_8421128741771149 : Nat.Prime 8421128741771149 := by
  apply prime_from 8421128741771149 2 7 [(2, 2), (3, 1), (13, 2), (28949, 1), (143439509, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_28949
  · exact p_143439509
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12328449901190419 : Nat.Prime 12328449901190419 := by
  apply prime_from 12328449901190419 2 7 [(2, 1), (3, 1), (12774233, 1), (160850491, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12774233
  · exact p_160850491
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12375752136761179 : Nat.Prime 12375752136761179 := by
  apply prime_from 12375752136761179 3 7 [(2, 1), (3, 3), (11, 3), (172186773197, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_172186773197
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_44581062186197401 : Nat.Prime 44581062186197401 := by
  apply prime_from 44581062186197401 26 7 [(2, 3), (3, 1), (5, 2), (23, 1), (29, 1), (47, 1), (2370148021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2370148021
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_45008803679780651 : Nat.Prime 45008803679780651 := by
  apply prime_from 45008803679780651 6 7 [(2, 1), (5, 2), (23, 1), (31, 1), (229, 1), (373, 1), (14780653, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14780653
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_91784998728487271 : Nat.Prime 91784998728487271 := by
  apply prime_from 91784998728487271 7 8 [(2, 1), (5, 1), (61, 1), (952229, 1), (158015783, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_952229
  · exact p_158015783
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply prime_from 99183883609707151 15 8 [(2, 1), (3, 1), (5, 2), (661225890731381, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_661225890731381
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_148509025641134149 : Nat.Prime 148509025641134149 := by
  apply prime_from 148509025641134149 2 8 [(2, 2), (3, 1), (12375752136761179, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12375752136761179
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_305018812971411529 : Nat.Prime 305018812971411529 := by
  apply prime_from 305018812971411529 47 8 [(2, 3), (3, 1), (11, 2), (17, 1), (31, 1), (113, 1), (321679, 1), (5483, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_321679
  · exact (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1675338575649436193 : Nat.Prime 1675338575649436193 := by
  apply prime_from 1675338575649436193 3 8 [(2, 5), (11, 1), (31, 1), (153531760964941, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_153531760964941
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_8424522828752714083 : Nat.Prime 8424522828752714083 := by
  apply prime_from 8424522828752714083 2 8 [(2, 1), (3, 2), (7, 1), (37, 1), (1807061953829411, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1807061953829411
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_14189089642670811181 : Nat.Prime 14189089642670811181 := by
  apply prime_from 14189089642670811181 2 8 [(2, 2), (3, 1), (5, 1), (13, 1), (173, 1), (105151101546397, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_105151101546397
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply prime_from 18446744069414584321 7 8 [(2, 32), (3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65537
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_21979146016022698891 : Nat.Prime 21979146016022698891 := by
  apply prime_from 21979146016022698891 2 9 [(2, 1), (3, 2), (5, 1), (29, 1), (8421128741771149, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_8421128741771149
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_34993397813102657363 : Nat.Prime 34993397813102657363 := by
  apply prime_from 34993397813102657363 2 9 [(2, 1), (7, 1), (73, 1), (557, 1), (33037, 1), (1860713119, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_33037
  · exact p_1860713119
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_59105668059197932127 : Nat.Prime 59105668059197932127 := by
  apply prime_from 59105668059197932127 5 9 [(2, 1), (29, 1), (37, 1), (8475067, 1), (3249797293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_8475067
  · exact p_3249797293
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2860730123226737535469 : Nat.Prime 2860730123226737535469 := by
  apply prime_from 2860730123226737535469 6 9 [(2, 2), (3, 2), (29, 1), (19217711, 1), (142585292977, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_19217711
  · exact p_142585292977
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2908583487240515402687 : Nat.Prime 2908583487240515402687 := by
  apply prime_from 2908583487240515402687 5 9 [(2, 1), (103, 1), (2232231097, 1), (6325213073, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2232231097
  · exact p_6325213073
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_3819771952480714520041 : Nat.Prime 3819771952480714520041 := by
  apply prime_from 3819771952480714520041 23 9 [(2, 3), (3, 1), (5, 1), (19, 1), (1675338575649436193, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1675338575649436193
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_4746702767461106214299 : Nat.Prime 4746702767461106214299 := by
  apply prime_from 4746702767461106214299 2 10 [(2, 1), (31, 1), (251, 1), (305018812971411529, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_305018812971411529
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_5388330135354573731327 : Nat.Prime 5388330135354573731327 := by
  apply prime_from 5388330135354573731327 5 10 [(2, 1), (149, 1), (197, 1), (91784998728487271, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_91784998728487271
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply prime_from 6963303732703100243107 5 10 [(2, 1), (3, 1), (11701, 1), (99183883609707151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11701
  · exact p_99183883609707151
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_13076104954312123998277 : Nat.Prime 13076104954312123998277 := by
  apply prime_from 13076104954312123998277 2 10 [(2, 2), (3, 1), (4852463129, 1), (224561296787, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4852463129
  · exact p_224561296787
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_67039754235538435581001 : Nat.Prime 67039754235538435581001 := by
  apply prime_from 67039754235538435581001 13 10 [(2, 3), (3, 1), (5, 3), (1153, 1), (82561, 1), (234750705919, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_82561
  · exact p_234750705919
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply prime_from 161570233917996756046751 7 10 [(2, 1), (5, 3), (113, 1), (137, 1), (2503, 1), (971851, 1), (17161759, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_971851
  · exact p_17161759
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_244848228024120010140271 : Nat.Prime 244848228024120010140271 := by
  apply prime_from 244848228024120010140271 3 10 [(2, 1), (3, 1), (5, 1), (7, 1), (457, 1), (647, 1), (1451, 1), (452027, 1), (6012089, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_452027
  · exact p_6012089
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply prime_from 252859540275487731718277 2 10 [(2, 2), (97, 1), (430139, 1), (1515091275310643, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_430139
  · exact p_1515091275310643
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_804477050826461226972013 : Nat.Prime 804477050826461226972013 := by
  apply prime_from 804477050826461226972013 2 10 [(2, 2), (3, 1), (67039754235538435581001, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_67039754235538435581001
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1633786336567229381932859 : Nat.Prime 1633786336567229381932859 := by
  apply prime_from 1633786336567229381932859 2 11 [(2, 1), (103, 1), (13348109, 1), (594166681873927, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_13348109
  · exact p_594166681873927
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6252267977895537819446231 : Nat.Prime 6252267977895537819446231 := by
  apply prime_from 6252267977895537819446231 13 11 [(2, 1), (5, 1), (21119749943, 1), (29603892066761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21119749943
  · exact p_29603892066761
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_17698495118182146993384287 : Nat.Prime 17698495118182146993384287 := by
  apply prime_from 17698495118182146993384287 5 11 [(2, 1), (11, 1), (804477050826461226972013, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_804477050826461226972013
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_266237335768145697199958069 : Nat.Prime 266237335768145697199958069 := by
  apply prime_from 266237335768145697199958069 2 11 [(2, 2), (24197, 1), (424273, 1), (6483388524044057, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_24197
  · exact p_424273
  · exact p_6483388524044057
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_48432859349712180667538561609 : Nat.Prime 48432859349712180667538561609 := by
  apply prime_from 48432859349712180667538561609 3 12 [(2, 3), (426673421, 1), (14189089642670811181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_426673421
  · exact p_14189089642670811181
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_110403121934249582512258723549 : Nat.Prime 110403121934249582512258723549 := by
  apply prime_from 110403121934249582512258723549 6 13 [(2, 2), (3, 1), (37, 1), (29515699, 1), (8424522828752714083, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_29515699
  · exact p_8424522828752714083
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_208852918659720804842333565823 : Nat.Prime 208852918659720804842333565823 := by
  apply prime_from 208852918659720804842333565823 3 13 [(2, 1), (3, 3), (7, 1), (43, 1), (2707, 1), (4746702767461106214299, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4746702767461106214299
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_392198651818916377373395799921 : Nat.Prime 392198651818916377373395799921 := by
  apply prime_from 392198651818916377373395799921 3 13 [(2, 4), (5, 1), (277, 1), (17698495118182146993384287, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_17698495118182146993384287
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_27757916351158460091419260401977 : Nat.Prime 27757916351158460091419260401977 := by
  apply prime_from 27757916351158460091419260401977 3 14 [(2, 3), (8641, 1), (74521, 1), (5388330135354573731327, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_74521
  · exact p_5388330135354573731327
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_36479107607750631229071812618741 : Nat.Prime 36479107607750631229071812618741 := by
  apply prime_from 36479107607750631229071812618741 2 14 [(2, 2), (5, 1), (291727, 1), (6252267977895537819446231, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_291727
  · exact p_6252267977895537819446231
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1316290420908171460047295585884961457 : Nat.Prime 1316290420908171460047295585884961457 := by
  apply prime_from 1316290420908171460047295585884961457 3 15 [(2, 4), (41, 1), (44581062186197401, 1), (45008803679780651, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_44581062186197401
  · exact p_45008803679780651
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_7641174987033350348121556196765455667 : Nat.Prime 7641174987033350348121556196765455667 := by
  apply prime_from 7641174987033350348121556196765455667 2 16 [(2, 1), (267034133, 1), (52986524538449, 1), (270021246450149, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_267034133
  · exact p_52986524538449
  · exact p_270021246450149
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_39154076560113610487929349028530941903 : Nat.Prime 39154076560113610487929349028530941903 := by
  apply prime_from 39154076560113610487929349028530941903 5 16 [(2, 1), (3, 1), (11, 1), (12248783, 1), (48432859349712180667538561609, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12248783
  · exact p_48432859349712180667538561609
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_250068846624099169831517034867709557791 : Nat.Prime 250068846624099169831517034867709557791 := by
  apply prime_from 250068846624099169831517034867709557791 7 16 [(2, 1), (5, 1), (58901, 1), (111147445919, 1), (3819771952480714520041, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_58901
  · exact p_111147445919
  · exact p_3819771952480714520041
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_748835148729268334115912507283014655367 : Nat.Prime 748835148729268334115912507283014655367 := by
  apply prime_from 748835148729268334115912507283014655367 7 17 [(2, 1), (7, 2), (7641174987033350348121556196765455667, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_7641174987033350348121556196765455667
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply prime_from 275509565477848842604777623828011666349761 3 18 [(2, 6), (5, 1), (11, 1), (9767, 1), (1150846739177, 1), (6963303732703100243107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1150846739177
  · exact p_6963303732703100243107
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply prime_from 20988936657440586486151264256610222593863921 17 18 [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (97, 1), (109, 1), (241, 1), (257, 1), (433, 1), (577, 1), (673, 1), (38737, 1), (487824887233, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_38737
  · exact p_487824887233
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1367423795137569629093068960789941230917302631 : Nat.Prime 1367423795137569629093068960789941230917302631 := by
  apply prime_from 1367423795137569629093068960789941230917302631 6 19 [(2, 1), (3, 1), (5, 1), (23, 1), (31, 1), (21979146016022698891, 1), (2908583487240515402687, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21979146016022698891
  · exact p_2908583487240515402687
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_346903339159490503257353731380033931901796756347 : Nat.Prime 346903339159490503257353731380033931901796756347 := by
  apply prime_from 346903339159490503257353731380033931901796756347 2 20 [(2, 1), (7, 1), (31, 1), (10039, 1), (29587, 1), (12885071, 1), (208852918659720804842333565823, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10039
  · exact p_29587
  · exact p_12885071
  · exact p_208852918659720804842333565823
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_12072931334429881212419915643135148981591799487011 : Nat.Prime 12072931334429881212419915643135148981591799487011 := by
  apply prime_from 12072931334429881212419915643135148981591799487011 2 21 [(2, 1), (5, 1), (173, 1), (307, 1), (90901, 1), (250068846624099169831517034867709557791, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_90901
  · exact p_250068846624099169831517034867709557791
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_190374597852954538199225121833066632780162457369618243 : Nat.Prime 190374597852954538199225121833066632780162457369618243 := by
  apply prime_from 190374597852954538199225121833066632780162457369618243 2 23 [(2, 1), (7, 1), (197, 1), (45281, 1), (249821506698293, 1), (494948975616037, 1), (12328449901190419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_45281
  · exact p_249821506698293
  · exact p_494948975616037
  · exact p_12328449901190419
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply prime_from 302231429220543108236732017630881391885393600268795969 3 23 [(2, 6), (79, 1), (2491255997, 1), (148509025641134149, 1), (161570233917996756046751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2491255997
  · exact p_148509025641134149
  · exact p_161570233917996756046751
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_9592794118360751641950404267038905517433819318894400203758864210306361441 : Nat.Prime 9592794118360751641950404267038905517433819318894400203758864210306361441 := by
  apply prime_from 9592794118360751641950404267038905517433819318894400203758864210306361441 3 31 [(2, 5), (5, 1), (1153, 1), (654835298849531, 1), (2860730123226737535469, 1), (27757916351158460091419260401977, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_654835298849531
  · exact p_2860730123226737535469
  · exact p_27757916351158460091419260401977
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_264300663549075429239017538365455924816336589874178514413964226722360870422433 : Nat.Prime 264300663549075429239017538365455924816336589874178514413964226722360870422433 := by
  apply prime_from 264300663549075429239017538365455924816336589874178514413964226722360870422433 11 33 [(2, 5), (3, 1), (7, 1), (41, 1), (9592794118360751641950404267038905517433819318894400203758864210306361441, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9592794118360751641950404267038905517433819318894400203758864210306361441
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply prime_from 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 3 34 [(2, 7), (17, 1), (37, 1), (252859540275487731718277, 1), (302231429220543108236732017630881391885393600268795969, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_252859540275487731718277
  · exact p_302231429220543108236732017630881391885393600268795969
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849 : Nat.Prime 50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849 := by
  apply prime_from 50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849 3 41 [(2, 5), (7, 2), (19, 1), (1433, 1), (92691626509, 1), (36479107607750631229071812618741, 1), (346903339159490503257353731380033931901796756347, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_92691626509
  · exact p_36479107607750631229071812618741
  · exact p_346903339159490503257353731380033931901796756347
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply prime_from 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 29 44 [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (257, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (65537, 1), (229153, 1), (5304641, 1), (119782433, 1), (2931542417, 1), (43872038849, 1), (275509565477848842604777623828011666349761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65537
  · exact p_229153
  · exact p_5304641
  · exact p_119782433
  · exact p_2931542417
  · exact p_43872038849
  · exact p_275509565477848842604777623828011666349761
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 : Nat.Prime 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 := by
  apply prime_from 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 15 45 [(2, 6), (5, 3), (97, 1), (34993397813102657363, 1), (39154076560113610487929349028530941903, 1), (1367423795137569629093068960789941230917302631, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_34993397813102657363
  · exact p_39154076560113610487929349028530941903
  · exact p_1367423795137569629093068960789941230917302631
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881 : Nat.Prime 71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881 := by
  apply prime_from 71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881 6 47 [(2, 4), (5, 1), (19, 1), (29, 1), (443, 1), (863, 1), (2346977, 1), (474380017, 1), (801572501, 1), (392198651818916377373395799921, 1), (12072931334429881212419915643135148981591799487011, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2346977
  · exact p_474380017
  · exact p_801572501
  · exact p_392198651818916377373395799921
  · exact p_12072931334429881212419915643135148981591799487011
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  apply prime_from 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 59 49 [(2, 12), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (257, 1), (641, 1), (673, 1), (65537, 1), (6700417, 1), (22253377, 1), (1983342450029, 1), (18446744069414584321, 1), (59105668059197932127, 1), (13076104954312123998277, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65537
  · exact p_6700417
  · exact p_22253377
  · exact p_1983342450029
  · exact p_18446744069414584321
  · exact p_59105668059197932127
  · exact p_13076104954312123998277
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881 : Nat.Prime 93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881 := by
  apply prime_from 93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881 3 49 [(2, 4), (5, 1), (137, 1), (8291, 1), (3720697, 1), (482977853188087, 1), (1633786336567229381932859, 1), (266237335768145697199958069, 1), (1316290420908171460047295585884961457, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3720697
  · exact p_482977853188087
  · exact p_1633786336567229381932859
  · exact p_266237335768145697199958069
  · exact p_1316290420908171460047295585884961457
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 : Nat.Prime 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 := by
  apply prime_from 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 13 49 [(2, 5), (3, 1), (7, 1), (113, 1), (457, 1), (5129671, 1), (97756123781, 1), (748835148729268334115912507283014655367, 1), (190374597852954538199225121833066632780162457369618243, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_5129671
  · exact p_97756123781
  · exact p_748835148729268334115912507283014655367
  · exact p_190374597852954538199225121833066632780162457369618243
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417 : Nat.Prime 653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417 := by
  apply prime_from 653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417 5 63 [(2, 5), (3, 1), (17, 1), (151, 1), (1051, 1), (353324933009, 1), (244848228024120010140271, 1), (110403121934249582512258723549, 1), (264300663549075429239017538365455924816336589874178514413964226722360870422433, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_353324933009
  · exact p_244848228024120010140271
  · exact p_110403121934249582512258723549
  · exact p_264300663549075429239017538365455924816336589874178514413964226722360870422433
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem p_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply prime_from 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 37 74 [(2, 4), (3, 1), (5, 1), (149, 1), (223, 1), (257, 1), (593, 1), (1777, 1), (80513, 1), (25781083, 1), (184481113, 1), (231769777, 1), (616318177, 1), (20988936657440586486151264256610222593863921, 1), (6152896135288560374679945371974689688835168151742564408104565373600581564260451457, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_80513
  · exact p_25781083
  · exact p_184481113
  · exact p_231769777
  · exact p_616318177
  · exact p_20988936657440586486151264256610222593863921
  · exact p_6152896135288560374679945371974689688835168151742564408104565373600581564260451457

private theorem small {v q : ℕ} (hv : v<17^39-1) (vp : 0<v) (h : 17^39∣q+1) : ¬q∣v := by
  intro dd
  have hi := Nat.le_of_dvd (by omega : 0<q+1) h
  have lo := Nat.le_of_dvd vp dd
  omega

private theorem medium {v c q : ℕ} (hv : v < (17^39-1)*17^39)
    (_hc : 0 < c) (hc' : c < 17^39) (rep : 17^39∣v+c) (bad : ¬c∣v)
    (h : 17^39∣q+1) : ¬q∣v := by
  rintro ⟨u,eq⟩
  have qlo := Nat.le_of_dvd (by omega : 0<q+1) h
  have uhi : u<17^39 := by
    by_contra! hh
    have hl := Nat.mul_le_mul (by omega : 17^39-1≤q) hh
    omega
  have div : 17^39∣v+u := by
    rw [eq,show q*u+u=(q+1)*u by ring]
    exact dvd_mul_of_dvd_left h _
  have cm : v+u ≡ v+c [MOD 17^39] :=
    (Nat.modEq_zero_iff_dvd.mpr div).trans (Nat.modEq_zero_iff_dvd.mpr rep).symm
  have agree : u=c := (Nat.ModEq.add_left_cancel' v cm).eq_of_lt_of_lt uhi hc'
  exact bad ⟨q,by rw [eq,agree,Nat.mul_comm]⟩

private theorem factor_list {q n : ℕ} (hq : q.Prime) (L : List ℕ) (e : n=L.prod)
    (exclude : ∀ p ∈ L, ¬q∣p) : ¬q∣n := by
  rw [e]
  intro hd
  obtain ⟨p,hp,dp⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  exact exclude p hp dp

private theorem b_4 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^4+1 := by
  apply factor_list hq [17] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_12 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^12+1 := by
  apply factor_list hq [4097] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_20 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^20+1 := by
  apply factor_list hq [1048577] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_28 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^28+1 := by
  apply factor_list hq [268435457] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_36 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^36+1 := by
  apply factor_list hq [68719476737] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_44 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^44+1 := by
  apply factor_list hq [17592186044417] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_52 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^52+1 := by
  apply factor_list hq [4503599627370497] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_60 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^60+1 := by
  apply factor_list hq [1152921504606846977] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_68 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^68+1 := by
  apply factor_list hq [295147905179352825857] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_76 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^76+1 := by
  apply factor_list hq [75557863725914323419137] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_84 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^84+1 := by
  apply factor_list hq [19342813113834066795298817] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_92 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^92+1 := by
  apply factor_list hq [4951760157141521099596496897] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_100 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^100+1 := by
  apply factor_list hq [1267650600228229401496703205377] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_108 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^108+1 := by
  apply factor_list hq [324518553658426726783156020576257] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_116 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^116+1 := by
  apply factor_list hq [83076749736557242056487941267521537] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_124 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^124+1 := by
  apply factor_list hq [21267647932558653966460912964485513217] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_132 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^132+1 := by
  apply factor_list hq [5444517870735015415413993718908291383297] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_140 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^140+1 := by
  apply factor_list hq [1393796574908163946345982392040522594123777] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_148 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^148+1 := by
  apply factor_list hq [356811923176489970264571492362373784095686657] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_156 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^156+1 := by
  apply factor_list hq [91343852333181432387730302044767688728495783937] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact small (by decide +kernel) (by decide) h
private theorem b_164 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^164+1 := by
  apply factor_list hq [23384026197294446691258957323460528314494920687617] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact medium (c:=907116342088650371731926249380036434000266611208) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_172 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^172+1 := by
  apply factor_list hq [5986310706507378352962293074805895248510699696029697] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact medium (c:=970106599767411123699908227847150698394069384689) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_180 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^180+1 := by
  apply factor_list hq [1532495540865888858358347027150309183618739122183602177] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact medium (c:=577635638749657624669493885896818354230852032624) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_188 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^188+1 := by
  apply factor_list hq [392318858461667547739736838950479151006397215279002157057] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · exact medium (c:=184576880463121772405862666714865012247381575143) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_196 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^196+1 := by
  apply factor_list hq [17, 7057, 273617, 1007441, 15790321, 375327457, 1405628248417, 364565561997841] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_204 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^204+1 := by
  apply factor_list hq [17, 17, 241, 8161, 354689, 40932193, 1467129352609, 2879347902817, 737539985835313] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_212 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^212+1 := by
  apply factor_list hq [17, 1692645313, 10920513604018498900801, 20946001591429012199281424246257] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_220 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^220+1 := by
  apply factor_list hq [17, 353, 61681, 109121, 148721, 2931542417, 3404676001, 11035465708081, 2546717317681681] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_228 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^228+1 := by
  apply factor_list hq [17, 241, 1217, 90289, 148961, 9036489073, 24517014940753, 29034057164920993379000074993] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_236 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^236+1 := by
  apply factor_list hq [17, 1889, 11329, 84961, 765373489, 4667813439458532797392797231517680422795032583489] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=190415068418086615205379483050432526904004876276) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_244 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^244+1 := by
  apply factor_list hq [17, 977, 37831175201, 4889940029309876547089, 9200725871078697500072796227876997617] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_252 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^252+1 := by
  apply factor_list hq [17, 241, 433, 1009, 3361, 21169, 38737, 2627857, 15790321, 269389009, 88959882481, 1475204679190128571777] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_260 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^260+1 := by
  apply factor_list hq [17, 42641, 61681, 858001, 5746001, 308761441, 2400573761, 65427463921, 173308343918874810521923841] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_268 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^268+1 := by
  apply factor_list hq [17, 75041, 333808138537249, 1113767094422199900605896348724787045161997478687751948513969] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=698365272061326528387043978573708513983812793017) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_276 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^276+1 := by
  apply factor_list hq [17, 241, 5770338946481798744593, 291280009243618888211558641, 17631969887860014158574508770817] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_284 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^284+1 := by
  apply factor_list hq [17, 2273, 1433633, 561089862628529469701880307617682175171538701774485416358584106265670728689] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=476586334839840906704882208884669901814579791281) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_292 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^292+1 := by
  apply factor_list hq [17, 19602880710043505617, 23877558370585153535255125267231814835993843079185883107034076803873] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=905095247992633288274851735786956049145366674638) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_300 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^300+1 := by
  apply factor_list hq [17, 241, 401, 61681, 340801, 2787601, 3173389601, 4562284561, 1461503031127477825099979369543473122548042956801] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=481788372023169939939291316283772057331572027105) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_308 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^308+1 := by
  apply factor_list hq [17, 353, 13553, 15790321, 2931542417, 74153335873, 1867935023317328048519811865525337712653538206737478396129] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=44553528503180550751386215591655721748842480094) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_316 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^316+1 := by
  apply factor_list hq [17, 504337, 994769, 15652605325219818652993083172107461429783643502979960839389487552451781198261880337] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=452575988633983442018691548164447644952797778355) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_324 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^324+1 := by
  apply factor_list hq [17, 241, 433, 1297, 3889, 38737, 30433969, 33975937, 1164777409, 3718266498433, 134921168163073, 138991501037953, 1174029487714513] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_332 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^332+1 := by
  apply factor_list hq [17, 11953, 14767689550320172808742174828062347720350769, 2915547797343721112173446482628529057775979692132113] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=360953083825859267979181455252334633382591218840) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_340 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^340+1 := by
  apply factor_list hq [17, 17, 1361, 61681, 354689, 12717361, 1392971637361, 2879347902817, 8088220746627020943841, 630894905395143528221826310327361] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_348 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^348+1 := by
  apply factor_list hq [17, 241, 59393, 82129, 10389476529713761, 59372021171164475019217, 565288195624678452623377, 82280195167144119832390568177] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_356 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^356+1 := by
  apply factor_list hq [17, 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761).mp dd
    exact (by decide +kernel : ¬17^39∣8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761+1) h
private theorem b_364 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^364+1 := by
  apply factor_list hq [17, 858001, 15790321, 308761441, 593914915675537, 889699724270954868382634043341555740249741984247578510445178451442481793] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=148987919182243010966640016250908558594855119405) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_372 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^372+1 := by
  apply factor_list hq [17, 241, 1489, 29761, 290657, 3770202641, 22415398357688737, 1141629180401976895873, 1889440425670100451996180195442651130966948029537] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=53850977480547313043090490384594048912666954369) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_380 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^380+1 := by
  apply factor_list hq [17, 1217, 61681, 148961, 24517014940753, 3435950210316335724157758000789490561, 153787279330237476887106331233239525756635010497681] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=704387220239020433515688290026466043794380722846) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_388 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^388+1 := by
  apply factor_list hq [17, 25507121, 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001).mp dd
    exact (by decide +kernel : ¬17^39∣1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001+1) h
private theorem b_396 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^396+1 := by
  apply factor_list hq [17, 241, 353, 433, 7393, 38737, 1761345169, 2931542417, 98618273953, 311712063697, 5669586229480120735856356719714111819572775485914444634179633] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=173385568916316769565530687301139073053546233317) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_404 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^404+1 := by
  apply factor_list hq [17, 4126631533969610752526181761, 588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=170973830377331094858338309605748606933037795290) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_412 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^412+1 := by
  apply factor_list hq [17, 454849, 667441, 40151873, 52317884766401, 142500609730433, 6846308393020964165241534187187578280122560160805821004078877538585253503361] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=648267970139157082921562502812157704738275539507) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_420 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^420+1 := by
  apply factor_list hq [17, 241, 3361, 61681, 127681, 1130641, 15790321, 755667361, 4562284561, 88959882481, 84179842077657862011867889681, 54169520413224311136354324156824071681] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_428 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^428+1 := by
  apply factor_list hq [17, 4209809, 13012913, 992005069953996722026755979686303668059315249, 750305988172977439124935900508680523429897046359842693070433217278337] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=440237250758919484128492475093840010538698501908) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_436 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^436+1 := by
  apply factor_list hq [17, 598193, 35695338233523972669330604417, 576694829762330794568961139476826913, 847676809695323228372386223737948820266344360100553839813537] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=833143515699277481860778480502476449146811240599) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_444 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^444+1 := by
  apply factor_list hq [17, 241, 92353, 126097, 532801, 854257, 85337232196804809313, 20988936657440586486151264256610222593863921, 1167921844796930836978129504180973017018182961] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_452 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^452+1 := by
  apply factor_list hq [17, 9041, 30500013280577, 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713).mp dd
    exact (by decide +kernel : ¬17^39∣2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713+1) h
private theorem b_460 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^460+1 := by
  apply factor_list hq [17, 61681, 291280009243618888211558641, 254697295909573204954870539927521, 38270370273627701558694122020168438884826027965104715922556374000428385841] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=478316230873613400842216382652731749158035379679) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_468 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^468+1 := by
  apply factor_list hq [17, 241, 433, 1873, 38737, 858001, 308761441, 6440452782193, 623293182848475361, 84159375948762099254554456081, 66160413724915364725540228212461512514283877255084129] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=885386751589082986781557212876879897494486979547) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_476 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^476+1 := by
  apply factor_list hq [17, 17, 354689, 15790321, 94994369, 1580019259393, 2879347902817, 115846651946400929, 2488196881582734135904733409191377, 967651113494068011489137268940159136059745761] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_484 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^484+1 := by
  apply factor_list hq [17, 353, 209089, 33186913, 1251287137, 2931542417, 38608979869428210686559330362638245355335498797441, 8469440919770574005769693908434732506225873994236085602665729] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=256848193584744614226083353906658242256800880679) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact medium (c:=547824450145581458989017983151479835460014656333) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_492 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^492+1 := by
  apply factor_list hq [17, 241, 13121, 62966161, 8562191377, 12243864122465612155106392056552353, 36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=570390556136363357238502221590725318676594480127) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_500 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^500+1 := by
  apply factor_list hq [17, 401, 4001, 61681, 340801, 1074001, 2020001, 2787601, 22624001, 3173389601, 1481124532001, 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=677152585217172308459425621153099748418012853411) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_508 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^508+1 := by
  apply factor_list hq [17, 3108961, 17664039857, 357319966758824298104849, 3284305317126808646829056321, 78829341974215087229120114369, 9702750326896479671727000542228750333832492673090744273] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=654590337634782530910760336005311891321957766709) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_516 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^516+1 := by
  apply factor_list hq [17, 241, 328177, 359137, 3855260977, 64082150767423457, 52547670996812050561, 1425343275103126327372769, 7277473036504760410488618498577, 3299127482423741580907799021277068588977] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_524 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^524+1 := by
  apply factor_list hq [17, 1271332666556177, 36441674155824796521521, 88628235147538969385874281472055436801, 786754396494306877551409790749000906808183097801133060108602658143355250410059953] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=785632190888596380753991934884963699399192526253) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_532 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^532+1 := by
  apply factor_list hq [17, 1217, 148961, 15790321, 1692116131441, 24517014940753, 139065006256539545729, 50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849).mp dd
    exact (by decide +kernel : ¬17^39∣50077084767631215481459045535942286719035243087652929001293138096831344998442654133431262500866849+1) h
private theorem b_540 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^540+1 := by
  apply factor_list hq [17, 241, 433, 2161, 21601, 38737, 61681, 33975937, 4562284561, 168692292721, 201519653761, 138991501037953, 1117180440577441, 469775495062434961, 47322686948898415351505582462576221839235677646571281] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=345300626159022730737278688852781192706441507631) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_548 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^548+1 := by
  apply factor_list hq [17, 38226289, 15164972751718165538717288739219937057169, 93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881).mp dd
    exact (by decide +kernel : ¬17^39∣93494255860086990512492657107875993907936741226417407522152230021039368123083029492734398464387952766267944617520881+1) h
private theorem b_556 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^556+1 := by
  apply factor_list hq [17, 6673, 77764617112817456421627629713, 1716319040365034397790860195913303021663915471096474850983729, 15578566211941397840517234387216637465324132360973879251752384554033387041] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=447821091252212467450907423853474534537738790010) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact medium (c:=923709947040687461874727151026274571575883262805) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_564 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^564+1 := by
  apply factor_list hq [17, 241, 1198107457, 23592342593, 201777278450257, 4501946625921233, 181352306852476069537, 4409486883238989864703786561, 38573092257178550307394862497, 18608722347327079478372693516842174661089] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
private theorem b_572 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^572+1 := by
  apply factor_list hq [17, 353, 858001, 145143857, 308761441, 2931542417, 311195251370951377, 1614501783881444871695814328568586673, 45483796440687588262115924373387768147329001606295881165522247483317566319074638433] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=600237545392003570700482117169173536509422225927) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_580 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^580+1 := by
  apply factor_list hq [17, 6961, 9281, 59393, 61681, 167859997042321, 82280195167144119832390568177, 71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881).mp dd
    exact (by decide +kernel : ¬17^39∣71211964136863299257428519035724012135945227198802022227182141348386640523337537415373528248136871950971226500881+1) h
private theorem b_588 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^588+1 := by
  apply factor_list hq [17, 241, 3361, 7057, 84673, 273617, 1007441, 15790321, 375327457, 88959882481, 1405628248417, 364565561997841, 265549217634074770386573489863592827112366481, 6225705473971244034925408772395577890626984089129137] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=600181723431404260414504994915665707302319305687) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_596 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^596+1 := by
  apply factor_list hq [17, 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961).mp dd
    exact (by decide +kernel : ¬17^39∣15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961+1) h
private theorem b_604 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^604+1 := by
  apply factor_list hq [17, 2417, 4363297, 730685377, 775168188161, 653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417).mp dd
    exact (by decide +kernel : ¬17^39∣653808671299113056111001018542841523761991448586791856568695751243639329591800517371853173041023849415855456598161525027268946487044402838962062944417+1) h
private theorem b_612 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^612+1 := by
  apply factor_list hq [17, 17, 241, 433, 8161, 38737, 354689, 40932193, 1467129352609, 2879347902817, 737539985835313, 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · intro dd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq p_39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721).mp dd
    exact (by decide +kernel : ¬17^39∣39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721+1) h
private theorem b_620 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^620+1 := by
  apply factor_list hq [17, 61681, 290657, 3770202641, 1141629180401976895873, 6338840521320763912823441, 8972288213208726237756413079825557066213015494366305516001, 58319447632426853300803396227854424776337771144062766873542561] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=465403362798413446038472314015346080096180531803) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact medium (c:=107157082161614084726537357025228972495355283300) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_628 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^628+1 := by
  apply factor_list hq [17, 7537, 118528721, 262400181553, 992000324534793042722401, 20605715069815219132625364745038097331729, 277433242225210532955711783957443819730099281, 49288330652393075300915237861031663676228928431198767809] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=775422827924299422306577649675741207280478879641) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_636 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^636+1 := by
  apply factor_list hq [17, 241, 12721, 239372593, 1692645313, 208306541869009, 971476396313002897, 10920513604018498900801, 20946001591429012199281424246257, 291722737109948490183187857446037548026124538480397861084471373829887391773162449] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=920330575923755347264584768538846471853901165442) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
private theorem b_644 {q : ℕ} (hq : q.Prime) (h : 17^39∣q+1) : ¬q∣2^644+1 := by
  apply factor_list hq [17, 15790321, 53632321, 291280009243618888211558641, 508294185549580458441687901500833, 187348880910146760908202953046841356170561257966417, 182798997930203486591575451032018938175829861019439101155664557947361] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact small (by decide +kernel) (by decide) h
  · exact medium (c:=178739493890748418086668135487803687821587980512) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact medium (c:=47164114227735219506096117157655257518971485532) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem normalized_gt {q b : ℕ} (pr : q.Prime) (high : 17^39∣q+1) (mod8 : b%8=4) (binary : q∣2^b+1) : 644<b := by
  by_contra! upper
  by_cases split_316 : b≤316
  · by_cases split_156 : b≤156
    · by_cases split_76 : b≤76
      · by_cases split_36 : b≤36
        · by_cases split_12 : b≤12
          · by_cases split_4 : b≤4
            · have eb : b=4 := by clear * - mod8 split_4;omega
              subst b
              exact b_4 pr high binary
            · have eb : b=12 := by clear * - mod8 split_4 split_12;omega
              subst b
              exact b_12 pr high binary
          · by_cases split_20 : b≤20
            · have eb : b=20 := by clear * - mod8 split_12 split_20;omega
              subst b
              exact b_20 pr high binary
            · by_cases split_28 : b≤28
              · have eb : b=28 := by clear * - mod8 split_20 split_28;omega
                subst b
                exact b_28 pr high binary
              · have eb : b=36 := by clear * - mod8 split_28 split_36;omega
                subst b
                exact b_36 pr high binary
        · by_cases split_52 : b≤52
          · by_cases split_44 : b≤44
            · have eb : b=44 := by clear * - mod8 split_36 split_44;omega
              subst b
              exact b_44 pr high binary
            · have eb : b=52 := by clear * - mod8 split_44 split_52;omega
              subst b
              exact b_52 pr high binary
          · by_cases split_60 : b≤60
            · have eb : b=60 := by clear * - mod8 split_52 split_60;omega
              subst b
              exact b_60 pr high binary
            · by_cases split_68 : b≤68
              · have eb : b=68 := by clear * - mod8 split_60 split_68;omega
                subst b
                exact b_68 pr high binary
              · have eb : b=76 := by clear * - mod8 split_68 split_76;omega
                subst b
                exact b_76 pr high binary
      · by_cases split_116 : b≤116
        · by_cases split_92 : b≤92
          · by_cases split_84 : b≤84
            · have eb : b=84 := by clear * - mod8 split_76 split_84;omega
              subst b
              exact b_84 pr high binary
            · have eb : b=92 := by clear * - mod8 split_84 split_92;omega
              subst b
              exact b_92 pr high binary
          · by_cases split_100 : b≤100
            · have eb : b=100 := by clear * - mod8 split_92 split_100;omega
              subst b
              exact b_100 pr high binary
            · by_cases split_108 : b≤108
              · have eb : b=108 := by clear * - mod8 split_100 split_108;omega
                subst b
                exact b_108 pr high binary
              · have eb : b=116 := by clear * - mod8 split_108 split_116;omega
                subst b
                exact b_116 pr high binary
        · by_cases split_132 : b≤132
          · by_cases split_124 : b≤124
            · have eb : b=124 := by clear * - mod8 split_116 split_124;omega
              subst b
              exact b_124 pr high binary
            · have eb : b=132 := by clear * - mod8 split_124 split_132;omega
              subst b
              exact b_132 pr high binary
          · by_cases split_140 : b≤140
            · have eb : b=140 := by clear * - mod8 split_132 split_140;omega
              subst b
              exact b_140 pr high binary
            · by_cases split_148 : b≤148
              · have eb : b=148 := by clear * - mod8 split_140 split_148;omega
                subst b
                exact b_148 pr high binary
              · have eb : b=156 := by clear * - mod8 split_148 split_156;omega
                subst b
                exact b_156 pr high binary
    · by_cases split_236 : b≤236
      · by_cases split_196 : b≤196
        · by_cases split_172 : b≤172
          · by_cases split_164 : b≤164
            · have eb : b=164 := by clear * - mod8 split_156 split_164;omega
              subst b
              exact b_164 pr high binary
            · have eb : b=172 := by clear * - mod8 split_164 split_172;omega
              subst b
              exact b_172 pr high binary
          · by_cases split_180 : b≤180
            · have eb : b=180 := by clear * - mod8 split_172 split_180;omega
              subst b
              exact b_180 pr high binary
            · by_cases split_188 : b≤188
              · have eb : b=188 := by clear * - mod8 split_180 split_188;omega
                subst b
                exact b_188 pr high binary
              · have eb : b=196 := by clear * - mod8 split_188 split_196;omega
                subst b
                exact b_196 pr high binary
        · by_cases split_212 : b≤212
          · by_cases split_204 : b≤204
            · have eb : b=204 := by clear * - mod8 split_196 split_204;omega
              subst b
              exact b_204 pr high binary
            · have eb : b=212 := by clear * - mod8 split_204 split_212;omega
              subst b
              exact b_212 pr high binary
          · by_cases split_220 : b≤220
            · have eb : b=220 := by clear * - mod8 split_212 split_220;omega
              subst b
              exact b_220 pr high binary
            · by_cases split_228 : b≤228
              · have eb : b=228 := by clear * - mod8 split_220 split_228;omega
                subst b
                exact b_228 pr high binary
              · have eb : b=236 := by clear * - mod8 split_228 split_236;omega
                subst b
                exact b_236 pr high binary
      · by_cases split_276 : b≤276
        · by_cases split_252 : b≤252
          · by_cases split_244 : b≤244
            · have eb : b=244 := by clear * - mod8 split_236 split_244;omega
              subst b
              exact b_244 pr high binary
            · have eb : b=252 := by clear * - mod8 split_244 split_252;omega
              subst b
              exact b_252 pr high binary
          · by_cases split_260 : b≤260
            · have eb : b=260 := by clear * - mod8 split_252 split_260;omega
              subst b
              exact b_260 pr high binary
            · by_cases split_268 : b≤268
              · have eb : b=268 := by clear * - mod8 split_260 split_268;omega
                subst b
                exact b_268 pr high binary
              · have eb : b=276 := by clear * - mod8 split_268 split_276;omega
                subst b
                exact b_276 pr high binary
        · by_cases split_292 : b≤292
          · by_cases split_284 : b≤284
            · have eb : b=284 := by clear * - mod8 split_276 split_284;omega
              subst b
              exact b_284 pr high binary
            · have eb : b=292 := by clear * - mod8 split_284 split_292;omega
              subst b
              exact b_292 pr high binary
          · by_cases split_300 : b≤300
            · have eb : b=300 := by clear * - mod8 split_292 split_300;omega
              subst b
              exact b_300 pr high binary
            · by_cases split_308 : b≤308
              · have eb : b=308 := by clear * - mod8 split_300 split_308;omega
                subst b
                exact b_308 pr high binary
              · have eb : b=316 := by clear * - mod8 split_308 split_316;omega
                subst b
                exact b_316 pr high binary
  · by_cases split_476 : b≤476
    · by_cases split_396 : b≤396
      · by_cases split_356 : b≤356
        · by_cases split_332 : b≤332
          · by_cases split_324 : b≤324
            · have eb : b=324 := by clear * - mod8 split_316 split_324;omega
              subst b
              exact b_324 pr high binary
            · have eb : b=332 := by clear * - mod8 split_324 split_332;omega
              subst b
              exact b_332 pr high binary
          · by_cases split_340 : b≤340
            · have eb : b=340 := by clear * - mod8 split_332 split_340;omega
              subst b
              exact b_340 pr high binary
            · by_cases split_348 : b≤348
              · have eb : b=348 := by clear * - mod8 split_340 split_348;omega
                subst b
                exact b_348 pr high binary
              · have eb : b=356 := by clear * - mod8 split_348 split_356;omega
                subst b
                exact b_356 pr high binary
        · by_cases split_372 : b≤372
          · by_cases split_364 : b≤364
            · have eb : b=364 := by clear * - mod8 split_356 split_364;omega
              subst b
              exact b_364 pr high binary
            · have eb : b=372 := by clear * - mod8 split_364 split_372;omega
              subst b
              exact b_372 pr high binary
          · by_cases split_380 : b≤380
            · have eb : b=380 := by clear * - mod8 split_372 split_380;omega
              subst b
              exact b_380 pr high binary
            · by_cases split_388 : b≤388
              · have eb : b=388 := by clear * - mod8 split_380 split_388;omega
                subst b
                exact b_388 pr high binary
              · have eb : b=396 := by clear * - mod8 split_388 split_396;omega
                subst b
                exact b_396 pr high binary
      · by_cases split_436 : b≤436
        · by_cases split_412 : b≤412
          · by_cases split_404 : b≤404
            · have eb : b=404 := by clear * - mod8 split_396 split_404;omega
              subst b
              exact b_404 pr high binary
            · have eb : b=412 := by clear * - mod8 split_404 split_412;omega
              subst b
              exact b_412 pr high binary
          · by_cases split_420 : b≤420
            · have eb : b=420 := by clear * - mod8 split_412 split_420;omega
              subst b
              exact b_420 pr high binary
            · by_cases split_428 : b≤428
              · have eb : b=428 := by clear * - mod8 split_420 split_428;omega
                subst b
                exact b_428 pr high binary
              · have eb : b=436 := by clear * - mod8 split_428 split_436;omega
                subst b
                exact b_436 pr high binary
        · by_cases split_452 : b≤452
          · by_cases split_444 : b≤444
            · have eb : b=444 := by clear * - mod8 split_436 split_444;omega
              subst b
              exact b_444 pr high binary
            · have eb : b=452 := by clear * - mod8 split_444 split_452;omega
              subst b
              exact b_452 pr high binary
          · by_cases split_460 : b≤460
            · have eb : b=460 := by clear * - mod8 split_452 split_460;omega
              subst b
              exact b_460 pr high binary
            · by_cases split_468 : b≤468
              · have eb : b=468 := by clear * - mod8 split_460 split_468;omega
                subst b
                exact b_468 pr high binary
              · have eb : b=476 := by clear * - mod8 split_468 split_476;omega
                subst b
                exact b_476 pr high binary
    · by_cases split_556 : b≤556
      · by_cases split_516 : b≤516
        · by_cases split_492 : b≤492
          · by_cases split_484 : b≤484
            · have eb : b=484 := by clear * - mod8 split_476 split_484;omega
              subst b
              exact b_484 pr high binary
            · have eb : b=492 := by clear * - mod8 split_484 split_492;omega
              subst b
              exact b_492 pr high binary
          · by_cases split_500 : b≤500
            · have eb : b=500 := by clear * - mod8 split_492 split_500;omega
              subst b
              exact b_500 pr high binary
            · by_cases split_508 : b≤508
              · have eb : b=508 := by clear * - mod8 split_500 split_508;omega
                subst b
                exact b_508 pr high binary
              · have eb : b=516 := by clear * - mod8 split_508 split_516;omega
                subst b
                exact b_516 pr high binary
        · by_cases split_532 : b≤532
          · by_cases split_524 : b≤524
            · have eb : b=524 := by clear * - mod8 split_516 split_524;omega
              subst b
              exact b_524 pr high binary
            · have eb : b=532 := by clear * - mod8 split_524 split_532;omega
              subst b
              exact b_532 pr high binary
          · by_cases split_540 : b≤540
            · have eb : b=540 := by clear * - mod8 split_532 split_540;omega
              subst b
              exact b_540 pr high binary
            · by_cases split_548 : b≤548
              · have eb : b=548 := by clear * - mod8 split_540 split_548;omega
                subst b
                exact b_548 pr high binary
              · have eb : b=556 := by clear * - mod8 split_548 split_556;omega
                subst b
                exact b_556 pr high binary
      · by_cases split_596 : b≤596
        · by_cases split_572 : b≤572
          · by_cases split_564 : b≤564
            · have eb : b=564 := by clear * - mod8 split_556 split_564;omega
              subst b
              exact b_564 pr high binary
            · have eb : b=572 := by clear * - mod8 split_564 split_572;omega
              subst b
              exact b_572 pr high binary
          · by_cases split_580 : b≤580
            · have eb : b=580 := by clear * - mod8 split_572 split_580;omega
              subst b
              exact b_580 pr high binary
            · by_cases split_588 : b≤588
              · have eb : b=588 := by clear * - mod8 split_580 split_588;omega
                subst b
                exact b_588 pr high binary
              · have eb : b=596 := by clear * - mod8 split_588 split_596;omega
                subst b
                exact b_596 pr high binary
        · by_cases split_620 : b≤620
          · by_cases split_604 : b≤604
            · have eb : b=604 := by clear * - mod8 split_596 split_604;omega
              subst b
              exact b_604 pr high binary
            · by_cases split_612 : b≤612
              · have eb : b=612 := by clear * - mod8 split_604 split_612;omega
                subst b
                exact b_612 pr high binary
              · have eb : b=620 := by clear * - mod8 split_612 split_620;omega
                subst b
                exact b_620 pr high binary
          · by_cases split_628 : b≤628
            · have eb : b=628 := by clear * - mod8 split_620 split_628;omega
              subst b
              exact b_628 pr high binary
            · by_cases split_636 : b≤636
              · have eb : b=636 := by clear * - mod8 split_628 split_636;omega
                subst b
                exact b_636 pr high binary
              · have eb : b=644 := by clear * - mod8 split_636 upper;omega
                subst b
                exact b_644 pr high binary
end Equipo2BinH4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
open Finset
private theorem primitive_order_dvd
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ (x ^ (p ^ (j + 1)) + 1)) (hold : ¬ q ∣ (x ^ (p ^ j) + 1)) :
    p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

/-- A prime outside the residue class 1 modulo 17 which occurs at a higher
stage already occurs at the base. -/
theorem at_base {x q : ℕ} (hq : q.Prime) (hz : ¬17 ∣ q-1) :
    ∀ k : ℕ, q ∣ x^(17^k)+1 → q ∣ x+1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    apply ih
    by_contra hno
    have d := primitive_order_dvd (by decide : Nat.Prime 17) (by decide) hq h hno
    exact hz ((dvd_pow_self _ (by omega : k+1≠0)).trans d)


private theorem strip_source {x q e : ℕ} (hq : q.Prime) (hz : ¬17 ∣ q-1)
    (h : q ∣ x^e+1) : q ∣ x^(e / 17^(e.factorization 17))+1 := by
  apply at_base hq hz (e.factorization 17)
  rw [←pow_mul,Nat.div_mul_cancel (Nat.ordProj_dvd e 17)]
  exact h

private theorem residue_core (a : ℕ) :
    (a/17^(a.factorization 17))%8=a%8 := by
  have ev := Nat.div_mul_cancel (Nat.ordProj_dvd a 17)
  change a/17^(a.factorization 17) * 17^(a.factorization 17) = a at ev
  have cong := congrArg (fun x=>x%8) ev
  rw [Nat.mul_mod,Nat.pow_mod] at cong
  norm_num at cong
  exact cong

private theorem exclude_one_mod17 {q : ℕ} (pos : 0<q) (high : 17^39∣q+1) :
    ¬17∣q-1 := by
  have d := (dvd_pow_self 17 (by decide : (39:ℕ)≠0)).trans high
  clear high
  omega

private theorem odd_congruence {q e : ℕ} (hq : q.Prime) (ne : q≠17)
    (he : Odd e) (supply : 17∣1+q^e) (lift : 17^39∣q^16-1) : 17^39 ∣ q+1 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have q0 : (q : ZMod 17) ≠ 0 := fun h => ne
    ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have hpow := (ZMod.natCast_eq_zero_iff _ _).mpr supply
  push_cast at hpow
  have one : (-(q:ZMod 17))^e=1 := by rw [he.neg_pow];linear_combination -hpow
  have de := orderOf_dvd_of_pow_eq_one one
  have d16 := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr q0)
  have cop : Nat.Coprime e 16 := he.coprime_two_right.pow_right 4
  have eq : orderOf (-(q:ZMod 17))=1 :=
    Nat.dvd_one.mp (by simpa only [cop.gcd_eq_one] using Nat.dvd_gcd de d16)
  have hm := orderOf_eq_one_iff.mp eq
  have basic : 17∣1+q^1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;linear_combination -hm)
  have pos : 0<q^16-1 := by have := one_lt_pow₀ hq.one_lt (by decide : (16:ℕ)≠0);omega
  have val := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.shift_valuation (by decide : Nat.Prime 17) (by decide) hq.one_lt
    (by decide : (1:ℕ)≠0) basic
  norm_num at val
  have low := ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization pos.ne').mp lift
  apply ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr
  simpa [add_comm] using (show 39≤(1+q).factorization 17 by clear * - val low;omega)

private theorem even_prime {n q e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (h2 : q≠2) (h3 : q≠3) (h17 : q≠17)
    (qe : e=n.factorization q) (he : Even e) (supply : 17∣1+q^e)
    (lift : 17^39∣q^16-1) :
    ∃ p ∈ n.primeFactors, p ∉ ({2,5,17,29,354689} : Finset ℕ) ∧ p≠q ∧
      (1+q^e).factorization p%2=1 := by
  have hq := Nat.prime_of_mem_primeFactors qm
  have ep : e ≠ 0 := qe ▸ (hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)).ne'
  have pos : 0<q^16-1 := by have := one_lt_pow₀ hq.one_lt (by decide : (16:ℕ)≠0);omega
  have low := ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization pos.ne').mp lift
  have val := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.shift_valuation (by decide : Nat.Prime 17) (by decide) hq.one_lt ep supply
  change (1+q^e).factorization 17 = e.factorization 17 + (q^16-1).factorization 17 at val
  have big : 17^39∣1+q^e := ((show Nat.Prime 17 by decide).pow_dvd_iff_le_factorization
    (by positivity : 1+q^e≠0)).mpr (by clear * - low val;omega)
  obtain ⟨k,hk⟩ := he
  have pk : (q^k)^2+1 = 1+q^e := by rw [←pow_mul,show k*2=e by omega,add_comm]
  obtain ⟨p,pm,outside,odd⟩ := Equipo2Pell.new_prime hq h2 h3 h17 (pk ▸ big)
  rw [pk] at pm odd
  have pr := Nat.prime_of_mem_primeFactors pm
  have d := Nat.dvd_of_mem_primeFactors pm
  have total : 1+q^e∣2*n := by rw [qe,← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]; exact Finset.dvd_prod_of_mem _ qm
  have pn := (pr.dvd_mul.mp (d.trans total)).resolve_left
    (fun h => outside (by rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h]; decide))
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩,outside,?_,odd⟩
  intro same
  subst p
  exact hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self q ep)).mpr d)

private theorem donor {n q a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈n.primeFactors) (ae : a=padicValNat 2 n)
    (q17 : 17^39∣q+1) (no : ¬q∣2^a+1) :
    ∃ r ∈ n.primeFactors, r≠2 ∧ r≠q ∧ q∣r^(n.factorization r / 17^((n.factorization r).factorization 17))+1 := by
  have pr := Nat.prime_of_mem_primeFactors qm
  have qn := Nat.dvd_of_mem_primeFactors qm
  have all : q ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn];exact dvd_mul_of_dvd_right qn 2
  obtain ⟨r,rm,ds⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp all
  have epos := (Nat.prime_of_mem_primeFactors rm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
  have ndz := exclude_one_mod17 pr.pos q17
  refine ⟨r,rm,?_,?_,strip_source pr ndz (by simpa [add_comm] using ds)⟩
  · intro same;subst r;apply no;simpa only [ae,Nat.factorization_def n Nat.prime_two,add_comm] using ds
  · intro same;subst r
    exact pr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self q epos.ne')).mpr ds)
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    let a := padicValNat 2 n
    (∃ q ∈ n.primeFactors, q ∉ ({2,5,17,29,354689} : Finset ℕ) ∧
      Odd (n.factorization q) ∧ 17^39∣q+1 ∧
      q∣2^(a/17^(a.factorization 17))+1 ∧ 644<a/17^(a.factorization 17)) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    let a := padicValNat 2 n
    (∃ q ∈ n.primeFactors, q ∉ ({2,5,17,29,354689} : Finset ℕ) ∧
      Odd (n.factorization q) ∧ 17^39∣q+1 ∧ ¬q∣2^a+1 ∧
      ∃ r ∈ n.primeFactors, r≠2 ∧ r≠q ∧ q∣r^(n.factorization r / 17^((n.factorization r).factorization 17))+1) → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    let a := padicValNat 2 n
    (∃ q ∈ n.primeFactors, q ∉ ({2,5,17,29,354689} : Finset ℕ) ∧
      Even (n.factorization q) ∧ 17∣1+q^n.factorization q ∧ 17^39∣q^16-1 ∧
      ∃ p ∈ n.primeFactors, p ∉ ({2,5,17,29,354689} : Finset ℕ) ∧ p≠q ∧
        (1+q^n.factorization q).factorization p%2=1) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H4 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max (max A B) C,?_⟩
  intro n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 source
  obtain ⟨q,qm,outside,supply,lift⟩ := source
  have hq := Nat.prime_of_mem_primeFactors qm
  have h2 : q≠2 := fun eq => outside (by rw [eq];decide)
  have h17 : q≠17 := fun eq => outside (by rw [eq];decide)
  have h3 : q≠3 := fun eq => absent (eq ▸ Nat.dvd_of_mem_primeFactors qm)
  by_cases od : Odd (n.factorization q)
  · have qr := odd_congruence hq h17 od supply lift
    by_cases binary : q∣2^(padicValNat 2 n)+1
    · have ndz := exclude_one_mod17 hq.pos qr
      have stripped := strip_source hq ndz binary
      have wide := Equipo2BinH4.normalized_gt hq qr ((residue_core _).trans mod8) stripped
      exact (hA n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 ⟨q,qm,outside,od,qr,stripped,wide⟩).trans ((le_max_left A B).trans (le_max_left _ _))
    · have witness := donor hn qm rfl qr binary
      exact (hB n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 ⟨q,qm,outside,od,qr,binary,witness⟩).trans ((le_max_right A B).trans (le_max_left _ _))
  · have ev := Nat.not_odd_iff_even.mp od
    have fresh := even_prime hn qm h2 h3 h17 rfl ev supply lift
    exact (hC n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 ⟨q,qm,outside,ev,supply,lift,fresh⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1
