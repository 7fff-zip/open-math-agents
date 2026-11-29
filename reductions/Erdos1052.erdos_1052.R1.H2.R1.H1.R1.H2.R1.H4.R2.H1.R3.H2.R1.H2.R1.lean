import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

/-!
Write the exponent of two as a = 8m and the exponent of 257 as e.
The full unitary equation gives τ(m) ≤ 2e+1, Ω(m) ≤ 2e and, for even e,
2^ω(m) ≤ e. Consequently, m ≤ max(1,B)^(2e) if every prime divisor of m
is at most B.

For d dividing m, let s be its radical and t = d/s. In the Möbius
product for |Φ_d(−256)|, the leading correction to 256^φ(d) is
(1+256^(−t))^μ(s). All remaining nonzero terms have index at least 3t.
If t = 1 mod 3, allocating this factor to a pure power of two requires
growth by at least 19/10. For positive Möbius sign this follows from the
next dyadic power. For negative sign the only possible pure power gives
an Euler product near 1+256^(−t). The forest bound then forces a Mersenne
prime at one of the exponents 8t+1 and 8t+2. Both are composite.

The product of the growth factors in the full equation is less than two.
At most one of these divisors can therefore have a pure output. Each
remaining divisor uses an occurrence of 257. A multiplicative character
modulo three shows that more than half of all divisors have t = 1 mod 3.
Every squarefree divisor has t = 1.

The largest-first factor allocation adapts @IBaklanov's merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R2.
The geometric bound for pure forests and their valuations adapts
@RGerhardt-Pressmind's research/Erdos1052/Weight257IndexMultiplicity.lean,
published with PR 62857 at 79e311bb11357a0dad6255530fd198389652fd0f.
-/
-- Credit: @by14

namespace OMA.RadicalForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1


theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : (∏p∈T,(1+1/(p:ℚ)))≤ (∏p∈S,(1+1/(p:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 8 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    (∏p∈S,(1+1/(p:ℚ))) ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : (∏p∈S,(1+1/(p:ℚ))) ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

end OMA.RadicalForest

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.RadicalForest
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*(∏p∈S,(1+1/(p:ℚ)))=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : (∏p∈S,(1+1/(p:ℚ)))*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

theorem radial_gap {S : Finset ℕ} {F i t : ℕ} (tp : 0 < t) (one : t%3=1)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (fp : 0<F)
    (eq : F*(∏p∈S,(p+1))=2^i*(∏p∈S,p))
    (lo : (1+3/(4*(2:ℚ)^(8*t)))*F ≤ (2:ℚ)^i)
    (hi : (2:ℚ)^i < (1+1/((2:ℚ)^(8*t)-1))*F) : False := by
  let X := (2:ℚ)^(8*t)
  have ge : 256 ≤ X := by
    have b := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 8≤8*t by omega)
    norm_num at b
    exact b
  have x1 : 0 < X-1 := by linarith
  have fpos : (0:ℚ)<F := by exact_mod_cast fp
  have sc := scalar (fun p hp => (pr p hp).1.pos) eq
  push_cast at sc
  have mlo : 1+3/(4*X) ≤ (∏p∈S,(1+1/(p:ℚ))) := by
    apply le_of_mul_le_mul_left (a:=(F:ℚ)) _ fpos
    rw [sc,mul_comm (F:ℚ)];exact lo
  have mhi : (∏p∈S,(1+1/(p:ℚ))) < 1+1/(X-1) := by
    apply lt_of_mul_lt_mul_left (a:=(F:ℚ)) _ fpos.le
    rw [sc,mul_comm (F:ℚ)];exact hi
  have min (p : ℕ) (hp : p∈S) : 2^(8*t) < p := by
    by_contra! small
    have ne : p≠2^(8*t) := by
      intro equal
      have div : 2∣p := equal ▸ dvd_pow_self 2 (by omega : 8*t≠0)
      exact (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp).1).mp div).symm
    have under : (p:ℚ)+1 ≤ X := by dsimp only [X];exact_mod_cast (show p+1 ≤ 2^(8*t) by omega)
    have pp : 0 < (p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    have single := mass_mono (singleton_subset_iff.mpr hp)
    simp only [prod_singleton] at single
    have inv := one_div_le_one_div_of_le pp (by linarith : (p:ℚ)≤X-1)
    linarith
  have pr' (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 ∧ p≠3 := by
    have b := min p hp
    have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤8*t by omega)
    norm_num at lb
    exact ⟨(pr p hp).1,(pr p hp).2,by omega⟩
  obtain ⟨child,unique,no3⟩ := forest pr' eq
  have cap := geometric_tail (t:=8*t) (by omega) pr' child unique no3 min
    (fun h => no_three_mersenne (by omega : 3∣8*t+1) (by omega) (pr _ h).1)
    (fun h => no_even_mersenne (show Even (8*t+2) from ⟨4*t+1,by omega⟩) (by omega) (pr _ h).1)
  change (∏p∈S,(1+1/(p:ℚ))) ≤ 8*X/(8*X-4) at cap
  have up := (le_div_iff₀ (by linarith : 0 < 8*X-4)).mp cap
  have low := mul_le_mul_of_nonneg_right mlo (show 0 ≤ 8*X-4 by linarith)
  have bad : (1+3/(4*X))*(8*X-4) ≤ 8*X := low.trans up
  field_simp [show X≠0 by linarith] at bad
  nlinarith

end OMA.RadicalForest

namespace CyclotomicBudget

theorem radial_estimates {X : ℚ} (ge : 256 ≤ X) :
    let P := 1+1/X
    let T := 1+2/X^3
    T < P ∧ P*T < 20/19 ∧ (1+3/(4*X))*T ≤ P ∧ P*T < 1+1/(X-1) := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le ge
  dsimp only
  have xp : (0:ℚ)<256+u := by positivity
  have op : (0:ℚ)<256+u-1 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  all_goals field_simp
  all_goals first | apply sub_pos.mp; ring_nf; positivity | apply sub_nonneg.mp; ring_nf; positivity

end CyclotomicBudget

namespace CyclotomicBudget
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 3000000 in
theorem radial_family : ∃ f : ℕ→ℕ,
    (∀n : ℕ,0 < n → 0 < f n) ∧
    (∀n : ℕ,Odd n → (∏d∈n.divisors,f d)=256^n+1) ∧
    (∀n i : ℕ,∀S : Finset ℕ,Odd n → n/radical n%3=1 →
      (∀p∈S,p.Prime ∧ p≠2) → f n ≤ 2^i → 2^i < 2*f n →
      f n*(∏p∈S,(p+1))=2^i*(∏p∈S,p) → 19*f n ≤ 10*2^i) := by
  classical
  let factor (n : ℕ) : ℕ := ((cyclotomic n ℤ).eval (-256)).natAbs
  let scaled (n : ℕ) : ℚ := (factor n : ℚ)/256^n.totient

  have allFactors {n : ℕ} (hn : 0<n) :
      (∏d∈n.divisors,factor d)=(((-256:ℤ)^n)-1).natAbs := by
    have e := congrArg (fun f : ℤ[X] => f.eval (-256)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at e
    simpa only [map_prod,Int.natAbsHom_apply,factor] using congrArg Int.natAbsHom e

  have oddFactors {n : ℕ} (hn : Odd n) : (∏d∈n.divisors,factor d)=256^n+1 := by
    have nz : 0<n := by obtain ⟨k,h⟩ := hn;omega
    rw [allFactors nz,show (-256:ℤ)=-(256:ℤ) by decide,hn.neg_pow]
    have eq : -(256:ℤ)^n-1 = -((256:ℤ)^n+1) := by ring
    rw [eq,Int.natAbs_neg]
    exact_mod_cast (Int.natAbs_natCast (256^n+1))

  have factor_pos {n : ℕ} (hn : 0<n) : 0<factor n := by
    have nz : ((-256:ℤ)^n-1).natAbs≠0 := by
      intro z
      have e := Int.natAbs_eq_zero.mp z
      have one : (-256:ℤ)^n=1 := by omega
      have h := congrArg Int.natAbs one
      rw [Int.natAbs_pow] at h
      change (256:ℕ)^n=1 at h
      exact (Nat.one_lt_pow hn.ne' (by decide : 1<256)).ne' h
    have all := (allFactors hn).trans_ne nz
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp all n (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩))

  have normalized {n : ℕ} (hn : Odd n) :
      scaled n = ∏ i∈n.divisorsAntidiagonal,(1+1/(256:ℚ)^i.2)^μ i.1 := by
    let oddSet : Set ℕ := {n | Odd n}
    have inheritOdd (m n : ℕ) (d : m∣n) (odd : n∈oddSet) : m∈oddSet := by
      obtain ⟨k,rfl⟩ := d
      exact (Nat.odd_mul.mp odd).1
    have bridge (k : ℕ) (kp : 0<k) (ok : k∈oddSet) :
        (∏i∈k.divisors,scaled i)=1+1/(256:ℚ)^k := by
      simp only [scaled,Finset.prod_div_distrib,←Nat.cast_prod,Finset.prod_pow_eq_pow_sum,
        Nat.sum_totient,oddFactors ok]
      push_cast
      field_simp
    have sf (k : ℕ) (pos : 0<k) : scaled k≠0 := by
      unfold scaled
      exact div_ne_zero (by exact_mod_cast (factor_pos pos).ne') (by positivity)
    have norm := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (f:=scaled)
      (g:=fun k => (1:ℚ)+1/256^k) oddSet inheritOdd sf (fun k _ => by positivity)).mp bridge
    exact (norm n (by obtain ⟨k,eq⟩ := hn;omega) hn).symm
  let w (i : ℕ) : ℚ := 1+1/256^i

  have envelope (S : Finset ℕ) (m : ℕ) (floor : ∀ k ∈ S, m ≤ k) :
      (∏i∈S,w i)≤1+2/(256:ℚ)^m := by
    induction S using Finset.induction_on_min generalizing m with
    | empty => simp;positivity
    | insert p S lt ih =>
      have prior := ih (p+1) (fun i hi => lt i hi)
      have pm := floor p (mem_insert_self ..)
      have wp : 0≤w p := by unfold w;positivity
      have pp : 1≤(256:ℚ)^p := one_le_pow₀ (by norm_num)
      rw [prod_insert (fun h => (lt_irrefl p) (lt p h))]
      calc
        _ ≤ w p*(1+2/(256:ℚ)^(p+1)) := mul_le_mul_of_nonneg_left prior wp
        _ ≤ 1+2/(256:ℚ)^p := by
          unfold w;rw [pow_succ];field_simp;nlinarith
        _ ≤ _ := by gcongr;norm_num

  have band (std : ℕ) (s : ℤ) (sgn : s=0 ∨ s=1 ∨ s= -1) :
      (w std)⁻¹≤(w std)^s ∧ (w std)^s≤w std := by
    have lo : 1≤w std := le_add_of_nonneg_right (by positivity)
    have dl : (w std)⁻¹≤1 := inv_le_one_of_one_le₀ lo
    rcases sgn with rfl|rfl|rfl <;> simp only [zpow_zero,zpow_one,zpow_neg_one]
    · exact ⟨dl,lo⟩
    · exact ⟨dl.trans lo,le_rfl⟩
    · exact ⟨le_rfl,dl.trans lo⟩
  have radical_band {n : ℕ} (odd : Odd n) :
      let s := radical n
      let t := n/s
      let binaryPower := (256:ℚ)^t
      (1+1/binaryPower)^μ s*(1+2/binaryPower^3)⁻¹ ≤ scaled n ∧ scaled n ≤ (1+1/binaryPower)^μ s*(1+2/binaryPower^3) := by
    classical
    let s := radical n
    let t := n/s
    let binaryPower := (256:ℚ)^t
    have np : 0 < n := by obtain ⟨k,eq⟩ := odd;omega
    have sp : 0 < s := Nat.radical_pos n
    have prod : s*t=n := Nat.mul_div_cancel' radical_dvd_self
    let D := n.divisorsAntidiagonal
    let A := (D.erase (s,t)).filter (fun i => μ i.1≠0)
    let f (i : ℕ×ℕ) := (w i.2)^μ i.1
    have root : (s,t)∈D := Nat.mem_divisorsAntidiagonal.mpr ⟨prod,np.ne'⟩
    have old : scaled n = f (s,t)*(∏i∈D.erase (s,t),f i) :=
      (normalized odd).trans (D.mul_prod_erase f root).symm
    have clean : (∏i∈A,f i)=∏i∈D.erase (s,t),f i := by
      apply prod_subset (filter_subset ..)
      intro i hi no
      have z : μ i.1=0 := by by_contra ne;exact no (mem_filter.mpr ⟨hi,ne⟩)
      simp [f,z]
    rw [←clean] at old
    have info {i : ℕ×ℕ} (hi : i∈A) : i∈D ∧ i≠(s,t) ∧ μ i.1≠0 := by
      obtain ⟨rem,non⟩ := mem_filter.mp hi
      exact ⟨(mem_erase.mp rem).2,(mem_erase.mp rem).1,non⟩
    have floor (q : ℕ) (hq : q∈A.image Prod.snd) : 3*t ≤ q := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      obtain ⟨hd,ne,mu⟩ := info hi
      have eq := (Nat.mem_divisorsAntidiagonal.mp hd).1
      have ip := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
      have sq : Squarefree i.1 := by by_contra no;exact mu (moebius_eq_zero_of_not_squarefree no)
      have rd : i.1∣s := (dvd_radical_iff ((isRadical_iff_squarefree_of_ne_zero ip).mpr sq) np.ne').mpr ⟨i.2,eq.symm⟩
      obtain ⟨b,sb⟩ := rd
      have times : i.1*i.2=i.1*(b*t) := by rw [←mul_assoc,←sb,prod,eq]
      have ib := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ip) times
      have bo : Odd b := by
        have so := (Nat.odd_mul.mp (prod.symm ▸ odd : Odd (s*t))).1
        exact (Nat.odd_mul.mp (sb ▸ so : Odd (i.1*b))).2
      have bne : b≠1 := by
        intro one
        simp [one] at ib sb
        exact ne (Prod.ext sb.symm ib)
      have big : 3 ≤ b := by obtain ⟨k,form⟩ := bo;omega
      rw [ib]
      exact Nat.mul_le_mul_right _ big
    have inj {i : ℕ×ℕ} (hi : i∈A) {j : ℕ×ℕ} (hj : j∈A) (eq : i.2=j.2) : i=j := by
      have ie := (Nat.mem_divisorsAntidiagonal.mp (info hi).1).1
      have je := (Nat.mem_divisorsAntidiagonal.mp (info hj).1).1
      have nz := Nat.right_ne_zero_of_mem_divisorsAntidiagonal (info hj).1
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero nz) (by rwa [eq,←je] at ie)) eq
    let W := ∏i∈A,w i.2
    have env := envelope (A.image Prod.snd) (3*t) floor
    rw [prod_image (by intro i hi j hj eq;exact inj hi hj eq)] at env
    have cub : (256:ℚ)^(3*t)=binaryPower^3 := by dsimp [binaryPower];rw [mul_comm,pow_mul]
    rw [cub] at env
    have wp (i : ℕ) : 0<w i := by dsimp [w];positivity
    have Wp : 0<W := prod_pos (fun _ _ => wp _)
    have lo : W⁻¹ ≤ ∏i∈A,f i := by
      dsimp only [W];rw [←prod_inv_distrib]
      exact prod_le_prod (fun _ _ => (inv_pos.mpr (wp _)).le)
        (fun i _ => (band _ _ (moebius_eq_or i.1)).1)
    have up : (∏i∈A,f i) ≤ W := prod_le_prod (fun i _ => (zpow_pos (wp _) _).le)
      (fun i _ => (band _ _ (moebius_eq_or i.1)).2)
    have fp : 0 ≤ f (s,t) := (zpow_pos (wp _) _).le
    change f (s,t)*(1+2/binaryPower^3)⁻¹ ≤ scaled n ∧ scaled n ≤ f (s,t)*(1+2/binaryPower^3)
    rw [old]
    exact ⟨mul_le_mul_of_nonneg_left ((inv_anti₀ Wp env).trans lo) fp,
      mul_le_mul_of_nonneg_left (up.trans env) fp⟩
  have radial_heavy {n i : ℕ} {S : Finset ℕ} (odd : Odd n) (one : n/radical n%3=1)
      (pr : ∀p∈S,p.Prime ∧ p≠2) (low : factor n ≤ 2^i) (cap : 2^i < 2*factor n)
      (forest : factor n*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) : 19*factor n ≤ 10*2^i := by
    let t := n/radical n
    let K := 8*n.totient
    let binaryPower := (2:ℚ)^(8*t)
    let P := 1+1/binaryPower
    let T := 1+2/binaryPower^3
    have tp : 0 < t := by
      apply Nat.pos_of_ne_zero
      intro eq
      change t%3=1 at one
      simp [eq] at one
    have np : 0 < n := by obtain ⟨k,e⟩ := odd;omega
    have ge : 256 ≤ binaryPower := by
      have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 8≤8*t by omega)
      norm_num at e
      exact e
    have pp : 0 < P := by dsimp [P,binaryPower];positivity
    have Tpos : 0 < T := by dsimp [T,binaryPower];positivity
    have kp : 0 < (2:ℚ)^K := by positivity
    have val : (256:ℚ)^n.totient=(2:ℚ)^K := by dsimp [K];rw [pow_mul];norm_num
    have vt : (256:ℚ)^t=binaryPower := by dsimp [binaryPower];rw [pow_mul];norm_num
    have b := radical_band odd
    change (1+1/(256:ℚ)^t)^μ (radical n)*(1+2/((256:ℚ)^t)^3)⁻¹ ≤ scaled n ∧
      scaled n ≤ (1+1/(256:ℚ)^t)^μ (radical n)*(1+2/((256:ℚ)^t)^3) at b
    rw [vt] at b
    change P^μ (radical n)*T⁻¹ ≤ scaled n ∧ scaled n ≤ P^μ (radical n)*T at b
    obtain ⟨less,thin,down,up⟩ := radial_estimates ge
    change T < P at less
    change P*T < 20/19 at thin
    change (1+3/(4*binaryPower))*T ≤ P at down
    change P*T < 1+1/(binaryPower-1) at up
    have base : scaled n*(2:ℚ)^K = factor n := by
      unfold scaled;rw [val,div_mul_cancel₀ _ kp.ne']
    have spos : 0 < scaled n := by unfold scaled;exact div_pos (by exact_mod_cast factor_pos np) (by positivity)
    have lc : (factor n:ℚ) ≤ (2:ℚ)^i := by exact_mod_cast low
    have uc : (2:ℚ)^i < 2*(factor n:ℚ) := by exact_mod_cast cap
    rw [←base] at lc uc
    rcases sq_eq_one_iff.mp (moebius_sq_eq_one_of_squarefree (squarefree_radical (a:=n))) with s|s
    · rw [s,zpow_one] at b
      have grow : 1 < scaled n := lt_of_lt_of_le
        (by rw [←div_eq_mul_inv,lt_div_iff₀ Tpos,one_mul];exact less) b.1
      have ki : K < i := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
        (by nlinarith [mul_pos (sub_pos.mpr grow) kp])
      have rise : (2:ℚ)^(K+1) ≤ 2^i := pow_le_pow_right₀ (by norm_num) ki
      rw [pow_succ] at rise
      have nb := b.2.trans thin.le
      have bound : 19*(factor n:ℚ) ≤ 10*(2:ℚ)^i := by rw [←base];linarith [mul_le_mul_of_nonneg_right nb kp.le]
      exact_mod_cast bound
    · rw [s,zpow_neg_one] at b
      have floor : 1 ≤ (P*T)*scaled n := by
        have h : 1/(P*T) ≤ scaled n := by simpa [one_div,mul_comm] using b.1
        simpa [mul_comm] using (div_le_iff₀ (mul_pos pp Tpos)).mp h
      have ceil : P*scaled n ≤ T := by
        have h : scaled n ≤ T/P := by simpa [div_eq_mul_inv,mul_comm] using b.2
        simpa [mul_comm] using (le_div_iff₀ pp).mp h
      have sl : 1 < 2*scaled n := by nlinarith only [floor,mul_lt_mul_of_pos_right thin spos,spos]
      have su : scaled n < 1 := by
        by_contra! no
        have h := mul_le_mul_of_nonneg_left no pp.le
        linarith
      have kl : K < i+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
        (by rw [pow_succ];nlinarith [mul_pos (sub_pos.mpr sl) kp])
      have ku : i < K+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
        (by rw [pow_succ];nlinarith [mul_pos (sub_pos.mpr su) kp])
      obtain rfl : i=K := by omega
      have lo : (1+3/(4*binaryPower))*scaled n ≤ 1 := by
        apply le_of_mul_le_mul_left (a:=T) _ Tpos
        have e := mul_le_mul_of_nonneg_right down spos.le
        linarith only [e,ceil]
      have hi : 1 < (1+1/(binaryPower-1))*scaled n := floor.trans_lt (mul_lt_mul_of_pos_right up spos)
      exfalso
      apply OMA.RadicalForest.radial_gap tp one pr (factor_pos np) forest
      · change (1+3/(4*binaryPower))*(factor n:ℚ) ≤ (2:ℚ)^K
        rw [←base];nlinarith only [mul_le_mul_of_nonneg_right lo kp.le]
      · change (2:ℚ)^K < (1+1/(binaryPower-1))*(factor n:ℚ)
        rw [←base];nlinarith only [mul_lt_mul_of_pos_right hi kp]
  exact ⟨factor,fun _ hn => factor_pos hn,fun _ od => oddFactors od,
    fun _ _ _ od one pr lo hi eq => radial_heavy od one pr lo hi eq⟩

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.zeta

theorem radical_parity {m : ℕ} (mp : 0 < m) (no3 : ¬3∣m) :
    m.divisors.card+1 ≤ 2*(m.divisors.filter (fun d => (d/radical d)%3=1)).card := by
  classical
  let signThree (n : ℕ) : ℤ := if n%3=1 then 1 else if n%3=2 then -1 else 0

  have signThree_mul (a b : ℕ) : signThree (a*b)=signThree a*signThree b := by
    simp only [signThree]
    rw [Nat.mul_mod]
    have xa := Nat.mod_lt a (by decide : 0<3)
    have xb := Nat.mod_lt b (by decide : 0<3)
    interval_cases a%3 <;> interval_cases b%3 <;> decide

  have signThree_pow (a k : ℕ) : signThree (a^k)=(signThree a)^k := by
    induction k with
    | zero => simp [signThree]
    | succ k ih => simp only [pow_succ,signThree_mul,ih]

  let radicalSign : ArithmeticFunction ℤ :=
    ⟨fun n => signThree (n/radical n),by simp [signThree]⟩

  have radicalSign_mult : IsMultiplicative radicalSign := by
    constructor
    · simp [radicalSign,signThree]
    · intro a b cop
      have eq : (a*b)/(radical (a*b))=(a/radical a)*(b/radical b) := by
        rw [radical_mul (Nat.coprime_iff_isRelPrime.mp cop)]
        apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
        calc
          a*b = (radical a*(a/radical a))*(radical b*(b/radical b)) := by
            rw [Nat.mul_div_cancel' radical_dvd_self,Nat.mul_div_cancel' radical_dvd_self]
          _ = _ := by ring
      change signThree _=signThree _*signThree _
      rw [eq,signThree_mul]

  have radicalSign_pp {p : ℕ} (pp : p.Prime) (k : ℕ) :
      radicalSign (p^(k+1))= (signThree p)^k := by
    change signThree ((p^(k+1))/radical (p^(k+1)))=_
    rw [radical_pow_of_prime pp.prime (by omega),show normalize p=p by simp,pow_succ,Nat.mul_div_cancel _ pp.pos,
      signThree_pow]

  have sum_sign_positive (m : ℕ) (mp : 0 < m) : 1 ≤ ∑d∈m.divisors,radicalSign d := by
    let f : ArithmeticFunction ℤ := radicalSign*ζ
    have eq (n : ℕ) : f n=∑d∈n.divisors,radicalSign d := coe_mul_zeta_apply ..
    have mult : IsMultiplicative f := radicalSign_mult.mul isMultiplicative_zeta.natCast
    rw [←eq]
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => rw [mult.map_one]
    | prime_pow p k pp pos =>
      rw [eq,Nat.sum_divisors_prime_pow pp,sum_range_succ']
      have re : (∑i∈range k,radicalSign (p^(i+1)))=∑i∈range k,(signThree p)^i :=
        sum_congr rfl (fun i _ => radicalSign_pp pp i)
      rw [re,pow_zero,radicalSign_mult.map_one]
      have signs : signThree p=0 ∨ signThree p=1 ∨ signThree p= -1 := by
        dsimp [signThree];split_ifs <;> norm_num
      rcases signs with z|o|neg
      · rw [z];have h : 0 ≤ ∑i∈range k,(0:ℤ)^i := sum_nonneg (fun _ _ => by positivity);omega
      · rw [o];simp
      · rw [neg]
        have ub : (-1:ℤ)^k ≤ 1 := by rcases neg_one_pow_eq_or ℤ k with e|e <;> omega
        have geom := geom_sum_mul (-1:ℤ) k
        linarith
    | coprime a b aa bb cop ha hb =>
      rw [mult.map_mul_of_coprime cop]
      exact one_le_mul_of_one_le_of_one_le (ha (by omega)) (hb (by omega))

  have point (d : ℕ) (hd : d∈m.divisors) :
      radicalSign d=2*(if (d/radical d)%3=1 then (1:ℤ) else 0)-1 := by
    have dv : d/radical d∣d := Nat.div_dvd_of_dvd radical_dvd_self
    have away : ¬3∣d/radical d := fun h => no3 ((h.trans dv).trans (Nat.mem_divisors.mp hd).1)
    change signThree _=_
    dsimp [signThree]
    by_cases h : (d/radical d)%3=1
    · simp [h]
    · simp [show (d/radical d)%3=2 by omega]
  have good := sum_sign_positive m mp
  rw [sum_congr rfl point,sum_sub_distrib,←mul_sum] at good
  simp only [sum_boole,sum_const,nsmul_eq_mul,mul_one] at good
  omega

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction
/-- In a balanced product, each factor of the source can be increased
until their product is the smooth numerator. Process simple primes from
largest to smallest. No remaining shifted prime can supply the largest. -/
theorem allocate_sets {ι : Type*} (I : Finset ι) (P : Finset ℕ) (M : ℕ)
    (q : ι → ℕ) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i ∈ I, q i)*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p)) :
    ∃ (c : ι → ℕ) (T : ι → Finset ℕ), (∀ i ∈ I, q i ≤ c i) ∧ (∏ i ∈ I, c i) = M ∧
      ∀ i∈I,T i⊆P ∧ q i*(∏p∈T i,(p+1))=c i*(∏p∈T i,p) := by
  classical
  induction P using Finset.induction_on_max generalizing q with
  | empty =>
    exact ⟨q,fun _ => ∅,fun _ _ => le_rfl,by simpa using balance,by simp⟩
  | insert p S lt ih =>
    have hp := pr p (Finset.mem_insert_self p S)
    have pnot : p ∉ S := fun h => (lt p h).false
    have pd : p ∣ (∏ i ∈ I, q i)*(∏ j ∈ insert p S, (j+1)) := by
      rw [balance]
      exact (Finset.dvd_prod_of_mem (fun j : ℕ => j) (Finset.mem_insert_self p S)).mul_left _
    have source : p ∣ ∏ i ∈ I, q i := by
      rcases hp.1.dvd_mul.mp pd with h | h
      · exact h
      · obtain ⟨j,hj,hdiv⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp h
        rcases Finset.mem_insert.mp hj with rfl | hrem
        · rw [Nat.add_comm] at hdiv
          exact False.elim (hp.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl j)).mpr hdiv))
        · have jl := lt j hrem
          have ub := Nat.le_of_dvd (Nat.succ_pos _) hdiv
          have jo := Nat.odd_iff.mp ((pr j (Finset.mem_insert_of_mem hrem)).1.odd_of_ne_two
            (pr j (Finset.mem_insert_of_mem hrem)).2)
          have po := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2)
          omega
    obtain ⟨i,hi,hd⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp source
    obtain ⟨z,hz⟩ := hd
    let q' := Function.update q i ((p+1)*z)
    have inc (j : ι) : q j ≤ q' j := by
      by_cases same : j=i
      · subst j
        simp [q',hz,Nat.add_mul]
      · simp [q',same]
    have eqrest : (∏ j ∈ I.erase i, q' j) = ∏ j ∈ I.erase i, q j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [q',(Finset.mem_erase.mp hj).1]
    have total : (∏ j ∈ I, q' j)*p = (∏ j ∈ I, q j)*(p+1) := by
      rw [←I.mul_prod_erase q' hi,←I.mul_prod_erase q hi,eqrest,hz]
      simp only [q',Function.update_self]
      ac_rfl
    rw [Finset.prod_insert pnot,Finset.prod_insert pnot] at balance
    have next : (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1)) = M*(∏ j ∈ S, j) := by
      apply Nat.eq_of_mul_eq_mul_right hp.1.pos
      calc
        (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1))*p =
            (∏ i ∈ I, q' i)*p*(∏ j ∈ S, (j+1)) := by ac_rfl
        _ = (∏ i ∈ I, q i)*(p+1)*(∏ j ∈ S, (j+1)) := by rw [total]
        _ = (M*(∏ j ∈ S,j))*p := by
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
    obtain ⟨c,T,mon,prod,parts⟩ := ih q' (fun j hj => pr j (Finset.mem_insert_of_mem hj)) next
    refine ⟨c,Function.update T i (insert p (T i)),fun j hj => (inc j).trans (mon j hj),prod,?_⟩
    intro j hj
    obtain ⟨sub,bill⟩ := parts j hj
    by_cases same : j=i
    · subst j
      rw [Function.update_self]
      have off : p∉T i := fun h => pnot (sub h)
      refine ⟨Finset.insert_subset_insert _ sub,?_⟩
      simp only [q',Function.update_self] at bill
      rw [Finset.prod_insert off,Finset.prod_insert off,hz]
      calc
        _ = p*((p+1)*z*(∏r∈T i,(r+1))) := by ring
        _ = _ := by rw [bill];ring
    · simpa only [Function.update_of_ne same] using
        And.intro (sub.trans (Finset.subset_insert p S)) (show q j*(∏r∈T j,(r+1))=c j*(∏r∈T j,r) by
          simpa only [q',Function.update_of_ne same] using bill)

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction
theorem factor_count_mono {a b : ℕ} (hd : a∣b) (bn : b≠0) : cardFactors a ≤ cardFactors b := by
  obtain ⟨k,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul bn) (right_ne_zero_of_mul bn)]
  omega

theorem prime_product_count {ι : Type*} (S : Finset ι) (f : ι→ℕ) (pr : ∀i∈S,(f i).Prime) :
    cardFactors (∏i∈S,f i)=S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S fresh ih =>
    have p := pr i (mem_insert_self ..)
    have ps (j : ι) (hj : j∈S) := pr j (mem_insert_of_mem hj)
    rw [prod_insert fresh,card_insert_of_notMem fresh,cardFactors_mul p.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun j hj => (ps j hj).ne_zero)),cardFactors_apply_prime p,ih ps,add_comm]

theorem odd_charge {ι : Type*} {I S : Finset ι} {c : ι→ℕ} {i j v : ℕ}
    (vpos : 0<v) (sub : S⊆I) (pos : ∀k∈S,0<c k) (multiple : (∏k∈I,c k)=2^i*(257^j*v))
    (nontwo : ∀k∈S,∀a : ℕ,c k≠2^a) : S.card≤j+cardFactors v := by
  classical
  have get (k : ι) (hk : k∈S) : ∃p : ℕ,p.Prime ∧ p≠2 ∧ p∣c k := by
    by_contra! absent
    have only {p : ℕ} (pp : p.Prime) (dv : p∣c k) : p=2 := by
      by_contra off
      exact absent p pp off dv
    exact nontwo k hk _ (Nat.eq_prime_pow_of_unique_prime_dvd (pos _ hk).ne' only)
  choose! f hf using get
  have pd : (∏k∈S,f k) ∣ 2^i*(257^j*v) := by
    rw [←multiple]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun k hk => (hf k hk).2.2)).trans
      (Finset.prod_dvd_prod_of_subset S I c sub)
  have prime2 : (∏k∈S,f k).Coprime 2 := Nat.Coprime.prod_left (fun k hk =>
    (Nat.coprime_primes (hf k hk).1 Nat.prime_two).mpr (hf k hk).2.1)
  have oddD := (prime2.pow_right i).dvd_of_dvd_mul_left pd
  have count := factor_count_mono oddD (by positivity)
  rw [prime_product_count S f (fun k hk => (hf _ hk).1),cardFactors_mul (by positivity) vpos.ne',
    cardFactors_apply_prime_pow (by norm_num : Nat.Prime 257)] at count
  exact count


end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction
theorem many_squarefree (m : ℕ) (mp : 0 < m) :
    2^m.primeFactors.card  ≤  (m.divisors.filter (fun d => Squarefree d)).card := by
  classical
  rw [←Finset.card_powerset]
  let prod (T : Finset ℕ) := ∏p∈T,p
  have pr {T : Finset ℕ} (sub : T∈m.primeFactors.powerset) (p : ℕ) (mem : p∈T) : p.Prime :=
    (Nat.mem_primeFactors.mp ((mem_powerset.mp sub) mem)).1
  apply Finset.card_le_card_of_injOn prod
  · intro T sub
    have dv : prod T∣m := (Finset.prod_dvd_prod_of_subset T m.primeFactors id (mem_powerset.mp sub)).trans m.prod_primeFactors_dvd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,mp.ne'⟩,?_⟩
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (pr sub p hp).squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr sub _ hp) (pr sub _ hq)).mpr ne)
  · intro S hs T ht eq
    have a := Nat.primeFactors_prod (pr hs)
    have b := Nat.primeFactors_prod (pr ht)
    change prod S=prod T at eq
    exact a.symm.trans ((congrArg Nat.primeFactors eq).trans b)


end CyclotomicBudget

namespace CyclotomicBudget
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem raw_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ p≠2) ∧
      (2^(padicValNat 2 n)+1)*(1+257^(n.factorization 257))*(∏p∈P,(p+1))
      =2^(padicValNat 2 n+1)*257^(n.factorization 257)*(∏p∈P,p) := by
  obtain ⟨div,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨pr,eq⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),div,hn.2.ne'⟩) (by decide) simple
  rw [n.factorization_def Nat.prime_two] at eq
  exact ⟨_,pr,eq⟩

theorem index_excludes_three {a e : ℕ} {P : Finset ℕ} (phase : a%16=8)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (raw : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : ¬3∣a/8 := by
  intro dv
  obtain ⟨k,eq⟩ := dv
  have odd : Odd k := ⟨k/2,by omega⟩
  have power : a=24*k := by omega
  have hit : 97∣2^a+1 := by
    rw [power,pow_mul]
    exact (by decide : 97∣2^24+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^24) 1)
  obtain ⟨_,root,_,_,_,sq,_,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) (by norm_num : Nat.Prime 257)) raw
  have member := root 97 (by norm_num) (by decide) (by decide) hit
  exact sq 7 (by norm_num) (by decide) (by decide) 97 member (by decide)

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction UniqueFactorizationMonoid
theorem omega_lt_divisors {m : ℕ} (mp : 0 < m) : cardFactors m+1 ≤ m.divisors.card := by
  rw [Nat.card_divisors mp.ne',cardFactors_eq_sum_factorization]
  have bound (s : Finset ℕ) : (∑p∈s,m.factorization p)+1 ≤ ∏p∈s,(m.factorization p+1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s fresh ih =>
      rw [sum_insert fresh,prod_insert fresh]
      calc
        _ ≤ (m.factorization p+1)*((∑q∈s,m.factorization q)+1) := by
          nlinarith only [Nat.zero_le (m.factorization p*(∑q∈s,m.factorization q))]
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  exact bound _

set_option maxHeartbeats 2000000 in
theorem physical_math {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (phase : padicValNat 2 n%16=8)
    (ev : Even (n.factorization 257)) :
    let m := padicValNat 2 n/8
    let e := n.factorization 257
    ¬3∣m ∧ 2^m.primeFactors.card ≤ e ∧ m.divisors.card ≤ 2*e+1 ∧ cardFactors m ≤ 2*e := by
  classical
  obtain ⟨factor,posFactor,oddPieces,heavyPiece⟩ := radial_family
  let pool (m : ℕ) := insert 0 m.divisors
  let piece (e d : ℕ) := if d=0 then 257^e+1 else factor d

  let Frame (m e a : ℕ) (P : Finset ℕ) (c : ℕ→ℕ) (T : ℕ→Finset ℕ) : Prop :=
    (∀d∈pool m,0 < piece e d) ∧ (∀d∈pool m,piece e d ≤ c d) ∧
    (∏d∈pool m,c d)=2^(a+1)*(257^e*1) ∧
    (∏d∈pool m,c d) < 2*(∏d∈pool m,piece e d) ∧
    ∀d∈pool m,T d⊆P ∧ piece e d*(∏p∈T d,(p+1))=c d*(∏p∈T d,p)
  have frame {a e : ℕ} {P : Finset ℕ} (phase : a%16=8) (pr : ∀p∈P,p.Prime ∧ p≠2)
      (raw : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
      ∃ c T, Frame (a/8) e a P c T := by
    let m := a/8
    have odd : Odd m := ⟨a/16,by dsimp [m];omega⟩
    have mp : 0 < m := by obtain ⟨k,eq⟩ := odd;omega
    have np {d : ℕ} (hd : d∈m.divisors) : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 mp
    have z0 : 0∉m.divisors := fun h => (np h).false
    have same : 256^m=2^a := calc
      _ = (2^8)^m := rfl
      _ = 2^a := by rw [←pow_mul,show 8*m=a by dsimp [m];omega]
    have pf : (∏d∈pool m,piece e d)=(2^a+1)*(1+257^e) := by
      dsimp only [pool]
      rw [prod_insert z0,show piece e 0=257^e+1 by simp [piece],mul_comm]
      have part : (∏d∈m.divisors,piece e d)=256^m+1 :=
        (prod_congr rfl (fun d hd => if_neg (np hd).ne')).trans (oddPieces _ odd)
      rw [part,same,add_comm (257^e)]
    have raw' : (∏d∈pool m,piece e d)*(∏p∈P,(p+1))=(2^(a+1)*257^e)*(∏p∈P,p) := by rw [pf,raw]
    obtain ⟨c,T,grow,total,subforest⟩ := allocate_sets (pool m) P _ (piece e) pr raw'
    refine ⟨c,T,?_,grow,by simpa using total,?_,subforest⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl|hd
      · simp [piece]
      · simpa [piece,(np hd).ne'] using posFactor _ (np hd)
    · rw [total,pf,pow_succ]
      nlinarith [show 0 < 2^a by positivity, show 0 < 257^e by positivity]

  have smallFrame {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      {d : ℕ} (hd : d∈pool m) : c d < 2*piece e d := by
    have pos : 0 < ∏k∈(pool m).erase d,piece e k := prod_pos (fun k hk => h.1 k (mem_erase.mp hk).2)
    have rest : (∏k∈(pool m).erase d,piece e k) ≤ ∏k∈(pool m).erase d,c k :=
      prod_le_prod' (fun k hk => h.2.1 k (mem_erase.mp hk).2)
    apply Nat.lt_of_mul_lt_mul_right (a:=∏k∈(pool m).erase d,piece e k)
    calc
      c d*(∏k∈(pool m).erase d,piece e k) ≤ c d*(∏k∈(pool m).erase d,c k) := Nat.mul_le_mul_left _ rest
      _ = _ := (pool m).mul_prod_erase c hd
      _ < _ := h.2.2.2.1
      _ = _ := by rw [mul_assoc,(pool m).mul_prod_erase (piece e) hd]

  have goodFrame {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      (pr : ∀p∈P,p.Prime ∧ p≠2)
      (mp : 0 < m) (od : Odd m) :
      (m.divisors.filter (fun d => d/radical d%3=1)).card ≤ e+1 := by
    classical
    let I := pool m
    let S := m.divisors.filter (fun d => d/radical d%3=1)
    let isPure := fun d : ℕ => ∃k : ℕ,c d=2^k
    let H := S.filter isPure
    let C := S.filter (fun d => ¬isPure d)
    let ratio := fun d : ℕ => (c d:ℚ)/piece e d
    have si : S⊆I := fun d hd => mem_insert_of_mem (mem_filter.mp hd).1
    have hi : H⊆I := fun d hd => si (mem_filter.mp hd).1
    have ci : C⊆I := fun d hd => si (mem_filter.mp hd).1
    have pos (d : ℕ) (hd : d∈I) : (0:ℚ)<piece e d := by exact_mod_cast h.1 d hd
    have minone (d : ℕ) (hd : d∈I) : 1 ≤ ratio d :=
      (le_div_iff₀ (pos d hd)).mpr (by simpa [one_mul] using (show (piece e d:ℚ) ≤ c d by exact_mod_cast h.2.1 d hd))
    have total : (∏d∈I,ratio d) < 2 := by
      change (∏d∈I,(c d:ℚ)/(piece e d:ℚ)) < 2
      rw [prod_div_distrib]
      apply (div_lt_iff₀ (prod_pos pos)).mpr
      exact_mod_cast h.2.2.2.1
    have heavy (d : ℕ) (hd : d∈H) : (19/10:ℚ) ≤ ratio d := by
      obtain ⟨mem,k,ck⟩ := mem_filter.mp hd
      have data := mem_filter.mp mem
      obtain ⟨v,mul⟩ := (Nat.mem_divisors.mp data.1).1
      have dOdd := (Nat.odd_mul.mp (mul ▸ od : Odd (d*v))).1
      have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp data.1).1 mp
      have eq : piece e d=factor d := if_neg dp.ne'
      have lb := h.2.1 d (si mem)
      have cap := smallFrame h (si mem)
      obtain ⟨ts,forest⟩ := h.2.2.2.2 d (si mem)
      rw [eq,ck] at lb cap forest
      have huge := heavyPiece _ _ _ dOdd data.2 (fun p hp => pr p (ts hp)) lb cap forest
      change _ ≤ (c d:ℚ)/piece e d
      apply (le_div_iff₀ (pos _ (hi hd))).mpr
      rw [eq,ck]
      have cast : 19*(factor d:ℚ) ≤ 10*(2:ℚ)^k := by exact_mod_cast huge
      push_cast;linarith
    have power : (19/10:ℚ)^H.card < 2 := by
      apply lt_of_le_of_lt _ total
      calc
        _ = ∏_∈H,(19/10:ℚ) := by rw [prod_const]
        _ ≤ ∏d∈H,ratio d := prod_le_prod (fun _ _ => by norm_num) heavy
        _ ≤ _ := prod_le_prod_of_subset_of_one_le hi
          (fun d hd => zero_le_one.trans (minone d (hi hd))) (fun d hd _ => minone d hd)
    have countH : H.card ≤ 1 := by
      by_contra! ge
      have cross : (2:ℚ) ≤ (19/10:ℚ)^2 := by decide +kernel
      exact (not_lt_of_ge (cross.trans (pow_le_pow_right₀ (by norm_num) ge))) power
    have pay (d : ℕ) (hd : d∈C) (k : ℕ) (eq : c d=2^k) := (mem_filter.mp hd).2 ⟨k,eq⟩
    have countC := odd_charge (v:=1) (by decide) ci
      (fun d hd => (h.1 d (ci hd)).trans_le (h.2.1 d (ci hd))) h.2.2.1 pay
    rw [cardFactors_one,Nat.add_zero] at countC
    have split := Finset.card_filter_add_card_filter_not (s:=S) isPure
    change H.card+C.card=S.card at split
    change S.card ≤ e+1
    omega
  let a := padicValNat 2 n
  let m := a/8
  let e := n.factorization 257
  have od : Odd m := ⟨a/16,by dsimp only [m];change a%16=8 at phase;omega⟩
  have mp : 0 < m := by obtain ⟨k,eq⟩ := od;omega
  obtain ⟨P,pr,raw⟩ := raw_sources hn hs
  obtain ⟨c,T,fr⟩ := frame phase pr raw
  have no3 : ¬3∣m := index_excludes_three phase pr raw
  have cap : (m.divisors.filter (fun d => d/radical d%3=1)).card ≤ e+1 := goodFrame fr pr mp od
  have parity := radical_parity mp no3
  have size := omega_lt_divisors mp
  have dv : m.divisors.card ≤ 2*e+1 := by omega
  have sqsub : m.divisors.filter (fun d => Squarefree d) ⊆
      m.divisors.filter (fun d => d/radical d%3=1) := by
    intro d hd
    obtain ⟨mem,sq⟩ := mem_filter.mp hd
    have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1 mp
    have dRad : radical d=d := Nat.dvd_antisymm radical_dvd_self
      ((dvd_radical_iff ((isRadical_iff_squarefree_of_ne_zero dp.ne').mpr sq) dp.ne').mpr (dvd_refl d))
    exact mem_filter.mpr ⟨mem,by rw [dRad,Nat.div_self dp]⟩
  have rank := (many_squarefree m mp).trans ((card_le_card sqsub).trans cap)
  refine ⟨no3,?_,dv,by change cardFactors m ≤ 2*e;omega⟩
  change 2^m.primeFactors.card ≤ e
  obtain ⟨j,hj⟩ := ev
  change e=j+j at hj
  cases h : m.primeFactors.card with
  | zero =>
    have e2 : 2 ≤ e := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn.2.ne').mp
      (((hs 257).mpr rfl).2.2)
    simpa using (show 1 ≤ e by omega)
  | succ k => rw [h,pow_succ] at rank;rw [pow_succ];omega

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction

theorem smooth_index {m E B : ℕ} (mp : 0 < m) (count : cardFactors m ≤ 2*E)
    (smooth : ∀p∈m.primeFactors,p ≤ B) : m ≤ (max 1 B)^(2*E) := by
  let b := max 1 B
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
  have eq := Nat.prod_factorization_pow_eq_self mp.ne'
  have factors : cardFactors m=∑p∈m.primeFactors,m.factorization p := cardFactors_eq_sum_factorization
  calc
    m = _ := eq.symm
    _ ≤ ∏p∈m.primeFactors,b^m.factorization p := prod_le_prod' (fun p hp =>
      Nat.pow_le_pow_left ((smooth p hp).trans (le_max_right ..)) _)
    _ = b^(cardFactors m) := by rw [prod_pow_eq_pow_sum,factors]
    _ ≤ _ := Nat.pow_le_pow_right bp count

end CyclotomicBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1
open Finset CyclotomicBudget

/-- For a single prime-power index, bound the prime base at each fixed multiplicity. -/
def H1 : Prop :=
  ∀ E k : ℕ, ∃ B : ℕ, ∀ n p : ℕ, 0 < k → k ≤ 2*E → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    p.Prime → p≠2 → p≠3 → padicValNat 2 n/8=p^k → p ≤ B

/-- For a mixed index with a fixed number of distinct primes, bound only its largest prime. -/
def H2 : Prop :=
  ∀ E r : ℕ, ∃ B : ℕ, ∀ n : ℕ, 2 ≤ r → 2^r ≤ E → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    let m := padicValNat 2 n/8
    m.primeFactors.card=r → ¬3∣m → m.divisors.card ≤ 2*E+1 →
    ∀p∈m.primeFactors,(∀q∈m.primeFactors,q ≤ p) → p ≤ B

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H2 := by
  classical
  let admissible (E n : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)
  intro one many E
  let L := (range (2*E+1)).sup (fun k => (one E k).choose)
  let R := (range (Nat.log 2 E+1)).sup (fun r => (many E r).choose)
  let B := max L R
  refine ⟨8*(max 1 B)^(2*E),?_⟩
  intro n hn hs phase even limit level avoid
  have good : admissible E n := ⟨hn,hs,phase,even,limit,level,avoid⟩
  let a := padicValNat 2 n
  let m := a/8
  have mp : 0 < m := by change a%16=8 at phase;dsimp only [m];omega
  obtain ⟨no3,rank,divisors,multiplicity⟩ := physical_math hn hs phase even
  have rankE : 2^m.primeFactors.card ≤ E := rank.trans limit
  have count : ArithmeticFunction.cardFactors m ≤ 2*E := multiplicity.trans (Nat.mul_le_mul_left 2 limit)
  have divisorsE : m.divisors.card ≤ 2*E+1 := divisors.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 limit) 1)
  have degreeE (p : ℕ) (hp : p∈m.primeFactors) : m.factorization p ≤ 2*E := by
    apply le_trans _ count
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    exact single_le_sum (fun q _ => Nat.zero_le (m.factorization q)) hp
  have smooth (q : ℕ) (hq : q∈m.primeFactors) : q ≤ B := by
    have non : m.primeFactors.Nonempty := ⟨q,hq⟩
    by_cases s : m.primeFactors.card=1
    · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp s
      have qp : q=p := mem_singleton.mp (eq ▸ hq)
      subst p
      have degreePos := (Nat.mem_primeFactors.mp hq).1.factorization_pos_of_dvd mp.ne' (Nat.mem_primeFactors.mp hq).2.1
      have form : m=q^m.factorization q := by
        have prod : (∏p∈m.primeFactors,p^m.factorization p)=m := Nat.prod_factorization_pow_eq_self mp.ne'
        rw [eq,prod_singleton] at prod;exact prod.symm
      have q2 : q≠2 := by
        rintro rfl
        have od : m%2=1 := by change a%16=8 at phase;dsimp [m];omega
        have dv := (Nat.mem_primeFactors.mp hq).2.1
        omega
      have q3 : q≠3 := fun eq => no3 (eq ▸ (Nat.mem_primeFactors.mp hq).2.1)
      have small := (one E (m.factorization q)).choose_spec n q degreePos (degreeE _ hq) good
        (Nat.mem_primeFactors.mp hq).1 q2 q3 form
      have mem : m.factorization q∈range (2*E+1) := mem_range.mpr (by have := degreeE q hq;omega)
      exact small.trans ((le_sup (f:=fun k => (one E k).choose) mem).trans (le_max_left L R))
    · let p := m.primeFactors.max' non
      have pm : p∈m.primeFactors := max'_mem _ _
      have top (z : ℕ) (hz : z∈m.primeFactors) : z ≤ p := le_max' _ _ hz
      have two : 2 ≤ m.primeFactors.card := by have := Finset.card_pos.mpr non;omega
      have cap := (many E m.primeFactors.card).choose_spec n two rankE good rfl no3 divisorsE p pm top
      have mem : m.primeFactors.card∈range (Nat.log 2 E+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) rankE))
      exact (top q hq).trans (cap.trans ((le_sup (f:=fun r => (many E r).choose) mem).trans (le_max_right L R)))
  have bound := smooth_index mp count smooth
  change a%16=8 at phase
  have aeq : a=8*m := by dsimp [m];omega
  calc
    a = 8*m := aeq
    _ ≤ _ := Nat.mul_le_mul_left 8 bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1
