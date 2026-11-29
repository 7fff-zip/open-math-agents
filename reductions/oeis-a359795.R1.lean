import OMAStatements.S_oeis_a359795
import Mathlib

/-!
# Odd collisions in the Dirichlet inverse A359795

The parity of the Dirichlet inverse restricts odd terms to squarefree odd
indices m and to 4m. Logarithmic differentiation of Dirichlet convolution
gives two explicit weighted subset sums for the corresponding values.
Each family is injective by its lowest differing binary digit. The remaining
possibilities are collisions between the two families, with matching signs.

Source: Antti Karttunen, https://oeis.org/A359795. The entry cross-references
A091428 for the indices of odd terms.
-/

namespace OMA.R_oeis_a359795_R1
open OMA.S_oeis_a359795 ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def H1 : Prop :=
  ∀ S T : Finset ℕ, Even S.card → Even T.card → S.Nonempty →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

def H2 : Prop :=
  ∀ S T : Finset ℕ, Odd S.card → Odd T.card →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)


theorem odd_indices (n : ℕ) (hn : n ≠ 0) : Odd (a n) ↔
    (¬2 ∣ n ∧ Squarefree n) ∨ (4 ∣ n ∧ Squarefree (n/2)) := by
  have weight_mod (n : ℕ) : (A048675 n : ZMod 2) = (n.factorization 2 : ℕ) := by
    unfold A048675
    simp only [Finsupp.sum, Nat.cast_sum, Nat.cast_mul,Nat.cast_pow]
    rw [Finset.sum_eq_single 2]
    · have hc : Nat.primeCounting 2 = 1 := by decide
      simp [hc]
    · intro p hp hne
      have prime := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from hp)
      have h3 : 3 ≤ p := by have := prime.two_le; omega
      have hcnt := Nat.monotone_primeCounting h3
      have hc : Nat.primeCounting 3 = 2 := by decide
      rw [hc] at hcnt
      have hpos : Nat.primeCounting p - 1 ≠ 0 := by omega
      simp [show (2:ZMod 2) = 0 by decide,hpos]
    · intro hn
      have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hn
      simp [hz]

  let ff : ArithmeticFunction (ZMod 2) :=
    ⟨fun n => if n=0 then 0 else (f n : ZMod 2), by simp⟩

  let aa : ArithmeticFunction (ZMod 2) :=
    ⟨fun n => if n=0 then 0 else (a n : ZMod 2), by simp⟩

  have conv : ff * aa = 1 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    by_cases ho : n = 1
    · subst n
      have ha : a 1 = 1 := by rw [a, if_pos (by omega)]
      rw [ArithmeticFunction.mul_apply_one]; simp [ff,aa,ha,f,A048675]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => ff x * aa y),
      ← Nat.cons_self_properDivisors hn, Finset.sum_cons]
    have ha : a n = -∑ d ∈ n.properDivisors, (f (n/d):ℤ)*a d := by
      rw [a,if_neg (by omega)]
      rw [← Finset.sum_attach n.properDivisors]
    have hh : (∑ d ∈ n.properDivisors, ff (n/d) * aa d) =
        ∑ d ∈ n.properDivisors, (f (n/d):ZMod 2) * (a d:ZMod 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdd := Nat.mem_properDivisors.mp hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdd.1 (by omega)
      have hq : 0 < n/d := Nat.div_pos (by omega) hpos
      simp [ff,aa,hpos.ne',hq.ne']
    rw [hh]
    simp only [ff,aa,ArithmeticFunction.coe_mk, if_neg hn, Nat.div_self (by omega : 0 < n)]
    rw [ha]
    push_cast
    simp [f,A048675,ho,CharTwo.add_self_eq_zero]

  let delta : ArithmeticFunction (ZMod 2) :=
    ⟨fun n => if n=2 then 1 else 0, by decide⟩

  have delta_mul (v : ArithmeticFunction (ZMod 2)) (n : ℕ) :
      (delta*v) n = if 2 ∣ n then v (n/2) else 0 := by
    by_cases hn : n=0
    · subst n; simp
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => delta x * v y)]
    simp [delta, Nat.mem_divisors, hn]

  have subAt (f g : ArithmeticFunction (ZMod 2)) (n : ℕ) : (f-g) n = f n - g n := by
    simp [sub_eq_add_neg]

  have zeta_eq : (1-delta)*ff = (ArithmeticFunction.zeta : ArithmeticFunction (ZMod 2)) := by
    ext n
    by_cases hn : n=0
    · subst n; simp
    rw [sub_mul,one_mul,subAt,delta_mul]
    have hval {k : ℕ} (hk : k ≠ 0) : ff k = 1+(k.factorization 2 : ZMod 2) := by
      simp [ff,hk,f,weight_mod]
    rw [hval hn]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one]
    split
    next hd =>
      obtain ⟨m,hm⟩ := hd
      have hm0 : m ≠ 0 := by omega
      rw [hm, show 2*m/2=m by omega, hval hm0,
        Nat.factorization_mul (by decide) hm0, Finsupp.add_apply, Nat.cast_add]
      simp [Nat.Prime.factorization_self Nat.prime_two]
    next h => simp [Nat.factorization_eq_zero_of_not_dvd h]

  have parity_formula (n : ℕ) (hn : n ≠ 0) :
      (a n : ZMod 2) = (μ n : ZMod 2) - (if 2 ∣ n then (μ (n/2) : ZMod 2) else 0) := by
    have eq : aa = (1-delta)*(μ : ArithmeticFunction (ZMod 2)) := by
      calc
        aa = aa*((ArithmeticFunction.zeta : ArithmeticFunction (ZMod 2)) * μ) := by simp
        _ = aa*(((1-delta)*ff)*μ) := by rw [zeta_eq]
        _ = (1-delta)*μ*(ff*aa) := by ring
        _ = _ := by rw [conv,mul_one]
    have atn := congrArg (fun v : ArithmeticFunction (ZMod 2) => v n) eq
    change aa n = ((1-delta)*(μ : ArithmeticFunction (ZMod 2))) n at atn
    rw [sub_mul,one_mul,subAt,delta_mul] at atn
    simpa [aa,hn] using atn
  have mu_sq (n : ℕ) : (μ n : ZMod 2) = if Squarefree n then 1 else 0 := by
    split
    next h => simp [moebius_apply_of_squarefree h, show (-1:ZMod 2) = 1 by decide]
    next h => simp [h]
  rw [← ZMod.intCast_eq_one_iff_odd, parity_formula n hn, mu_sq, mu_sq]
  by_cases hd : 2 ∣ n
  · rw [if_pos hd]
    by_cases h4 : 4 ∣ n
    · have hns : ¬Squarefree n := fun h => (Nat.squarefree_iff_prime_squarefree.mp h) 2 Nat.prime_two h4
      by_cases hs : Squarefree (n/2) <;> simp [hd,h4,hns,hs]
    · have hc : Nat.Coprime 2 (n/2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hsf : Squarefree n ↔ Squarefree (n/2) := by
        nth_rw 1 [← Nat.mul_div_cancel' hd]
        simpa [Nat.prime_two.squarefree] using Nat.squarefree_mul hc
      simp [hd,h4,hsf]
  · have h4 : ¬4 ∣ n := by omega
    by_cases hs : Squarefree n <;> simp [hd,h4,hs]

/- The Dirichlet coefficients when a fresh odd prime is adjoined, and when the index is multiplied by four. -/
set_option maxHeartbeats 2400000 in
private theorem coefficientRec :
    ∃ c : ℕ → ℕ → ℤ, (∀ b, c b 1 = 1) ∧ (∀ m, 0 < m → c 1 m = a m) ∧
      (∀ p : ℕ, p.Prime → ∀ b m, ¬p ∣ m →
        c b (p*m) = -c b m - (b:ℤ)*2^(p.primeCounting-1)*c (b+1) m) ∧
      (∀ m, ¬2 ∣ m → c 1 (4*m) = c 3 m) := by
  let input : ArithmeticFunction (ℤ) :=
    ⟨fun n => if n=0 then 0 else (f n : ℤ), by simp⟩

  let invSeq : ArithmeticFunction (ℤ) :=
    ⟨fun n => if n=0 then 0 else (a n : ℤ), by simp⟩

  have inverse : input * invSeq = 1 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    by_cases ho : n = 1
    · subst n
      have ha : a 1 = 1 := by rw [a, if_pos (by omega)]
      rw [ArithmeticFunction.mul_apply_one]; simp [input,invSeq,ha,f,A048675]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => input x * invSeq y),
      ← Nat.cons_self_properDivisors hn, Finset.sum_cons]
    have ha : a n = -∑ d ∈ n.properDivisors, (f (n/d):ℤ)*a d := by
      rw [a,if_neg (by omega)]
      rw [← Finset.sum_attach n.properDivisors]
    have hh : (∑ d ∈ n.properDivisors, input (n/d) * invSeq d) =
        ∑ d ∈ n.properDivisors, (f (n/d):ℤ) * (a d:ℤ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdd := Nat.mem_properDivisors.mp hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdd.1 (by omega)
      have hq : 0 < n/d := Nat.div_pos (by omega) hpos
      simp [input,invSeq,hpos.ne',hq.ne']
    rw [hh]
    simp only [input,invSeq,ArithmeticFunction.coe_mk, if_neg hn, Nat.div_self (by omega : 0 < n)]
    rw [ha]
    push_cast
    simp [f,A048675,ho]

  let z : (ArithmeticFunction ℤ) := (ArithmeticFunction.zeta : (ArithmeticFunction ℤ))

  /- Multiplication by the exponent of p in the index. This is a derivation for Dirichlet convolution. -/
  let D (p : ℕ) (x : (ArithmeticFunction ℤ)) : (ArithmeticFunction ℤ) :=
    ⟨fun n => (n.factorization p : ℤ) * x n, by simp⟩

  have Dprod (p : ℕ) (x y : (ArithmeticFunction ℤ)) : D p (x*y) = D p x*y + x*D p y := by
    ext n
    change (n.factorization p:ℤ)*(x*y) n = (D p x * y) n + (x*D p y) n
    rw [mul_apply,mul_apply,mul_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    simp only [D,coe_mk]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ h
    obtain ⟨rfl,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
    rw [Nat.factorization_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), Finsupp.add_apply,
      Nat.cast_add]
    ring

  have Dsub (p : ℕ) (x y : (ArithmeticFunction ℤ)) : D p (x-y) = D p x-D p y := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    ext n; change (n.factorization p:ℤ)*(x n + -y n) = _ + -_
    exact mul_add _ _ _ |>.trans (by rw [mul_neg]; rfl)

  have Done (p : ℕ) : D p 1 = 0 := by
    ext n; by_cases h : n=1 <;> simp [D,one_apply,h]

  let atom (p : ℕ) (hp : p.Prime) : (ArithmeticFunction ℤ) :=
    ⟨fun n => if n=p then 1 else 0, by simp [hp.ne_zero.symm]⟩

  have atom_mul (p : ℕ) (hp : p.Prime) (x : (ArithmeticFunction ℤ)) (n : ℕ) :
      (atom p hp*x) n = if p ∣ n then x (n/p) else 0 := by
    by_cases hn : n=0
    · subst n; simp
    rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => atom p hp a*x b)]
    simp [atom, Nat.mem_divisors,hn]

  have Datom (p : ℕ) (hp : p.Prime) : D p (atom p hp) = atom p hp := by
    ext n; by_cases h : n=p <;> simp [D, atom,h,hp.factorization_self]

  let u (p : ℕ) (hp : p.Prime) : (ArithmeticFunction ℤ) := 1-atom p hp
  let w (p : ℕ) : ℤ := 2^(p.primeCounting-1)

  have subAt (x y : (ArithmeticFunction ℤ)) (n : ℕ) : (x-y) n = x n-y n := by simp [sub_eq_add_neg]
  have u_mul (p : ℕ) (hp : p.Prime) (x : (ArithmeticFunction ℤ)) (n : ℕ) :
      (u p hp*x) n = x n - (if p ∣ n then x (n/p) else 0) := by
    change ((1-atom p hp)*x) n = _
    rw [sub_mul,one_mul,subAt,atom_mul p hp]

  have input_shift (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
      input (p*n) = input n + w p := by
    have addw : A048675 (p*n) = A048675 p + A048675 n := by
      unfold A048675
      rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.sum_add_index'] <;> intros <;> simp [add_mul]
    have wp : A048675 p = 2^(p.primeCounting-1) := by simp [A048675,hp.factorization]
    simp [input, f, mul_ne_zero hp.ne_zero hn, hn, addw, wp, w]
    ring

  have val_succ (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
      (p*n).factorization p = n.factorization p+1 := by
    simp [Nat.factorization_mul hp.ne_zero hn,hp.factorization_self,add_comm]

  have diff_z (p : ℕ) (hp : p.Prime) : D p (u p hp*z) = 0 := by
    ext n
    rw [show D p (u p hp*z) n = (n.factorization p:ℤ)*(u p hp*z) n from rfl, u_mul p hp]
    by_cases hn : n=0
    · subst n; simp
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm := right_ne_zero_of_mul hn
      simp [z,hn,hm,hp.pos]
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

  have smulAt (k : ℤ) (x : (ArithmeticFunction ℤ)) (n : ℕ) : ((k:(ArithmeticFunction ℤ))*x) n = k*x n := by
    let ev : (ArithmeticFunction ℤ) →+ ℤ := ⟨⟨fun v => v n, rfl⟩, fun _ _ => rfl⟩
    have h := map_zsmul ev k x
    simp only [zsmul_eq_mul,Int.cast_id] at h
    exact h

  have diff_input (p : ℕ) (hp : p.Prime) :
      u p hp * D p (u p hp*input) = (w p : (ArithmeticFunction ℤ))* (atom p hp*z) := by
    ext n
    rw [u_mul p hp, smulAt, atom_mul p hp]
    by_cases hn : n=0
    · subst n; simp
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm := right_ne_zero_of_mul hn
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,D,coe_mk]
      rw [u_mul p hp,u_mul p hp,input_shift p hp hm,val_succ p hp hm]
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,Nat.cast_add,Nat.cast_one]
      by_cases hmdiv : p ∣ m
      · obtain ⟨j,rfl⟩ := hmdiv
        have hj := right_ne_zero_of_mul hm
        simp [input_shift p hp hj, z,hm,hp.pos]; ring
      · simp [Nat.factorization_eq_zero_of_not_dvd hmdiv,hmdiv,z,hm]
    · simp [hd,D,Nat.factorization_eq_zero_of_not_dvd hd]

  let H : (ArithmeticFunction ℤ) := z*invSeq
  let C (b : ℕ) : (ArithmeticFunction ℤ) := μ * H^b

  have raised_z (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p z = u p hp * atom p hp * z := by
    have h := diff_z p hp
    rw [Dprod, show D p (u p hp) = -atom p hp by simp [u,Dsub,Done,Datom]] at h
    linear_combination u p hp * h

  have raised_input (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p input = u p hp * atom p hp * input + (w p:(ArithmeticFunction ℤ))*atom p hp*z := by
    have h := diff_input p hp
    rw [Dprod, show D p (u p hp) = -atom p hp by simp [u,Dsub,Done,Datom]] at h
    linear_combination h

  have Dinv (p : ℕ) : D p invSeq = -(invSeq^2*D p input) := by
    have h := congrArg (D p) inverse
    rw [Dprod,Done] at h
    linear_combination invSeq * h - D p invSeq * inverse

  have Dmu (p : ℕ) : D p (μ : (ArithmeticFunction ℤ)) = -((μ : (ArithmeticFunction ℤ))^2 * D p z) := by
    have e : z*(μ:(ArithmeticFunction ℤ))=1 := coe_zeta_mul_coe_moebius
    have h := congrArg (D p) e
    rw [Dprod,Done] at h
    linear_combination (μ:(ArithmeticFunction ℤ)) * h - D p (μ:(ArithmeticFunction ℤ)) * e

  have DH (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p H = -(w p:(ArithmeticFunction ℤ))*atom p hp*H^2 := by
    unfold H; rw [Dprod,Dinv]
    linear_combination invSeq * raised_z p hp - z*invSeq^2 * raised_input p hp -
      u p hp*atom p hp*z*invSeq * inverse

  have Dpow (p : ℕ) (x : (ArithmeticFunction ℤ)) (k : ℕ) :
      D p (x^(k+1)) = (k+1:ℕ)*x^k*D p x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ _ (k+1), Dprod, ih,pow_succ]; push_cast; ring

  have DC (p : ℕ) (hp : p.Prime) (b : ℕ) :
      u p hp^2 * D p (C b) = -(u p hp*atom p hp*C b) - (b:(ArithmeticFunction ℤ))*(w p:(ArithmeticFunction ℤ))*atom p hp*C (b+1) := by
    have ez : z*(μ:(ArithmeticFunction ℤ))=1 := coe_zeta_mul_coe_moebius
    have em : u p hp^2 * D p (μ:(ArithmeticFunction ℤ)) = -(u p hp*atom p hp*(μ:(ArithmeticFunction ℤ))) := by
      rw [Dmu]
      linear_combination -(μ:(ArithmeticFunction ℤ))^2 * raised_z p hp - u p hp*atom p hp*(μ:(ArithmeticFunction ℤ)) * ez
    cases b with
    | zero => simpa [C] using em
    | succ k =>
      unfold C; rw [Dprod,Dpow]
      simp only [pow_succ]
      simp only [Nat.cast_succ]
      linear_combination H^k*H*em + (μ:(ArithmeticFunction ℤ))*((k:(ArithmeticFunction ℤ))+1)*H^k * DH p hp

  have C_one : C 1 = invSeq := by
    simp [C,H,← mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,z]

  have eval_DC (p : ℕ) (hp : p.Prime) (b n : ℕ) :
      (u p hp*(u p hp*D p (C b))) n =
        -(u p hp*(atom p hp*C b)) n - (b:ℤ)*w p*(atom p hp*C (b+1)) n := by
    have h := DC p hp b
    have hc : (b:(ArithmeticFunction ℤ))*(w p:(ArithmeticFunction ℤ)) = ((↑b*w p:ℤ):(ArithmeticFunction ℤ)) := by push_cast; rfl
    rw [pow_two,mul_assoc,mul_assoc (u p hp),hc,mul_assoc _ (atom p hp)] at h
    have hh := congrArg (fun v : (ArithmeticFunction ℤ) => v n) h
    change _ = -_ - _ at hh ⊢
    simpa only [subAt,ArithmeticFunction.neg_apply,smulAt] using hh

  have shifted (p : ℕ) (hp : p.Prime) (b : ℕ) {m : ℕ} (hm : ¬p ∣ m) :
      C b (p*m) = -C b m - (b:ℤ)*w p*C (b+1) m := by
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
    have hh := eval_DC p hp b (p*m)
    have hn : (p*m).factorization p = 1 := by
      simp [val_succ p hp hm0,Nat.factorization_eq_zero_of_not_dvd hm]
    simp_rw [u_mul,atom_mul] at hh
    simpa only [ dvd_mul_right, if_true,Nat.mul_div_cancel_left _ hp.pos,
      if_neg hm,D,coe_mk,hn,Nat.factorization_eq_zero_of_not_dvd hm,Nat.cast_zero,
      Nat.cast_one,zero_mul,one_mul,sub_zero] using hh

  have at_four (m : ℕ) (hm : ¬2 ∣ m) : C 1 (4*m) = C 3 m := by
    have hm0 : m ≠ 0 := by omega
    have v0 := Nat.factorization_eq_zero_of_not_dvd hm
    have v1 := val_succ 2 Nat.prime_two hm0
    have v2 := val_succ 2 Nat.prime_two (show 2*m ≠ 0 by omega)
    rw [v0] at v1
    rw [v1] at v2
    have h := eval_DC 2 Nat.prime_two 1 (2*(2*m))
    simp_rw [u_mul,atom_mul] at h
    have hx : w 2 = 1 := by decide
    simp only [dvd_mul_right,if_true, Nat.mul_div_cancel_left _ (by decide : 0<2),
      if_neg hm,D,coe_mk,v0,v1,v2, hx] at h
    have h1 := shifted 2 Nat.prime_two 1 hm
    have h2 := shifted 2 Nat.prime_two 2 hm
    norm_num only [hx,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,mul_one,sub_zero] at h h1 h2
    rw [show 4*m=2*(2*m) by omega]
    linarith

  have C_unit (b : ℕ) : C b 1 = 1 := by
    have hh : H 1 = 1 := by
      rw [show H 1 = z 1 * invSeq 1 from mul_apply_one]
      have h : a 1 = 1 := by rw [a,if_pos (by omega)]
      simp [z,invSeq,h]
    have hpow : (H^b) 1 = 1 := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ,mul_apply_one,ih,hh,one_mul]
    rw [show C b 1 = μ 1 * (H^b) 1 from mul_apply_one,hpow]
    simp
  refine ⟨fun b n => C b n,C_unit,?_,fun p hp b m hm => shifted p hp b hm,at_four⟩
  intro m hm
  change C 1 m = a m
  rw [C_one]; simp [invSeq,hm.ne']

private lemma splitIndex {n : ℕ} (hn : n ≠ 0) (h : Odd (a n)) :
    (¬2 ∣ n ∧ Squarefree n) ∨ ∃ k, n=4*k ∧ ¬2 ∣ k ∧ Squarefree k := by
  rcases (odd_indices n hn).mp h with h | ⟨⟨k,e⟩,hs⟩
  · exact Or.inl h
  · right
    rw [e, show 4*k/2 = 2*k by omega, Nat.squarefree_mul_iff] at hs
    exact ⟨k,e,Nat.prime_two.coprime_iff_not_dvd.mp hs.1,hs.2.2⟩



set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359795.main := by
  obtain ⟨C,C_unit,ev,shifted,at_four⟩ := coefficientRec
  let W (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
    Nat.rec (fun _ => 1) (fun n prev b =>
      prev b + if f n then b * 2^(n+1) * prev (b+1) else 0) n
  have W0 (f : ℕ → Bool) (b : ℕ) : W f 0 b = 1 := rfl
  have Ws (f : ℕ → Bool) (n b : ℕ) : W f (n+1) b =
    W f n b + if f n then b*2^(n+1)*W f n (b+1) else 0 := rfl
  have Wodd (f : ℕ → Bool) (n b : ℕ) : Odd (W f n b) := by
    induction n generalizing b with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      rw [Ws]
      split
      · obtain ⟨x,hx⟩ := ih b
        refine ⟨x+b*2^n*W f n (b+1), ?_⟩
        rw [hx,pow_succ]; ring
      · simpa using ih b

  have prefixAgree (f g : ℕ → Bool) (n : ℕ) (h : ∀ i < n, f i = g i) (b : ℕ) :
      W f n b = W g n b := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      have eq := ih (fun i hi => h i (by omega))
      simp [Ws,W0,h n (by omega),eq]

  have truncate (f : ℕ → Bool) (b k n : ℕ) (h : k ≤ n) :
      W f n b ≡ W f k b [MOD 2^(k+1)] := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Ws]
      split
      · apply Nat.ModEq.trans _ ih
        have hd : 2^(k+1) ∣ (b*2^(n+1))*W f n (b+1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
        simpa using (Nat.ModEq.refl (W f n b)).add ((Nat.modEq_zero_iff_dvd).2 hd)
      · simpa using ih

  have same_family (b : ℕ) (hb : Odd b) (f g : ℕ → Bool) (N : ℕ)
      (he : W f N b = W g N b) : ∀ i < N, f i = g i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have eq (c : ℕ) := prefixAgree f g i (fun j hj => ih j hj (by omega)) c
      have hmod := (truncate f b (i+1) N (by omega)).symm
      rw [he] at hmod
      have hh := hmod.trans (truncate g b (i+1) N (by omega))
      rw [Ws,Ws,eq b,eq (b+1)] at hh
      by_contra hn
      have hdiv : ¬2^(i+1+1) ∣ b*2^(i+1)*W g i (b+1) := by
        rw [show b*2^(i+1)*W g i (b+1) = 2^(i+1)*(b*W g i (b+1)) by ring,
          pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
        exact (Nat.not_even_iff_odd.mpr (hb.mul (Wodd g i (b+1)))) ∘ even_iff_two_dvd.mpr
      cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at hn hh
      all_goals exact hdiv hh

  let primeAt (i : ℕ) := Nat.nth Nat.Prime (i+1)
  have prime_primeAt (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime _
  have weight_primeAt (i : ℕ) : (2:ℤ)^((primeAt i).primeCounting-1) = 2^(i+1) := by
    have h := Nat.primeCounting'_nth_eq (i+1)
    change Nat.count Nat.Prime (primeAt i) = i+1 at h
    simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,prime_primeAt,h]

  let M (f : ℕ → Bool) (N : ℕ) : ℕ :=
    ∏ i ∈ Finset.range N with f i, primeAt i

  have Mpos (f : ℕ → Bool) (N : ℕ) : 0 < M f N :=
    Finset.prod_pos (fun i _ => (prime_primeAt i).pos)

  have fresh (f : ℕ → Bool) (N : ℕ) : ¬primeAt N ∣ M f N := by
    intro hd
    obtain ⟨i,hi,hd'⟩ := ((prime_primeAt N).prime.dvd_finsetProd_iff _).mp hd
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he := (Nat.prime_dvd_prime_iff_eq (prime_primeAt N) (prime_primeAt i)).mp hd'
    have e := Nat.nth_injective Nat.infinite_setOfPred_prime he
    omega

  let signRow (f : ℕ → Bool) (N : ℕ) : ℤ :=
    (-1)^((Finset.range N).filter (fun i => f i)).card

  have coeff_eq (f : ℕ → Bool) (N b : ℕ) :
      C b (M f N) = signRow f N * (Int.ofNat (W f N b)) := by
    induction N generalizing b with
    | zero => rw [show M f 0 = 1 by simp [M],C_unit]; simp [signRow,W0]
    | succ N ih =>
      have eM : M f (N+1) = if f N then primeAt N * M f N else M f N := by
        cases he : f N <;> simp [M,Finset.range_add_one,Finset.filter_insert,he]
      have es : signRow f (N+1) = if f N then -signRow f N else signRow f N := by
        cases he : f N <;> simp [signRow,Finset.range_add_one,Finset.filter_insert,he,pow_succ]
      rw [Ws,eM,es]
      cases he : f N with
      | false => simpa only [he,Bool.false_eq_true,if_false,add_zero] using ih b
      | true =>
        simp only [he,if_true]
        rw [shifted _ (prime_primeAt N) _ _ (fresh f N),ih,ih,weight_primeAt]
        simp only [Int.ofNat_eq_natCast]
        push_cast; ring

  have represent {n : ℕ} (hs : Squarefree n) (ho : ¬2 ∣ n) (N : ℕ) (hN : n ≤ N) :
      M (fun i => decide (primeAt i ∣ n)) N = n := by
    classical
    dsimp only [M]
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    conv_lhs => rw [Nat.prod_primeFactors_of_squarefree hs]
    apply Finset.prod_bij (fun i _ => primeAt i)
    · intro i hi; exact Nat.mem_primeFactors.mpr ⟨prime_primeAt i, of_decide_eq_true (Finset.mem_filter.mp hi).2,
        hs.ne_zero⟩
    · intro i hi j hj he
      have e := Nat.nth_injective Nat.infinite_setOfPred_prime he
      omega
    · intro p hp
      obtain ⟨hp',hpn,_⟩ := Nat.mem_primeFactors.mp hp
      let c := Nat.count Nat.Prime p
      have e : Nat.nth Nat.Prime c = p := Nat.nth_count hp'
      have hc : 0 < c := by
        by_contra! h
        have h0 : c = 0 := by omega
        rw [h0,Nat.nth_prime_zero_eq_two] at e
        exact ho (e ▸ hpn)
      have ep : primeAt (c-1) = p := by simpa [primeAt,Nat.sub_add_cancel hc] using e
      have bound := Nat.add_two_le_nth_prime c
      rw [e] at bound
      have hpLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpn
      exact ⟨c-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [ep,hpn]⟩,ep⟩
    · intros; rfl

  let bits (f : ℕ → Bool) (N : ℕ) := (Finset.range N).filter (fun i => f i)
  let total (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ T ∈ S.powerset, b.ascFactorial T.card * ∏ i ∈ T, 2^(i+1)

  have Wsum (f : ℕ → Bool) (N b : ℕ) : W f N b = total b (bits f N) := by
    induction N generalizing b with
    | zero => simp [Ws,W0,total,bits]
    | succ N ih =>
      have hf : N ∉ bits f N := by simp [bits]
      have bs : bits f (N+1) = if f N then insert N (bits f N) else bits f N := by
        cases he : f N <;> simp [bits,Finset.range_add_one,Finset.filter_insert,he]
      rw [bs,Ws]
      cases he : f N with
      | false => simpa only [he,Bool.false_eq_true,if_false,add_zero] using ih b
      | true =>
        simp only [if_true,ih,total,Finset.sum_powerset_insert hf,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        have hnt : N ∉ t := fun h => hf (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hnt,Finset.prod_insert hnt,Nat.ascFactorial_succ,←Nat.succ_ascFactorial]
        ring

  have Meq {f g : ℕ → Bool} {N b : ℕ} (hb : Odd b) (h : C b (M f N) = C b (M g N)) :
      M f N = M g N := by
    have e : W f N b = W g N b := by
      rw [coeff_eq,coeff_eq] at h
      have hn := congrArg Int.natAbs h
      simpa [signRow,Int.natAbs_mul,Int.natAbs_pow] using hn
    have agree := same_family b hb _ _ N e
    unfold M
    congr 1
    ext i
    by_cases hi : i<N
    · simp [hi,agree i hi]
    · simp [hi]

  have ordinary {m n : ℕ} (ms : Squarefree m) (mo : ¬2 ∣ m)
      (ns : Squarefree n) (no : ¬2 ∣ n) (b : ℕ) (hb : Odd b) (e : C b m = C b n) : m=n := by
    let N := max m n
    rw [←represent ms mo N (le_max_left ..), ←represent ns no N (le_max_right ..)] at e
    have he := Meq hb e
    simpa only [represent ms mo N (le_max_left ..),represent ns no N (le_max_right ..)] using he

  have cross (he : H1) (ho : H2) {m n : ℕ} (ms : Squarefree m) (mo : ¬2 ∣ m)
      (ns : Squarefree n) (no : ¬2 ∣ n) (e : C 1 m = C 3 n) : C 1 m = 1 := by
    let N := max m n
    let f := fun i => decide (primeAt i ∣ m)
    let g := fun i => decide (primeAt i ∣ n)
    have hm : M f N = m := represent ms mo N (le_max_left ..)
    have hn : M g N = n := represent ns no N (le_max_right ..)
    rw [← hm, ← hn,coeff_eq,coeff_eq,Wsum,Wsum] at e
    rw [←hm,coeff_eq,Wsum]
    change (-1:ℤ)^(bits f N).card * (Int.ofNat (total 1 (bits f N))) =
      (-1:ℤ)^(bits g N).card * (Int.ofNat (total 3 (bits g N))) at e
    have eqw : total 1 (bits f N) = total 3 (bits g N) := by
      simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs e
    have nonzero (b : ℕ) (s : Finset ℕ) : 0 < total b s := by
      unfold total
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨∅,by simp,by simp⟩
    have eqw' := eqw
    unfold total at eqw'
    simp only [Nat.one_ascFactorial] at eqw'
    rcases Nat.even_or_odd (bits f N).card with sf | sf <;>
      rcases Nat.even_or_odd (bits g N).card with sg | sg
    · by_cases h : (bits f N).Nonempty
      · exact False.elim (he _ _ sf sg h eqw')
      · have emp := Finset.not_nonempty_iff_eq_empty.mp h
        change (-1:ℤ)^(bits f N).card * (Int.ofNat (total 1 (bits f N))) = 1
        simp [emp,total]
    · rw [sf.neg_one_pow,sg.neg_one_pow,eqw] at e
      simp only [one_mul,neg_one_mul,Int.ofNat_eq_natCast] at e
      have pos : (0:ℤ) < (↑(total 3 (bits g N)) : ℤ) := Int.natCast_pos.mpr (nonzero _ _)
      omega
    · rw [sf.neg_one_pow,sg.neg_one_pow,eqw] at e
      simp only [one_mul,neg_one_mul,Int.ofNat_eq_natCast] at e
      have pos : (0:ℤ) < (↑(total 3 (bits g N)) : ℤ) := Int.natCast_pos.mpr (nonzero _ _)
      omega
    · exact False.elim (ho _ _ sf sg eqw')
  intro he ho i j hi hj hne eq hodd
  have hodd' : Odd (a j) := eq ▸ hodd
  rw [← ev i hi,← ev j hj] at eq
  rw [← ev i hi]
  rcases splitIndex (by omega) hodd with h | ⟨k,rfl,hk,ks⟩
  · rcases splitIndex (by omega) hodd' with g | ⟨t,rfl,ht,ts⟩
    · exact False.elim (hne (ordinary h.2 h.1 g.2 g.1 1 (by decide) eq))
    · rw [at_four t ht] at eq
      exact cross he ho h.2 h.1 ts ht eq
  · rcases splitIndex (by omega) hodd' with g | ⟨t,rfl,ht,ts⟩
    · rw [eq]
      rw [at_four k hk] at eq
      exact cross he ho g.2 g.1 ks hk eq.symm
    · rw [at_four k hk,at_four t ht] at eq
      have hh := ordinary ks hk ts ht 3 (by decide) eq
      exact False.elim (hne (by rw [hh]))

end OMA.R_oeis_a359795_R1
