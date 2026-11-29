import OMAStatements.S_oeis_a086558
import Mathlib

/-! Murthy's 2003 conjecture about preserving the prime exponents of an integer
while writing it as the leading digits of an integer of prescribed length.
The large-index input is Dusart (2010), Proposition 6.8 (arXiv:1002.0442).
The second input lists the primes in the finite witnesses below the uniform cutoff. -/
namespace OMA.R_oeis_a086558_R1
open OMA.S_oeis_a086558
def H1 : Prop := ∀ x : ℝ, 396738 ≤ x → ∃ q : ℕ,
  q.Prime ∧ x < q ∧ (q:ℝ) ≤ x*(1+1/(25*(Real.log x)^2))
def H2 : Prop := ∀ q ∈ ([23, 307, 67, 50021, 200003, 7000003, 431, 30011, 200000033, 11000000021, 200003, 1300000000021, 2000000000003, 30000000000011, 6329, 17000000000000009, 20000000000000003, 1900000000000000009, 2000000011, 30000000000000000041, 200000000000000000089, 23000000000000000000003, 43088699, 1581138830087, 2000000000000000000000003, 646330423, 20000000000021, 29000000000000000000000000023, 20000000000000000000000000131, 3100000000000000000000000000291] : List ℕ), Nat.Prime q
end OMA.R_oeis_a086558_R1

namespace OMA.R_oeis_a086558_R1
open OMA.S_oeis_a086558
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086558.main := by
  classical
  intro hd hf
  have decimal_interval {n m : ℕ} (hn : 0<n) (dn : (Nat.digits 10 n).length≤n)
      (lo : n*10^(n-(Nat.digits 10 n).length) ≤ m)
      (hi : m < (n+1)*10^(n-(Nat.digits 10 n).length)) :
      (Nat.digits 10 m).length=n ∧ (Nat.digits 10 n) <:+ (Nat.digits 10 m) := by
    let t := n-(Nat.digits 10 n).length
    let r := m-n*10^t
    change n*10^t ≤ m at lo
    change m < (n+1)*10^t at hi
    have er : r+n*10^t=m := Nat.sub_add_cancel lo
    have small : r<10^t := by rw [Nat.add_mul,one_mul] at hi;omega
    have len := (Nat.digits_length_le_iff (by decide : 1<10) r).mpr small
    have eq:=Nat.digits_append_zeroes_append_digits (b:=10) (m:=n) (n:=r)
      (k:=t-(Nat.digits 10 r).length) (by decide) hn
    rw [Nat.add_sub_of_le len, Nat.mul_comm _ n, er] at eq
    constructor
    · rw [←eq];simp only [List.length_append,List.length_replicate]
      dsimp [t] at *;omega
    · exact ⟨_,eq⟩
  have sig_mul {u p e : ℕ} (hu : 0<u) (hp : p.Prime) (he : 0<e) (hpu : ¬p∣u) :
      primeSig (u*p^e) = e ::ₘ primeSig u := by
    have hnot : p∉u.primeFactors := fun h=>hpu (Nat.dvd_of_mem_primeFactors h)
    have nz := pow_ne_zero e hp.ne_zero
    have ins : (u*p^e).primeFactors = insert p u.primeFactors := by
      rw [Nat.primeFactors_mul hu.ne' nz,Nat.primeFactors_prime_pow he.ne' hp]
      ext q;simp
    unfold primeSig
    rw [ins,Finset.insert_val_of_notMem hnot,Multiset.map_cons]
    rw [Nat.factorization_mul hu.ne' nz]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpu,
      Nat.factorization_pow_self hp, zero_add]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    have qp : q≠p := by intro heq; subst q;exact hnot hq
    simp [hp.factorization_pow, Finsupp.single_eq_of_ne qp]
  have length_le (n:ℕ) : (Nat.digits 10 n).length≤n := by
    apply (Nat.digits_length_le_iff (by decide : 1<10) n).mpr
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤10) _)
  have exact_power (n:ℕ) (h:2≤n) : ∃ p e u:ℕ,
      p.Prime ∧ 0<e ∧ 0<u ∧ ¬p∣u ∧ n=u*p^e := by
    let p:=n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    let e := n.factorization p
    have hn : n≠0 := by omega
    have he : 0<e := hp.factorization_pos_of_dvd hn (Nat.minFac_dvd _)
    have hd : p^e∣n := Nat.ordProj_dvd _ _
    obtain ⟨u,hu⟩:=hd
    have uz : u≠0 := by intro H; simp [H] at hu;omega
    refine ⟨p,e,u,hp,he,Nat.pos_of_ne_zero uz,?_,by simpa [mul_comm] using hu⟩
    intro dvd
    have plus:=Nat.factorization_mul (pow_ne_zero e hp.ne_zero) uz
    have v:=congrArg (fun f:ℕ→₀ℕ=>f p) plus
    rw [←hu] at v
    change e = _ at v
    simp only [Finsupp.add_apply,Nat.factorization_pow_self hp] at v
    have := hp.factorization_pos_of_dvd uz dvd
    omega
  have quad_two (k : ℕ) (h : 5 ≤ k) : k*(k+1) ≤ 2^k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      rw [pow_succ]
      nlinarith
  have seven_two (k : ℕ) (h : 6 ≤ k) : 7*k ≤ 2^k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have two_ten (k : ℕ) (h : 1 ≤ k) : 2^(k+1) ≤ 10^k := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ (2:ℕ),pow_succ (10:ℕ)]; omega
  have cube_two (e : ℕ) : e^3 ≤ 4*2^e := by
    by_cases h : e<5
    · interval_cases e <;> decide
    have he : 5≤e := by omega
    clear h
    induction e, he using Nat.le_induction with
    | base => decide
    | succ e h ih =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_succ (2:ℕ)]
      nlinarith [Nat.zero_le (i^3),Nat.zero_le (i^2)]
  have digit_bounds {n e : ℕ} (hn : 32 ≤ n) (he : 0<e) (hpow : 2^e ≤ n) :
      let d := (Nat.digits 10 n).length
      e*d ≤ n-d ∧ 6*e ≤ n-d ∧ d + d ≤ n := by
    let d := (Nat.digits 10 n).length
    change e*d ≤ n-d ∧ 6*e ≤ n-d ∧ d+d ≤ n
    let k := Nat.log 2 n
    have hn0 : n≠0 := by omega
    have hk : 5 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1<(2:ℕ)) hn0).2 hn
    have he' : e ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0).2 hpow
    have lower : 2^k≤n := Nat.pow_log_le_self 2 hn0
    have upper : n<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
    have hd : d ≤ k := by
      have hx := Nat.log_lt_of_lt_pow (b:=10) hn0 (upper.trans_le (two_ten k (by omega)))
      change (Nat.digits 10 n).length ≤ k
      rw [Nat.length_digits _ _ (by decide) hn0]
      omega
    have quad := (quad_two k hk).trans lower
    have hd1 := Nat.mul_le_mul he' hd
    have hd2 := Nat.mul_le_mul_right d (show 1≤e by omega)
    have bounds : e*d+d≤n := by nlinarith
    refine ⟨by omega,?_,by simpa using (show d+d ≤ n by nlinarith)⟩
    by_cases hk5 : k=5
    · rw [hk5] at upper
      norm_num at upper
      have hd2 : d≤2 := by
        change (Nat.digits 10 n).length ≤ 2
        rw [Nat.length_digits _ _ (by decide) hn0]
        have := Nat.log_lt_of_lt_pow (b:=10) (x:=2) hn0 (by norm_num; omega)
        omega
      omega
    · have := (seven_two k (by omega)).trans lower
      omega
  have relative_power {n e : ℕ} {x q : ℝ}
      (hn : 1 ≤ n) (he : 0 < e) (hx : 0 < x) (hq : 0 < q)
      (hl : (n:ℝ) < e*Real.log x) (hc : e^3 ≤ 4*n)
      (hD : q ≤ x*(1+1/(25*(Real.log x)^2))) :
      (q/x)^e < 1+1/(n:ℝ) := by
    have N : (1:ℝ) ≤ n := by exact_mod_cast hn
    have E : (0:ℝ) < e := by exact_mod_cast he
    have C : (e:ℝ)^3 ≤ 4*n := by exact_mod_cast hc
    have L : 0 < Real.log x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos E.le h]
    have relative : q/x ≤ 1+1/(25*(Real.log x)^2) := (div_le_iff₀ hx).2 (by linarith)
    have log_bound := Real.log_le_sub_one_of_pos (div_pos hq hx)
    have small : (e:ℝ)*((n:ℝ)+1) < 25*(Real.log x)^2 := by
      have c : (e:ℝ)^3*((n:ℝ)+1) < 25*(n:ℝ)^2 := by
        have h := mul_le_mul_of_nonneg_right C (show (0:ℝ)≤n+1 by positivity)
        nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (sub_nonneg.mpr N)]
      have s := mul_self_lt_mul_self (show (0:ℝ)≤n by positivity) hl
      apply (lt_of_mul_lt_mul_right (a := (e:ℝ)^2) ?_ (by positivity))
      nlinarith
    have B : (e:ℝ)*(1/(25*(Real.log x)^2)) < 1/((n:ℝ)+1) := by
      rw [mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
      exact small
    have lb := Real.one_sub_inv_le_log_of_pos (show 0<1+1/(n:ℝ) by positivity)
    have ident : 1-(1+1/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
      field_simp; ring
    rw [ident] at lb
    apply (Real.log_lt_log_iff (pow_pos (div_pos hq hx) _) (by positivity)).1
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (by linarith : Real.log (q/x)≤1/(25*(Real.log x)^2)) E.le).trans_lt
      (B.trans_le lb)
  have large_interval (hd : H1) {n p e u : ℕ} (hn : 32 ≤ n) (hp : 2 ≤ p)
      (he : 0 < e) (hu : 0 < u) (hfac : n = u*p^e) :
      ∃ q : ℕ, q.Prime ∧ n < q ∧
        n*10^(n-(Nat.digits 10 n).length) < u*q^e ∧
        u*q^e < (n+1)*10^(n-(Nat.digits 10 n).length) := by
    let d := (Nat.digits 10 n).length
    let v := n-d
    let x := (p:ℝ)* (10:ℝ)^((v:ℝ)/e)
    have E : (0:ℝ)<e := by exact_mod_cast he
    have P : (2:ℝ)≤p := by exact_mod_cast hp
    have N : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have U : (0:ℝ)<u := by exact_mod_cast hu
    have p0 : (0:ℝ)<p := by linarith
    have hpow : 2^e ≤ n := by
      calc
        2^e ≤ p^e := Nat.pow_le_pow_left hp _
        _ ≤ u*p^e := Nat.le_mul_of_pos_left _ hu
        _ = n := hfac.symm
    obtain ⟨ed,six,two⟩ := digit_bounds hn he hpow
    change e*d ≤ v at ed
    change 6*e ≤ v at six
    change d+d ≤ n at two
    have vsub : (v:ℝ) = (n:ℝ)-d := Nat.cast_sub (by omega)
    have hv : (0:ℝ) ≤ v := by positivity
    have hve : (6:ℝ)≤(v:ℝ)/e := (le_div_iff₀ E).2 (by exact_mod_cast six)
    have hde : (d:ℝ)≤(v:ℝ)/e := (le_div_iff₀ E).2 (by rw [mul_comm];exact_mod_cast ed)
    have X : 0<x := mul_pos p0 (Real.rpow_pos_of_pos (by norm_num) _)
    have Xlarge : 396738 ≤ x := by
      have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤10) hve
      norm_num at h
      change 396738 ≤ (p:ℝ)*_
      nlinarith [mul_le_mul_of_nonneg_right P (Real.rpow_nonneg (by norm_num : (0:ℝ)≤10) ((v:ℝ)/e))]
    have nltx : (n:ℝ)<x := by
      have hp10 : n<10^d := Nat.lt_base_pow_length_digits (by decide)
      have hb : (n:ℝ)<(10:ℝ)^d := by exact_mod_cast hp10
      have hh:= Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤10) hde
      rw [Real.rpow_natCast] at hh
      exact hb.trans_le (hh.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    have logTen : (2:ℝ)<Real.log 10 := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1, sq_nonneg (3-Real.exp 1),
        mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three]
    have hl : (n:ℝ) < e*Real.log x := by
      have tt : (d:ℝ)+d≤n := by exact_mod_cast two
      have vp : (0:ℝ)<v := by nlinarith
      have hlog := Real.log_nonneg (show (1:ℝ)≤p by linarith)
      change _ < (e:ℝ)*Real.log ((p:ℝ)* (10:ℝ)^((v:ℝ)/e))
      rw [Real.log_mul p0.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',Real.log_rpow (by norm_num)]
      have cancel : (e:ℝ)*((v:ℝ)/e*Real.log 10) = v*Real.log 10 := by field_simp
      nlinarith [mul_nonneg E.le hlog,mul_lt_mul_of_pos_left logTen vp]
    have hcube : e^3 ≤ 4*n := (cube_two e).trans (Nat.mul_le_mul_left _ hpow)
    obtain ⟨q,Q,qx,qd⟩ := hd x Xlarge
    have q0 := X.trans qx
    have hratio := relative_power (by omega : 1≤n) he X q0 hl hcube qd
    have scale : (u:ℝ)*x^e = n*(10:ℝ)^v := by
      change (u:ℝ)*((p:ℝ)* (10:ℝ)^((v:ℝ)/e))^e = _
      rw [mul_pow,←Real.rpow_natCast (_ ^ (_:ℝ)) e,←Real.rpow_mul (by norm_num)]
      rw [div_mul_cancel₀ _ E.ne',Real.rpow_natCast]
      rw [←mul_assoc]
      congr 1
      exact_mod_cast hfac.symm
    refine ⟨q,Q,by exact_mod_cast nltx.trans qx,?_,?_⟩
    · have hq := pow_lt_pow_left₀ qx X.le he.ne'
      have := mul_lt_mul_of_pos_left hq U
      rw [scale] at this
      exact_mod_cast this
    · rw [div_pow,div_lt_iff₀ (pow_pos X _)] at hratio
      have hh:=mul_lt_mul_of_pos_left hratio U
      rw [show (u:ℝ)*((1+1/(n:ℝ))*x^e)=(1+1/(n:ℝ))*((u:ℝ)*x^e) by ring,scale] at hh
      have eq : (1+1/(n:ℝ))*((n:ℝ)*(10:ℝ)^v)=(n+1)*(10:ℝ)^v := by field_simp
      rw [eq] at hh
      exact_mod_cast hh
  have witness {n p e q u : ℕ} (hn : 0<n) (hp : p.Prime) (he : 0<e) (hq : q.Prime)
      (hu : 0<u) (hpu : ¬p∣u) (hqu : ¬q∣u) (hfac : n=u*p^e)
      (lo : n*10^(n-(Nat.digits 10 n).length) ≤ u*q^e)
      (hi : u*q^e < (n+1)*10^(n-(Nat.digits 10 n).length)) :
      ∃ m : ℕ, (Nat.digits 10 m).length=n ∧
          (Nat.digits 10 n) <:+ (Nat.digits 10 m) ∧ primeSig m=primeSig n := by
    obtain ⟨l,h⟩ := decimal_interval hn (length_le n) lo hi
    exact ⟨_,l,h,by rw [hfac,sig_mul hu hq he hqu,sig_mul hu hp he hpu]⟩
  have small (n : ℕ) (hn : 0<n) (h : n<32) :
      ∃ m : ℕ, (Nat.digits 10 m).length=n ∧
          (Nat.digits 10 n) <:+ (Nat.digits 10 m) ∧ primeSig m=primeSig n := by
    interval_cases n
    · exact ⟨1,by decide,⟨[],rfl⟩,rfl⟩
    · apply witness (p:=2) (e:=1) (q:=23) (u:=1) (by decide) (by norm_num1) (by decide) (hf 23 (by decide)) <;> decide +kernel
    · apply witness (p:=3) (e:=1) (q:=307) (u:=1) (by decide) (by norm_num1) (by decide) (hf 307 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=2) (q:=67) (u:=1) (by decide) (by norm_num1) (by decide) (hf 67 (by decide)) <;> decide +kernel
    · apply witness (p:=5) (e:=1) (q:=50021) (u:=1) (by decide) (by norm_num1) (by decide) (hf 50021 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=200003) (u:=3) (by decide) (by norm_num1) (by decide) (hf 200003 (by decide)) <;> decide +kernel
    · apply witness (p:=7) (e:=1) (q:=7000003) (u:=1) (by decide) (by norm_num1) (by decide) (hf 7000003 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=3) (q:=431) (u:=1) (by decide) (by norm_num1) (by decide) (hf 431 (by decide)) <;> decide +kernel
    · apply witness (p:=3) (e:=2) (q:=30011) (u:=1) (by decide) (by norm_num1) (by decide) (hf 30011 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=200000033) (u:=5) (by decide) (by norm_num1) (by decide) (hf 200000033 (by decide)) <;> decide +kernel
    · apply witness (p:=11) (e:=1) (q:=11000000021) (u:=1) (by decide) (by norm_num1) (by decide) (hf 11000000021 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=2) (q:=200003) (u:=3) (by decide) (by norm_num1) (by decide) (hf 200003 (by decide)) <;> decide +kernel
    · apply witness (p:=13) (e:=1) (q:=1300000000021) (u:=1) (by decide) (by norm_num1) (by decide) (hf 1300000000021 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=2000000000003) (u:=7) (by decide) (by norm_num1) (by decide) (hf 2000000000003 (by decide)) <;> decide +kernel
    · apply witness (p:=3) (e:=1) (q:=30000000000011) (u:=5) (by decide) (by norm_num1) (by decide) (hf 30000000000011 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=4) (q:=6329) (u:=1) (by decide) (by norm_num1) (by decide) (hf 6329 (by decide)) <;> decide +kernel
    · apply witness (p:=17) (e:=1) (q:=17000000000000009) (u:=1) (by decide) (by norm_num1) (by decide) (hf 17000000000000009 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=20000000000000003) (u:=9) (by decide) (by norm_num1) (by decide) (hf 20000000000000003 (by decide)) <;> decide +kernel
    · apply witness (p:=19) (e:=1) (q:=1900000000000000009) (u:=1) (by decide) (by norm_num1) (by decide) (hf 1900000000000000009 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=2) (q:=2000000011) (u:=5) (by decide) (by norm_num1) (by decide) (hf 2000000011 (by decide)) <;> decide +kernel
    · apply witness (p:=3) (e:=1) (q:=30000000000000000041) (u:=7) (by decide) (by norm_num1) (by decide) (hf 30000000000000000041 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=200000000000000000089) (u:=11) (by decide) (by norm_num1) (by decide) (hf 200000000000000000089 (by decide)) <;> decide +kernel
    · apply witness (p:=23) (e:=1) (q:=23000000000000000000003) (u:=1) (by decide) (by norm_num1) (by decide) (hf 23000000000000000000003 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=3) (q:=43088699) (u:=3) (by decide) (by norm_num1) (by decide) (hf 43088699 (by decide)) <;> decide +kernel
    · apply witness (p:=5) (e:=2) (q:=1581138830087) (u:=1) (by decide) (by norm_num1) (by decide) (hf 1581138830087 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=2000000000000000000000003) (u:=13) (by decide) (by norm_num1) (by decide) (hf 2000000000000000000000003 (by decide)) <;> decide +kernel
    · apply witness (p:=3) (e:=3) (q:=646330423) (u:=1) (by decide) (by norm_num1) (by decide) (hf 646330423 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=2) (q:=20000000000021) (u:=7) (by decide) (by norm_num1) (by decide) (hf 20000000000021 (by decide)) <;> decide +kernel
    · apply witness (p:=29) (e:=1) (q:=29000000000000000000000000023) (u:=1) (by decide) (by norm_num1) (by decide) (hf 29000000000000000000000000023 (by decide)) <;> decide +kernel
    · apply witness (p:=2) (e:=1) (q:=20000000000000000000000000131) (u:=15) (by decide) (by norm_num1) (by decide) (hf 20000000000000000000000000131 (by decide)) <;> decide +kernel
    · apply witness (p:=31) (e:=1) (q:=3100000000000000000000000000291) (u:=1) (by decide) (by norm_num1) (by decide) (hf 3100000000000000000000000000291 (by decide)) <;> decide +kernel
  intro n hn
  by_cases h : n<32
  · exact small n hn h
  · obtain ⟨p,e,u,hp,he,hu,hpu,hfac⟩:=exact_power n (by omega)
    obtain ⟨q,hq,nq,lo,hi⟩:=large_interval hd (by omega) hp.two_le he hu hfac
    have un : u≤n := by rw [hfac];exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    exact witness hn hp he hq hu hpu (fun d=> (not_lt_of_ge (Nat.le_of_dvd hu d)) (un.trans_lt nq)) hfac lo.le hi
end OMA.R_oeis_a086558_R1
