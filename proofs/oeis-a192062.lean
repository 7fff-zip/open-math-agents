import OMAStatements.S_oeis_a192062

/-!
Complete proof of the iterated prime quotient conjecture in OEIS A192062.
Credit: 7fff-zip with Codex (gpt-6-astra).

The defining recurrences give eigenvector identities for the conjugate units
u,v with u*v=1 and u+v=j+2. These prove the doubling identity and identify
the first quotient with a normalized cyclotomic value of index 3 or 6.
Each subsequent prime multiplies that index; the cyclotomic expansion identity
proves the quotient formula inductively, with all denominators positive.
Both units are algebraic integers, so every normalized cyclotomic value is
integral. Since the original quotient is rational, it belongs to the integers.
The degenerate column j=0 and both triangular identities are handled directly.
All rows, columns, and quotient stages are included, without a finite cutoff.
-/


/- Basic. -/

namespace OMA.P_oeis_a192062
open OMA.S_oeis_a192062

lemma T_even (m j : ℕ) : T (2*m) j = (tPair j m).1 := by simp [T]
lemma T_odd (m j : ℕ) : T (2*m+1) j = (tPair j m).2 := by
  simp [T,show (2*m+1)/2=m by omega]
lemma A_even (m j : ℕ) : A (2*m) j = (aPair j m).1 := by simp [A]
lemma A_odd (m j : ℕ) : A (2*m+1) j = (aPair j m).2 := by
  simp [A,show (2*m+1)/2=m by omega]

lemma aPair_positive (m j : ℕ) : 0 < (aPair j m).1 ∧ 0 < (aPair j m).2 := by
  induction m with
  | zero => simp [aPair]
  | succ m ih => simp only [aPair]; constructor <;> omega

lemma A_positive (n j : ℕ) : 0 < A n j := by
  unfold A
  split_ifs
  · exact (aPair_positive _ _).1
  · exact (aPair_positive _ _).2

lemma stage_positive (r n j : ℕ) : 0 < stage r n j := by
  induction r generalizing n with
  | zero => change (0:ℚ)<(A n j:ℚ); exact_mod_cast A_positive n j
  | succ r ih => exact div_pos (ih _) (ih _)

lemma zero_column_t (m : ℕ) : tPair 0 m = (m,1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tPair,ih]

lemma zero_column_a (m : ℕ) : aPair 0 m = (2,2*m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [aPair,ih]; omega

lemma tPair_invariant (m j : ℕ) :
    (tPair j m).2^2 = j*(tPair j m).1*((tPair j m).1+(tPair j m).2)+1 := by
  induction m with
  | zero => simp [tPair]
  | succ m ih =>
    simp only [tPair]
    nlinarith

lemma triangular_second (i j : ℕ) :
    j*T (2*i) j*(T (2*i+1) j)^2*T (2*i+2) j =
      (j*T (2*i) j*T (2*i+2) j)*(j*T (2*i) j*T (2*i+2) j+1) := by
  rw [show 2*i+2=2*(i+1) by omega,T_even,T_odd,T_even]
  simp only [tPair]
  rw [tPair_invariant]
  ring

lemma triangular_first (i j : ℕ) (hi : 0 < i) :
    j*T (2*i-1) j*(T (2*i) j)^2*T (2*i+1) j =
      (j*(T (2*i) j)^2)*(j*(T (2*i) j)^2+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [show 2*(m+1)-1=2*m+1 by omega,T_odd,T_even,T_odd]
  simp only [tPair]
  have hh := tPair_invariant m j
  have he : (tPair j m).2*((tPair j m).2+j*((tPair j m).1+(tPair j m).2)) =
      j*((tPair j m).1+(tPair j m).2)^2+1 := by nlinarith
  nlinarith [congrArg (fun x => j*((tPair j m).1+(tPair j m).2)^2*x) he]

end OMA.P_oeis_a192062


/- Root. -/

namespace OMA.P_oeis_a192062

noncomputable def root (j : ℕ) : ℝ :=
  ((j:ℝ)+2+Real.sqrt ((j:ℝ)^2+4*j))/2

lemma root_gt_one (j : ℕ) (hj : 0 < j) : 1 < root j := by
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hs := Real.sqrt_nonneg ((j:ℝ)^2+4*j)
  unfold root
  linarith

lemma root_quadratic (j : ℕ) : (root j)^2-((j:ℝ)+2)*root j+1=0 := by
  have hs := Real.sq_sqrt (show 0 ≤ (j:ℝ)^2+4*j by positivity)
  unfold root
  nlinarith

lemma root_ne_zero (j : ℕ) : root j ≠ 0 := by
  intro he
  have hh := root_quadratic j
  rw [he] at hh
  norm_num at hh

lemma root_add_inv (j : ℕ) : root j+(root j)⁻¹=(j:ℝ)+2 := by
  have hh := root_quadratic j
  apply (mul_right_cancel₀ (root_ne_zero j))
  rw [add_mul,inv_mul_cancel₀ (root_ne_zero j)]
  nlinarith

lemma root_integral (j : ℕ) : IsIntegral ℤ (root j) := by
  let p : Polynomial ℤ := Polynomial.X^2-
    (Polynomial.C ((j:ℤ)+2)*Polynomial.X-1)
  refine ⟨p,?_,?_⟩
  · apply Polynomial.monic_X_pow_sub
    calc
      (Polynomial.C ((j:ℤ)+2)*Polynomial.X-1).degree ≤ max 1 0 := by
        apply Polynomial.degree_sub_le_of_le
        · exact Polynomial.degree_C_mul_X_le ((j:ℤ)+2)
        · simp
      _ < (2:WithBot ℕ) := by decide
  · simp only [p,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_one]
    push_cast
    norm_num
    nlinarith [root_quadratic j]

lemma root_inv_integral (j : ℕ) : IsIntegral ℤ ((root j)⁻¹) := by
  have he : (root j)⁻¹=((j:ℝ)+2)-root j := by linarith [root_add_inv j]
  rw [he]
  exact ((isIntegral_natCast j).add (isIntegral_natCast 2)).sub (root_integral j)

lemma root_inv_quadratic (j : ℕ) :
    ((root j)⁻¹)^2-((j:ℝ)+2)*(root j)⁻¹+1=0 := by
  have hm := mul_inv_cancel₀ (root_ne_zero j)
  nlinarith [root_add_inv j]

lemma root_inv_lt_one (j : ℕ) (hj : 0 < j) : (root j)⁻¹ < 1 := by
  exact inv_lt_one_of_one_lt₀ (root_gt_one j hj)

end OMA.P_oeis_a192062


/- Eigen. -/

namespace OMA.P_oeis_a192062
open OMA.S_oeis_a192062

lemma tPair_eigen (j m : ℕ) (u : ℝ) (hu : u^2-((j:ℝ)+2)*u+1=0) :
    (u-j-1)*(tPair j m).1+(tPair j m).2 = u^m := by
  induction m with
  | zero => simp [tPair]
  | succ m ih =>
    simp only [tPair,pow_succ]
    push_cast
    linear_combination u*ih - ((tPair j m).1:ℝ)*hu

lemma aPair_eigen (j m : ℕ) (u : ℝ) (hu : u^2-((j:ℝ)+2)*u+1=0) :
    (aPair j m).1+(u-1)*(aPair j m).2 = (u+1)*u^m := by
  induction m with
  | zero => simp [aPair]; ring
  | succ m ih =>
    simp only [aPair,pow_succ]
    push_cast
    linear_combination u*ih - ((aPair j m).2:ℝ)*hu

lemma closed_pairs (j m : ℕ) (hj : 0 < j) :
    let u := root j
    let v := (root j)⁻¹
    ((tPair j m).1:ℝ)*(u-v)=u^m-v^m ∧
    ((tPair j m).2:ℝ)*(u+1)=u^(m+1)+v^m ∧
    ((aPair j m).1:ℝ)=u^m+v^m ∧
    ((aPair j m).2:ℝ)*(u-1)=u^(m+1)-v^m := by
  let u := root j
  let v := (root j)⁻¹
  change ((tPair j m).1:ℝ)*(u-v)=u^m-v^m ∧
    ((tPair j m).2:ℝ)*(u+1)=u^(m+1)+v^m ∧
    ((aPair j m).1:ℝ)=u^m+v^m ∧
    ((aPair j m).2:ℝ)*(u-1)=u^(m+1)-v^m
  have huv : u*v=1 := mul_inv_cancel₀ (root_ne_zero j)
  have hjv : (j:ℝ)=u+v-2 := by linarith [root_add_inv j]
  have htu := tPair_eigen j m u (root_quadratic j)
  have htv := tPair_eigen j m v (root_inv_quadratic j)
  have hau := aPair_eigen j m u (root_quadratic j)
  have hav := aPair_eigen j m v (root_inv_quadratic j)
  rw [hjv] at htu htv
  have hte : ((tPair j m).1:ℝ)*(u-v)=u^m-v^m := by
    linear_combination htu-htv
  have hto : ((tPair j m).2:ℝ)*(u+1)=u^(m+1)+v^m := by
    rw [pow_succ]
    linear_combination (u+1)*htu-hte+((tPair j m).1:ℝ)*huv
  have hae0 : (v-u)*(((aPair j m).1:ℝ)-u^m-v^m)=0 := by
    linear_combination (v-1)*hau-(u-1)*hav+(u^m-v^m)*huv
  have hne : v-u≠0 := by
    have h1 : 1<u := root_gt_one j hj
    have h2 : v<1 := root_inv_lt_one j hj
    linarith
  have hae : ((aPair j m).1:ℝ)=u^m+v^m := by
    have he := (mul_eq_zero.mp hae0).resolve_left hne
    linarith
  refine ⟨hte,hto,hae,?_⟩
  rw [pow_succ]
  linear_combination hau-hae

end OMA.P_oeis_a192062


/- Closed. -/

namespace OMA.P_oeis_a192062
open OMA.S_oeis_a192062

lemma inverse_powers (j m : ℕ) : (root j)^m*((root j)⁻¹)^m=1 := by
  rw [← mul_pow,mul_inv_cancel₀ (root_ne_zero j),one_pow]

lemma doubling_positive (n j : ℕ) (hj : 0<j) : T (2*n) j=A n j*T n j := by
  let u := root j
  let v := (root j)⁻¹
  have huv : u*v=1 := mul_inv_cancel₀ (root_ne_zero j)
  have hne : u-v≠0 := by
    have h1 := root_gt_one j hj
    have h2 := root_inv_lt_one j hj
    change root j-(root j)⁻¹≠0
    linarith
  have hn : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases hn with hn | hn <;> rw [hn]
  · let m := n/2
    rw [T_even,A_even,T_even]
    apply Nat.cast_injective (R := ℝ)
    push_cast
    apply mul_right_cancel₀ hne
    have hs := closed_pairs j m hj
    have hd := (closed_pairs j (2*m) hj).1
    change ((tPair j (2*m)).1:ℝ)*(u-v)=
      ((aPair j m).1:ℝ)*(tPair j m).1*(u-v)
    rw [mul_assoc,hs.1,hs.2.2.1,hd,pow_mul,pow_mul]
    ring
  · let m := n/2
    rw [T_even,A_odd,T_odd]
    apply Nat.cast_injective (R := ℝ)
    push_cast
    apply mul_right_cancel₀ (mul_ne_zero (root_ne_zero j) hne)
    have hs := closed_pairs j m hj
    have hd := (closed_pairs j (2*m+1) hj).1
    change ((tPair j (2*m+1)).1:ℝ)*(u*(u-v))=
      ((aPair j m).2:ℝ)*(tPair j m).2*(u*(u-v))
    calc
      _ = u*(u^(2*m+1)-v^(2*m+1)) := by
        rw [← hd]; ring
      _ = (u^(m+1)-v^m)*(u^(m+1)+v^m) := by
        simp only [pow_add,pow_mul,pow_one]
        linear_combination -(v^m)^2*huv
      _ = ((aPair j m).2:ℝ)*(tPair j m).2*((u-1)*(u+1)) := by
        rw [← hs.2.2.2,← hs.2.1]; ring
      _ = _ := by congr 1; nlinarith

lemma doubling (n j : ℕ) : T (2*n) j=A n j*T n j := by
  by_cases hj : j=0
  · subst j
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn <;>
      rw [hn,T_even] <;>
      simp [A_even,A_odd,T_even,T_odd,zero_column_t,zero_column_a]
  · exact doubling_positive n j (by omega)

lemma triple_even (m j : ℕ) (hj : 0<j) :
    (A (3*(2*m)) j:ℝ)=(A (2*m) j:ℝ)*((A (2*(2*m)) j:ℝ)-1) := by
  rw [show 3*(2*m)=2*(3*m) by omega,A_even,A_even,A_even]
  rw [(closed_pairs j (3*m) hj).2.2.1,(closed_pairs j m hj).2.2.1,
    (closed_pairs j (2*m) hj).2.2.1]
  simp only [pow_mul]
  linear_combination -((root j)^m+((root j)⁻¹)^m)*inverse_powers j m

lemma triple_odd (m j : ℕ) (hj : 0<j) :
    (A (3*(2*m+1)) j:ℝ)=(A (2*m+1) j:ℝ)*((A (2*(2*m+1)) j:ℝ)+1) := by
  let u := root j
  let v := (root j)⁻¹
  have huv : u*v=1 := mul_inv_cancel₀ (root_ne_zero j)
  have hxy : u^m*v^m=1 := inverse_powers j m
  rw [show 3*(2*m+1)=2*(3*m+1)+1 by omega,A_odd,A_odd,A_even]
  apply mul_right_cancel₀ (show u-1≠0 by have := root_gt_one j hj; dsimp [u]; linarith)
  rw [show ((aPair j m).2:ℝ)*(((aPair j (2*m+1)).1:ℝ)+1)*(u-1)=
    (((aPair j m).2:ℝ)*(u-1))*(((aPair j (2*m+1)).1:ℝ)+1) by ring]
  rw [(closed_pairs j (3*m+1) hj).2.2.2,(closed_pairs j m hj).2.2.2,
    (closed_pairs j (2*m+1) hj).2.2.1]
  change u^(3*m+1+1)-v^(3*m+1)=
    (u^(m+1)-v^m)*(u^(2*m+1)+v^(2*m+1)+1)
  simp only [pow_add,pow_mul,pow_one]
  linear_combination -(v^m)*(u^m*v^m)*huv-(v^m-u*u^m)*hxy

lemma first_quotient (n j : ℕ) (hj : 0<j) :
    (stage 1 n j:ℝ)=(root j)^n+((root j)⁻¹)^n+(if n%2=0 then -1 else 1) := by
  have hp := A_positive n j
  have ha : (A n j:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
  simp only [stage,Rat.cast_div,Rat.cast_natCast]
  apply (div_eq_iff ha).mpr
  rw [← (closed_pairs j n hj).2.2.1,← A_even n j]
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with hn | hn
  · rw [hn]
    simp only [Nat.mul_mod_right, ↓reduceIte]
    simpa [mul_comm,sub_eq_add_neg] using triple_even (n/2) j hj
  · rw [hn]
    simp only [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,
      Nat.mod_eq_of_lt (by decide : 1<2),Nat.one_ne_zero,↓reduceIte]
    simpa [mul_comm] using triple_odd (n/2) j hj

end OMA.P_oeis_a192062


/- Primes. -/

namespace OMA.P_oeis_a192062

noncomputable def prime (r : ℕ) : ℕ := Nat.nth Nat.Prime r

lemma prime_prime (r : ℕ) : Nat.Prime (prime r) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r

lemma prime_strictMono : StrictMono prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_ge_three (r : ℕ) : 3 ≤ prime (r+1) := by
  have hh := prime_strictMono.monotone (show 1≤r+1 by omega)
  simpa [prime] using hh

lemma prime_odd (r : ℕ) : prime (r+1)%2=1 := by
  exact (prime_prime (r+1)).mod_two_eq_one_iff_ne_two.mpr (by have := prime_ge_three r; omega)

noncomputable def index : ℕ → ℕ → ℕ
  | 0,n => if n%2=0 then 2*3 else 3
  | r+1,n => index r n*prime (r+2)

noncomputable def scale : ℕ → ℕ
  | 0 => 1
  | r+1 => (prime (r+2)-1)*scale r

lemma index_parity (r n p : ℕ) (hp : p%2=1) : index r (p*n)=index r n := by
  induction r with
  | zero => simp [index,Nat.mul_mod,hp]
  | succ r ih => simp only [index,ih]

lemma prime_not_dvd_index (r n k : ℕ) (hk : r+1<k) : ¬prime k ∣ index r n := by
  have hp := prime_prime k
  induction r with
  | zero =>
    have h3 : 3<prime k := by simpa [prime] using prime_strictMono hk
    have h2 : ¬prime k∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3' : ¬prime k∣3 := Nat.not_dvd_of_pos_of_lt (by decide) h3
    simp only [index]
    split_ifs
    · simpa only [hp.dvd_mul,not_or] using And.intro h2 h3'
    · exact h3'
  | succ r ih =>
    rw [index,hp.dvd_mul,not_or]
    refine ⟨ih (by omega),?_⟩
    exact Nat.not_dvd_of_pos_of_lt (prime_prime (r+2)).pos (prime_strictMono (by omega))

lemma scale_exponents (r n : ℕ) :
    prime (r+2)*n*scale r=n*scale (r+1)+n*scale r := by
  have hp : 1≤prime (r+2) := (prime_prime (r+2)).one_lt.le
  have hh := Nat.sub_add_cancel hp
  simp only [scale]
  calc
    _ = (prime (r+2)-1+1)*n*scale r := by rw [hh]
    _ = _ := by ring

end OMA.P_oeis_a192062


/- Integral. -/

namespace OMA.P_oeis_a192062
open Polynomial

lemma integral_aeval (p : ℤ[X]) (x : ℝ) (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℝ a))
  | add p q hp hq => simpa using hp.add hq
  | monomial n a ih =>
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    exact (isIntegral_algebraMap (x := a)).mul (hx.pow (n+1))

lemma rational_integral (q : ℚ) (hq : IsIntegral ℤ (q:ℝ)) : ∃ z : ℤ, q=z := by
  have hq' : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ) Rat.cast_injective).mp hq
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hq'
  exact ⟨z,hz.symm⟩

end OMA.P_oeis_a192062


/- Cyclotomic. -/

namespace OMA.P_oeis_a192062
open OMA.S_oeis_a192062 Polynomial

lemma first_cyclotomic (n j : ℕ) (hj : 0<j) :
    (stage 1 n j:ℝ)=((root j)⁻¹)^(n*scale 0)*
      aeval ((root j)^n) (cyclotomic (index 0 n) ℤ) := by
  rw [first_quotient n j hj]
  simp only [scale,mul_one,index]
  split_ifs with hn
  · rw [show 2*3=6 by decide,cyclotomic_six]
    simp only [map_add,map_sub,map_pow,map_one,aeval_X]
    linear_combination -((root j)^n-1)*inverse_powers j n
  · rw [cyclotomic_three]
    simp only [map_add,map_pow,map_one,aeval_X]
    linear_combination -((root j)^n+1)*inverse_powers j n

lemma stage_cyclotomic (r n j : ℕ) (hj : 0<j) :
    (stage (r+1) n j:ℝ)=((root j)⁻¹)^(n*scale r)*
      aeval ((root j)^n) (cyclotomic (index r n) ℤ) := by
  induction r generalizing n with
  | zero => exact first_cyclotomic n j hj
  | succ r ih =>
    have hne : (stage (r+1) n j:ℝ)≠0 := by
      exact_mod_cast (ne_of_gt (stage_positive (r+1) n j))
    change ((stage (r+1) (prime (r+2)*n) j / stage (r+1) n j:ℚ):ℝ)=_
    rw [Rat.cast_div]
    apply (div_eq_iff hne).mpr
    rw [ih,ih,index_parity r n (prime (r+2)) (prime_odd (r+1))]
    have he := congrArg (fun P : ℤ[X] => aeval ((root j)^n) P)
      (cyclotomic_expand_eq_cyclotomic_mul (prime_prime (r+2))
        (prime_not_dvd_index r n (r+2) (by omega)) ℤ)
    simp only [expand_aeval,map_mul] at he
    rw [scale_exponents,pow_add,show (root j)^(prime (r+2)*n)=
      ((root j)^n)^(prime (r+2)) by rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _,he,index]
    ring

lemma stage_integral_positive (r n j : ℕ) (hj : 0<j) :
    ∃ z : ℤ, stage r n j=z := by
  cases r with
  | zero => exact ⟨A n j,by simp [stage]⟩
  | succ r =>
    apply rational_integral
    rw [stage_cyclotomic r n j hj]
    exact ((root_inv_integral j).pow (n*scale r)).mul
      (integral_aeval _ _ ((root_integral j).pow n))

end OMA.P_oeis_a192062


/- Zero. -/

namespace OMA.P_oeis_a192062
open OMA.S_oeis_a192062

lemma A_zero_column (n : ℕ) : A n 0=if n%2=0 then 2 else n := by
  unfold A
  rw [zero_column_a]
  split_ifs with hn
  · rfl
  · dsimp
    omega

lemma first_zero_column (n : ℕ) : stage 1 n 0=if n%2=0 then 1 else 3 := by
  simp only [stage,A_zero_column,Nat.zero_add,Nat.nth_prime_one_eq_three]
  have he : (3*n)%2=n%2 := by omega
  rw [he]
  split_ifs with hn
  · norm_num
  · have hn0 : n≠0 := by omega
    have hnq : (n:ℚ)≠0 := by exact_mod_cast hn0
    push_cast
    exact mul_div_cancel_right₀ 3 hnq

lemma later_zero_column (r n : ℕ) : stage (r+2) n 0=1 := by
  induction r generalizing n with
  | zero =>
    change stage 1 (prime 2*n) 0 / stage 1 n 0=1
    rw [first_zero_column,first_zero_column]
    have he : (prime 2*n)%2=n%2 := by rw [Nat.mul_mod,prime_odd 1,one_mul,Nat.mod_mod]
    rw [he]
    split_ifs <;> norm_num
  | succ r ih =>
    change stage (r+2) (prime (r+3)*n) 0 / stage (r+2) n 0=1
    rw [ih,ih,div_self (by norm_num : (1:ℚ)≠0)]

lemma stage_integral_zero (r n : ℕ) : ∃ z : ℤ, stage r n 0=z := by
  rcases r with _ | (_ | r)
  · exact ⟨A n 0,by simp [stage]⟩
  · rw [first_zero_column]
    split_ifs
    · exact ⟨1,by norm_num⟩
    · exact ⟨3,by norm_num⟩
  · exact ⟨1,by rw [later_zero_column]; norm_num⟩

end OMA.P_oeis_a192062


/- Solution. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := by
  refine ⟨OMA.P_oeis_a192062.doubling,?_,OMA.P_oeis_a192062.triangular_first,
    OMA.P_oeis_a192062.triangular_second⟩
  intro r n j
  by_cases hj : j=0
  · subst j
    exact OMA.P_oeis_a192062.stage_integral_zero r n
  · exact OMA.P_oeis_a192062.stage_integral_positive r n j (by omega)
