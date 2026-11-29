import OMAStatements.S_oeis_a142992

/-!
The conjectured type-C diagonal acceleration of log(2), Peter Bala (A142992).
The radial coefficient enumerator comes from the root-lattice shell model of
Bacher, de la Harpe and Venkov. The proof obtains the finite-square identity
and transfers the diagonal path to the alternating harmonic series.
-/

namespace OMA.S_oeis_a142992
noncomputable def B (n m:ℕ) := PowerSeries.coeff n (kernel^m)

lemma ker : kernel = 1 + PowerSeries.X + kernel*PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [kernel]
  | succ n =>
    simp only [map_add,PowerSeries.coeff_succ_mul_X,kernel,PowerSeries.coeff_mk,
      PowerSeries.coeff_one,PowerSeries.coeff_X]
    cases n <;> norm_num


lemma recB (n m:ℕ) : B (n+1) (m+1)=B (n+1) m+B n m+B n (m+1) := by
  have s : kernel^(m+1) = kernel^m + kernel^m*PowerSeries.X + kernel^(m+1)*PowerSeries.X := by
    calc kernel^(m+1) = kernel^m*kernel := pow_succ _ _
         _ = kernel^m*(1+PowerSeries.X+kernel*PowerSeries.X) := congrArg (kernel^m*·) ker
         _ = _ := by rw [pow_succ];ring
  have h:=congrArg (PowerSeries.coeff (R:=ℝ) (n+1)) s
  simpa only [B,map_add,PowerSeries.coeff_succ_mul_X] using h

lemma B0 (m:ℕ) : B 0 m=1 := by
  simp [B,PowerSeries.coeff_zero_eq_constantCoeff,kernel]
lemma Bleft (n:ℕ) : B (n+1) 0=0 := by simp [B,PowerSeries.coeff_one]
lemma Bone (n:ℕ) : B (n+1) 1=2 := by simp [B,kernel]
lemma Btop (m:ℕ) : B 1 m=2*m := by
  induction m with
  | zero => norm_num [Bleft]
  | succ m ih => rw [recB 0 m,ih,B0,B0];push_cast;ring

lemma Bnonneg (n m:ℕ) : 0≤B n m := by
  induction n generalizing m with
  | zero => simp [B0]
  | succ n ih =>
    induction m with
    | zero => simp [Bleft]
    | succ m h => rw [recB];linarith only [h,ih m,ih (m+1)]

lemma Bmono (n:ℕ) : Monotone (B n) := by
  apply monotone_nat_of_le_succ
  intro m
  cases n with
  | zero => simp [B0]
  | succ n => rw [recB];linarith [Bnonneg n m,Bnonneg n (m+1)]

lemma Btwo (n:ℕ) : B (n+1) 2=4*(n+1) := by
  induction n with
  | zero => norm_num [Btop]
  | succ n ih =>
    rw [recB (n+1) 1,ih,Bone,Bone]
    push_cast;ring
lemma Bthree (n:ℕ) : B (n+1) 3=4*(n+1)^2+2 := by
  induction n with
  | zero => norm_num [Btop]
  | succ n ih =>
    rw [recB (n+1) 2,ih,Btwo,Btwo]
    push_cast;ring

/-- The residual of the contiguous identity again satisfies the same grid recurrence. -/
noncomputable def residual (n m:ℕ) : ℝ :=
  m*B n (m+1)-(n+1)*B (n+1) m-((n:ℝ)-m)*B n m

lemma residual_zero (n m:ℕ) : residual n m=0 := by
  induction n generalizing m with
  | zero => simp [residual,B0,Btop];ring
  | succ n ih =>
    induction m with
    | zero => simp [residual,Bleft]
    | succ m sub =>
      have R : residual (n+1) (m+1) = residual (n+1) m+residual n (m+1)+residual n m := by
        unfold residual
        rw [recB (n+1) m,recB n (m+1),recB n m]
        push_cast;ring
      rw [R,ih,ih,sub];ring

lemma dual (n m:ℕ) : B n (m+2)-B n m=2*B (m+1) n := by
  induction n generalizing m with
  | zero => simp [B0,Bleft]
  | succ n ih =>
    induction m with
    | zero =>
      rw [Btwo,Bleft,Btop]
      push_cast;ring
    | succ m sub =>
      rw [recB n (m+2),recB n m,recB (m+1) n]
      linarith only [ih (m+1),ih m,sub]

noncomputable def t (i k:ℕ) := T (i+1) k
lemma tB (i k:ℕ) : t i k=B (i+1) (2*k+1)/2 := by
  induction k with
  | zero => rw [show t i 0=B 0 (i+1) by simp [t,T,B],B0];norm_num [Bone]
  | succ k ih =>
    have e : t i (k+1)=t i k+B (2*(k+1)) (i+1) :=
      Finset.sum_range_succ _ _
    have d:=dual (i+1) (2*k+1)
    rw [e,ih,show 2*(k+1)=2*k+1+1 by omega]
    linarith only [d]
lemma tzero (i:ℕ) : t i 0=1 := by rw [tB];norm_num [Bone]
lemma tfirst (i:ℕ) : t i 1=2*(i+1)^2+1 := by rw [tB];norm_num [Bthree];ring
lemma ttop (k:ℕ) : t 0 k=2*k+1 := by rw [tB,Btop];push_cast;ring
lemma tmono (i:ℕ) : Monotone (t i) := by
  intro a b h
  rw [tB,tB]
  exact div_le_div_of_nonneg_right (Bmono _ (by omega)) (by norm_num)
lemma tone (i k:ℕ) : 1≤t i k := tzero i ▸ tmono i (Nat.zero_le k)
lemma tpos (i k:ℕ) : 0<t i k := lt_of_lt_of_le (by norm_num) (tone i k)
end OMA.S_oeis_a142992

namespace OMA.S_oeis_a142992

lemma raw_square (n m:ℕ) : let x:=B n m; let y:=B (n+1) m; let z:=B n (m+2); let w:=B (n+1) (m+2)
    ((m:ℝ)+1-n)*x-(m+1+n)*z-n*y+n*w=0 ∧
    (m-2*(n:ℝ))*x-m*z-(m+2+2*n)*y+m*w=0 := by
  dsimp only
  have a:=residual_zero n m
  have b:=residual_zero n (m+1)
  have c:=recB n m
  have d:=recB n (m+1)
  unfold residual at a b
  push_cast at b
  constructor
  · linear_combination a-b-c+n*d
  · linear_combination 2*a+m*(c+d)

lemma square (i k:ℕ) : let n:ℝ:=i+1; let m:ℝ:=2*k+1
    let A:=t i k; let B:=t i (k+1); let C:=t (i+1) k; let D:=t (i+1) (k+1)
    (m+1-n)*A-(m+1+n)*B-n*C+n*D=0 ∧
    (m-2*n)*A-m*B-(m+2+2*n)*C+m*D=0 := by
  obtain ⟨h,j⟩:=raw_square (i+1) (2*k+1)
  dsimp only
  simp only [tB,show 2*(k+1)+1=2*k+1+2 by omega]
  push_cast at h j
  constructor
  · linear_combination h/2
  · linear_combination j/2

lemma compat {n m A B C D:ℝ} (hn:0<n)
    (f:(m+1-n)*A-(m+1+n)*B-n*C+n*D=0)
    (g:(m-2*n)*A-m*B-(m+2+2*n)*C+m*D=0) :
    2*n*(n+1)*(C*D+A*B)+(m+1)*((m+2)*A*C-m*B*D)=0 := by
  let L:=2*n*(n+1)
  have nz:L≠0 := by dsimp [L];positivity
  have c : C= ((2*m*n-2*n^2-m^2-m)*A+m*(m+1)*B)/L := by
    apply (eq_div_iff nz).2
    dsimp [L];linear_combination m*f-n*g
  have d : D= (-(m+1)*(m+2)*A+(m*(m+1)+2*(n+1)*(m+n+1))*B)/L := by
    apply (eq_div_iff nz).2
    dsimp [L];linear_combination (m+2*n+2)*f-n*g
  rw [c,d]
  field_simp [nz]
  dsimp [L];ring

noncomputable def H (i k:ℕ) : ℝ := (-1)^i/((k+1)*t i k*t i (k+1))
noncomputable def V (i k:ℕ) : ℝ := (2*k+1)*(-1)^i/((i+1)*(i+2)*t i k*t (i+1) k)

lemma square_frac (n k S A B C D:ℝ) (hn:0<n) (hk:0≤k) (ha:0<A) (hb:0<B) (hc:0<C) (hd:0<D)
    (f:(2*k+1+1-n)*A-(2*k+1+1+n)*B-n*C+n*D=0)
    (g:(2*k+1-2*n)*A-(2*k+1)*B-(2*k+1+2+2*n)*C+(2*k+1)*D=0) :
    S/((k+1)*A*B)+(2*(k+1)+1)*S/(n*(n+1)*B*D) =
    (2*k+1)*S/(n*(n+1)*A*C)+(-S)/((k+1)*C*D) := by
  have c:=compat hn f g
  field_simp
  linear_combination S*c/2

lemma closed_square (i k:ℕ) : H i k+V i (k+1)=V i k+H (i+1) k := by
  have h:=square i k
  dsimp only at h
  have f:=square_frac (i+1) k ((-1)^i) _ _ _ _ (by positivity) (by positivity)
    (tpos i k) (tpos i (k+1)) (tpos (i+1) k) (tpos (i+1) (k+1)) h.1 h.2
  unfold H V
  push_cast
  rw [pow_succ]
  convert f using 1 <;> ring_nf

lemma diag_frac (n S A B D:ℝ) (hn:0<n) (ha:0<A) (hb:0<B) (hd:0<D)
    (h:(2*n+3)*A-(5*n+3)*B+n*D=0) :
    S/((n+1)*A*B)+(2*(n+1)+1)*S/(n*(n+1)*B*D)=
      S*(5*n+3)/(n*(n+1)*A*D) := by
  field_simp
  linear_combination S*h

lemma diag_eq (i:ℕ) : H i (i+1)+V i (i+2)=diagonal i := by
  obtain ⟨f,g⟩:=square i (i+1)
  push_cast at f g
  have rel : (2*((i:ℝ)+1)+3)*t i (i+1)-(5*(i+1)+3)*t i (i+2)+(i+1)*t (i+1) (i+2)=0 := by
    have e : (2*((i:ℝ)+2))*((2*((i:ℝ)+1)+3)*t i (i+1)-(5*(i+1)+3)*t i (i+2)+(i+1)*t (i+1) (i+2))=0 := by
      linear_combination (4*((i:ℝ)+1)+3)*f-((i:ℝ)+1)*g
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have e:=diag_frac (i+1) ((-1)^i) _ _ _ (by positivity) (tpos i (i+1)) (tpos i (i+2)) (tpos (i+1) (i+2)) rel
  unfold H V diagonal
  push_cast
  change _ = _ / (_ * t i (i+1) * t (i+1) (i+2))
  convert e using 1 <;> ring_nf

end OMA.S_oeis_a142992

namespace OMA.S_oeis_a142992
open Filter
noncomputable def alt (n:ℕ) : ℝ := ∑ i ∈ Finset.range n, (-1:ℝ)^i/(i+1)
noncomputable def axis (n:ℕ) : ℝ := 1+∑ i ∈ Finset.range n, (-1:ℝ)^i/((i+1)*(i+2))
lemma alt_step (n:ℕ) : alt (n+1)=alt n+(-1:ℝ)^n/(n+1) := Finset.sum_range_succ _ _
lemma axis_formula (n:ℕ) : axis n=2*alt n+(-1:ℝ)^n/(n+1) := by
  induction n with
  | zero => norm_num [axis,alt]
  | succ n ih =>
    have s : axis (n+1)=axis n+(-1:ℝ)^n/((n+1)*(n+2)) := by simp only [axis,Finset.sum_range_succ];ring
    rw [s,ih,alt_step,pow_succ]
    push_cast
    field_simp;ring

lemma alt_even (n:ℕ) : alt (2*n)=(harmonic (2*n):ℝ)-(harmonic n:ℝ) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,alt_step,alt_step,ih,harmonic_succ (2*n+1),harmonic_succ (2*n),harmonic_succ n]
    push_cast
    rw [pow_succ, pow_mul]
    norm_num
    field_simp;ring

lemma alt_even_lim : Tendsto (fun n:ℕ=>alt (2*n)) atTop (nhds (Real.log 2)) := by
  have up : Tendsto (fun n:ℕ=>2*n) atTop atTop := tendsto_atTop_mono (fun n=>show n≤2*n by omega) tendsto_id
  have adj:=((Real.tendsto_harmonic_sub_log.comp up).sub Real.tendsto_harmonic_sub_log).add (tendsto_const_nhds (x:=Real.log 2))
  simp only [sub_self,zero_add] at adj
  apply adj.congr'
  filter_upwards [eventually_ge_atTop 1] with n hp
  change (((harmonic (2*n):ℝ)-Real.log (2*n:ℕ))-((harmonic n:ℝ)-Real.log n))+Real.log 2=alt (2*n)
  rw [alt_even]
  push_cast
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n≠0 by omega))]
  ring

lemma alt_lim : Tendsto alt atTop (nhds (Real.log 2)) := by
  have up : Tendsto (fun n:ℕ=>n/2) atTop atTop := tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨2*b,fun _ h=>by omega⟩
  have eu : Tendsto (fun n:ℕ=>2*(n/2)) atTop atTop :=
    (tendsto_atTop_mono (fun n=>show n≤2*n by omega) tendsto_id).comp up
  have e:=alt_even_lim.comp up
  have f: Tendsto (fun n:ℕ=>1/((2*(n/2):ℕ)+1:ℝ)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp eu
  have r:=e.add f
  rw [add_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le e r
  · intro n
    change alt (2*(n/2)) ≤ alt n
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · exact le_of_eq (congrArg alt h.symm)
    · conv_rhs => rw [h,alt_step]
      rw [pow_mul]
      norm_num
      positivity
  · intro n
    change alt n≤alt (2*(n/2))+1/((2*(n/2):ℕ)+1:ℝ)
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with h|h
    · conv_lhs => rw [h]
      exact le_add_of_nonneg_right (by positivity)
    · conv_lhs => rw [h,alt_step]
      rw [pow_mul]
      norm_num

lemma axis_lim : Tendsto axis atTop (nhds (2*Real.log 2)) := by
  have v : Tendsto (fun n:ℕ=>(-1:ℝ)^n/(n+1)) atTop (nhds 0) := by
    apply squeeze_zero_norm (fun n=>?_ ) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs,abs_div,abs_pow]
    norm_num [abs_of_pos (show 0<(n:ℝ)+1 by positivity)]
  have h:=(tendsto_const_nhds (x:=(2:ℝ))).mul alt_lim |>.add v
  rw [add_zero] at h
  exact h.congr fun n=>(axis_formula n).symm
end OMA.S_oeis_a142992

namespace OMA.S_oeis_a142992
open Filter
noncomputable def row (i k:ℕ) := ∑ j ∈ Finset.range k, H i j

lemma traverse (i k:ℕ) : row i k+V i k=V i 0+row (i+1) k := by
  induction k with
  | zero => simp [row]
  | succ k ih =>
    simp only [row,Finset.sum_range_succ] at ih ⊢
    linarith only [ih,closed_square i k]

lemma Vzero (i:ℕ) : V i 0=(-1:ℝ)^i/((i+1)*(i+2)) := by simp [V,tzero]

lemma staircase (N:ℕ) :
    4/3+∑ i ∈ Finset.range N, diagonal i = axis N+row N (N+1) := by
  induction N with
  | zero => norm_num [axis,row,H,ttop]
  | succ N ih =>
    have h:=traverse N (N+2)
    rw [show row N (N+2)=row N (N+1)+H N (N+1) from Finset.sum_range_succ _ _,Vzero] at h
    have a:axis (N+1)=axis N+(-1:ℝ)^N/((N+1)*(N+2)) := by simp only [axis,Finset.sum_range_succ];ring
    rw [Finset.sum_range_succ,a,←diag_eq]
    linarith

lemma Hbound (i j:ℕ) : |H i j|≤1/(2*((i:ℝ)+1)^2+1) := by
  have p := tpos i j
  have q := tpos i (j+1)
  have r := tmono i (show 1≤j+1 by omega)
  rw [tfirst] at r
  have h : 1≤((j:ℝ)+1)*t i j := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (tone i j)
  unfold H
  rw [abs_div,abs_pow,abs_of_pos (mul_pos (mul_pos (by positivity) p) q)]
  norm_num only [abs_neg,abs_one,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have := mul_le_mul_of_nonneg_right h q.le
  linarith

lemma row_lim : Tendsto (fun n:ℕ=>row n (n+1)) atTop (nhds 0) := by
  apply squeeze_zero_norm (fun n=>?_ ) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.norm_eq_abs]
  calc |row n (n+1)| ≤ ∑ j ∈ Finset.range (n+1), |H n j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j ∈ Finset.range (n+1), 1/(2*((n:ℝ)+1)^2+1) := Finset.sum_le_sum fun j _=>Hbound n j
       _ = ((n:ℝ)+1)/(2*((n:ℝ)+1)^2+1) := by simp;ring
       _ ≤ 1/((n:ℝ)+1) := by
         apply (div_le_div_iff₀ (by positivity) (by positivity)).2
         nlinarith [sq_nonneg ((n:ℝ)+1)]

theorem result : Statement := by
  have h:=axis_lim.add row_lim
  rw [add_zero] at h
  exact h.congr fun n=>(staircase n).symm
end OMA.S_oeis_a142992

theorem OMA.solution : type_of% @OMA.S_oeis_a142992.main := OMA.S_oeis_a142992.result
