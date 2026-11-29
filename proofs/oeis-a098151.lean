import OMAStatements.S_oeis_a098151

/-!
Chair's partition generating function and Peter Bala's continued-fraction
conjectures (A098151). The theta quotient is the primary entry's formula
attributed to Somos and Sloane. Polynomial-period and one-sided floor
lemmas in A098151Period adapt the A247112 proof from project PR #54883.
-/

namespace A098151Period
open Polynomial Filter

-- The period and one-sided floor lemmas are from the A247112 proof in PR #54883.
lemma power_jump (D t r i : ℕ) : ∃ a : ℤ,
    ((D*t+r:ℕ):ℤ)^i=(r:ℤ)^i+(D:ℤ)*a := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(t:ℤ)*(r:ℤ)^i+k*((D*t+r:ℕ):ℤ),?_⟩
    rw [pow_succ,pow_succ,hk]; push_cast; ring

lemma period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ r t : ℕ, ∃ z : ℤ,
    P.eval ((D*t+r:ℕ):ℚ)=P.eval (r:ℚ)+(z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,p1⟩ := hp; obtain ⟨K,hK,q1⟩ := hq
    refine ⟨D*K,by positivity,?_⟩; intro r t
    obtain ⟨v,hv⟩ := p1 r (K*t); obtain ⟨w,hw⟩ := q1 r (D*t)
    rw [←Nat.mul_assoc] at hv; rw [←Nat.mul_assoc,Nat.mul_comm K D] at hw
    exact ⟨v+w,by rw [eval_add,eval_add,hv,hw]; push_cast;ring⟩
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩; intro r t
    obtain ⟨z,hz⟩ := power_jump c.den t r i
    have hq : ((c.den*t+r:ℕ):ℚ)^i = (r:ℚ)^i+(c.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    rw [eval_monomial,eval_monomial,hq]
    push_cast
    have hh : (c.num:ℚ)/(c.den:ℚ)=c := c.num_div_den
    have hc : c*(c.den:ℚ) = (c.num:ℚ) := ((eq_div_iff (by exact_mod_cast c.den_nz : (c.den:ℚ)≠0)).mp hh.symm)
    linear_combination (z:ℚ)*hc

lemma floor_side (q : ℚ) (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hs : (∀ᶠ n in atTop, 0 < e n) ∨ (∀ᶠ n in atTop, e n < 0)) :
    ∃ z : ℤ, 0 ≤ q-(z:ℚ) ∧ q-(z:ℚ) ≤ 1 ∧ ∀ᶠ n in atTop, ⌊(q:ℝ)+e n⌋ = z := by
  rcases hs with hp|hm
  · let z := ⌊q⌋
    have h1 : (z:ℚ) ≤ q := Int.floor_le _
    have h2 : q < (z:ℚ)+1 := Int.lt_floor_add_one _
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) ≤ (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) < (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hp,he.eventually_lt_const (by linarith : 0 < (z:ℝ)+1-(q:ℝ))] with n hp hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  · let z := ⌈q⌉-1
    have h1 : (z:ℚ) < q := by dsimp [z]; push_cast; linarith [Int.ceil_lt_add_one q]
    have h2 : q ≤ (z:ℚ)+1 := by dsimp [z]; push_cast; simpa using Int.le_ceil q
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) < (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) ≤ (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hm,he.eventually_const_lt (by linarith : (z:ℝ)-(q:ℝ)<0)] with n hm hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩


theorem fract_period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i j : ℕ,
    i % D = j % D → Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval (j:ℚ)) := by
  obtain ⟨D,hD,h⟩ := period P
  refine ⟨D,hD,?_⟩
  have reduce (i : ℕ) : Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval ((i % D:ℕ):ℚ)) := by
    obtain ⟨z,hz⟩ := h (i%D) (i/D)
    rw [Nat.div_add_mod] at hz
    rw [hz,Int.fract_add_intCast]
  intro i j hij
  rw [reduce i,reduce j,hij]
end A098151Period

namespace OMA.S_oeis_a098151
open Filter Finset
abbrev Seq := ℕ → ℝ
def Bounded (a:ℕ→ℚ) := ∃ C:ℝ, 0≤C ∧ ∀ j, |(a j:ℝ)|≤C
noncomputable def ev (a:ℕ→ℚ) (n:ℕ) : ℝ := ∑' j:ℕ, (a j:ℝ)*(1/(n:ℝ))^j
noncomputable def val (p:Polynomial ℚ) (x:ℚ) : ℝ := (p.eval x:ℚ)

lemma weight_bound (d:ℕ) : Bounded (weight d) := by
  refine ⟨2,by norm_num,fun j=>?_⟩
  simp only [weight]
  split_ifs <;> push_cast <;> simp [abs_mul,abs_pow]

lemma summ {a:ℕ→ℚ} (h:Bounded a) {n:ℕ} (hn:2≤n) :
    Summable (fun j:ℕ=>(a j:ℝ)*(1/(n:ℝ))^j) := by
  obtain ⟨C,hC,ha⟩:=h
  have hx : |1/(n:ℝ)|<1 := by rw [abs_of_nonneg (by positivity)];exact (div_lt_one (by positivity)).2 (by exact_mod_cast (show 1<n by omega))
  apply Summable.of_norm_bounded ((summable_geometric_of_abs_lt_one hx).mul_left C)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1/(n:ℝ))^j)]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)

lemma ev_add {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) {n:ℕ} (hn:2≤n) :
    ev (fun j=>a j+b j) n=ev a n+ev b n := by
  unfold ev
  rw [←(summ ha hn).tsum_add (summ hb hn)]
  apply tsum_congr
  intro j;push_cast;ring

def shift (i:ℕ) (a:ℕ→ℚ) (j:ℕ) := if i≤j then a (j-i) else 0
noncomputable def polyMix (p:Polynomial ℚ) (a:ℕ→ℚ) (j:ℕ) : ℚ :=
  ∑ i ∈ p.support, p.coeff i*shift i a j

lemma shiftBound {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (ha:∀ j,|(a j:ℝ)|≤C) (i j:ℕ) :
    |(shift i a j:ℝ)|≤C := by unfold shift;split_ifs <;> simp_all

lemma polyBound {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) : Bounded (polyMix p a) := by
  obtain ⟨C,hC,ha⟩:=h
  refine ⟨∑ i ∈ p.support, |(p.coeff i:ℝ)| *C,by positivity,fun j=>?_⟩
  unfold polyMix
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (shiftBound hC ha i j) (abs_nonneg _)

lemma shiftSum {a:ℕ→ℚ} (h:Bounded a) (i:ℕ) {n:ℕ} (hn:2≤n) :
    HasSum (fun j:ℕ=>(shift i a j:ℝ)*(1/(n:ℝ))^j) ((1/(n:ℝ))^i*ev a n) := by
  rw [←hasSum_nat_add_iff' i]
  have e : (∑ j ∈ range i,(shift i a j:ℝ)*(1/(n:ℝ))^j)=0 := by
    apply sum_eq_zero;intro j hj
    simp [shift,not_le.mpr (mem_range.mp hj)]
  rw [e,sub_zero]
  have e' : (fun j:ℕ=>(shift i a (j+i):ℝ)*(1/(n:ℝ))^(j+i)) =
      (fun j:ℕ=>(1/(n:ℝ))^i*((a j:ℝ)*(1/(n:ℝ))^j)) := by
    funext j;simp [shift,pow_add];ring
  rw [e']
  exact (summ h hn).hasSum.mul_left _

lemma polyEval {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) {n:ℕ} (hn:2≤n) :
    ev (polyMix p a) n=val p (1/n)*ev a n := by
  have s (i:ℕ) (_:i∈p.support) := (shiftSum h i hn).mul_left (p.coeff i:ℝ)
  have e:=hasSum_sum s
  have v : val p (1/n)*ev a n = ∑ i ∈ p.support,(p.coeff i:ℝ)*((1/(n:ℝ))^i*ev a n) := by
    rw [val,Polynomial.eval_eq_sum,Polynomial.sum]
    push_cast
    rw [Finset.sum_mul]
    apply sum_congr rfl;intro i _;ring
  rw [v,←e.tsum_eq]
  apply tsum_congr
  intro j
  unfold polyMix
  push_cast
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro i _;ring

lemma addBound {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) : Bounded (fun j=>a j+b j) := by
  obtain ⟨C,hC,h⟩:=ha;obtain ⟨D,hD,g⟩:=hb
  exact ⟨C+D,add_nonneg hC hD,fun j=>by push_cast;exact (abs_add_le _ _).trans (add_le_add (h j) (g j))⟩

lemma evTail {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (hb:∀ j, |(a j:ℝ)|≤C) {n:ℕ} (hn:2≤n) :
    |ev a n|≤2*C := by
  have h:=summ (a:=a) ⟨C,hc,hb⟩ hn
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have hx : 0≤1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ)≤1/2 := by gcongr
  have hs:=summable_geometric_of_abs_lt_one (show |1/(n:ℝ)|<1 by rw [abs_of_nonneg hx];linarith)
  calc |ev a n| = ‖∑'j,(a j:ℝ)*(1/(n:ℝ))^j‖ := (Real.norm_eq_abs _).symm
       _ ≤ ∑' j, ‖(a j:ℝ)*(1/(n:ℝ))^j‖ := norm_tsum_le_tsum_norm h.norm
       _ ≤ ∑' j, C*(1/(n:ℝ))^j := h.norm.tsum_le_tsum (fun j=>by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx j)]
          exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg hx j)) (hs.mul_left C)
       _ = C*(1-1/(n:ℝ))⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hx (by linarith)]
       _ ≤ 2*C := by
         rw [←div_eq_mul_inv]
         apply (div_le_iff₀ (by linarith)).2
         nlinarith [mul_nonneg hc (sub_nonneg.mpr hy)]

lemma leading {a:ℕ→ℚ} (hb:Bounded a) (k:ℕ) (hz:∀ j<k,a j=0) :
    Tendsto (fun n:ℕ=>ev a n*(n:ℝ)^k) atTop (nhds (a k:ℝ)) := by
  obtain ⟨C,hC,ha⟩:=hb
  have hlim : Tendsto (fun n:ℕ=>2*C/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let b:=fun j:ℕ=>a (j+(k+1))
  have he:= (summ (a:=a) ⟨C,hC,ha⟩ hn).sum_add_tsum_nat_add (k+1)
  have pre : (∑j ∈ range (k+1),(a j:ℝ)*(1/(n:ℝ))^j)=(a k:ℝ)*(1/(n:ℝ))^k := by
    rw [sum_range_succ]
    rw [show (∑j ∈ range k,(a j:ℝ)*(1/(n:ℝ))^j)=0 by
      apply sum_eq_zero;intro j hj;simp [hz j (mem_range.mp hj)],zero_add]
  have rem : (∑'j:ℕ,(a (j+(k+1)):ℝ)*(1/(n:ℝ))^(j+(k+1))) =
      ev b n*(1/(n:ℝ))^(k+1) := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [pre,rem] at he
  have eq : ev a n*(n:ℝ)^k-(a k:ℝ)=ev b n/n := by
    change _=ev a n at he
    rw [←he,pow_succ,div_pow,one_pow]
    field_simp;ring
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (evTail hC (fun j=>ha (j+(k+1))) hn) pos.le
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
open Finset Polynomial
lemma supported {d n:ℕ} (h:weight d n≠0) : ∃k,n=d*k^2 := by
  by_cases e:n=0
  · exact ⟨0,by simp [e]⟩
  unfold weight at h
  simp only [if_neg e] at h
  split_ifs at h with he
  · exact ⟨_,he.symm⟩
  · contradiction

lemma weight_sq {d j:ℕ} (hd:0<d) (hj:0<j) : weight d (d*j^2)≠0 := by
  unfold weight
  have nz : d*j^2≠0 := by positivity
  rw [if_neg nz,Nat.mul_div_cancel_left _ hd,Nat.sqrt_eq',if_pos rfl]
  positivity

lemma apart (D j:ℕ) (h:10*(D+1)≤j) : ¬ ( (∃k,3*k^2≤j^2+D ∧ j^2≤3*k^2+D) ∧
    (∃l,3*l^2≤(j+1)^2+D ∧ (j+1)^2≤3*l^2+D)) := by
  rintro ⟨⟨k,_,q⟩,⟨l,r,s⟩⟩
  have lk : k<l := by
    by_contra! ne
    have := Nat.pow_le_pow_left ne 2
    nlinarith
  have kj : j≤2*k := by
    by_contra! ne
    have w:=Nat.pow_le_pow_left ne.le 2
    nlinarith [Nat.mul_le_mul h (show 1≤j by omega)]
  have z:=Nat.pow_le_pow_left (show k+1≤l by omega) 2
  nlinarith

lemma isolated (D:ℕ) : ∃ j:ℕ, D+1<j ∧ ∀k, ¬(3*k^2≤j^2+D ∧ j^2≤3*k^2+D) := by
  let j:=10*(D+1)
  have h:=apart D j (le_refl _)
  by_cases e:∃k,3*k^2≤j^2+D ∧ j^2≤3*k^2+D
  · refine ⟨j+1,by dsimp [j];omega,?_⟩
    intro k hk;exact h ⟨e,⟨k,hk⟩⟩
  · exact ⟨j,by dsimp [j];omega,fun k hk=>e ⟨k,hk⟩⟩

lemma sq_unique {j k i u D d:ℕ} (hd:0<d) (hi:i≤D) (hu:u≤D) (hj:D+1<j)
    (h:d*j^2+i=d*k^2+u) : j=k ∧ i=u := by
  have gap {a b:ℕ} (ha:a<b) : d*a^2+2*a+1≤d*b^2 := by
    have e:=Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show a+1≤b by omega) 2)
    have w:=Nat.mul_le_mul_right (2*a+1) hd
    nlinarith
  by_cases lt:j<k
  · have:=gap lt;omega
  by_cases gt:k<j
  · have w:=Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show k≤j-1 by omega) 2)
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    simp only [Nat.succ_sub_one] at w
    have z:=gap (lt_add_one t)
    change d*(t+1)^2+i=d*k^2+u at h
    omega
  · have ej:j=k := by omega
    exact ⟨ej,by simpa [ej] using h⟩

lemma mix_spot (p:Polynomial ℚ) {d i j D:ℕ} (hd:0<d) (hi:i≤D) (hp:p.natDegree≤D) (hj:D+1<j) :
    polyMix p (weight d) (d*j^2+i)=p.coeff i*weight d (d*j^2) := by
  unfold polyMix
  rw [Finset.sum_eq_single i]
  · rw [shift,if_pos (by omega),Nat.add_sub_cancel]
  · intro u hu ne
    have hdeg:=le_natDegree_of_mem_supp u hu
    have e : shift u (weight d) (d*j^2+i)=0 := by
      by_contra! nz
      unfold shift at nz
      split_ifs at nz with en
      · obtain ⟨k,he⟩:=supported nz
        have : d*j^2+i=d*k^2+u := by omega
        exact ne (sq_unique hd hi (hdeg.trans hp) hj this).2.symm
      · contradiction
    rw [e,mul_zero]
  · intro hn
    simp [notMem_support_iff.mp hn]

lemma independent (p q:Polynomial ℚ) (h:p≠0 ∨ q≠0) :
    ∃ k,polyMix p (weight 3) k+polyMix q (weight 1) k≠0 := by
  let D:=max p.natDegree q.natDegree
  have dp:p.natDegree≤D:=le_max_left _ _
  have dq:q.natDegree≤D:=le_max_right _ _
  obtain ⟨j,hj,sep⟩:=isolated D
  by_cases z:q=0
  · obtain hp|hh:=h
    · let i:=p.natDegree
      use 3*j^2+i
      rw [mix_spot p (by decide) dp dp hj,z]
      simp only [polyMix,Polynomial.support_zero,Finset.sum_empty,add_zero]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (weight_sq (by decide) (by omega))
    · contradiction
  · let i:=q.natDegree
    use 1*j^2+i
    rw [mix_spot q (by decide) dq dq hj]
    have z' : polyMix p (weight 3) (1*j^2+i)=0 := by
      apply sum_eq_zero
      intro u hu
      have du: u≤D := (le_natDegree_of_mem_supp u hu).trans dp
      have bad : shift u (weight 3) (1*j^2+i)=0 := by
        by_contra! nz
        unfold shift at nz
        split_ifs at nz with en
        · obtain ⟨k,he⟩:=supported nz
          simp only [one_mul] at he en
          exact sep k (by dsimp [i] at *;omega)
        · contradiction
      rw [bad,mul_zero]
    rw [z',zero_add]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr z) (weight_sq (by decide) (by omega))
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
open Filter Polynomial
noncomputable def line (p q:Polynomial ℚ) (n:ℕ) : ℝ := val p n*theta 3 n+val q n*theta 1 n
def Shape (f:Seq) (z:ℤ) (c:ℚ) := Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds (c:ℝ))
def HasLead (f:Seq) := ∃ z:ℤ, ∃ c:ℚ, c≠0 ∧ Shape f z c

lemma reflected (p:Polynomial ℚ) (D n:ℕ) (hd:p.natDegree≤D) (hn:0<n) :
    val (reflect D p) (1/n)*(n:ℝ)^D=val p n := by
  have nz:(n:ℚ)≠0 := by exact_mod_cast hn.ne'
  let _ : Invertible (n:ℚ):=invertibleOfNonzero nz
  have h:=eval₂_reflect_mul_pow (RingHom.id ℚ) (n:ℚ) D p hd
  simp only [invOf_eq_inv,eval₂_id] at h
  unfold val
  simpa only [one_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using congrArg ((↑):ℚ→ℝ) h

lemma line_lead (p q:Polynomial ℚ) (nz:p≠0 ∨ q≠0) : HasLead (line p q) := by
  let D:=max p.natDegree q.natDegree
  let P:=reflect D p
  let Q:=reflect D q
  have nz':P≠0 ∨ Q≠0 := by simpa [P,Q,reflect_eq_zero_iff] using nz
  let a:=fun j=>polyMix P (weight 3) j + polyMix Q (weight 1) j
  have h:∃ k,a k≠0:=independent P Q nz'
  let k:=Nat.find h
  have z:∀j<k,a j=0:=fun j hj=>not_ne_iff.mp (Nat.find_min h hj)
  have bound:=addBound (polyBound (weight_bound 3) P) (polyBound (weight_bound 1) Q)
  have v:=leading (a:=a) bound k z
  refine ⟨(D:ℤ)-k,a k,Nat.find_spec h,v.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have en:=ev_add (polyBound (weight_bound 3) P) (polyBound (weight_bound 1) Q) hn
  change ev a n=_ at en
  rw [polyEval (weight_bound 3) P hn,polyEval (weight_bound 1) Q hn] at en
  change ev a n=val P (1/n)*theta 3 n+val Q (1/n)*theta 1 n at en
  have r:=reflected p D n (le_max_left _ _) (by omega)
  have s:=reflected q D n (le_max_right _ _) (by omega)
  change val P _*_=val p _ at r
  change val Q _*_=val q _ at s
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [line,en,←r,←s,zpow_sub₀ np.ne',zpow_natCast,zpow_natCast]
  field_simp

structure Mob where
  a : Polynomial ℚ
  b : Polynomial ℚ
  c : Polynomial ℚ
  d : Polynomial ℚ
  reg : a*d-b*c≠0

noncomputable def quotient (M:Mob) (n:ℕ) := line M.a M.b n/line M.c M.d n
noncomputable def lower (M:Mob) (P:Polynomial ℚ) : Mob :=
  ⟨M.a-P*M.c,M.b-P*M.d,M.c,M.d,by
    convert M.reg using 1
    ring⟩
noncomputable def swap (M:Mob) : Mob :=
  ⟨M.c,M.d,M.a,M.b,by
    intro e
    apply M.reg
    linear_combination -e⟩
noncomputable def start : Mob := ⟨1,0,0,1,by simp⟩

lemma shape_sign {f:Seq} {z:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f z c) :
    (∀ᶠ n in atTop, 0<f n) ∨ (∀ᶠ n in atTop, f n<0) := by
  have nz : (c:ℝ)≠0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    filter_upwards [h.eventually_lt_const neg,eventually_ge_atTop 1] with n hn hp
    have := (div_lt_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this
  · left
    filter_upwards [h.eventually_const_lt pos,eventually_ge_atTop 1] with n hn hp
    have := (lt_div_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this

lemma shape_ne {f:Seq} (hf:HasLead f) : ∀ᶠ n in atTop,f n≠0 := by
  obtain ⟨z,c,hc,h⟩:=hf
  rcases shape_sign hc h with e|e
  · exact e.mono fun _ q=>q.ne'
  · exact e.mono fun _ q=>q.ne

lemma den_lead (M:Mob) : HasLead (line M.c M.d) := by
  apply line_lead
  by_contra! e
  exact M.reg (by simp [e.1,e.2])

lemma mob_lead (M:Mob) : HasLead (quotient M) := by
  have top: M.a≠0 ∨ M.b≠0 := by by_contra! e;exact M.reg (by simp [e.1,e.2])
  obtain ⟨u,c,hc,h⟩:=line_lead M.a M.b top
  obtain ⟨v,d,hd,k⟩:=den_lead M
  have hd':(d:ℝ)≠0 := by exact_mod_cast hd
  refine ⟨u-v,c/d,div_ne_zero hc hd,?_⟩
  unfold Shape
  rw [Rat.cast_div]
  apply (h.div k hd').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (line M.a M.b n/(n:ℝ)^u)/(line M.c M.d n/(n:ℝ)^v) = _
  rw [quotient,zpow_sub₀ (by positivity : (n:ℝ)≠0)]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma lower_eq (M:Mob) (P:Polynomial ℚ) :
    ∀ᶠ n in atTop, quotient (lower M P) n=quotient M n-val P n := by
  filter_upwards [shape_ne (den_lead M)] with n hn
  have top : line (M.a-P*M.c) (M.b-P*M.d) n =
      line M.a M.b n-val P n*line M.c M.d n := by simp [line,val];ring
  change line (M.a-P*M.c) (M.b-P*M.d) n / line M.c M.d n = _
  rw [top,quotient];field_simp
lemma quotient_start (n:ℕ) : quotient start n=value n := by simp [quotient,start,line,val,value]
lemma quotient_swap (M:Mob) (n:ℕ) : quotient (swap M) n=(quotient M n)⁻¹ := by simp [quotient,swap]
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
open Polynomial Filter
lemma small_shape {f:Seq} {z:ℤ} {c:ℚ} (h:Shape f z c) (hn:z<0) :
    Tendsto f atTop (nhds 0) := by
  have v:=h.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) hn).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hp
  change f n/(n:ℝ)^z*(n:ℝ)^z=f n
  exact div_mul_cancel₀ _ (by positivity)

lemma order_drop {f:Seq} {z u:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f u c)
    (small:Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds 0)) : u<z := by
  by_contra! ne
  rcases eq_or_lt_of_le ne with rfl|lt
  · have e:=tendsto_nhds_unique h small
    exact hc (by exact_mod_cast e)
  · have a:=small.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) (show z-u<0 by omega)).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at a
    have eq : (fun n:ℕ=>f n/(n:ℝ)^u) =ᶠ[atTop] (fun n:ℕ=>f n/(n:ℝ)^z*(n:ℝ)^(z-u)) := by
      filter_upwards [eventually_ge_atTop 1] with n hp
      rw [zpow_sub₀ (by positivity : (n:ℝ)≠0)]
      field_simp
    have e:=tendsto_nhds_unique h (a.congr' eq.symm)
    exact hc (by exact_mod_cast e)

lemma polynomial_part (f:Seq) (hyp:∀P:Polynomial ℚ,HasLead (fun n=>f n-val P n)) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>f n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<f n-val P n) ∨ (∀ᶠ n in atTop, f n-val P n<0)) := by
  have go (j:ℕ) : ∀ (P:Polynomial ℚ) (z:ℤ) (c:ℚ), z<(j:ℤ) → c≠0 →
      Shape (fun n=>f n-val P n) z c →
      ∃ Q:Polynomial ℚ, Tendsto (fun n=>f n-val Q n) atTop (nhds 0) ∧
      ((∀ᶠ n in atTop, 0<f n-val Q n) ∨ (∀ᶠ n in atTop, f n-val Q n<0)) := by
    induction j with
    | zero =>
      intro P z c hz hc hs
      exact ⟨P,small_shape hs (by omega),shape_sign hc hs⟩
    | succ j ih =>
      intro P z c hz hc hs
      by_cases hn:z<0
      · exact ⟨P,small_shape hs hn,shape_sign hc hs⟩
      let Q:=P+monomial z.toNat c
      obtain ⟨v,d,hd,he⟩:=hyp Q
      have sm : Tendsto (fun n:ℕ=>(f n-val Q n)/(n:ℝ)^z) atTop (nhds 0) := by
        have h:=hs.sub (tendsto_const_nhds (x:=(c:ℝ)))
        rw [sub_self] at h
        apply h.congr'
        filter_upwards [eventually_ge_atTop 1] with n hp
        simp only [Q,val,eval_add,eval_monomial,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
        have ez:(n:ℝ)^z=(n:ℝ)^z.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg (by omega)]
        rw [ez]
        field_simp
        ring
      have less:=order_drop hd he sm
      exact ih Q v d (by omega) hd he
  obtain ⟨z,c,hc,hs⟩:=hyp 0
  exact go (z.toNat+1) 0 z c (by omega) hc hs

lemma mob_part (M:Mob) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>quotient M n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<quotient M n-val P n) ∨ (∀ᶠ n in atTop, quotient M n-val P n<0)) := by
  apply polynomial_part
  intro P
  obtain ⟨z,c,hc,hs⟩:=mob_lead (lower M P)
  exact ⟨z,c,hc,hs.congr' ((lower_eq M P).mono fun n h=>by simp only [h])⟩

lemma digit (M:Mob) :
    ∃ (D:ℕ) (hD:0<D) (Q:Fin D→Polynomial ℚ), ∀ᶠ n in atTop,
      let q:=Q ⟨n%D,Nat.mod_lt _ hD⟩
      ((⌊quotient M n⌋:ℤ):ℚ)=q.eval (n:ℚ) ∧ Int.fract (quotient M n)≠0 ∧
      (Int.fract (quotient M n))⁻¹ = quotient (swap (lower M q)) n := by
  obtain ⟨P,he,hs⟩:=mob_part M
  obtain ⟨D,hD,per⟩:=A098151Period.period P
  let e:=fun n:ℕ=>quotient M n-val P n
  have side (r:Fin D) := A098151Period.floor_side (P.eval (r.val:ℚ)) e he hs
  choose z _ _ floor using side
  let Q:=fun r:Fin D=>P-C (P.eval (r.val:ℚ))+C (z r:ℚ)
  refine ⟨D,hD,Q,?_⟩
  have all' : ∀ᶠ n:ℕ in atTop, ∀r:Fin D,
      ⌊val P r.val+e n⌋=z r ∧ quotient (lower M (Q r)) n=quotient M n-val (Q r) n ∧
      quotient (lower M (Q r)) n≠0 :=
    eventually_all.mpr fun r=>(floor r).and ((lower_eq M (Q r)).and (shape_ne (mob_lead _)))
  filter_upwards [all'] with n hn
  let r:Fin D:=⟨n%D,Nat.mod_lt _ hD⟩
  obtain ⟨h1,h2,h3⟩:=hn r
  obtain ⟨v,hv⟩:=per r.val (n/D)
  change P.eval (((D*(n/D)+n%D):ℕ):ℚ)=_ at hv
  rw [Nat.div_add_mod] at hv
  have vr : val P n=val P r.val+v := by unfold val;exact_mod_cast hv
  have eq : quotient M n=(val P r.val+e n)+v := by dsimp [e];linarith
  have ff : ⌊quotient M n⌋=z r+v := by rw [eq,Int.floor_add_intCast,h1]
  have pq : ((⌊quotient M n⌋:ℤ):ℚ)=(Q r).eval (n:ℚ) := by
    simp only [Q,eval_add,eval_sub,eval_C,hv,ff,Int.cast_add]
    ring
  have pa : (⌊quotient M n⌋:ℝ)=val (Q r) n := by unfold val;exact_mod_cast pq
  have er : Int.fract (quotient M n)=quotient (lower M (Q r)) n := by
    rw [Int.fract,pa,h2]
  exact ⟨pq,er ▸ h3,by rw [quotient_swap,er]⟩
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
open Polynomial Filter
def residue {D:ℕ} (h:0<D) (n:ℕ) : Fin D := ⟨n%D,Nat.mod_lt _ h⟩

def Built (i:ℕ) : Prop := ∃ (D:ℕ) (hD:0<D) (M:Fin D→Mob), ∀ᶠ n in atTop,
  complete (value n) i=some (quotient (M (residue hD n)) n)

lemma advance (i:ℕ) (h:Built i) : Built (i+1) ∧
    EventualQP (fun n=>(complete (value n) i).map Int.floor) := by
  classical
  obtain ⟨D,hd,M,hit⟩:=h
  choose F hf Q dq using fun r:Fin D=>digit (M r)
  let K:=D * ∏r:Fin D, F r
  have hp:0<K := Nat.mul_pos hd (Finset.prod_pos fun r _=>hf r)
  have dd:D∣K := dvd_mul_right _ _
  have fd (r:Fin D) : F r∣K := dvd_trans (Finset.dvd_prod_of_mem F (Finset.mem_univ r)) (dvd_mul_left _ _)
  let R := fun j:ℕ => residue hd j
  let poly := fun j:ℕ => Q (R j) (residue (hf (R j)) j)
  let mx := fun j:ℕ => swap (lower (M (R j)) (poly j))
  have red (n:ℕ) : R (n%K)=R n := Fin.ext (Nat.mod_mod_of_dvd _ dd)
  have redF (n:ℕ) (r:Fin D) : residue (hf r) (n%K)=residue (hf r) n :=
    Fin.ext (Nat.mod_mod_of_dvd _ (fd r))
  have pick (n:ℕ) : poly (n%K)=poly n := by
    have same (u v:Fin D) (e:u=v) :
        Q u (residue (hf u) (n%K))=Q v (residue (hf v) n) := by
      subst v;rw [redF]
    exact same _ _ (red n)
  have good : ∀ᶠ n in atTop,
      complete (value n) (i+1)=some (quotient (mx (n%K)) n) ∧
      ∃z:ℤ,(complete (value n) i).map Int.floor=some z ∧ (z:ℚ)=(poly (n%K)).eval (n:ℚ) := by
    filter_upwards [hit,eventually_all.mpr dq] with n occ ev
    obtain ⟨fq,ne,nxt⟩:=ev (R n)
    change ((⌊quotient (M (R n)) n⌋:ℤ):ℚ)=(poly n).eval (n:ℚ) at fq
    change _=quotient (mx n) n at nxt
    change complete (value n) i=some (quotient (M (R n)) n) at occ
    have mxred : mx (n%K)=mx n := by simp only [mx,red,pick]
    rw [mxred,pick]
    exact ⟨by simp [complete,occ,ne,nxt],⌊quotient (M (R n)) n⌋,by simp [occ],fq⟩
  refine ⟨⟨K,hp,fun r=>mx r.val,good.mono fun n e=>e.1⟩,K,hp,fun r=>poly r.val,?_⟩
  exact eventually_atTop.mp (good.mono fun n e=>e.2)

lemma built (i:ℕ) : Built i := by
  induction i with
  | zero => exact ⟨1,by decide,fun _=>start,Eventually.of_forall fun n=>by simp [complete,quotient_start]⟩
  | succ i ih => exact (advance i ih).1

lemma parity_comp {f:ℕ→Option ℤ} (h:EventualQP f) (b:ℕ) : EventualQP (fun n=>f (2*n+b)) := by
  obtain ⟨D,hd,P,N,H⟩:=h
  let S:Polynomial ℚ := 2*X+C (b:ℚ)
  let r:=fun n:ℕ=>residue hd (2*n+b)
  have eq (m:ℕ) : r (m%D)=r m := by
    apply Fin.ext
    change (2*(m%D)+b)%D=(2*m+b)%D
    rw [Nat.add_mod,Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod]
  refine ⟨D,hd,fun u=>(P (r u.val)).comp S,N,?_⟩
  intro m hm
  obtain ⟨z,fz,pz⟩:=H (2*m+b) (by omega)
  refine ⟨z,fz,?_⟩
  change (z:ℚ)=((P (r (m%D))).comp S).eval (m:ℚ)
  rw [eq,eval_comp]
  simpa [S,r,residue] using pz

theorem general : General := fun i b=>parity_comp (advance i (built i)).2 b.val
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
open Finset
lemma scaled_tail (a:ℕ→ℚ) (hb:∀j,|(a j:ℝ)|≤2) (L n:ℕ) (hn:2≤n) :
    |ev a n*(n:ℝ)^L-∑j ∈ range L, (a j:ℝ)*(n:ℝ)^(L-j)|≤4 := by
  have h:=summ (a:=a) ⟨2,by norm_num,hb⟩ hn
  have e:=h.sum_add_tsum_nat_add L
  let b:=fun j:ℕ=>a (j+L)
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tail : (∑'j:ℕ,(a (j+L):ℝ)*(1/(n:ℝ))^(j+L)) =
      ev b n*(1/(n:ℝ))^L := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [tail] at e
  change _=ev a n at e
  have pre : (∑j ∈ range L,(a j:ℝ)*(1/(n:ℝ))^j)*(n:ℝ)^L=
      ∑j ∈ range L,(a j:ℝ)*(n:ℝ)^(L-j) := by
    rw [sum_mul]
    apply sum_congr rfl;intro j hj
    have p:(n:ℝ)^L=(n:ℝ)^(L-j)*(n:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
    rw [p,div_pow,one_pow]
    field_simp
  rw [←e,add_mul,pre,add_sub_cancel_left,div_pow,one_pow]
  have t:=evTail (a:=b) (by norm_num : (0:ℝ)≤2) (fun j=>hb (j+L)) hn
  rw [show ev b n*(1/(n:ℝ)^L)*(n:ℝ)^L=ev b n by field_simp]
  linarith only [t]

def p1 (x:ℝ):ℝ:=x^22-2*x^21+2*x^18-2*x^13+2*x^6
def p3 (x:ℝ):ℝ:=x^22-2*x^19+2*x^10

lemma tBounds (n:ℕ) (h:2≤n) : |theta 1 n*(n:ℝ)^22-p1 n|≤4 ∧ |theta 3 n*(n:ℝ)^22-p3 n|≤4 := by
  have wb (d j:ℕ) : |(weight d j:ℝ)|≤2 := by
    simp only [weight];split_ifs <;> push_cast <;> simp [abs_mul,abs_pow]
  constructor
  · have e:=scaled_tail (weight 1) (wb 1) 22 n h
    change |ev (weight _) n * (n:ℝ)^22 - _| ≤ 4
    convert e using 2
    norm_num [p1,Finset.sum_range_succ,weight]
    ring
  · have e:=scaled_tail (weight 3) (wb 3) 22 n h
    change |ev (weight _) n * (n:ℝ)^22 - _| ≤ 4
    convert e using 2
    norm_num [p3,Finset.sum_range_succ,weight]
    ring
end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151

noncomputable def w0 (_ y z:ℝ):ℝ := (1)*z + (-1)*y
lemma w0_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w0 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(1:ℝ)*(1) := by
    rw [show (1:ℝ)*(1)=1 by ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.1)
  have b1 : 0≤(-1:ℝ)*(-1) := by
    rw [show (-1:ℝ)*(-1)=1 by ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.2)
  have B : (1)*(p3 x-4*(1))+(-1)*(p1 x-4*(-1))=(((((((((((((((((((((2*t+168)*t+6718)*t+170086)*t+3058704)*t+41545824)*t+442441728)*t+3784882176)*t+26432028674)*t+152300781672)*t+728749574592)*t+2904628170498)*t+9643432973904)*t+26586173160864)*t+60469663939584)*t+112266609140734)*t+167404035760080)*t+195676939107872)*t+172718418556416)*t+108259605864960)*t+42950114398208)*t+8109034561528) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<(((((((((((((((((((((2*t+168)*t+6718)*t+170086)*t+3058704)*t+41545824)*t+442441728)*t+3784882176)*t+26432028674)*t+152300781672)*t+728749574592)*t+2904628170498)*t+9643432973904)*t+26586173160864)*t+60469663939584)*t+112266609140734)*t+167404035760080)*t+195676939107872)*t+172718418556416)*t+108259605864960)*t+42950114398208)*t+8109034561528) := by positivity
  unfold w0
  linarith only [B,e0,e1,pos]

noncomputable def w1 (x y z:ℝ):ℝ := (1 - x/2)*z + (x/2)*y
lemma w1_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w1 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(-1:ℝ)*(1 - x/2) := by
    rw [show (-1:ℝ)*(1 - x/2)=(1/2*t+1) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.2)
  have b1 : 0≤(1:ℝ)*(x/2) := by
    rw [show (1:ℝ)*(x/2)=(1/2*t+2) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.1)
  have B : (1 - x/2)*(p3 x-4*(-1))+(x/2)*(p1 x-4*(1))=((((((((((((((((((((1*t+79)*t+2964)*t+70224)*t+1178304)*t+14883840)*t+146853887)*t+1158954952)*t+7430011472)*t+39076340991)*t+169514112726)*t+607607895264)*t+1796399705184)*t+4356852478465)*t+8583563406364)*t+13525399568720)*t+16646239930560)*t+15421693960960)*t+10117407724544)*t+4190942294012)*t+824363204596) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<((((((((((((((((((((1*t+79)*t+2964)*t+70224)*t+1178304)*t+14883840)*t+146853887)*t+1158954952)*t+7430011472)*t+39076340991)*t+169514112726)*t+607607895264)*t+1796399705184)*t+4356852478465)*t+8583563406364)*t+13525399568720)*t+16646239930560)*t+15421693960960)*t+10117407724544)*t+4190942294012)*t+824363204596) := by positivity
  unfold w1
  linarith only [B,e0,e1,pos]

noncomputable def w2 (x y z:ℝ):ℝ := (x^2 - 3*x/2)*z + (-x^2 - x/2 - 1)*y
lemma w2_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w2 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(1:ℝ)*(x^2 - 3*x/2) := by
    rw [show (1:ℝ)*(x^2 - 3*x/2)=((1*t+13/2)*t+10) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.1)
  have b1 : 0≤(-1:ℝ)*(-x^2 - x/2 - 1) := by
    rw [show (-1:ℝ)*(-x^2 - x/2 - 1)=((1*t+17/2)*t+19) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.2)
  have B : (x^2 - 3*x/2)*(p3 x-4*(1))+(-x^2 - x/2 - 1)*(p1 x-4*(-1))=((((((((((((((((((((1*t+79)*t+2962)*t+70080)*t+1173408)*t+14779394)*t+145287289)*t+1141411162)*t+7277996442)*t+38034280221)*t+163785365436)*t+582162506160)*t+1704870857278)*t+4090864820671)*t+7963739346018)*t+12382959780480)*t+15017391810912)*t+13688357458688)*t+8821051756024)*t+3582907342788)*t+689765719948) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<((((((((((((((((((((1*t+79)*t+2962)*t+70080)*t+1173408)*t+14779394)*t+145287289)*t+1141411162)*t+7277996442)*t+38034280221)*t+163785365436)*t+582162506160)*t+1704870857278)*t+4090864820671)*t+7963739346018)*t+12382959780480)*t+15017391810912)*t+13688357458688)*t+8821051756024)*t+3582907342788)*t+689765719948) := by positivity
  unfold w2
  linarith only [B,e0,e1,pos]

noncomputable def w3 (x y z:ℝ):ℝ := (-x^2 + x + 1)*z + (x^2 + x + 1)*y
lemma w3_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w3 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(-1:ℝ)*(-x^2 + x + 1) := by
    rw [show (-1:ℝ)*(-x^2 + x + 1)=((1*t+7)*t+11) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.2)
  have b1 : 0≤(1:ℝ)*(x^2 + x + 1) := by
    rw [show (1:ℝ)*(x^2 + x + 1)=((1*t+9)*t+21) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.1)
  have B : (-x^2 + x + 1)*(p3 x-4*(-1))+(x^2 + x + 1)*(p1 x-4*(1))=((((((((((((((((((2*t+144)*t+4896)*t+104446)*t+1566598)*t+17543790)*t+152015030)*t+1042060770)*t+5728747290)*t+25445389104)*t+91528847906)*t+265987657794)*t+619824060346)*t+1142439788240)*t+1628848119648)*t+1733336502272)*t+1296355968504)*t+608034951104)*t+134597484416) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<((((((((((((((((((2*t+144)*t+4896)*t+104446)*t+1566598)*t+17543790)*t+152015030)*t+1042060770)*t+5728747290)*t+25445389104)*t+91528847906)*t+265987657794)*t+619824060346)*t+1142439788240)*t+1628848119648)*t+1733336502272)*t+1296355968504)*t+608034951104)*t+134597484416) := by positivity
  unfold w3
  linarith only [B,e0,e1,pos]

noncomputable def w4 (x y z:ℝ):ℝ := (x^4/2 - x^3 + 1)*z + (-x^4/2 + x)*y
lemma w4_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w4 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(1:ℝ)*(x^4/2 - x^3 + 1) := by
    rw [show (1:ℝ)*(x^4/2 - x^3 + 1)=((((1/2*t+7)*t+36)*t+80)*t+65) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.1)
  have b1 : 0≤(-1:ℝ)*(-x^4/2 + x) := by
    rw [show (-1:ℝ)*(-x^4/2 + x)=((((1/2*t+8)*t+48)*t+127)*t+124) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.2)
  have B : (x^4/2 - x^3 + 1)*(p3 x-4*(1))+(-x^4/2 + x)*(p1 x-4*(-1))=(((((((((((((((((1*t+68)*t+2176)*t+43519)*t+609222)*t+6334952)*t+50666304)*t+318343169)*t+1590764072)*t+6357785296)*t+20322426370)*t+51655725624)*t+103124169376)*t+158295470460)*t+180411581892)*t+143850841776)*t+71641390276)*t+16778296588) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<(((((((((((((((((1*t+68)*t+2176)*t+43519)*t+609222)*t+6334952)*t+50666304)*t+318343169)*t+1590764072)*t+6357785296)*t+20322426370)*t+51655725624)*t+103124169376)*t+158295470460)*t+180411581892)*t+143850841776)*t+71641390276)*t+16778296588) := by positivity
  unfold w4
  linarith only [B,e0,e1,pos]

noncomputable def w5 (x y z:ℝ):ℝ := (-x^5 + 2*x^4 - x^2 - x + 1)*z + (x^5 - x^2 + x + 1)*y
lemma w5_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w5 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(-1:ℝ)*(-x^5 + 2*x^4 - x^2 - x + 1) := by
    rw [show (-1:ℝ)*(-x^5 + 2*x^4 - x^2 - x + 1)=(((((1*t+18)*t+128)*t+449)*t+777)*t+531) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.2)
  have b1 : 0≤(1:ℝ)*(x^5 - x^2 + x + 1) := by
    rw [show (1:ℝ)*(x^5 - x^2 + x + 1)=(((((1*t+20)*t+160)*t+639)*t+1273)*t+1013) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.1)
  have B : (-x^5 + 2*x^4 - x^2 - x + 1)*(p3 x-4*(-1))+(x^5 - x^2 + x + 1)*(p1 x-4*(1))=((((((((((((((2*t+110)*t+2806)*t+44000)*t+473794)*t+3705936)*t+21712798)*t+96795586)*t+329916602)*t+855492296)*t+1661191880)*t+2342161280)*t+2266445056)*t+1347219448)*t+371099616) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<((((((((((((((2*t+110)*t+2806)*t+44000)*t+473794)*t+3705936)*t+21712798)*t+96795586)*t+329916602)*t+855492296)*t+1661191880)*t+2342161280)*t+2266445056)*t+1347219448)*t+371099616) := by positivity
  unfold w5
  linarith only [B,e0,e1,pos]

noncomputable def w6 (x y z:ℝ):ℝ := (x^8/2 - x^7/2 - x^5/2 - x^4/2 + 3*x^2/2)*z + (-x^8/2 - x^7/2 - x^6 - x^5/2 - x^4/2 - x^2/2 - x - 1)*y
lemma w6_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w6 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(1:ℝ)*(x^8/2 - x^7/2 - x^5/2 - x^4/2 + 3*x^2/2) := by
    rw [show (1:ℝ)*(x^8/2 - x^7/2 - x^5/2 - x^4/2 + 3*x^2/2)=((((((((1/2*t+31/2)*t+210)*t+3247/2)*t+15659/2)*t+24104)*t+92451/2)*t+50444)*t+23960) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.1)
  have b1 : 0≤(-1:ℝ)*(-x^8/2 - x^7/2 - x^6 - x^5/2 - x^4/2 - x^2/2 - x - 1) := by
    rw [show (-1:ℝ)*(-x^8/2 - x^7/2 - x^6 - x^5/2 - x^4/2 - x^2/2 - x - 1)=((((((((1/2*t+33/2)*t+239)*t+3969/2)*t+20661/2)*t+34520)*t+144609/2)*t+86789)*t+45709) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.2)
  have B : (x^8/2 - x^7/2 - x^5/2 - x^4/2 + 3*x^2/2)*(p3 x-4*(1))+(-x^8/2 - x^7/2 - x^6 - x^5/2 - x^4/2 - x^2/2 - x - 1)*(p1 x-4*(-1))=(((((((((((((1*t+53)*t+1295)*t+19315)*t+196200)*t+1433323)*t+7747422)*t+31370498)*t+95151824)*t+213510880)*t+344472576)*t+378355192)*t+253530044)*t+78258028) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<(((((((((((((1*t+53)*t+1295)*t+19315)*t+196200)*t+1433323)*t+7747422)*t+31370498)*t+95151824)*t+213510880)*t+344472576)*t+378355192)*t+253530044)*t+78258028) := by positivity
  unfold w6
  linarith only [B,e0,e1,pos]

noncomputable def w7 (x y z:ℝ):ℝ := (-x^8/2 + x^7/2 - x^5/2 + 5*x^4/2 - 5*x^2/2 - x + 1)*z + (x^8/2 + x^7/2 + x^6 + 3*x^5/2 + x^4/2 - x^2/2 + 2*x + 2)*y
lemma w7_pos (x y z:ℝ) (hx:4≤x) (hy:|y-p1 x|≤4) (hz:|z-p3 x|≤4) : 0<w7 x y z := by
  let t:=x-4
  have ht:0≤t := by dsimp [t];linarith
  have ex:x=t+4 := by dsimp [t];ring
  rw [abs_le] at hy hz
  have b0 : 0≤(-1:ℝ)*(-x^8/2 + x^7/2 - x^5/2 + 5*x^4/2 - 5*x^2/2 - x + 1) := by
    rw [show (-1:ℝ)*(-x^8/2 + x^7/2 - x^5/2 + 5*x^4/2 - 5*x^2/2 - x + 1)=((((((((1/2*t+31/2)*t+210)*t+3249/2)*t+15695/2)*t+24232)*t+93349/2)*t+51221)*t+24491) by rw [ex];ring]
    positivity
  have e0:=mul_nonneg b0 (sub_nonneg.mpr hz.2)
  have b1 : 0≤(1:ℝ)*(x^8/2 + x^7/2 + x^6 + 3*x^5/2 + x^4/2 - x^2/2 + 2*x + 2) := by
    rw [show (1:ℝ)*(x^8/2 + x^7/2 + x^6 + 3*x^5/2 + x^4/2 - x^2/2 + 2*x + 2)=((((((((1/2*t+33/2)*t+239)*t+3971/2)*t+20701/2)*t+34680)*t+145887/2)*t+88062)*t+46722) by rw [ex];ring]
    positivity
  have e1:=mul_nonneg b1 (sub_nonneg.mpr hy.1)
  have B : (-x^8/2 + x^7/2 - x^5/2 + 5*x^4/2 - 5*x^2/2 - x + 1)*(p3 x-4*(-1))+(x^8/2 + x^7/2 + x^6 + 3*x^5/2 + x^4/2 - x^2/2 + 2*x + 2)*(p1 x-4*(1))=((((((((((((((2*t+109)*t+2753)*t+42705)*t+454479)*t+3509736)*t+20279467)*t+89047908)*t+298542512)*t+760311608)*t+1447535720)*t+1997219712)*t+1887141624)*t+1092591540)*t+292284236) := by
    rw [ex]; unfold p3 p1;ring
  have pos:0<((((((((((((((2*t+109)*t+2753)*t+42705)*t+454479)*t+3509736)*t+20279467)*t+89047908)*t+298542512)*t+760311608)*t+1447535720)*t+1997219712)*t+1887141624)*t+1092591540)*t+292284236) := by positivity
  unfold w7
  linarith only [B,e0,e1,pos]

end OMA.S_oeis_a098151

namespace OMA.S_oeis_a098151
lemma digit_step (f:ℝ) (i:ℕ) (a:ℤ) (U V R:ℝ)
    (h:complete f i=some (U/V)) (vp:0<V) (rp:0<R) (rv:R<V) (e:U=(a:ℝ)*V+R) :
    (complete f i).map Int.floor=some a ∧ complete f (i+1)=some (V/R) := by
  have q:U/V=(a:ℝ)+R/V := by rw [e];field_simp
  have qpos:0<R/V:=div_pos rp vp
  have qlt:R/V<1:=(div_lt_one vp).mpr rv
  have d:⌊U/V⌋=a := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have frac:Int.fract (U/V)=R/V := by rw [Int.fract,d,q];ring
  simp [complete,h,d,frac,qpos.ne']

lemma path (m:ℕ) (hm:2≤ m) :
    (complete (value (2*m)) 4).map Int.floor=some ((2*(m:ℤ)+1)*(m-1)) ∧
    (complete (value (2*m)) 6).map Int.floor=some ((2*(m:ℤ)+1)*(2*m^2+1)) := by
  let x:ℝ:=2*m
  let y:ℝ:=theta 1 (2*m)*x^22
  let z:ℝ:=theta 3 (2*m)*x^22
  let f:=value (2*m)
  have hx:4≤x := by dsimp [x];exact_mod_cast (show 4≤2*m by omega)
  have h:=tBounds (2*m) (by omega)
  push_cast at h
  change |y-p1 x|≤4 ∧ |z-p3 x|≤4 at h
  have start:complete f 0=some (z/y) := by
    change some (theta 3 (2*m)/theta 1 (2*m))=_
    dsimp [y,z];rw [mul_div_mul_right _ _ (by positivity : x^22≠0)]
  have xp:0<x := by linarith
  let v0:=w0 x y z
  have p0:0<v0:=w0_pos _ _ _ hx h.1 h.2
  let v1:=w1 x y z
  have p1:0<v1:=w1_pos _ _ _ hx h.1 h.2
  let v2:=w2 x y z
  have p2:0<v2:=w2_pos _ _ _ hx h.1 h.2
  let v3:=w3 x y z
  have p3:0<v3:=w3_pos _ _ _ hx h.1 h.2
  let v4:=w4 x y z
  have p4:0<v4:=w4_pos _ _ _ hx h.1 h.2
  let v5:=w5 x y z
  have p5:0<v5:=w5_pos _ _ _ hx h.1 h.2
  let v6:=w6 x y z
  have p6:0<v6:=w6_pos _ _ _ hx h.1 h.2
  let v7:=w7 x y z
  have p7:0<v7:=w7_pos _ _ _ hx h.1 h.2
  have a0 : z=((1:ℤ):ℝ)*y+v0 := by
    dsimp only [v0, w0,x];push_cast;ring
  have a1 : y=((((m:ℤ)-1):ℤ):ℝ)*v0+v1 := by
    dsimp only [v0, w0, v1, w1,x];push_cast;ring
  have a2 : v0=(((4*(m:ℤ)+1):ℤ):ℝ)*v1+v2 := by
    dsimp only [v0, w0, v1, w1, v2, w2,x];push_cast;ring
  have a3 : v1=((1:ℤ):ℝ)*v2+v3 := by
    dsimp only [v1, w1, v2, w2, v3, w3,x];push_cast;ring
  have a4 : v2=((((2*(m:ℤ)+1)*(m-1)):ℤ):ℝ)*v3+v4 := by
    dsimp only [v2, w2, v3, w3, v4, w4,x];push_cast;ring
  have a5 : v3=(((4*(m:ℤ)):ℤ):ℝ)*v4+v5 := by
    dsimp only [v3, w3, v4, w4, v5, w5,x];push_cast;ring
  have a6 : v4=((((2*(m:ℤ)+1)*(2*m^2+1)):ℤ):ℝ)*v5+v6 := by
    dsimp only [v4, w4, v5, w5, v6, w6,x];push_cast;ring
  have l0:v0<y := by
    have L:(1:ℝ)≤((((m:ℤ)-1):ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤((m:ℤ)-1) by omega)
    nlinarith only [a1,p1,mul_le_mul_of_nonneg_right L p0.le]
  have l1:v1<v0 := by
    have L:(1:ℝ)≤(((4*(m:ℤ)+1):ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤(4*(m:ℤ)+1) by omega)
    nlinarith only [a2,p2,mul_le_mul_of_nonneg_right L p1.le]
  have l2:v2<v1 := by
    have L:(1:ℝ)≤((1:ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤1 by omega)
    nlinarith only [a3,p3,mul_le_mul_of_nonneg_right L p2.le]
  have l3:v3<v2 := by
    have L:(1:ℝ)≤((((2*(m:ℤ)+1)*(m-1)):ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤((2*(m:ℤ)+1)*(m-1)) by nlinarith [show (2:ℤ)≤ m by exact_mod_cast hm, sq_nonneg ((m:ℤ)-2), mul_nonneg (show (0:ℤ)≤ m by positivity) (sq_nonneg ((m:ℤ)-1))])
    nlinarith only [a4,p4,mul_le_mul_of_nonneg_right L p3.le]
  have l4:v4<v3 := by
    have L:(1:ℝ)≤(((4*(m:ℤ)):ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤(4*(m:ℤ)) by omega)
    nlinarith only [a5,p5,mul_le_mul_of_nonneg_right L p4.le]
  have l5:v5<v4 := by
    have L:(1:ℝ)≤((((2*(m:ℤ)+1)*(2*m^2+1)):ℤ):ℝ) := by exact_mod_cast (show (1:ℤ)≤((2*(m:ℤ)+1)*(2*m^2+1)) by nlinarith [show (2:ℤ)≤ m by exact_mod_cast hm, sq_nonneg ((m:ℤ)-2), mul_nonneg (show (0:ℤ)≤ m by positivity) (sq_nonneg ((m:ℤ)-1))])
    nlinarith only [a6,p6,mul_le_mul_of_nonneg_right L p5.le]
  have l6:v6<v5 := by have e:v7=v5-v6 := by dsimp [v7,v5,v6,w7,w5,w6];ring
                      linarith only [e,p7]
  have py:0<y:=p0.trans l0
  have h0:=digit_step f 0 1 z y v0 start py p0 l0 a0
  have h1:=digit_step f 1 ((m:ℤ)-1) y v0 v1 h0.2 p0 p1 l1 a1
  have h2:=digit_step f 2 (4*(m:ℤ)+1) v0 v1 v2 h1.2 p1 p2 l2 a2
  have h3:=digit_step f 3 1 v1 v2 v3 h2.2 p2 p3 l3 a3
  have h4:=digit_step f 4 ((2*(m:ℤ)+1)*(m-1)) v2 v3 v4 h3.2 p3 p4 l4 a4
  have h5:=digit_step f 5 (4*(m:ℤ)) v3 v4 v5 h4.2 p4 p5 l5 a5
  have h6:=digit_step f 6 ((2*(m:ℤ)+1)*(2*m^2+1)) v4 v5 v6 h5.2 p5 p6 l6 a6
  exact ⟨h4.1,h6.1⟩
end OMA.S_oeis_a098151

theorem OMA.solution : type_of% @OMA.S_oeis_a098151.main :=
  ⟨OMA.S_oeis_a098151.general, OMA.S_oeis_a098151.path⟩
