import OMAReductions.R_Erdos1100_erdos_1100_variants_normal_order_R1
import Mathlib
/-! Proof of Erdos1100.erdos_1100.variants.normal_order.R1.H1. -/namespace Erdos1100H1Proof
private abbrev mL:=@mul_le_mul_of_nonneg_left
private abbrev mR:=@mul_le_mul_of_nonneg_right
private abbrev dL:=@div_le_div_of_nonneg_left
private abbrev dR:=@div_le_div_of_nonneg_right
private abbrev pL:=@pow_le_pow_left₀
private noncomputable abbrev vM:=ArithmeticFunction.vonMangoldt
private abbrev pM:=@Nat.prime_of_mem_primeFactors
private abbrev nP:=@Nat.pos_of_ne_zero
private abbrev nL:=Nat.primesLE
private abbrev eP:=Real.exp_pos
private abbrev lL:=@Real.log_le_log
private abbrev aE:=Real.add_one_le_exp
section P1
open Real Finset Filter
open scoped BigOperators
lemma qR (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))≤1:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 ·
  have ho:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1:ℝ)/((n:ℝ)*((n:ℝ)-1))=1-1/(m:ℝ):=by
   intro m hm
   induction m,hm using Nat.le_induction with
   | base=>simp
   | succ j hj ihj =>
    have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
    rw[hs,sum_insert hnm,ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:(j:ℝ)+1≠0:=by positivity
    push_cast;field_simp[hj0,hj1];ring
  rw[ho N (by omega)]
  have:(0:ℝ)≤1/(N:ℝ):=by positivity
  linarith
lemma vF (N:ℕ) :
  ∑ n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1:=by
 refine le_trans (sum_le_sum fun n hn=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
 apply one_div_le_one_div_of_le (by nlinarith);nlinarith
lemma ja (N:ℕ) :
  ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))≤8:=by
 rcases Nat.lt_or_ge N 2 with hN | hN
 ·
  have:Icc 2 N = ∅:=Icc_eq_empty (by omega)
  simp[this]
 have h1:∀ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1)) ≤ 8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by
  intro n hn;have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
  have hG:(0:ℝ)<(n:ℝ)-1:=by linarith
  have ho:(0:ℝ)<(n:ℝ):=by linarith
  have hW:log (n:ℝ)≤2*sqrt (n:ℝ):=(by have h:=log_le_rpow_div ho.le (show (0:ℝ)<1/2 by norm_num);rw[← sqrt_eq_rpow] at h;linarith);have hs1:0< sqrt (n:ℝ):=sqrt_pos.mpr ho;have hs2:0< sqrt ((n:ℝ)-1):=sqrt_pos.mpr hG;have hV:sqrt (n:ℝ)*sqrt (n:ℝ)=n:=mul_self_sqrt ho.le;have hX:sqrt ((n:ℝ)-1)*sqrt ((n:ℝ)-1)=(n:ℝ)-1:=
   mul_self_sqrt hG.le
  have hH:0< sqrt (n:ℝ)+sqrt ((n:ℝ)-1):=by linarith
  have hK:1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ) =1/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
   have h00:(sqrt (n:ℝ)-sqrt ((n:ℝ)-1)) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))=1:=(by nlinarith[hV,hX]);field_simp[hs1.ne',hs2.ne',hH.ne'];linarith
  rw[hK,mul_one_div];have hO:0< sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)):=by positivity
  have hZ:sqrt ((n:ℝ)-1)≤ sqrt (n:ℝ):=
   sqrt_le_sqrt (by linarith)
  calc log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
      ≤ (2*sqrt (n:ℝ))/((n:ℝ)*((n:ℝ)-1)):=
        dR hW (by nlinarith)
    _≤8/(sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))):=by
        rw[div_le_div_iff₀ (by nlinarith) hO];have hA:sqrt ((n:ℝ)-1)*sqrt (n:ℝ)≤ n:=by nlinarith[hV]
        have hB:sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1))≤2*n:=(by nlinarith[hV]);have hC:sqrt ((n:ℝ)-1)*sqrt (n:ℝ) *(sqrt (n:ℝ)*(sqrt (n:ℝ)+sqrt ((n:ℝ)-1)))≤2*n*n:=by
          have:=mul_le_mul hA hB (by positivity) (by positivity)
          nlinarith
        have hD:(n:ℝ)≤2*((n:ℝ)-1):=by linarith
        nlinarith
 have hY:∀ m:ℕ,1≤ m → ∑ n∈Icc 2 m,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)) =1-1/sqrt (m:ℝ):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);have hnm:j+1∉Icc 2 j:=by simp
   rw[hs,sum_insert hnm,ihj];push_cast;ring
 calc ∑ n∈Icc 2 N,log (n:ℝ)/((n:ℝ)*((n:ℝ)-1))
     ≤ ∑ n∈Icc 2 N,8*(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=
       sum_le_sum h1
   _=8 * ∑ n∈Icc 2 N,(1/sqrt ((n:ℝ)-1)-1/sqrt (n:ℝ)):=by rw[← mul_sum]
   _=8*(1-1/sqrt (N:ℝ)):=by rw[hY N (by omega)]
   _≤8:=by
       have:(0:ℝ)≤1/sqrt (N:ℝ):=by positivity
       linarith
lemma qO (N:ℕ) :
  log (N.factorial:ℝ) =∑ p∈nL N,((N.factorial.factorization p:ℕ):ℝ)*log (p:ℝ):=by
 rw[log_nat_eq_sum_factorization];apply Finsupp.sum_of_support_subset
 ·
  intro p hp
  rw[Nat.support_factorization,Nat.mem_primeFactors] at hp;rw[Nat.mem_primesLE];exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1,hp.1⟩
 ·
  intro p _
  simp
lemma vg (N:ℕ):log (N.factorial:ℝ)≤(N:ℝ)*log (N:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 rw[← log_pow];apply lL (by exact_mod_cast Nat.factorial_pos N);exact_mod_cast Nat.factorial_le_pow N
lemma vf (N:ℕ):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤ log (N.factorial:ℝ):=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 have h:=pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N;have hf:(0:ℝ)<(N.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos N
 have hNp:(0:ℝ)<(N:ℝ)^N:=by positivity
 have h2:=lL (by positivity) h;rw[log_exp,log_div hNp.ne' hf.ne',log_pow] at h2;linarith
lemma j8 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  (N:ℝ)/(p:ℝ)-1≤((N.factorial.factorization p:ℕ):ℝ):=by
 have ho:N/p≤ N.factorial.factorization p:=by
  rcases lt_or_ge N p with h | h
  · simp[Nat.div_eq_of_lt h]
  rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];have h1:1∈Ico 1 (Nat.log p N+1):=by
   simp only[mem_Ico,le_refl,true_and]
   have:=Nat.log_pos hp.one_lt h
   omega
  simpa using single_le_sum (f:=fun i=>N/p^i) (fun _ _=>Nat.zero_le _) h1
 have hlt:N<(N/p)*p+p:=Nat.lt_div_mul_add hp.pos;have hpR:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have hG:(N:ℝ)<((N/p:ℕ):ℝ)*(p:ℝ)+(p:ℝ):=by exact_mod_cast hlt
 have h1:(N:ℝ)/(p:ℝ)-1≤((N/p:ℕ):ℝ):=(by rw[div_sub_one hpR.ne',div_le_iff₀ hpR];linarith);exact h1.trans (by exact_mod_cast ho)
lemma j4 {p:ℕ} (hp:p.Prime) (N:ℕ) :
  ((N.factorial.factorization p:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
 rw[Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))];set L:=Nat.log p N;have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp.two_le
 have hV:((∑ i∈Ico 1 (L+1),N/p^i:ℕ):ℝ) ≤ ∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i:=by
  rw[Nat.cast_sum];apply sum_le_sum;intro i _;have hK:(0:ℝ)<(p:ℝ)^i:=by positivity
  rw[le_div_iff₀ hK];exact_mod_cast Nat.div_mul_le_self N (p^i)
 have hW:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i ≤ (N:ℝ)/((p:ℝ)-1):=by
  have hG:∑ i∈Ico 1 (L+1),(N:ℝ)/(p:ℝ)^i =((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k:=by
   rw[mul_sum];refine sum_bij (fun i _=>i-1) ?_ ?_ ?_ ?_
   · intro i hi;simp only[mem_Ico] at hi;simp only[mem_range];omega
   · intro i₁ hi₁ i₂ hi₂ h;simp only[mem_Ico] at hi₁ hi₂;omega
   ·
    intro k hk;simp only[mem_range] at hk
    exact ⟨k+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro i hi
    simp only[mem_Ico] at hi;obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩;simp only[Nat.add_sub_cancel,pow_succ',inv_pow,div_eq_mul_inv];ring
  rw[hG];have ho:(p:ℝ)⁻¹ < 1:=by rw[inv_lt_one_iff₀];right;linarith
  have hgs:∑ k∈range L,((p:ℝ)⁻¹)^k≤(1-(p:ℝ)⁻¹)⁻¹:=by
   rw[geom_sum_eq ho.ne];have hO:0<1-(p:ℝ)⁻¹:=by linarith
   rw[div_eq_mul_inv,show ((p:ℝ)⁻¹ - 1)⁻¹ = -(1-(p:ℝ)⁻¹)⁻¹ by
    rw[show (p:ℝ)⁻¹ - 1=-(1-(p:ℝ)⁻¹) by ring,inv_neg]]
   have hH:0≤((p:ℝ)⁻¹)^L:=by positivity
   have:(1-((p:ℝ)⁻¹)^L)*(1-(p:ℝ)⁻¹)⁻¹≤1*(1-(p:ℝ)⁻¹)⁻¹:=
    mR (by linarith) (inv_nonneg.mpr hO.le)
   linarith
  calc ((N:ℝ)/(p:ℝ)) * ∑ k∈range L,((p:ℝ)⁻¹)^k
      ≤ ((N:ℝ)/(p:ℝ))*(1-(p:ℝ)⁻¹)⁻¹:=
        mL hgs (by positivity)
    _=(N:ℝ)/((p:ℝ)-1):=by
        have hp0:(p:ℝ)≠0:=by linarith
        have hp1:(p:ℝ)-1≠0:=by linarith
        field_simp[hp0,hp1]
 have heq:(N:ℝ)/((p:ℝ)-1)=(N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)):=by
  have hp0:(p:ℝ)≠0:=by linarith
  have hp1:(p:ℝ)-1≠0:=by linarith
  field_simp[hp0,hp1];ring
 linarith
lemma jZ (N:ℕ) (hN:1≤ N) :
  |∑ p∈nL N,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤9:=by
 have hG:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 have hH:∑ p∈nL N,log (p:ℝ)/(p:ℝ)≤ log (N:ℝ)+log 4:=by
  have hK:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) ≤ log (N.factorial:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);rw[mul_comm];exact mR (j8 hpp N) hl);have ho:∑ p∈nL N,log (p:ℝ)*((N:ℝ)/(p:ℝ)-1) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ)-Chebyshev.theta (N:ℝ):=(by rw[Chebyshev.theta_eq_sum_primesLE_log,mul_sum,← sum_sub_distrib];apply sum_congr rfl;intro p _;ring);have hth:Chebyshev.theta (N:ℝ)≤ log 4*(N:ℝ):=
   Chebyshev.theta_le_log4_mul_x hG.le
  have hO:=vg N;nlinarith
 have hV:log (N:ℝ)-9≤∑ p∈nL N,log (p:ℝ)/(p:ℝ):=by
  have hK:log (N.factorial:ℝ) ≤ ∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ):=(by rw[qO];apply sum_le_sum;intro p hp;have hpp:=(Nat.mem_primesLE.mp hp).2;have hl:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);exact mR (j4 hpp N) hl);have ho:∑ p∈nL N,((N:ℝ)/(p:ℝ)+(N:ℝ)/((p:ℝ)*((p:ℝ)-1)))*log (p:ℝ) =(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/(p:ℝ) +(N:ℝ) * ∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)):=(by rw[mul_sum,mul_sum,← sum_add_distrib];apply sum_congr rfl;intro p _;ring);have hW:nL N⊆Icc 2 N:=(by intro p hp;have ⟨hle,hpp⟩:=Nat.mem_primesLE.mp hp;exact mem_Icc.mpr ⟨hpp.two_le,hle⟩);have hY:∑ p∈nL N,log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))≤8:=by
   refine le_trans (sum_le_sum_of_subset_of_nonneg hW fun n hn _=>?_) (ja N);have hn2:(2:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Icc.mp hn).1
   apply div_nonneg (log_nonneg (by linarith)) (by nlinarith)
  have hO:=vf N;nlinarith
 have hX:log 4≤9:=by
  have h4:(4:ℝ)≤ exp 9:=(by have:=aE (9:ℝ);linarith)
  have:=lL (by norm_num) h4
  rwa[log_exp] at this
 rw[abs_le];constructor <;> linarith
lemma vA (f g:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))*g n =f b*g b-f a*g a + ∑ n∈Ico a b,f n*(g n-g (n+1)):=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);have hG:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),hG,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma v0 (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ioc a b,(f n-f (n-1))=f b-f a:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ioc a (k+1)=insert (k+1) (Ioc a k):=(by ext x;simp only[mem_Ioc,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];simp only[Nat.add_sub_cancel];ring
lemma vw (f:ℕ→ ℝ) {a b:ℕ} (hab:a≤ b) :
  ∑ n∈Ico a b,(f n-f (n+1))=f a-f b:=by
 induction b,hab using Nat.le_induction with
 | base=>simp
 | succ k hk ihk =>
  have ho:Ico a (k+1)=insert k (Ico a k):=(by ext x;simp only[mem_Ico,mem_insert];omega);rw[ho,sum_insert (by simp),ihk];ring
lemma zf {a b:ℕ} (ha:2≤ a) (hab:a≤ b) :
  |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
   log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ):=by
 let M:ℕ→ ℝ:=fun n=>∑ p∈nL n,log (p:ℝ)/(p:ℝ);let E:ℕ→ ℝ:=fun n=>M n-log (n:ℝ);have hE:∀ n,1≤ n→|E n|≤9:=fun n hn=>jZ n hn;have h07:∀ n:ℕ,2≤ n → M n-M (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ) else 0:=by
  intro n hn;have h08:nL n=if n.Prime then insert n (nL (n-1)) else nL (n-1):=by
   ext p
   by_cases hnp:n.Prime
   ·
    simp only[if_pos hnp,mem_insert,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     rcases eq_or_lt_of_le hle with rfl | hlt
     · exact Or.inl rfl
     · exact Or.inr ⟨by omega,hp⟩
    ·
     rintro (rfl | ⟨hle,hp⟩)
     · exact ⟨le_rfl,hnp⟩
     · exact ⟨by omega,hp⟩
   ·
    simp only[if_neg hnp,Nat.mem_primesLE];constructor
    ·
     rintro ⟨hle,hp⟩
     have hne:p≠n:=fun h=>hnp (h ▸ hp);exact ⟨by omega,hp⟩
    · rintro ⟨hle,hp⟩;exact ⟨by omega,hp⟩
  dsimp only[M];rw[h08]
  split_ifs with hnp
  ·
   have hnm:n∉nL (n-1):=by
    simp only[Nat.mem_primesLE,not_and];intro h;omega
   rw[sum_insert hnm];ring
  · ring
 have hX:∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) =∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ):=by
  have h1:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(n:ℝ):=by
   rw[sum_filter];apply sum_congr rfl;intro n hn;have hn2:2≤ n:=by have:=(mem_Ioc.mp hn).1;omega
   rw[h07 n hn2]
   split_ifs with hnp
   ·
    have hY:log (n:ℝ)≠0:=
     (log_pos (by exact_mod_cast hnp.one_lt)).ne'
    field_simp[hY]
   · simp
  rw[h1];apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_filter,Nat.mem_primesLE,mem_Ioc]
  tauto
 have h09:∑ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +E b/log (b:ℝ)-E a/log (a:ℝ) +∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hZ:∀ n∈Ioc a b,(M n-M (n-1))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) +(E n-E (n-1))*(1/log (n:ℝ)):=(by intro n _;dsimp only[E];ring);rw[sum_congr rfl hZ,sum_add_distrib,vA E (fun n=>1/log (n:ℝ)) hab];ring
 rw[hX,h09];have ho:0< log (a:ℝ):=log_pos (by exact_mod_cast (by omega:1< a));have hG:0< log (b:ℝ):=log_pos (by exact_mod_cast (by omega:1< b));have hK:∀ n∈Ioc a b,log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) ≤ (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) ∧(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)):=by
  intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
  have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have h05:log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ)) =log (log (n:ℝ)/log ((n-1:ℕ):ℝ)):=(by rw[log_div hl2.ne' hl1.ne']);rw[h05];constructor
  ·
   have h1:=log_le_sub_one_of_pos (div_pos hl2 hl1)
   have h2:log (n:ℝ)/log ((n-1:ℕ):ℝ)-1 =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by field_simp[hl1.ne']);linarith
  ·
   have h1:=one_sub_inv_le_log_of_pos (div_pos hl2 hl1)
   have h2:1-(log (n:ℝ)/log ((n-1:ℕ):ℝ))⁻¹ =(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=(by field_simp[hl1.ne',hl2.ne']);linarith
 have hH:∑ n∈Ioc a b,(log (log (n:ℝ))-log (log ((n-1:ℕ):ℝ))) =log (log (b:ℝ)/log (a:ℝ)):=(by rw[log_div hG.ne' ho.ne'];exact v0 (fun n=>log (log (n:ℝ))) hab);have h02 :
   ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ log (log (b:ℝ)/log (a:ℝ)):=by
  rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).2
 have h03 :
   log (log (b:ℝ)/log (a:ℝ))-2/log (a:ℝ) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ):=by
  have h0i:∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ)) ≤ 2/log (a:ℝ):=by
   have h0a:∀ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
     (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) ≤ 2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by
    intro n hn;have hna:a< n:=(mem_Ioc.mp hn).1;have h0h:2≤ n-1:=by omega
    have hl1:0< log ((n-1:ℕ):ℝ):=log_pos (by exact_mod_cast (by omega:1< n-1));have hl2:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log ((n-1:ℕ):ℝ)≤ log (n:ℝ):=
     lL (by exact_mod_cast (by omega:0< n-1)) (by exact_mod_cast (by omega:n-1≤ n))
    have h0b:log (n:ℝ)-log ((n-1:ℕ):ℝ)≤2:=by
     have hr:(n:ℝ)/((n-1:ℕ):ℝ)≤2:=by
      rw[div_le_iff₀ (by exact_mod_cast (by omega:0< n-1))]
      have:n≤2*(n-1):=by omega
      exact_mod_cast this
     have h0c:log (n:ℝ)-log ((n-1:ℕ):ℝ) =log ((n:ℝ)/((n-1:ℕ):ℝ)):=
      (log_div (by exact_mod_cast (by omega:n≠0))
       (by exact_mod_cast (by omega:n-1≠0))).symm
     rw[h0c];have h00:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
     have hO:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast (by omega:0< n-1)
     have h1:=log_le_sub_one_of_pos (div_pos h00 hO);linarith
    have h0j:(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
      (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ) =(log (n:ℝ)-log ((n-1:ℕ):ℝ)) *(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=by ring
    rw[h0j];have hV:0≤1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ):=by
     have:=one_div_le_one_div_of_le hl1 hle
     linarith
    exact mR h0b hV
   have hW:∑ n∈Ioc a b,(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=by
    have h:=v0 (fun n=>-(1/log (n:ℝ))) hab;have h1:∀ n∈Ioc a b,1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ) =-(1/log (n:ℝ)) - -(1/log ((n-1:ℕ):ℝ)):=fun _ _=>by ring
    rw[sum_congr rfl h1,h];ring
   calc ∑ n∈Ioc a b,((log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ) -
          (log (n:ℝ)-log ((n-1:ℕ):ℝ))/log (n:ℝ))
       ≤ ∑ n∈Ioc a b,2*(1/log ((n-1:ℕ):ℝ)-1/log (n:ℝ)):=
         sum_le_sum h0a
     _=2*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,hW]
     _≤2/log (a:ℝ):=by
         have:(0:ℝ)≤2/log (b:ℝ):=by positivity
         have:2*(1/log (a:ℝ)-1/log (b:ℝ)) =2/log (a:ℝ)-2/log (b:ℝ):=by ring
         linarith
  have h0e:log (log (b:ℝ)/log (a:ℝ)) ≤ ∑ n∈Ioc a b,(log (n:ℝ)-log ((n-1:ℕ):ℝ))/log ((n-1:ℕ):ℝ):=(by rw[← hH];exact sum_le_sum fun n hn=>(hK n hn).1);rw[sum_sub_distrib] at h0i;linarith
 have h06:|∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))| ≤ 9*(1/log (a:ℝ)-1/log (b:ℝ)):=by
  have h0d:∑ n∈Ico a b,(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)) =1/log (a:ℝ)-1/log (b:ℝ):=
   vw (fun n=>1/log (n:ℝ)) hab
  calc |∑ n∈Ico a b,E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|
      ≤ ∑ n∈Ico a b,|E n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=
        abs_sum_le_sum_abs _ _
    _≤∑ n∈Ico a b,9*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
        apply sum_le_sum;intro n hn;have hna:a≤ n:=(mem_Ico.mp hn).1;have hl1:0< log (n:ℝ):=log_pos (by exact_mod_cast (by omega:1< n));have hle:log (n:ℝ)≤ log ((n+1:ℕ):ℝ):=
          lL (by exact_mod_cast (by omega:0< n)) (by exact_mod_cast (by omega:n≤ n+1))
        have h04:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=(by have:=one_div_le_one_div_of_le hl1 hle;linarith);rw[abs_mul,abs_of_nonneg h04];exact mR (hE n (by omega)) h04
    _=9*(1/log (a:ℝ)-1/log (b:ℝ)):=by rw[← mul_sum,h0d]
 have hEb:|E b/log (b:ℝ)|≤9/log (b:ℝ):=(by rw[abs_div,abs_of_pos hG];exact dR (hE b (by omega)) hG.le);have hEa:|E a/log (a:ℝ)|≤9/log (a:ℝ):=(by rw[abs_div,abs_of_pos ho];exact dR (hE a (by omega)) ho.le);have h0f:=abs_le.mp h06;have h0k:=abs_le.mp hEb;have h0l:=abs_le.mp hEa;have h0g:9*(1/log (a:ℝ)-1/log (b:ℝ))+9/log (b:ℝ) +9/log (a:ℝ)+2/log (a:ℝ)=20/log (a:ℝ):=by ring
 rw[abs_le];constructor <;> linarith
lemma z5 (N:ℕ) (hN:2≤ N) :
  |∑ p∈nL N,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32:=by
 have hV:∑ p∈nL N,(1:ℝ)/(p:ℝ) =(1:ℝ)/2 + ∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ):=by
  have hW:2∈nL N:=Nat.mem_primesLE.mpr ⟨hN,Nat.prime_two⟩;rw[← add_sum_erase _ _ hW];have h1:(1:ℝ)/((2:ℕ):ℝ)=(1:ℝ)/2:=by push_cast;rfl
  rw[h1];congr 1;apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_erase,mem_filter,Nat.mem_primesLE];constructor
  · rintro ⟨hne,hle,hp⟩;exact ⟨⟨hle,hp⟩,by have:=hp.two_le;omega⟩
  · rintro ⟨⟨hle,hp⟩,hgt⟩;exact ⟨by omega,hle,hp⟩
 have hZ:=zf (le_refl 2) hN;have ho:0< log 2:=log_pos (by norm_num);have hX:(2/3:ℝ)≤ log 2:=by
  have h1:exp (2/3)≤(2:ℝ):=by
   have he1:exp 1<2.72:=by linarith[exp_one_lt_d9]
   have he2:exp 2<8:=by
    have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
    nlinarith[eP 1]
   have hc:exp (2/3)^3=exp 2:=(by rw[← exp_nat_mul];congr 1;norm_num)
   by_contra hlt
   push Not at hlt
   have:(2:ℝ)^3≤ exp (2/3)^3:=pL (by norm_num) hlt.le 3
   norm_num at this;linarith
  have:=lL (eP _) h1
  rwa[log_exp] at this
 have hK:log 2≤1:=(by have h:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);have hG:|log (log 2)|≤1:=by
  rw[abs_le];have h1:log (log 2)≤0:=log_nonpos ho.le hK;have h2 : -1≤ log (log 2):=by
   have:=one_sub_inv_le_log_of_pos ho
   have:(log 2)⁻¹≤3/2:=by rw[inv_le_iff_one_le_mul₀ ho];linarith
   linarith
  exact ⟨h2,by linarith⟩
 have h20:20/log 2≤30:=(by rw[div_le_iff₀ ho];linarith);have hH:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hO:log (log (N:ℝ)/log 2) =log (log (N:ℝ))-log (log 2):=
  log_div hH.ne' ho.ne'
 rw[hV];have hY:|∑ p∈(nL N).filter (fun p=>2< p),(1:ℝ)/(p:ℝ) -
   (log (log (N:ℝ))-log (log 2))|≤20/log 2:=by
  simpa only [Nat.cast_ofNat,hO] using hZ
 have h00:=abs_le.mp hY;have h02:=abs_le.mp hG;rw[abs_le];constructor <;> linarith
lemma j2 (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  (1/2:ℝ)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
 let M:=S.sup id+2;have hH:S⊆Icc 2 M:=(by intro p hp;exact mem_Icc.mpr ⟨(hS p hp).two_le,le_trans (le_sup (f:=id) hp) (by omega)⟩);have hK:∀ m:ℕ,1≤ m → ∏ k∈Icc 2 m,(1-1/(k:ℝ)^2)=((m:ℝ)+1)/(2*(m:ℝ)):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  | base=>simp
  | succ j hj ihj =>
   have hs:Icc 2 (j+1)=insert (j+1) (Icc 2 j):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,prod_insert (by simp),ihj];have hj0:(j:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have hj1:((j+1:ℕ):ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);push_cast;field_simp[hj0,hj1];ring
 have ho:∏ k∈Icc 2 M,(1-1/(k:ℝ)^2)≤∏ p∈S,(1-1/(p:ℝ)^2):=by
  rw[← prod_sdiff hH];have hG:∏ k∈Icc 2 M \ S,(1-1/(k:ℝ)^2)≤1:=by
   apply prod_le_one
   ·
    intro k hk
    have hk2:(2:ℝ)≤ k:=by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hk).1).1
    have:1/(k:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
    linarith
   ·
    intro k hk
    have:(0:ℝ)≤1/(k:ℝ)^2:=by positivity
    linarith
  have hO:0≤∏ p∈S,(1-1/(p:ℝ)^2):=by
   apply prod_nonneg;intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hS p hp).two_le
   have:1/(p:ℝ)^2≤1:=by rw[div_le_one (by positivity)];nlinarith
   linarith
  nlinarith
 have hM1:1≤ M:=by omega
 have hX:=hK M hM1;have hV:(0:ℝ)<(M:ℝ):=by exact_mod_cast hM1
 have hW:(1/2:ℝ)≤((M:ℝ)+1)/(2*(M:ℝ)):=(by rw[div_le_div_iff₀ (by norm_num) (by positivity)];linarith);linarith
lemma vv (N:ℕ) (hN:2≤ N) :
  exp (-33)/log (N:ℝ)≤∏ p∈nL N,(1-1/(p:ℝ)) ∧∏ p∈nL N,(1-1/(p:ℝ))≤ exp 32/log (N:ℝ):=by
 have hG:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hm2:=abs_le.mp (z5 N hN);have ho:∀ p∈nL N,0<1-1/(p:ℝ):=by
  intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
  linarith
 have hH:0<∏ p∈nL N,(1-1/(p:ℝ)):=prod_pos ho;have hK:log (∏ p∈nL N,(1-1/(p:ℝ))) =∑ p∈nL N,log (1-1/(p:ℝ)):=
  log_prod fun p hp=>(ho p hp).ne'
 constructor
 ·
  have hX : -(∑ p∈nL N,(1:ℝ)/(p:ℝ))-1 ≤ ∑ p∈nL N,log (1-1/(p:ℝ)):=by
   have hW:∀ p∈nL N,-(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1))≤ log (1-1/(p:ℝ)):=by
    intro p hp;have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have h1:=one_sub_inv_le_log_of_pos (ho p hp);have hid:1-(1-1/(p:ℝ))⁻¹ = -(1/(p:ℝ))-1/((p:ℝ)*((p:ℝ)-1)):=by
     have hp0:(p:ℝ)≠0:=by linarith
     have hp1:(p:ℝ)-1≠0:=by linarith
     field_simp[hp0,hp1];ring
    linarith
   have hZ:nL N⊆Icc 2 N:=fun p hp =>mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩;have h00:∑ p∈nL N,(1:ℝ)/((p:ℝ)*((p:ℝ)-1))≤1:=by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hZ fun n hn _=>?_) (qR N);have hn2:(2:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
    apply div_nonneg (by norm_num) (by nlinarith)
   have hle:=sum_le_sum hW;rw[sum_sub_distrib,sum_neg_distrib] at hle;linarith
  have hO:log (exp (-33)/log (N:ℝ)) ≤ log (∏ p∈nL N,(1-1/(p:ℝ))):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff (by positivity) hH).mp hO
 ·
  have hY:∑ p∈nL N,log (1-1/(p:ℝ)) ≤ -(∑ p∈nL N,(1:ℝ)/(p:ℝ)):=by
   rw[← sum_neg_distrib];apply sum_le_sum;intro p hp;have h1:=log_le_sub_one_of_pos (ho p hp);linarith
  have hV:log (∏ p∈nL N,(1-1/(p:ℝ))) ≤ log (exp 32/log (N:ℝ)):=(by rw[log_div (eP _).ne' hG.ne',log_exp,hK];linarith);exact (log_le_log_iff hH (by positivity)).mp hV
lemma vz (N:ℕ) (hN:1≤ N) :
  ∑ k∈Icc 1 N,(1:ℝ)/(k:ℝ)≤ log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ m hm ihm =>
  have hs:Icc 1 (m+1)=insert (m+1) (Icc 1 m):=(by ext x;simp only[mem_Icc,mem_insert];omega);rw[hs,sum_insert (by simp)];have hG:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
  have hH:(1:ℝ)/((m+1:ℕ):ℝ)≤ log ((m+1:ℕ):ℝ)-log (m:ℝ):=by
   have ho:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   rw[← log_div ho.ne' hG.ne'];have h1:=one_sub_inv_le_log_of_pos (div_pos ho hG);have hid:1-(((m+1:ℕ):ℝ)/(m:ℝ))⁻¹ = 1/((m+1:ℕ):ℝ):=by push_cast;field_simp[hG.ne',ho.ne'];ring
   linarith
  linarith
end P1
section P2
open Complex Real MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable def q4 (s:ℂ):ℂ:=
 - deriv riemannZeta₁ s/riemannZeta₁ s
lemma qz {s:ℂ} (hs1:s≠1) (hζ : riemannZeta₁ s≠0) :
  q4 s=- deriv riemannZeta s/riemannZeta s-(s-1)⁻¹:=by
 have ho:s-1≠0:=sub_ne_zero.mpr hs1;have hG:(s-1)⁻¹≠0:=inv_ne_zero ho;rw[q4,riemannZeta_eq_inv_sub_mul hs1,deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1];field_simp[hG,hζ];ring
lemma qb {s:ℂ} (hs:1< s.re) :
  q4 s =LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹:=by
 have hs1:s≠1:=(by intro h;rw[h,one_re] at hs;exact lt_irrefl 1 hs);have hζne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le;have hζ1ne:riemannZeta₁ s≠0:=(by intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hζne;exact hζne rfl);rw[qz hs1 hζ1ne,ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
lemma qi {s:ℂ} (hζ : riemannZeta₁ s≠0) :
  DifferentiableAt ℂ q4 s:=by
 unfold q4;have hd1:Differentiable ℂ riemannZeta₁:=differentiable_riemannZeta₁;have hd2:Differentiable ℂ (deriv riemannZeta₁):=hd1.deriv;exact (hd2.differentiableAt.neg).div hd1.differentiableAt hζ
noncomputable def qh (n:ℕ) (s:ℂ):ℂ:=
 (s-1)⁻¹ * ((n:ℂ)^(1-s)-((n+1:ℕ):ℂ)^(1-s)) -
 (n:ℂ)/s*((n:ℂ)^(-s)-((n+1:ℕ):ℂ)^(-s))
lemma qo {x:ℝ} (hx:0< x) (c:ℂ) :
  HasDerivAt (fun t:ℝ=>(t:ℂ)^c) (c*(x:ℂ)^(c-1)) x:=by
 have ho:(x:ℂ)∈slitPlane:=Or.inl (by simp[hx]);have h1:HasDerivAt (fun z:ℂ=>z^c) (c*(x:ℂ)^(c-1)) (x:ℂ):=(by simpa using HasDerivAt.cpow_const (hasDerivAt_id (x:ℂ)) ho (c:=c));simpa using h1.comp_ofReal
lemma v6 (n:ℕ) (hn:1≤ n) (s:ℂ) (hs0:s≠0) (hs1:s≠1) :
  qh n s = ∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
 have hH:1-s≠0:=sub_ne_zero.mpr hs1.symm;have hK : -s≠0:=neg_ne_zero.mpr hs0;let F:ℝ→ ℂ:=fun x =>(x:ℂ)^(1-s)/(1-s)-(n:ℂ)*((x:ℂ)^(-s)/(-s));have hG:∀ x∈Set.uIcc (n:ℝ) ((n+1:ℕ):ℝ),HasDerivAt F (((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) x:=by
  intro x hx;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;have hX:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have hA:HasDerivAt (fun t:ℝ=>(t:ℂ)^(1-s)/(1-s))
    (((1-s)*(x:ℂ)^((1-s)-1))/(1-s)) x:=
   (qo ho (1-s)).div_const (1-s)
  have hB:HasDerivAt (fun t:ℝ=>(n:ℂ)*((t:ℂ)^(-s)/(-s)))
    ((n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s))) x:=
   ((qo ho (-s)).div_const (-s)).const_mul (n:ℂ)
  have hAB:=hA.sub hB;have hY:((1-s)*(x:ℂ)^((1-s)-1))/(1-s) -
    (n:ℂ)*((-s*(x:ℂ)^(-s-1))/(-s)) =((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1)):=by
   rw[mul_div_cancel_left₀ _ hH,mul_div_cancel_left₀ _ hK];have hO:(1-s)-1=-s:=by ring
   have hV : -s-1=-(s+1):=by ring
   rw[hO,hV];have hW:(x:ℂ)*(x:ℂ)^(-(s+1))=(x:ℂ)^(-s):=by
    calc (x:ℂ)*(x:ℂ)^(-(s+1))
        = (x:ℂ)^(1:ℂ)*(x:ℂ)^(-(s+1)):=by rw[Complex.cpow_one]
      _=(x:ℂ)^((1:ℂ)+(-(s+1))):=(Complex.cpow_add _ _ hX).symm
      _=(x:ℂ)^(-s):=by congr 1;ring
   rw[sub_mul,hW]
  rwa[hY] at hAB
 have hZ:IntervalIntegrable
   (fun x:ℝ=>((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))) volume (n:ℝ) ((n+1:ℕ):ℝ):=by
  apply ContinuousOn.intervalIntegrable;have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
  rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1;refine ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul ?_).continuousWithinAt;exact (qo ho (-(s+1))).continuousAt
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hG hZ];simp only[F,qh];have hc1:(((n:ℝ):ℂ))=(n:ℂ):=by norm_cast
 have hc2:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by norm_cast
 rw[hc1,hc2];have h1s:1-s=-(s-1):=by ring
 rw[h1s];field_simp[hs0,sub_ne_zero.mpr hs1];ring
lemma qL (n:ℕ) (hn:1≤ n) (s:ℂ) (hs:0< s.re) (hs1:s≠1) :
  ‖qh n s‖≤(n:ℝ)^(-s.re-1):=by
 have hs0:s≠0:=(by intro h;rw[h,zero_re] at hs;exact lt_irrefl 0 hs);rw[v6 n hn s hs0 hs1];have hle:(n:ℝ)≤((n+1:ℕ):ℝ):=by push_cast;linarith
 have hG:∀ x∈Set.uIoc (n:ℝ) ((n+1:ℕ):ℝ),‖((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖≤(n:ℝ)^(-s.re-1):=by
  intro x hx;rw[Set.uIoc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le (by positivity) hx.1.le;rw[norm_mul,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos ho];have hO:|x-(n:ℝ)|≤1:=by
   rw[abs_of_nonneg (sub_nonneg.mpr hx.1.le)];have hx2:x≤(n:ℝ)+1:=by exact_mod_cast hx.2
   linarith
  have hre:(-(s+1)).re=-s.re-1:=by simp;ring
  rw[hre];have hH:x^(-s.re-1)≤(n:ℝ)^(-s.re-1):=by
   have hV : -s.re-1≤0:=by linarith
   exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hV
  calc |x-(n:ℝ)| * x^(-s.re-1)
      ≤ 1*(n:ℝ)^(-s.re-1):=
        mul_le_mul hO hH (Real.rpow_nonneg ho.le _) zero_le_one
    _=(n:ℝ)^(-s.re-1):=one_mul _
 have hK:|((n+1:ℕ):ℝ)-(n:ℝ)| = 1:=(by push_cast;simp)
 calc ‖∫ x:ℝ in (n:ℝ)..((n+1:ℕ):ℝ),((x:ℂ)-(n:ℂ))*(x:ℂ)^(-(s+1))‖
     ≤ (n:ℝ)^(-s.re-1)*|((n+1:ℕ):ℝ)-(n:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const hG
   _=(n:ℝ)^(-s.re-1):=by rw[hK,mul_one]
lemma jw (n:ℕ) (hn:1≤ n) :
  DifferentiableOn ℂ (qh n) {s:ℂ | 0< s.re∧s≠1}:=by
 intro s hs;have hs0:s≠0:=by intro h;have h1:=hs.1;rw[h,zero_re] at h1;exact lt_irrefl 0 h1
 have hH:s-1≠0:=sub_ne_zero.mpr hs.2;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have ho:((n+1:ℕ):ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hd1:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hG
 have hd2:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(1-z)) s:=
  (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) ho
 have hd3:DifferentiableAt ℂ (fun z:ℂ=>(n:ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg hG
 have hd4:DifferentiableAt ℂ (fun z:ℂ=>((n+1:ℕ):ℂ)^(-z)) s:=
  (differentiableAt_const _).cpow differentiableAt_id.neg ho
 have hK:DifferentiableAt ℂ (fun z:ℂ=>(z-1)⁻¹) s:=
  (differentiableAt_id.sub (differentiableAt_const (1:ℂ))).inv hH
 have hA:DifferentiableAt ℂ
   (fun z:ℂ=>(z-1)⁻¹ * ((n:ℂ)^(1-z)-((n+1:ℕ):ℂ)^(1-z))) s:=
  hK.mul (hd1.sub hd2)
 have hB:DifferentiableAt ℂ
   (fun z:ℂ=>(n:ℂ)/z*((n:ℂ)^(-z)-((n+1:ℕ):ℂ)^(-z))) s:=
  ((differentiableAt_const _).div differentiableAt_id hs0).mul (hd3.sub hd4)
 exact (hA.sub hB).differentiableWithinAt
lemma zV (N:ℕ) {α : ℝ} (hα : 1< α) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-α)):=by
 have h1:Summable (fun m:ℕ=>((m:ℝ) ^ α)⁻¹):=Real.summable_nat_rpow_inv.mpr hα;have h2:Summable (fun k:ℕ=>(((k+N:ℕ):ℝ) ^ α)⁻¹):=
  (summable_nat_add_iff N).mpr h1
 refine h2.congr fun k=>?_
 rw[Nat.add_comm k N,Real.rpow_neg (Nat.cast_nonneg _)]
lemma qw (N:ℕ) {σ : ℝ} (hσ : 0< σ) :
  Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=by
 refine (zV N (α:=σ + 1) (by linarith)).congr fun k=>?_
 congr 1;ring
lemma zL (N:ℕ) (hN:1≤ N) {σ₀:ℝ} (hσ₀:0< σ₀) :
  DifferentiableOn ℂ (fun s:ℂ=>∑' k:ℕ,qh (N+k) s)
   {s:ℂ | σ₀< s.re∧s≠1}:=by
 have ho:IsOpen {s:ℂ | σ₀< s.re∧s≠1}:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 have hu:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-(σ₀+1))):=
  zV N (by linarith)
 refine differentiableOn_tsum_of_summable_norm hu (fun k=>?_) ho (fun k w hw=>?_)
 · exact (jw (N+k) (by omega)).mono (fun z hz=>⟨hσ₀.trans hz.1,hz.2⟩)
 ·
  calc ‖qh (N+k) w‖
      ≤ ((N+k:ℕ):ℝ)^(-w.re-1):=
        qL (N+k) (by omega) w (hσ₀.trans hw.1) hw.2
    _≤((N+k:ℕ):ℝ)^(-(σ₀+1)):=by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (by omega:1≤ N+k)
        · linarith[hw.1]
lemma vy (N M:ℕ) (s:ℂ) :
  ∑ k∈Finset.range M,qh (N+k) s =(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
 induction M with
 | zero =>
  simp
 | succ M ih =>
  rw[Finset.sum_range_succ,ih,Finset.sum_range_succ];simp only[qh];have hG:N+(M+1)=N+M+1:=by omega
  rw[hG];have ho:(((N+M+1:ℕ):ℂ)-1)=((N+M:ℕ):ℂ):=by push_cast;ring
  rw[ho];ring
lemma zv {N:ℕ} {w:ℂ} (hw:w.re<0) :
  Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^w) atTop (𝓝 0):=by
 rw[tendsto_zero_iff_norm_tendsto_zero];have h1:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)^w.re) atTop (𝓝 0):=by
  have ht:Tendsto (fun M:ℕ=>((N+M:ℕ):ℝ)) atTop atTop:=by
   have:(fun M:ℕ=>((N+M:ℕ):ℝ))=(fun M:ℕ=>(N:ℝ)+(M:ℝ)):=by ext M;push_cast;rfl
   rw[this];exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp ht |>.congr fun M=>by
   simp[neg_neg]
 refine h1.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop 1] with M hM
 have ho:(0:ℝ)<((N+M:ℕ):ℝ):=by positivity
 rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho]
lemma zj (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:1< s.re) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 have hs0:s≠0:=by intro h;rw[h,zero_re] at hs;linarith
 have hs1:s≠1:=by intro h;rw[h,one_re] at hs;linarith
 have h05:s-1≠0:=sub_ne_zero.mpr hs1;have h00:Summable (fun k:ℕ=>qh (N+k) s):=by
  refine Summable.of_norm_bounded (qw N (by linarith)) ?_
  intro k;exact qL (N+k) (by omega) s (by linarith) hs1
 have ho:Summable (fun n:ℕ=>(n:ℂ)^(-s)):=by
  have h1:Summable (fun n:ℕ=>1/(n:ℂ)^s):=
   (Complex.summable_one_div_nat_cpow).mpr hs
  refine h1.congr fun n=>?_
  rw[one_div,Complex.cpow_neg]
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℂ)^(-s)):=by
  have:=(summable_nat_add_iff N).mpr ho
  refine this.congr fun k=>by rw[Nat.add_comm]
 have hG:Tendsto (fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s)
   atTop (𝓝 (∑' k:ℕ,qh (N+k) s)):=h00.hasSum.tendsto_sum_nat
 have hV:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=
  zv (by simp;linarith)
 have h02:Tendsto (fun M:ℕ=>(((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s))
   atTop (𝓝 0):=by
  have hB:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(-s)) atTop (𝓝 0):=
   zv (by simp;linarith)
  have hY:Tendsto (fun M:ℕ=>((N+M:ℕ):ℂ)^(1-s)-((N+M:ℕ):ℂ)^(-s))
    atTop (𝓝 (0-0)):=hV.sub hB
  rw[sub_zero] at hY;refine hY.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hne:((N+M:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[sub_mul,one_mul];congr 1
  calc ((N+M:ℕ):ℂ)^(1-s)
      = ((N+M:ℕ):ℂ)^((1:ℂ)+(-s)):=by rw[sub_eq_add_neg]
    _=((N+M:ℕ):ℂ)^(1:ℂ)*((N+M:ℕ):ℂ)^(-s):=Complex.cpow_add _ _ hne
    _=((N+M:ℕ):ℂ)*((N+M:ℕ):ℂ)^(-s):=by rw[Complex.cpow_one]
 have hX:Tendsto (fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
    (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)))
   atTop (𝓝 ((s-1)⁻¹ * ((N:ℂ)^(1-s)-0) -
    s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))-0))):=by
  refine (tendsto_const_nhds.mul (tendsto_const_nhds.sub hV)).sub ?_
  exact tendsto_const_nhds.mul
   ((tendsto_const_nhds.add hW.hasSum.tendsto_sum_nat).sub h02)
 have hZ:∑' k:ℕ,qh (N+k) s =(s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s)):=by
  have h03:(fun M:ℕ=>∑ k∈Finset.range M,qh (N+k) s) =fun M:ℕ =>(s-1)⁻¹ * ((N:ℂ)^(1-s)-((N+M:ℕ):ℂ)^(1-s)) -
     s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) +(∑ k∈Finset.range M,((N+k:ℕ):ℂ)^(-s)) -
      (((N+M:ℕ):ℂ)-1)*((N+M:ℕ):ℂ)^(-s)):=by
   ext M;exact vy N M s
  rw[h03] at hG;have h06:=tendsto_nhds_unique hG hX;simpa only [sub_zero] using h06
 have hH:riemannZeta s =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s)) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  rw[zeta_eq_tsum_one_div_nat_cpow hs];have hEq:(∑' n:ℕ,1/(n:ℂ)^s) = ∑' n:ℕ,(n:ℂ)^(-s):=by congr 1;ext n;rw[one_div,Complex.cpow_neg]
  rw[hEq,← ho.sum_add_tsum_nat_add N];have h0:((0:ℕ):ℂ)^(-s)=0:=by rw[Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  have h04:∑ n∈Finset.range N,(n:ℂ)^(-s) =∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s):=by
   have hK:Finset.range N=insert 0 (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Icc];omega);rw[hK,Finset.sum_insert (by simp),h0,zero_add]
  rw[h04];congr 1;congr 1;ext k;rw[Nat.add_comm]
 have hO:∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s) =(∑ n∈Finset.Icc 1 (N-1),(n:ℂ)^(-s))+(N:ℂ)^(-s):=by
  have hK:Finset.Icc 1 N=insert N (Finset.Icc 1 (N-1)):=(by ext m;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[hK,Finset.sum_insert (by simp;omega),add_comm]
 have h08:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h07:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
  calc (N:ℂ)*(N:ℂ)^(-s)
      = (N:ℂ)^(1:ℂ)*(N:ℂ)^(-s):=by rw[Complex.cpow_one]
    _=(N:ℂ)^((1:ℂ)+(-s)):=(Complex.cpow_add _ _ h08).symm
    _=(N:ℂ)^(1-s):=by rw[sub_eq_add_neg]
 rw[hH,hO,hZ];have h1:s*((s-1)⁻¹ * (N:ℂ)^(1-s) -
   s⁻¹ * (((N:ℂ)-1)*(N:ℂ)^(-s) + ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s))) =s*(s-1)⁻¹ * (N:ℂ)^(1-s)-((N:ℂ)-1)*(N:ℂ)^(-s) -
    ∑' k:ℕ,((N+k:ℕ):ℂ)^(-s):=by
  field_simp[hs0,h05];ring
 rw[h1];have h2:(N:ℂ)^(1-s)/(s-1)-s*(s-1)⁻¹ * (N:ℂ)^(1-s) =-(N:ℂ)^(1-s):=by field_simp[h05];ring
 have h3:((N:ℂ)-1)*(N:ℂ)^(-s)=(N:ℂ)^(1-s)-(N:ℂ)^(-s):=(by rw[sub_mul,one_mul,h07]);rw[h3]
 linear_combination -h2
lemma ze {σ₀:ℝ} (hσ₀ : σ₀<1) :
  IsPreconnected {s:ℂ | σ₀< s.re∧s≠1}:=by
 let U:Set ℂ:={s:ℂ | σ₀< s.re∧s≠1}
 have hpc:IsPathConnected U:=by
  refine ⟨(2:ℂ),⟨by simp;linarith,by norm_num⟩,?_⟩;intro z hz;have ho:∀ a b:ℂ,a∈U→ b∈U → (∀ t:ℝ,0≤ t→ t≤1→(1-t) • a+t • b∈U)→ JoinedIn U a b:=by intro a b ha hb hseg;refine ⟨⟨⟨fun t=>(1-(t:ℝ)) • a+(t:ℝ) • b,by fun_prop⟩,by simp,by simp⟩,fun t=>hseg t t.2.1 t.2.2⟩
  by_cases hzim:z.im=0
  ·
   let w:ℂ:=z+I
   have hw:w∈U:=⟨by simp[w,hz.1],by
    intro h;have:=congr_arg Complex.im h;simp[w,hzim] at this⟩
   have h1:JoinedIn U z w:=by
    refine ho z w hz hw fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have:((1-t) • z+t • w).re=z.re:=by simp[w];ring
     rw[this];exact hz.1
    ·
     intro h
     have hre:z.re=1:=by
      have:=congr_arg Complex.re h
      simp[w] at this;linarith
     have him:t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;exact this
     exact hz.2 (Complex.ext hre hzim)
   have h2:JoinedIn U w (2:ℂ):=by
    refine ho w (2:ℂ) hw ⟨by simp;linarith,by norm_num⟩ fun t ht0 ht1=>?_
    refine ⟨?_,?_⟩
    ·
     have hre:((1-t) • w+t • (2:ℂ)).re=(1-t)*z.re+t*2:=by
      simp[w]
     rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht0 with rfl | htpos
     · linarith
     · nlinarith
    ·
     intro h
     have him:1-t=0:=by
      have:=congr_arg Complex.im h
      simp[w,hzim] at this;linarith
     have hG:t=1:=by linarith
     have hre:=congr_arg Complex.re h;simp[w,hG] at hre
   exact h2.symm.trans h1.symm
  ·
   refine ho (2:ℂ) z ⟨by simp;linarith,by norm_num⟩ hz fun t ht0 ht1=>?_
   refine ⟨?_,?_⟩
   ·
    have hre:((1-t) • (2:ℂ)+t • z).re=(1-t)*2+t*z.re:=by simp
    rw[hre];have hz1 : σ₀< z.re:=hz.1;rcases eq_or_lt_of_le ht1 with rfl | htlt
    · linarith
    · nlinarith
   ·
    intro h
    have him:=congr_arg Complex.im h;simp only[add_im,real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,im_ofNat,mul_zero,add_zero,zero_add,one_im,mul_eq_zero] at him;have hH:t=0:=him.resolve_right hzim;have hre:=congr_arg Complex.re h;simp[hH] at hre
 exact hpc.isConnected.isPreconnected
lemma zG (N:ℕ) (hN:1≤ N) {s:ℂ} (hs:0< s.re) (hs1:s≠1) :
  riemannZeta s =(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)) +(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s:=by
 let σ₀:ℝ:=min (s.re/2) (1/2);have hσ₀_pos:0< σ₀:=lt_min (half_pos hs) (by norm_num);have hσ₀_lt1 : σ₀<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num);have hK:s∈{z:ℂ | σ₀< z.re∧z≠1}:=
  ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs),hs1⟩
 let U:Set ℂ:={z:ℂ | σ₀< z.re∧z≠1}
 have ho:IsOpen U:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
 let rhs:ℂ→ ℂ:=fun z =>(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) +(N:ℂ)^(1-z)/(z-1) -
  z * ∑' k:ℕ,qh (N+k) z
 have hO:AnalyticOnNhd ℂ riemannZeta U:=
  (differentiableOn_riemannZeta.mono (fun z hz=>hz.2)).analyticOnNhd ho
 have hV:AnalyticOnNhd ℂ rhs U:=by
  refine DifferentiableOn.analyticOnNhd ?_ ho;have h1:DifferentiableOn ℂ (fun z:ℂ=>∑ n∈Finset.Icc 1 N,(n:ℂ)^(-z)) U:=by
   refine DifferentiableOn.fun_sum fun n hn=>?_
   intro z _;have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hG:(n:ℂ)∈slitPlane:=Or.inl (by simp;positivity);exact ((differentiableAt_const _).cpow differentiableAt_id.neg hG).differentiableWithinAt
  have h2:DifferentiableOn ℂ (fun z:ℂ=>(N:ℂ)^(1-z)/(z-1)) U:=by
   intro z hz;have hH:(N:ℂ)∈slitPlane:=Or.inl (by simp;positivity);have hdN:DifferentiableAt ℂ (fun w:ℂ=>(N:ℂ)^(1-w)) z:=
    (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id) hH
   exact (hdN.div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz.2)).differentiableWithinAt
  have h3:DifferentiableOn ℂ (fun z:ℂ=>z * ∑' k:ℕ,qh (N+k) z) U:=
   differentiableOn_id.mul (zL N hN hσ₀_pos)
  exact (h1.add h2).sub h3
 have heq:EqOn riemannZeta rhs U:=by
  refine hO.eqOn_of_preconnected_of_eventuallyEq hV
   (ze hσ₀_lt1)
   (show (2:ℂ)∈U from ⟨by simp;linarith,by norm_num⟩) ?_
  refine eventuallyEq_of_mem
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp:(1:ℝ)<(2:ℂ).re))
   fun z hz=>zj N hN hz
 exact heq hK
lemma jg (N:ℕ) (hN:1≤ N) {σ : ℝ} (hσ : 0< σ) :
  ∑' k:ℕ,((N+k:ℕ):ℝ)^(-σ - 1)≤(1+1 / σ)*(N:ℝ)^(-σ):=by
 have hW:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-σ - 1)):=
  qw N hσ
 have hO:∀ k:ℕ,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
  intro k;have hG:(0:ℝ)<((N+k:ℕ):ℝ):=by positivity
  have hle:((N+k:ℕ):ℝ)≤((N+(k+1):ℕ):ℝ):=by push_cast;linarith
  have hX:∫ x:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),x^(-σ - 1) =(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=by
   let F:ℝ→ ℝ:=fun x=>-(1 / σ)*x^(-σ);have hd:∀ x∈Set.uIcc ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ),HasDerivAt F (x^(-σ - 1)) x:=by
    intro x hx;rw[Set.uIcc_of_le hle] at hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;have h1:=(Real.hasDerivAt_rpow_const (Or.inl ho.ne') (p:=-σ)).const_mul (-(1 / σ));have hY : -(1 / σ)*(-σ * x^(-σ - 1))=x^(-σ - 1):=by field_simp[hσ.ne']
    rwa[hY] at h1
   have hi:IntervalIntegrable (fun x:ℝ=>x^(-σ - 1)) volume
     ((N+k:ℕ):ℝ) ((N+(k+1):ℕ):ℝ):=by
    apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi];simp only[F];ring
  rw[← hX];have hH:((N+(k+1):ℕ):ℝ)^(-σ - 1) =∫ _:ℝ in ((N+k:ℕ):ℝ)..((N+(k+1):ℕ):ℝ),((N+(k+1):ℕ):ℝ)^(-σ - 1):=by
   rw[intervalIntegral.integral_const];have hZ:((N+(k+1):ℕ):ℝ)-((N+k:ℕ):ℝ)=1:=by push_cast;ring
   rw[hZ,one_smul]
  rw[hH];refine intervalIntegral.integral_mono_on hle intervalIntegrable_const ?_ ?_
  ·
   apply ContinuousOn.intervalIntegrable
   rw[Set.uIcc_of_le hle];intro x hx;have ho:0< x:=lt_of_lt_of_le hG hx.1;exact (Real.continuousAt_rpow_const _ _ (Or.inl ho.ne')).continuousWithinAt
  ·
   intro x hx
   have ho:0< x:=lt_of_lt_of_le hG hx.1;exact Real.rpow_le_rpow_of_nonpos ho hx.2 (by linarith)
 have hV:∀ M:ℕ,∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) ≤ (1+1 / σ)*(N:ℝ)^(-σ):=by
  intro M;have h00:∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)) =(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=by
   induction M with
   | zero=>simp
   | succ m ih =>
    rw[Finset.sum_range_succ,ih];ring
  have hK:∑ k∈Finset.range (M+1),((N+k:ℕ):ℝ)^(-σ - 1) =(N:ℝ)^(-σ - 1) + ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1):=(by rw[Finset.sum_range_succ'];simp[add_comm]);rw[hK];have h2:∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1) ≤ (1 / σ)*(N:ℝ)^(-σ):=by
   calc ∑ k∈Finset.range M,((N+(k+1):ℕ):ℝ)^(-σ - 1)
       ≤ ∑ k∈Finset.range M,(1 / σ)*(((N+k:ℕ):ℝ)^(-σ)-((N+(k+1):ℕ):ℝ)^(-σ)):=
         Finset.sum_le_sum fun k _=>hO k
     _=(1 / σ)*((N:ℝ)^(-σ)-((N+M:ℕ):ℝ)^(-σ)):=h00
     _≤(1 / σ)*(N:ℝ)^(-σ):=by
         have hnn:0≤((N+M:ℕ):ℝ)^(-σ):=Real.rpow_nonneg (Nat.cast_nonneg _) _;have h1σ : 0≤1 / σ:=by positivity
         nlinarith
  have h02:(N:ℝ)^(-σ - 1)≤(N:ℝ)^(-σ):=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  linarith
 exact le_of_tendsto (hW.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  (Eventually.of_forall hV)
lemma jR {x:ℝ} (hx0:0< x) (hx1:x≤1) :
  ‖riemannZeta (1+(x:ℂ))‖≤6/x:=by
 have hre:(1+(x:ℂ)).re=1+x:=by simp
 have hG:0<(1+(x:ℂ)).re:=by rw[hre];linarith
 have hs1:(1+(x:ℂ))≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);rw[zG 1 le_rfl hG hs1];have hW:Summable (fun k:ℕ=>((1+k:ℕ):ℝ)^(-(1+x)-1)):=
  qw 1 (by linarith)
 have hH : ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
  have ho:Summable (fun k:ℕ=>‖qh (1+k) (1+(x:ℂ))‖):=by
   refine hW.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>?_)
   have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
   rwa[hre] at this
  calc ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖
      ≤ ∑' k:ℕ,‖qh (1+k) (1+(x:ℂ))‖:=norm_tsum_le_tsum_norm ho
    _≤∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1):=by
        refine Summable.tsum_le_tsum (fun k=>?_) ho hW
        have:=qL (1+k) (by omega) (1+(x:ℂ)) hG hs1
        rwa[hre] at this
 have hX:∑' k:ℕ,((1+k:ℕ):ℝ)^(-(1+x)-1)≤2:=by
  have h1:=jg 1 le_rfl (show 0<1+x by linarith);simp only[Nat.cast_one,Real.one_rpow,mul_one] at h1;have h2:1/(1+x)≤1:=(by rw[div_le_one (by linarith)];linarith);linarith
 have hK : ‖(1:ℂ)+(x:ℂ)‖≤2:=(by rw[← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)];linarith);have hO:(∑ n∈Finset.Icc (1:ℕ) 1,(n:ℂ)^(-(1+(x:ℂ))))=1:=by simp
 have hV : ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ = 1/x:=(by simp only[Nat.cast_one,Complex.one_cpow,add_sub_cancel_left,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]);rw[hO];have hY : ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1) -
   (1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖ ≤ ‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by
  calc _≤ ‖(1:ℂ)+((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖ +‖(1+(x:ℂ)) * ∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=norm_sub_le _ _
    _≤(‖(1:ℂ)‖ + ‖((1:ℕ):ℂ)^(1-(1+(x:ℂ)))/(1+(x:ℂ)-1)‖) +‖1+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 rw[norm_one,hV] at hY;have hZ : ‖(1:ℂ)+(x:ℂ)‖ * ‖∑' k:ℕ,qh (1+k) (1+(x:ℂ))‖≤4:=by
  calc _≤2*2:=mul_le_mul hK (hH.trans hX) (norm_nonneg _) (by norm_num)
    _=4:=by norm_num
 have h5:(5:ℝ)≤5/x:=(by rw[le_div_iff₀ hx0];linarith);linarith[show 1/x+5/x=6/x by ring]
lemma zZ (N:ℕ) (hN:1≤ N) :
  ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)≤ Real.log (N:ℝ)+1:=by
 induction N with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero=>simp
  | succ k =>
   have hkm:1≤ k+1:=by omega
   have ho:Finset.Icc 1 (k+2)=insert (k+2) (Finset.Icc 1 (k+1)):=(by ext x;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[ho,Finset.sum_insert (by simp)];have hG:(1:ℝ)/((k+2:ℕ):ℝ) ≤ Real.log ((k+2:ℕ):ℝ)-Real.log ((k+1:ℕ):ℝ):=by
    have hp1:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
    have hp2:(0:ℝ)<((k+2:ℕ):ℝ):=by positivity
    rw[← Real.log_div hp2.ne' hp1.ne'];have h1:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)) ≤ Real.log (((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)):=by
     have:=Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
     rwa[inv_div] at this
    have h2:1-(((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ))=1/((k+2:ℕ):ℝ):=(by push_cast;field_simp;ring);linarith
   linarith[ih hkm]
lemma qK:(3:ℝ)/2≤ Real.log 6:=by
 rw[Real.le_log_iff_exp_le (by norm_num)];have he:Real.exp 1≤(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp ((3:ℝ)/2)^2=Real.exp 1^3:=(by rw[← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;norm_num);have hle:Real.exp ((3:ℝ)/2)^2≤6^2:=by
  rw[hsq];have he0:0≤ Real.exp 1:=(eP 1).le
  calc Real.exp 1^3≤((272:ℝ)/100)^3:=by gcongr
    _≤6^2:=by norm_num
 nlinarith[eP ((3:ℝ)/2)]
lemma zB:(2:ℝ)< Real.log 8:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)];have he:Real.exp 1<(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=(by rw[← Real.exp_add];congr 1;norm_num);rw[hsq];nlinarith[eP 1]
lemma jm {s:ℂ} (ht:3≤|s.im|)
  (hre_lo:1-1/Real.log (|s.im| + 3)≤ s.re) (hre_hi:s.re≤2) :
  ‖riemannZeta s‖≤60*Real.log (|s.im| + 3):=by
 have h08:(3:ℝ)/2≤ Real.log (|s.im| + 3):=
  qK.trans (lL (by norm_num) (by linarith))
 have hV:0< Real.log (|s.im| + 3):=by linarith
 have h09:(1:ℝ)/3≤ s.re:=by
  have:1/Real.log (|s.im| + 3)≤2/3:=by rw[div_le_div_iff₀ hV (by norm_num)];linarith
  linarith
 have hG:0< s.re:=by linarith
 have hs1:s≠1:=(by intro h;rw[h,one_im,abs_zero] at ht;linarith);let N:ℕ:=Nat.floor |s.im|;have h03:3≤ N:=Nat.le_floor (by exact_mod_cast ht);have hK:1≤ N:=by omega
 have h0c:(N:ℝ)≤|s.im|:=Nat.floor_le (abs_nonneg _);have h0d:|s.im| < (N:ℝ)+1:=Nat.lt_floor_add_one |s.im|
 have ho:(0:ℝ)<(N:ℝ):=by positivity
 have hW:∀ n:ℕ,1≤ n→ n≤ N→(n:ℝ)^(1-s.re)≤3:=by
  intro n hn1 hnN;have hH:(0:ℝ)<(n:ℝ):=by positivity
  rw[Real.rpow_def_of_pos hH];have h04:Real.log (n:ℝ)≤ Real.log (|s.im| + 3):=
   lL hH (by
    have:(n:ℝ)≤(N:ℝ):=by exact_mod_cast hnN
    linarith)
  have hY:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn1);have hZ:Real.log (n:ℝ)*(1-s.re)≤1:=by
   have h1:1-s.re≤1/Real.log (|s.im| + 3):=by linarith
   calc Real.log (n:ℝ)*(1-s.re)
       ≤ Real.log (n:ℝ)*(1/Real.log (|s.im| + 3)):=
         mL h1 hY
     _≤ Real.log (|s.im| + 3)*(1/Real.log (|s.im| + 3)):=
         mR h04 (by positivity)
     _=1:=mul_one_div_cancel hV.ne'
  calc Real.exp (Real.log (n:ℝ)*(1-s.re))
      ≤ Real.exp 1:=Real.exp_le_exp.mpr hZ
    _≤3:=by linarith[Real.exp_one_lt_d9]
 rw[zG N hK hG hs1];have h0e : ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1) -
   s * ∑' k:ℕ,qh (N+k) s‖ ≤ ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ +‖(N:ℂ)^(1-s)/(s-1)‖ +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by
  calc _≤ ‖(∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)‖ +‖s * ∑' k:ℕ,qh (N+k) s‖:=norm_sub_le _ _
    _≤(‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ + ‖(N:ℂ)^(1-s)/(s-1)‖) +‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖:=by gcongr;exact norm_add_le _ _;exact le_of_eq (norm_mul _ _)
 have hT1 : ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖≤5*Real.log (|s.im| + 3):=by
  have h05:Real.log (N:ℝ)≤ Real.log (|s.im| + 3):=
   lL ho (by linarith)
  calc ‖∑ n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖
      ≤ ∑ n∈Finset.Icc 1 N,‖(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈Finset.Icc 1 N,3*((1:ℝ)/(n:ℝ)):=by
        refine Finset.sum_le_sum fun n hn=>?_
        have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnN:n≤ N:=(Finset.mem_Icc.mp hn).2;have hH:(0:ℝ)<(n:ℝ):=by positivity
        rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hH,neg_re];have heq:(n:ℝ)^(-s.re)=(n:ℝ)^(1-s.re)*((1:ℝ)/(n:ℝ)):=by rw[Real.rpow_sub hH,Real.rpow_one,Real.rpow_neg hH.le];field_simp[hH.ne']
        rw[heq];exact mR (hW n hn1 hnN) (by positivity)
    _=3 * ∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ):=by rw[← Finset.mul_sum]
    _≤3*(Real.log (N:ℝ)+1):=by gcongr;exact zZ N hK
    _≤3*(Real.log (|s.im| + 3)+1):=by linarith
    _≤5*Real.log (|s.im| + 3):=by linarith
 have hT2 : ‖(N:ℂ)^(1-s)/(s-1)‖≤ Real.log (|s.im| + 3):=by
  rw[norm_div,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos ho];have h0a:(1-s).re=1-s.re:=by simp
  rw[h0a];have h0b:|s.im|≤ ‖s-1‖:=by
   have:=Complex.abs_im_le_norm (s-1)
   simpa using this
  calc (N:ℝ)^(1-s.re) / ‖s-1‖
      ≤ 3/|s.im|:=div_le_div₀ (by positivity) (hW N hK le_rfl) (by linarith) h0b
    _≤1:=by rw[div_le_one (by linarith)];linarith
    _≤ Real.log (|s.im| + 3):=by linarith
 have hT3 : ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖≤24*Real.log (|s.im| + 3):=by
  have h06:Summable (fun k:ℕ=>((N+k:ℕ):ℝ)^(-s.re-1)):=
   qw N hG
  have hO:Summable (fun k:ℕ=>‖qh (N+k) s‖):=
   h06.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun k=>qL (N+k) (by omega) s hG hs1)
  have hX : ‖∑' k:ℕ,qh (N+k) s‖ ≤ ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=by
   calc ‖∑' k:ℕ,qh (N+k) s‖
       ≤ ∑' k:ℕ,‖qh (N+k) s‖:=norm_tsum_le_tsum_norm hO
     _≤∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1):=
         Summable.tsum_le_tsum (fun k=>qL (N+k) (by omega) s hG hs1)
           hO h06
  have h07:∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)≤12/(N:ℝ):=by
   have h1:=jg N hK hG;have h00:1+1/s.re≤4:=by
    have:1/s.re≤3:=by rw[div_le_iff₀ hG];linarith
    linarith
   have hNp:(N:ℝ)^(-s.re)≤3/(N:ℝ):=by
    have heq:(N:ℝ)^(-s.re)=(N:ℝ)^(1-s.re)/(N:ℝ):=(by rw[Real.rpow_sub ho,Real.rpow_one,Real.rpow_neg ho.le];field_simp[ho.ne']);rw[heq];exact dR (hW N hK le_rfl) ho.le
   calc ∑' k:ℕ,((N+k:ℕ):ℝ)^(-s.re-1)
       ≤ (1+1/s.re)*(N:ℝ)^(-s.re):=h1
     _≤4*(3/(N:ℝ)):=
         mul_le_mul h00 hNp (Real.rpow_nonneg ho.le _) (by norm_num)
     _=12/(N:ℝ):=by ring
  have h02 : ‖s‖≤3*(N:ℝ):=by
   have h1 : ‖s‖≤|s.re| + |s.im|:=Complex.norm_le_abs_re_add_abs_im s
   have h2:|s.re|≤2:=by rw[abs_of_pos hG];exact hre_hi
   have h3:(3:ℝ)≤(N:ℝ):=by exact_mod_cast h03
   linarith
  calc ‖s‖ * ‖∑' k:ℕ,qh (N+k) s‖
      ≤ (3*(N:ℝ))*(12/(N:ℝ)):=
        mul_le_mul h02 (hX.trans h07) (norm_nonneg _) (by positivity)
    _=36:=by field_simp[ho.ne'];ring
    _≤24*Real.log (|s.im| + 3):=by linarith
 linarith
lemma z7 {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/(2*Real.log (|s.im| + 4))≤ s.re) (hre_hi:s.re≤3/2) :
  ‖deriv riemannZeta s‖≤120*(Real.log (|s.im| + 4))^2:=by
 have h04:2< Real.log (|s.im| + 4):=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hK:0< Real.log (|s.im| + 4):=by linarith
 let R:ℝ:=1/(2*Real.log (|s.im| + 4))
 have hO:0< R:=by positivity
 have h0a:R≤1/4:=(by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have ho:∀ z∈Metric.closedBall s R,3≤|z.im|∧1-1/Real.log (|z.im| + 3)≤ z.re∧z.re≤2∧z≠1:=by
  intro z hz;rw[Metric.mem_closedBall,dist_eq_norm] at hz;have hG:|z.re-s.re|≤ R:=by
   have:=Complex.abs_re_le_norm (z-s)
   simpa using this.trans hz
  have h05:|z.im-s.im|≤ R:=by
   have:=Complex.abs_im_le_norm (z-s)
   simpa using this.trans hz
  have hZ:|s.im| - R≤|z.im|:=by
   have:=abs_sub_abs_le_abs_sub s.im z.im
   rw[abs_sub_comm] at this;linarith
  have h00:|z.im|≤|s.im| + R:=by
   have:=abs_sub_abs_le_abs_sub z.im s.im
   linarith
  have hV:3≤|z.im|:=by linarith
  have h02:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  have hH:0< Real.log (|z.im| + 3):=
   lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
    (qK.trans (lL (by norm_num) (by linarith)))
  have hW:1-1/Real.log (|z.im| + 3)≤ z.re:=by
   have h1:s.re-R≤ z.re:=by linarith[(abs_le.mp hG).1]
   have h2:1/Real.log (|s.im| + 4)≤1/Real.log (|z.im| + 3):=
    one_div_le_one_div_of_le hH h02
   have h3:1/(2*Real.log (|s.im| + 4))+R=1/Real.log (|s.im| + 4):=(by simp only[R];ring)
   linarith
  have hX:z.re≤2:=by
   have h1:z.re≤ s.re+R:=by linarith[(abs_le.mp hG).2]
   linarith
  have h03:z≠1:=(by intro h;rw[h,one_im,abs_zero] at hV;linarith);exact ⟨hV,hW,hX,h03⟩
 have h06:DiffContOnCl ℂ riemannZeta (Metric.ball s R):=by
  have hcl:DifferentiableOn ℂ riemannZeta (Metric.closedBall s R):=(by intro z hz;exact (differentiableAt_riemannZeta (ho z hz).2.2.2).differentiableWithinAt);refine ⟨hcl.mono Metric.ball_subset_closedBall,?_⟩;rw[closure_ball s hO.ne'];exact hcl.continuousOn
 have hC:∀ z∈Metric.sphere s R,‖riemannZeta z‖≤60*Real.log (|s.im| + 4):=by
  intro z hz;have h08:z∈Metric.closedBall s R:=Metric.sphere_subset_closedBall hz;obtain ⟨him3,hre1,hre2,_⟩:=ho z h08;have h09:|z.im|≤|s.im| + R:=by rw[Metric.mem_sphere,dist_eq_norm] at hz;have h1:=(Complex.abs_im_le_norm (z-s)).trans hz.le;simp only[sub_im] at h1;linarith[abs_sub_abs_le_abs_sub z.im s.im]
  have h07:Real.log (|z.im| + 3)≤ Real.log (|s.im| + 4):=
   lL (by linarith) (by linarith)
  calc ‖riemannZeta z‖
      ≤ 60*Real.log (|z.im| + 3):=jm him3 hre1 hre2
    _≤60*Real.log (|s.im| + 4):=by linarith
 have hY:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hO h06 hC
 calc ‖deriv riemannZeta s‖
     ≤ 60*Real.log (|s.im| + 4)/R:=hY
   _=120*(Real.log (|s.im| + 4))^2:=by simp only[R];field_simp[hK.ne'];ring
lemma jh {x:ℝ} (hx:0< x) (t:ℝ) :
  1≤ ‖riemannZeta (1+(x:ℂ))‖ ^ 3 *‖riemannZeta (1+(x:ℂ)+I*(t:ℂ))‖ ^ 4 *‖riemannZeta (1+(x:ℂ)+2*I*(t:ℂ))‖:=by
 have h:=DirichletCharacter.norm_LFunction_product_ge_one (N:=1)
  (χ:=(1:DirichletCharacter ℂ 1)) hx t
 have ho:∀ w:ℂ,DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) w=riemannZeta w:=
  fun w=>congr_fun (DirichletCharacter.LFunction_modOne_eq (χ:=1)) w
 have hG:∀ w:ℂ,DirichletCharacter.LFunctionTrivChar 1 w=riemannZeta w:=(by intro w;rw[DirichletCharacter.LFunctionTrivChar,ho]);have hH:((1:DirichletCharacter ℂ 1)^2)=1:=one_pow 2;rw[hG,ho,hH,ho] at h;simpa only [norm_mul,norm_pow,ge_iff_le] using h
lemma jd {s:ℂ} (ht:4≤|s.im|)
  (hre_lo:1-1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)≤ s.re)
  (hre_hi:s.re≤1+1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)) :
  riemannZeta s≠0 ∧‖- deriv riemannZeta s/riemannZeta s‖ ≤ 4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9:=by
 let L:ℝ:=Real.log (|s.im| + 4)
 have h0i:2< L:=
  zB.trans_le (lL (by norm_num) (by linarith))
 have hH:0< L:=by linarith
 let K:ℝ:=(10:ℝ)^5;have h02:K^4=(10:ℝ)^20:=by simp only[K];norm_num
 let x:ℝ:=1/(K^4*L^9);have hV:0< x:=by positivity
 have h06:x≤1:=by
  rw[div_le_one (by positivity)];have hL9:(1:ℝ)≤ L^9:=one_le_pow₀ (by linarith);have hK4:(1:ℝ)≤ K^4:=by simp only[K];norm_num
  nlinarith
 have ho:x≤1/(2*L):=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)];have hL8:(1:ℝ)≤ L^8:=one_le_pow₀ (by linarith);have hK4:(2:ℝ)≤ K^4:=by simp only[K];norm_num
  have h1:2*L≤ K^4*L*L^8:=by nlinarith
  linarith[show K^4*L*L^8=K^4*L^9 by ring]
 have hO:x=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=(by simp only[x,L,h02])
 let s1:ℂ:=1+(x:ℂ)+I*(s.im:ℂ);let s2:ℂ:=1+(x:ℂ)+2*I*(s.im:ℂ);have h0a:=jh hV s.im;have hζ0 : ‖riemannZeta (1+(x:ℂ))‖≤6/x:=jR hV h06;have hζ2 : ‖riemannZeta s2‖≤120*L:=by
  have hK:|s2.im| = 2*|s.im|:=by simp[s2,abs_mul]
  have hW:s2.re=1+x:=by simp[s2]
  have h0m:Real.log (2*|s.im| + 3)≤2*L:=by
   have hsq:2*|s.im| + 3≤(|s.im| + 4)^2:=by nlinarith
   calc Real.log (2*|s.im| + 3)
       ≤ Real.log ((|s.im| + 4)^2):=lL (by linarith) hsq
     _=2*Real.log (|s.im| + 4):=by rw[Real.log_pow];ring
  have hb:=jm (s:=s2)
   (by rw[hK];linarith)
   (by
    rw[hW];have h0o:0< Real.log (|s2.im| + 3):=by
     rw[hK];exact lt_of_lt_of_le (by norm_num:(0:ℝ)<3/2)
      (qK.trans (lL (by norm_num) (by linarith)))
    have:0≤1/Real.log (|s2.im| + 3):=by positivity
    linarith)
   (by rw[hW];linarith)
  rw[hK] at hb;linarith
 let m:ℝ:=1/(30*K^3*L^7);have h07:0< m:=by positivity
 have hζ1_ge:2*m≤ ‖riemannZeta s1‖:=by
  have h0b:(2*m)^4≤ ‖riemannZeta s1‖ ^ 4:=by
   have hX : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖ ≤ (6/x)^3*(120*L):=by gcongr
   have h09:0<(6/x)^3*(120*L):=by positivity
   have h0j:1≤(6/x)^3*(120*L) * ‖riemannZeta s1‖ ^ 4:=by
    have h1 : ‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s1‖ ^ 4 * ‖riemannZeta s2‖ =(‖riemannZeta (1+(x:ℂ))‖ ^ 3 * ‖riemannZeta s2‖) * ‖riemannZeta s1‖ ^ 4:=by ring
    rw[h1] at h0a;exact h0a.trans (mR hX (by positivity))
   have h0c:(2*m)^4*((6/x)^3*(120*L))≤1:=by
    simp only[m,x];have hK0:K≠0:=by simp only[K];norm_num
    field_simp[hK0,hH.ne'];norm_num
   have h2:(2*m)^4*((6/x)^3*(120*L)) ≤ ((6/x)^3*(120*L)) * ‖riemannZeta s1‖ ^ 4:=h0c.trans h0j;nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num:4≠0) (norm_nonneg _) h0b
 have h0p : ‖riemannZeta s1-riemannZeta s‖≤ m:=by
  let g:ℝ→ ℂ:=fun u=>riemannZeta ((u:ℂ)+I*(s.im:ℂ));have h0d:s=(s.re:ℂ)+I*(s.im:ℂ):=(by apply Complex.ext <;> simp);have h08:s1=((1+x:ℝ):ℂ)+I*(s.im:ℂ):=(by simp[s1]);have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have h04:∀ u∈Set.Icc s.re (1+x),HasDerivAt g (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) u:=by
   intro u _;have h0k:(u:ℂ)+I*(s.im:ℂ)≠1:=by
    intro h;have h0l:s.im=0:=by have:=congr_arg Complex.im h;simpa using this
    rw[h0l,abs_zero] at ht;linarith
   have h1:HasDerivAt riemannZeta (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ)))
     ((u:ℂ)+I*(s.im:ℂ)):=
    (differentiableAt_riemannZeta h0k).hasDerivAt
   have h0e:HasDerivAt (fun w:ℂ=>riemannZeta (w+I*(s.im:ℂ)))
     (deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))) (u:ℂ):=
    h1.comp_add_const (u:ℂ) (I*(s.im:ℂ))
   exact h0e.comp_ofReal
  have hY:∀ u∈Set.Icc s.re (1+x),‖deriv riemannZeta ((u:ℂ)+I*(s.im:ℂ))‖≤120*L^2:=by
   intro u hu;have hZ:((u:ℂ)+I*(s.im:ℂ)).im=s.im:=by simp
   have h05:((u:ℂ)+I*(s.im:ℂ)).re=u:=by simp
   have hb:=z7 (s:=(u:ℂ)+I*(s.im:ℂ))
    (by rw[hZ];exact ht)
    (by rw[hZ,h05];linarith[hu.1,ho])
    (by
     rw[h05]
     have:x≤1/2:=ho.trans (by
      rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
     linarith[hu.2])
   rwa[hZ] at hb
  have h0f : ‖g (1+x)-g s.re‖≤(120*L^2) * ‖(1+x)-s.re‖:=by
   refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(h04 u hu).hasDerivWithinAt)
    hY (convex_Icc s.re (1+x))
    ⟨le_rfl,hG⟩ ⟨hG,le_rfl⟩
  have h0g:g (1+x)-g s.re=riemannZeta s1-riemannZeta s:=(by simp only[g,← h08,← h0d]);rw[h0g] at h0f;have h0n : ‖(1+x)-s.re‖≤2*x:=by rw[Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have h0h:(120*L^2)*(2*x)≤ m:=(by simp only[x,m,K];field_simp[hH.ne'];norm_num)
  calc ‖riemannZeta s1-riemannZeta s‖
      ≤ (120*L^2) * ‖(1+x)-s.re‖:=h0f
    _≤(120*L^2)*(2*x):=by gcongr
    _≤ m:=h0h
 have hζs_ge:m≤ ‖riemannZeta s‖:=(by have h1:=norm_sub_norm_le (riemannZeta s1) (riemannZeta s);linarith);have hζs_ne:riemannZeta s≠0:=(by intro h;rw[h,norm_zero] at hζs_ge;linarith);refine ⟨hζs_ne,?_⟩;have h00 : ‖deriv riemannZeta s‖≤120*L^2:=by
  have h03:1-x≤ s.re:=by rw[hO];exact hre_lo
  have hG:s.re≤1+x:=by rw[hO];exact hre_hi
  refine z7 ht ?_ ?_
  · change 1-1/(2*L)≤ s.re;linarith
  ·
   have:x≤1/2:=ho.trans (by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith)
   linarith
 rw[norm_div,norm_neg]
 calc ‖deriv riemannZeta s‖ / ‖riemannZeta s‖
     ≤ (120*L^2)/m:=div_le_div₀ (by positivity) h00 h07 hζs_ge
   _=3600*K^3*L^9:=by simp only[m];field_simp[hH.ne'];ring
   _≤4*(10:ℝ)^18*L^9:=by
       simp only[K];have hL9:0≤ L^9:=by positivity
       nlinarith
lemma qA {s:ℂ} (hs:1≤ s.re):riemannZeta₁ s≠0:=by
 by_cases hs1:s=1
 · rw[hs1,riemannZeta₁_one];exact one_ne_zero
 ·
  have hne:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs
  intro h;rw[riemannZeta_eq_inv_sub_mul hs1,h,mul_zero] at hne;exact hne rfl
lemma zn :
  ∃ (δ₀ C_loc:ℝ),0< δ₀∧δ₀≤1/2∧0< C_loc ∧∀ s:ℂ,1 - δ₀≤ s.re→ s.re≤2→|s.im|≤4 → riemannZeta₁ s≠0∧‖q4 s‖≤ C_loc:=by
 let K:Set ℂ:=Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-4:ℝ) 4;have ho:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc;let U:Set ℂ:={s:ℂ | riemannZeta₁ s≠0}
 have hH:IsOpen U:=
  isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
 have hKU:K⊆U:=fun s hs=>qA hs.1.1;obtain ⟨r,hr_pos,hr_sub⟩:=ho.exists_thickening_subset_open hH hKU;let δ₀:ℝ:=min (r/2) (1/2);have hδ₀_pos:0< δ₀:=lt_min (half_pos hr_pos) (by norm_num);have hδ₀_le : δ₀≤1/2:=min_le_right _ _;let R:Set ℂ:=Set.Icc (1 - δ₀) 2 ×ℂ Set.Icc (-4:ℝ) 4;have hG:IsCompact R:=isCompact_Icc.reProdIm isCompact_Icc;have hRU:R⊆U:=by
  intro s hs;apply hr_sub;rw[Metric.mem_thickening_iff];let w:ℂ:=((max 1 s.re:ℝ):ℂ)+I*(s.im:ℂ);have hK:w.re=max 1 s.re:=by simp[w]
  have hO:w.im=s.im:=by simp[w]
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · change w.re∈Set.Icc 1 2;rw[hK];exact ⟨le_max_left _ _,max_le (by norm_num) hs.1.2⟩
  · change w.im∈Set.Icc (-4) 4;rw[hO];exact hs.2
  ·
   rw[dist_eq_norm]
   have hsw:s-w=((s.re-max 1 s.re:ℝ):ℂ):=(by apply Complex.ext <;> simp[w]);rw[hsw,Complex.norm_real,Real.norm_eq_abs];have h1:|s.re-max 1 s.re|≤ δ₀:=by
    rcases le_total 1 s.re with h | h
    · rw[max_eq_right h,sub_self,abs_zero];exact hδ₀_pos.le
    · rw[max_eq_left h,abs_of_nonpos (by linarith)];linarith[hs.1.1]
   exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
 have hV:ContinuousOn (fun s:ℂ=>‖q4 s‖) R:=by
  refine ContinuousOn.norm ?_
  intro s hs;exact (qi (hRU hs)).continuousAt.continuousWithinAt
 have hW:BddAbove ((fun s:ℂ=>‖q4 s‖) '' R):=
  (hG.image_of_continuousOn hV).bddAbove
 obtain ⟨M,hM⟩:=hW;refine ⟨δ₀,max M 1,hδ₀_pos,hδ₀_le,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩;intro s hre1 hre2 him;have hsR:s∈R:=⟨⟨hre1,hre2⟩,abs_le.mp him⟩;refine ⟨hRU hsR,?_⟩;exact (hM ⟨s,hsR,rfl⟩).trans (le_max_left _ _)
lemma qp {s:ℂ} (hs:1< s.re) :
  ‖LSeries (fun n=>(vM n:ℂ)) s‖ ≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=by
 have ho:∀ n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖ =(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by
  intro n
  by_cases hn:n=0
  · simp[LSeries.term,hn]
  ·
   simp only[LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,Real.norm_eq_abs]
   have hK:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;rw[abs_of_nonneg hΛ,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hK];rw[← Complex.ofReal_cpow hK.le,← Complex.ofReal_div,Complex.ofReal_re]
 have hH:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) s n‖):=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
 have hG:Summable (fun n:ℕ =>LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n):=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
 calc ‖LSeries (fun n=>(vM n:ℂ)) s‖
     ≤ ∑' n:ℕ,‖LSeries.term (fun k=>(vM k:ℂ)) s n‖:=
       norm_tsum_le_tsum_norm hH
   _ = ∑' n:ℕ,(LSeries.term (fun k=>(vM k:ℂ)) (s.re:ℂ) n).re:=by congr 1;ext n;exact ho n
   _=(LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)).re:=by rw[LSeries,Complex.re_tsum hG]
   _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖:=
       Complex.re_le_norm _
theorem zm :
  ∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9:=by
 obtain ⟨δ₀,C_loc,hδ₀_pos,hδ₀_le,hCloc_pos,hloc⟩:=zn;have hH:0< Real.log 4:=Real.log_pos (by norm_num);have hK:1≤ Real.log 4:=by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]
 let c_zf:ℝ:=min (1/(512*(10:ℝ)^20)) (min (1/4) (δ₀*(Real.log 4)^9));have hZ:0< c_zf:=lt_min (by positivity) (lt_min (by norm_num) (by positivity));have h06:c_zf≤1/4:=(min_le_right _ _).trans (min_le_left _ _);let C_ld:ℝ:=max C_loc (512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2);have hV:0< C_ld:=lt_of_lt_of_le hCloc_pos (le_max_left _ _);refine ⟨c_zf,C_ld,hZ,h06,hV,?_⟩;intro T hT s hre_lo hre_hi him_le;have hO:1≤ Real.log T:=hK.trans (lL (by norm_num) hT);have h04:0< Real.log T:=by linarith
 have ho:1≤(Real.log T)^9:=one_le_pow₀ hO
 by_cases him4:|s.im|≤4
 ·
  have hW:1 - δ₀≤ s.re:=by
   have h1:c_zf/(Real.log T)^9≤ δ₀:=by
    have hcz:c_zf≤ δ₀*(Real.log 4)^9:=(min_le_right _ _).trans (min_le_right _ _);have h07:(Real.log 4)^9≤(Real.log T)^9:=
     pL hH.le (lL (by norm_num) hT) 9
    rw[div_le_iff₀ (by positivity)]
    calc c_zf≤ δ₀*(Real.log 4)^9:=hcz
      _≤ δ₀*(Real.log T)^9:=by gcongr
   linarith
  obtain ⟨hne,hb⟩:=hloc s hW hre_hi him4;refine ⟨hne,?_⟩
  calc ‖q4 s‖
      ≤ C_loc:=hb
    _≤ C_ld:=le_max_left _ _
    _≤ C_ld*(Real.log T)^9:=le_mul_of_one_le_right hV.le ho
 ·
  push Not at him4
  have h08:Real.log (|s.im| + 4)≤2*Real.log T:=by
   have hsq:|s.im| + 4≤ T^2:=by nlinarith
   calc Real.log (|s.im| + 4)
       ≤ Real.log (T^2):=lL (by linarith) hsq
     _=2*Real.log T:=by rw[Real.log_pow];ring
  have h00:0< Real.log (|s.im| + 4):=by
   exact lt_of_lt_of_le (by norm_num:(0:ℝ)<2)
    (zB.le.trans (lL (by norm_num) (by linarith)))
  have h02:(Real.log (|s.im| + 4))^9≤512*(Real.log T)^9:=by
   calc (Real.log (|s.im| + 4))^9
       ≤ (2*Real.log T)^9:=pL h00.le h08 9
     _=512*(Real.log T)^9:=by ring
  let x:ℝ:=1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9)
  have h03:0< x:=by positivity
  have hG:s≠1:=(by intro h;rw[h,one_im,abs_zero] at him4;linarith);have h05 : ‖(s-1)⁻¹‖≤1:=by
   rw[norm_inv];have h1:4≤ ‖s-1‖:=by
    have:=Complex.abs_im_le_norm (s-1)
    simp only[sub_im,one_im,sub_zero] at this;linarith
   exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hsre_le:s.re≤1+x
  ·
   have hX:1-x≤ s.re:=by
    have h1:c_zf/(Real.log T)^9≤ x:=by
     have hcz:c_zf≤1/(512*(10:ℝ)^20):=min_le_left _ _
     calc c_zf/(Real.log T)^9
         ≤ (1/(512*(10:ℝ)^20))/(Real.log T)^9:=by gcongr
       _=1/((10:ℝ)^20*(512*(Real.log T)^9)):=by ring
       _≤1/((10:ℝ)^20*(Real.log (|s.im| + 4))^9):=by gcongr
    linarith
   obtain ⟨hζne,hld⟩:=jd him4.le hX hsre_le;have hζ1ne:riemannZeta₁ s≠0:=by intro h;rw[riemannZeta_eq_inv_sub_mul hG,h,mul_zero] at hζne;exact hζne rfl
   refine ⟨hζ1ne,?_⟩;rw[qz hG hζ1ne]
   calc ‖-deriv riemannZeta s/riemannZeta s-(s-1)⁻¹‖
       ≤ ‖-deriv riemannZeta s/riemannZeta s‖ + ‖(s-1)⁻¹‖:=norm_sub_le _ _
     _≤4*(10:ℝ)^18*(Real.log (|s.im| + 4))^9+1:=by gcongr
     _≤4*(10:ℝ)^18*(512*(Real.log T)^9)+1:=by gcongr
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
  ·
   push Not at hsre_le
   have hY:1< s.re:=by linarith
   have hζ1ne:riemannZeta₁ s≠0:=qA hY.le;refine ⟨hζ1ne,?_⟩;rw[qb hY];have h0c:=qp hY;have h09:LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ) =q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(s.re:ℂ)) (by simpa using hY)
    linear_combination -h
   have h0a : ‖q4 (s.re:ℂ)‖≤ C_loc:=
    (hloc (s.re:ℂ) (by simp;linarith) (by simp[hre_hi]) (by simp)).2
   have h0b : ‖((s.re:ℂ)-1)⁻¹‖≤1/x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),one_div];exact inv_anti₀ h03 (by linarith));have h0d:1/x≤512*(10:ℝ)^20*(Real.log T)^9:=(by simp only[x,one_div,inv_inv];nlinarith[h02])
   calc ‖LSeries (fun n=>(vM n:ℂ)) s-(s-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) s‖ + ‖(s-1)⁻¹‖:=
         norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (s.re:ℂ)‖ + 1:=by gcongr
     _ = ‖q4 (s.re:ℂ)+((s.re:ℂ)-1)⁻¹‖ + 1:=by rw[h09]
     _≤(‖q4 (s.re:ℂ)‖ + ‖((s.re:ℂ)-1)⁻¹‖)+1:=by gcongr;exact norm_add_le _ _
     _≤ C_loc+512*(10:ℝ)^20*(Real.log T)^9+1:=by linarith
     _≤(512*(4*(10:ℝ)^18+(10:ℝ)^20)+C_loc+2)*(Real.log T)^9:=by nlinarith[hCloc_pos,ho]
     _≤ C_ld*(Real.log T)^9:=by gcongr;exact le_max_right _ _
lemma qc {a:ℝ} (ha:0< a) (w:ℝ) :
  ∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =((a:ℂ)+(2 * π*w:ℝ)*I)⁻¹:=by
 let z:ℂ:=-((a:ℂ)+(2 * π*w:ℝ)*I);have ho:z.re<0:=by simp[z,ha]
 have heq:∀ u:ℝ,Complex.exp ((↑(-2 * π*u*w))*I)*(Real.exp (-a*u):ℂ) =Complex.exp (z*(u:ℂ)):=(by intro u;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[z];push_cast;ring);simp_rw[heq];rw[integral_exp_mul_complex_Ioi ho 0];simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero,z,neg_div_neg_eq,one_div]
lemma qC {c:ℝ} (hc:0< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have ho:∀ t:ℝ,‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖ ≤ (c*(c^2+t^2))⁻¹:=by
  intro t;rw[norm_inv,norm_mul,norm_mul];have h0:c≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I)
   simpa[abs_of_pos hc] using this
  have h1:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+1+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,one_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,one_im,mul_im,mul_one,zero_add];nlinarith);have h2:Real.sqrt (c^2+t^2)≤ ‖(c:ℂ)+2+(t:ℂ)*I‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,re_ofNat,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,im_ofNat,mul_im,mul_one,zero_add];nlinarith);have hsq:c*(c^2+t^2) ≤ ‖(c:ℂ)+(t:ℂ)*I‖ * ‖(c:ℂ)+1+(t:ℂ)*I‖ *‖(c:ℂ)+2+(t:ℂ)*I‖:=by
   have hH:c^2+t^2 ≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=by
    calc c^2+t^2
        = Real.sqrt (c^2+t^2)*Real.sqrt (c^2+t^2):=
          (Real.mul_self_sqrt (by positivity)).symm
      _≤ ‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖:=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
   calc c*(c^2+t^2)
       ≤ ‖(c:ℂ)+(t:ℂ)*I‖ *(‖(c:ℂ)+1+(t:ℂ)*I‖ * ‖(c:ℂ)+2+(t:ℂ)*I‖):=
         mul_le_mul h0 hH (by positivity) (norm_nonneg _)
     _=_:=by ring
  exact inv_anti₀ (by positivity) hsq
 have hK:Integrable (fun t:ℝ=>(c*(c^2+t^2))⁻¹):=by
  have h1:Integrable (fun t:ℝ=>(1+(t/c)^2)⁻¹):=by
   simpa[div_eq_mul_inv,mul_comm] using
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have h2:Integrable (fun t:ℝ=>(c^3)⁻¹ * (1+(t/c)^2)⁻¹):=h1.const_mul _;refine h2.congr (Eventually.of_forall fun t=>?_);field_simp[hc.ne']
 refine hK.mono' ?_ (Eventually.of_forall ho);have hG:Continuous (fun t:ℝ =>(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
  refine Continuous.inv₀ (by fun_prop) fun t=>?_
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
  · intro h;have:=congr_arg Complex.re h;simp at this;linarith
 exact hG.aestronglyMeasurable
lemma jO {c:ℝ} (hc:1< c) :
  Integrable (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
 have hc0:0< c:=by linarith
 have h3:=(qC hc0).norm.const_mul (c-1)⁻¹;refine h3.mono' ?_ (Eventually.of_forall fun t=>?_)
 ·
  have ho:Continuous (fun t:ℝ =>(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹):=by
   refine Continuous.inv₀ (by fun_prop) fun t=>?_
   refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
   · intro h;have:=congr_arg Complex.re h;simp at this;linarith
  exact ho.aestronglyMeasurable
 ·
  have hG:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)-1+(t:ℂ)*I) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[hG,mul_inv,norm_mul,norm_inv];have hH:c-1≤ ‖(c:ℂ)-1+(t:ℂ)*I‖:=by
   have:=Complex.abs_re_le_norm ((c:ℂ)-1+(t:ℂ)*I)
   simpa[abs_of_pos (show 0< c-1 by linarith)] using this
  gcongr
noncomputable def qk (c u:ℝ):ℂ:=
 if 0≤ u then (((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ) else 0
lemma zU (c:ℝ):Continuous (qk c):=by
 unfold qk;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zY {c:ℝ} (hc:0< c):Integrable (qk c):=by
 have hG:IntegrableOn (qk c) (Set.Ioi 0):=by
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/2:ℝ):ℂ)*((Real.exp (-c*u):ℂ) -
     2*(Real.exp (-(c+1)*u):ℂ)+(Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=((h1.sub (h2.const_mul (2:ℂ))).add h3).const_mul ((1/2:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=by rw[← Real.exp_add];congr 1;ring
  have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have hK:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=(by rw[← he1,← he2];ring);exact_mod_cast hK.symm
 have hO:IntegrableOn (qk c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[qk]
  · simp[qk,not_le.mpr hlt]
 have ho:IntegrableOn (qk c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma ju {c:ℝ} (hc:0< c) (w:ℝ) :
  𝓕 (qk c) w =(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • qk c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*qk c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*qk c u):=by
   refine (zY hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zU c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*qk c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[qk]
   · simp[qk,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hO:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*qk c u)
   (fun u:ℝ=>((1/2:ℝ):ℂ)*((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
     2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) +Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[qk,hu0,↓reduceIte];have hH:(1/2:ℝ)*Real.exp (-c*u)*(1-Real.exp (-u))^2 =(1/2:ℝ)*(Real.exp (-c*u)-2*Real.exp (-(c+1)*u)+Real.exp (-(c+2)*u)):=by
   have he1:Real.exp (-c*u)*Real.exp (-u)=Real.exp (-(c+1)*u):=(by rw[← Real.exp_add];congr 1;ring);have he2:Real.exp (-c*u)*Real.exp (-u)^2=Real.exp (-(c+2)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← he1,← he2];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hO,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi1:=hi c hc;have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>2*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 2;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ) -
   2*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hi1.sub hK
 rw[integral_add hV hi3,integral_sub hi1 hK,integral_const_mul,qc hc w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have h1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have h2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have h3:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have h4:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[h1,h2,h3,h4];push_cast;field_simp[hs0,hs1,hs2];ring
lemma jU {c:ℝ} (hc:0< c) {x:ℝ} (hx:0< x) {n:ℕ} (hn:1≤ n) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =if (n:ℝ)≤ x then (((1/2:ℝ)*(x-(n:ℝ))^2:ℝ):ℂ) else 0:=by
 have hG:Integrable (𝓕 (qk c)):=by
  have h05 : 𝓕 (qk c)=fun w:ℝ =>(((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact ju hc w);rw[h05];exact (qC hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h06:=(zU c).fourierInv_fourier_eq (zY hc) hG;have ho:(0:ℝ)<(n:ℝ):=by positivity
 let u:ℝ:=Real.log (x/(n:ℝ));have hK:=congr_fun h06 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[ju hc] at hK;have h07:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = qk c u:=(by rw[← hK,h07,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2)*(n:ℝ)^(-c):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I)*(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;rw[div_eq_mul_inv,← mul_assoc];congr 1;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx.ne';have hZ:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);rw[Complex.cpow_def_of_ne_zero hY,Complex.cpow_def_of_ne_zero hZ,← Complex.exp_add];have h00:Complex.log (x:ℂ)=(Real.log x:ℂ):=(Complex.ofReal_log hx.le).symm;have h02:Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ):=by rw[← Complex.ofReal_natCast,Complex.ofReal_log ho.le]
  rw[h00,h02];have hA:A=Complex.exp ((Real.log x:ℂ)*((c:ℂ)+2)+(Real.log (n:ℝ):ℂ)*(-(c:ℂ))):=by simp only[A,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];rw[Complex.ofReal_exp];congr 1;push_cast;ring
  rw[hA,← Complex.exp_add];congr 1;have h03:u=Real.log x-Real.log (n:ℝ):=Real.log_div hx.ne' ho.ne';rw[h03];push_cast;ring
 simp_rw[hO] at hH;rw[hH]
 by_cases hnx:(n:ℝ)≤ x
 ·
  have h04:0≤ u:=Real.log_nonneg ((one_le_div ho).mpr hnx)
  simp only[qk,h04,hnx,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-c*u)=x^(-c)*(n:ℝ)^c:=by rw[show u=Real.log x-Real.log (n:ℝ) from Real.log_div hx.ne' ho.ne',Real.rpow_def_of_pos hx,Real.rpow_def_of_pos ho,← Real.exp_add];congr 1;ring
  have h2:Real.exp (-u)=(n:ℝ)/x:=(by rw[show u=Real.log (x/(n:ℝ)) from rfl,Real.exp_neg,Real.exp_log (div_pos hx ho),inv_div]);rw[h1,h2];have h3:x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)=x^2:=by
   have hx1:x^(c+2)*x^(-c)=x^(2:ℝ):=(by rw[← Real.rpow_add hx];congr 1;ring);have hn1:(n:ℝ)^(-c)*(n:ℝ)^c=1:=(by rw[← Real.rpow_add ho,neg_add_cancel,Real.rpow_zero])
   calc x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c)
       = (x^(c+2)*x^(-c))*((n:ℝ)^(-c)*(n:ℝ)^c):=by ring
     _=x^(2:ℝ)*1:=by rw[hx1,hn1]
     _=x^2:=by rw[mul_one,Real.rpow_two]
  have h4:x^2*(1-(n:ℝ)/x)^2=(x-(n:ℝ))^2:=(by field_simp[hx.ne'])
  calc x^(c+2)*(n:ℝ)^(-c)*((1/2:ℝ)*(x^(-c)*(n:ℝ)^c)*(1-(n:ℝ)/x)^2)
      = (1/2:ℝ)*(x^(c+2)*(n:ℝ)^(-c)*(x^(-c)*(n:ℝ)^c))*(1-(n:ℝ)/x)^2:=by ring
    _=(1/2:ℝ)*(x^2*(1-(n:ℝ)/x)^2):=by rw[h3];ring
    _=(1/2:ℝ)*(x-(n:ℝ))^2:=by rw[h4]
 ·
  have hW : ¬ 0≤ u:=by
   push Not at hnx ⊢;exact Real.log_neg (div_pos hx ho) ((div_lt_one ho).mpr hnx)
  simp[qk,hW,hnx]
noncomputable def ql (c u:ℝ):ℂ:=
 if 0≤ u then (((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ) else 0
lemma zT (c:ℝ):Continuous (ql c):=by
 unfold ql;refine continuous_if_le continuous_const continuous_id
  (by fun_prop:Continuous fun u:ℝ =>(((1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3:ℝ):ℂ)).continuousOn
  continuousOn_const ?_
 intro u hu;rw[← hu];simp
lemma zW {c:ℝ} (hc:1< c):Integrable (ql c):=by
 have hG:IntegrableOn (ql c) (Set.Ioi 0):=by
  have h0:IntegrableOn (fun u:ℝ=>(Real.exp (-(c-1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c-1)) (by linarith) 0)
  have h1:IntegrableOn (fun u:ℝ=>(Real.exp (-c*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-c) (by linarith) 0)
  have h2:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+1)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+1)) (by linarith) 0)
  have h3:IntegrableOn (fun u:ℝ=>(Real.exp (-(c+2)*u):ℂ)) (Set.Ioi 0):=
   Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_Ioi (a:=-(c+2)) (by linarith) 0)
  have hH:IntegrableOn
    (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Real.exp (-(c-1)*u):ℂ) -
     3*(Real.exp (-c*u):ℂ)+3*(Real.exp (-(c+1)*u):ℂ)) -
     (Real.exp (-(c+2)*u):ℂ)))
    (Set.Ioi 0):=
   (((h0.sub (h1.const_mul (3:ℂ))).add (h2.const_mul (3:ℂ))).sub h3).const_mul ((1/6:ℝ):ℂ)
  refine hH.congr_fun (fun u hu=>?_) measurableSet_Ioi;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hK:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  exact_mod_cast hK.symm
 have hO:IntegrableOn (ql c) (Set.Ioi 0)ᶜ:=by
  have h0:IntegrableOn (fun _:ℝ=>(0:ℂ)) (Set.Ioi 0)ᶜ:=integrableOn_zero;refine h0.congr_fun (fun u hu=>?_) measurableSet_Ioi.compl;have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
  · simp[ql]
  · simp[ql,not_le.mpr hlt]
 have ho:IntegrableOn (ql c) (Set.Ioi 0∪(Set.Ioi 0)ᶜ):=
  integrableOn_union.mpr ⟨hG,hO⟩
 rwa[Set.union_compl_self,integrableOn_univ] at ho
lemma jt {c:ℝ} (hc:1< c) (w:ℝ) :
  𝓕 (ql c) w =(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹:=by
 rw[Real.fourier_real_eq_integral_exp_smul];have ho:∫ u:ℝ,Complex.exp (↑(-2 * π*u*w)*I) • ql c u =∫ u:ℝ in Set.Ioi (0:ℝ),Complex.exp (↑(-2 * π*u*w)*I)*ql c u:=by
  have hG:Integrable (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*ql c u):=by
   refine (zW hc).norm.mono' ?_ (Eventually.of_forall fun u=>?_)
   · exact ((by fun_prop:Continuous fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)).mul (zT c)).aestronglyMeasurable
   · rw[norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simp_rw[smul_eq_mul]
  conv_lhs =>
   rw[← Measure.restrict_univ (μ:=volume),← Set.union_compl_self (Set.Ioi (0:ℝ))]
  rw[setIntegral_union disjoint_compl_right measurableSet_Ioi.compl
    hG.integrableOn hG.integrableOn]
  have h0:∫ u:ℝ in (Set.Ioi (0:ℝ))ᶜ,Complex.exp (↑(-2 * π*u*w)*I)*ql c u=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>?_
   have hle:u≤0:=not_lt.mp hu;rcases hle.eq_or_lt with rfl | hlt
   · simp[ql]
   · simp[ql,not_le.mpr hlt]
  rw[h0,add_zero]
 rw[ho];have hX:Set.EqOn
   (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I)*ql c u)
   (fun u:ℝ=>((1/6:ℝ):ℂ)*(((Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
     3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ))) -
    Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+2)*u):ℂ)))
   (Set.Ioi 0):=by
  intro u hu;have hu0:0≤ u:=le_of_lt (Set.mem_Ioi.mp hu);simp only[ql,hu0,↓reduceIte];have hH:(1/6:ℝ)*Real.exp (-(c-1)*u)*(1-Real.exp (-u))^3 =(1/6:ℝ)*(Real.exp (-(c-1)*u)-3*Real.exp (-c*u) +3*Real.exp (-(c+1)*u)-Real.exp (-(c+2)*u)):=by
   have e1:Real.exp (-(c-1)*u)*Real.exp (-u)=Real.exp (-c*u):=(by rw[← Real.exp_add];congr 1;ring);have e2:Real.exp (-(c-1)*u)*Real.exp (-u)^2=Real.exp (-(c+1)*u):=(by rw[sq,← Real.exp_add,← Real.exp_add];congr 1;ring);have e3:Real.exp (-(c-1)*u)*Real.exp (-u)^3=Real.exp (-(c+2)*u):=(by rw[pow_three,← Real.exp_add,← Real.exp_add,← Real.exp_add];congr 1;ring);rw[← e1,← e2,← e3];ring
  rw[hH];push_cast;ring
 rw[setIntegral_congr_fun measurableSet_Ioi hX,integral_const_mul];have hi:∀ a:ℝ,0< a → IntegrableOn (fun u:ℝ=>Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-a*u):ℂ)) (Set.Ioi 0):=by
  intro a ha;have h1:=integrableOn_exp_mul_complex_Ioi
   (a:=-((a:ℂ)+(2 * π*w:ℝ)*I)) (by simp[ha]) 0
  refine h1.congr_fun (fun u _=>?_) measurableSet_Ioi;dsimp only;rw[Complex.ofReal_exp,← Complex.exp_add];congr 1;push_cast;ring
 have hi0:=hi (c-1) (by linarith);have hi1:=hi c (by linarith);have hi2:=hi (c+1) (by linarith);have hi3:=hi (c+2) (by linarith);have hK:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-c*u):ℂ))) (Set.Ioi 0):=hi1.const_mul 3;have hO:IntegrableOn (fun u:ℝ=>3*(Complex.exp (↑(-2 * π*u*w)*I) *(Real.exp (-(c+1)*u):ℂ))) (Set.Ioi 0):=hi2.const_mul 3;have hV:IntegrableOn (fun u:ℝ =>Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
   3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ)))
   (Set.Ioi 0):=hi0.sub hK
 have hW:IntegrableOn (fun u:ℝ =>(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c-1)*u):ℂ) -
    3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-c*u):ℂ))) +3*(Complex.exp (↑(-2 * π*u*w)*I)*(Real.exp (-(c+1)*u):ℂ)))
   (Set.Ioi 0):=hV.add hO
 rw[integral_sub hW hi3,integral_add hV hO,integral_sub hi0 hK,integral_const_mul,integral_const_mul,qc (by linarith:0< c-1) w,qc (by linarith:0< c) w,qc (by linarith:0< c+1) w,qc (by linarith:0< c+2) w];set s:ℂ:=(c:ℂ)+(2 * π*w:ℝ)*I;have hY:s-1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs0:s≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs1:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have hs2:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp[s] at this;linarith
 have e0:((c-1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s-1:=(by simp only[s];push_cast;ring);have e1:((c+1:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+1:=(by simp only[s];push_cast;ring);have e2:((c+2:ℝ):ℂ)+(2 * π*w:ℝ)*I=s+2:=(by simp only[s];push_cast;ring);have f0:(c:ℂ)-1+(2 * π*w:ℝ)*I=s-1:=by simp only[s];ring
 have f1:(c:ℂ)+1+(2 * π*w:ℝ)*I=s+1:=by simp only[s];ring
 have f2:(c:ℂ)+2+(2 * π*w:ℝ)*I=s+2:=by simp only[s];ring
 rw[e0,e1,e2,f0,f1,f2];push_cast;field_simp[hY,hs0,hs1,hs2];ring
lemma jX {c:ℝ} (hc:1< c) {x:ℝ} (hx:1≤ x) :
  (2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)) =(((1/6:ℝ)*(x-1)^3:ℝ):ℂ):=by
 have hG:Integrable (𝓕 (ql c)):=by
  have hZ : 𝓕 (ql c)=fun w:ℝ =>(((c:ℂ)-1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+1+((2 * π*w:ℝ):ℂ)*I) *((c:ℂ)+2+((2 * π*w:ℝ):ℂ)*I))⁻¹:=(by ext w;exact jt hc w);rw[hZ];exact (jO hc).comp_mul_left' (by positivity:(2 * π : ℝ)≠0)
 have h00:=(zT c).fourierInv_fourier_eq (zW hc) hG;have ho:0< x:=by linarith
 let u:ℝ:=Real.log x;have hW:0≤ u:=Real.log_nonneg hx;have hK:=congr_fun h00 u;rw[Real.fourierInv_eq'] at hK;simp only[RCLike.inner_apply,conj_trivial,smul_eq_mul] at hK;simp_rw[jt hc] at hK;have h02:∫ w:ℝ,Complex.exp (↑(2 * π*(u*w))*I) *(((c:ℂ)-1+(2 * π*w:ℝ)*I) *((c:ℂ)+(2 * π*w:ℝ)*I) *((c:ℂ)+1+(2 * π*w:ℝ)*I) *((c:ℂ)+2+(2 * π*w:ℝ)*I))⁻¹ =(2 * π : ℝ)⁻¹ • ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹:=by
  have hV:=Measure.integral_comp_mul_left
   (fun t:ℝ=>Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹)
   (2 * π)
  rw[abs_of_pos (by positivity:(0:ℝ)<(2 * π)⁻¹)] at hV
  convert hV using 1
  congr 1;ext w;congr 1;congr 1;push_cast;ring
 have hX:(2 * π : ℂ)⁻¹ * ∫ t:ℝ,Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹ = ql c u:=(by rw[← hK,h02,Complex.real_smul];push_cast;rfl);let A:ℂ:=((x:ℝ)^(c+2):ℝ);have hH:=congr_arg (fun z:ℂ=>A*z) hX;rw[← mul_assoc,mul_comm A _,mul_assoc,← integral_const_mul] at hH;have hO:∀ t:ℝ,A*(Complex.exp (↑(u*t)*I) *(((c:ℂ)-1+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹) =((c:ℂ)+(t:ℂ)*I-1)⁻¹ *(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by
  intro t;have hY:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ho.ne';have h03:A*Complex.exp (↑(u*t)*I) =(x:ℂ)^((c:ℂ)+2+(t:ℂ)*I):=by rw[Complex.cpow_def_of_ne_zero hY,← Complex.ofReal_log ho.le];simp only[A,Real.rpow_def_of_pos ho,Complex.ofReal_exp,← Complex.exp_add];congr 1;simp only[u];push_cast;ring
  have h04:((c:ℂ)-1+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I) =((c:ℂ)+(t:ℂ)*I-1) *(((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I)):=by ring
  rw[h04,mul_inv,← mul_assoc,h03,div_eq_mul_inv];ring
 simp_rw[hO] at hH;rw[hH];simp only[ql,hW,↓reduceIte,A];rw[← Complex.ofReal_mul];congr 1;have h1:Real.exp (-(c-1)*u)=x^(1-c):=by rw[Real.rpow_def_of_pos ho];congr 1;simp only[u];ring
 have h2:Real.exp (-u)=x⁻¹:=(by rw[Real.exp_neg,Real.exp_log ho]);rw[h1,h2];have h3:x^(c+2)*x^(1-c)=x^3:=by
  rw[← Real.rpow_add ho,show (c+2)+(1-c)=(3:ℝ) by ring]
  norm_cast
 have h4:x^3*(1-x⁻¹)^3=(x-1)^3:=(by field_simp[ho.ne'])
 calc x^(c+2)*((1/6:ℝ)*x^(1-c)*(1-x⁻¹)^3)
     = (1/6:ℝ)*(x^(c+2)*x^(1-c))*(1-x⁻¹)^3:=by ring
   _=(1/6:ℝ)*(x^3*(1-x⁻¹)^3):=by rw[h3];ring
   _=(1/6:ℝ)*(x-1)^3:=by rw[h4]
noncomputable def z2 (x:ℝ):ℝ:=
 ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*(x-(n:ℝ))^2
noncomputable def q6 (x:ℝ) (s:ℂ):ℂ:=
 q4 s*(x:ℂ)^(s+2)/(s*(s+1)*(s+2))
lemma j5 {c x:ℝ} (hc:1< c) (hx:1≤ x) :
  (((z2 x-(1/6:ℝ)*(x-1)^3:ℝ):ℂ)) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I):=by
 have hG:0< x:=by linarith
 have hc0:0< c:=by linarith
 let K:ℂ→ ℂ:=fun s=>(x:ℂ)^(s+2)/(s*(s+1)*(s+2));let F:ℕ→ ℝ→ ℂ:=fun n t =>LSeries.term (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) n *K ((c:ℂ)+(t:ℂ)*I);have hX:∀ n:ℕ,AEStronglyMeasurable (F n) volume:=by
  intro n
  by_cases hn:n=0
  ·
   have h0:F n=fun _=>0:=by ext t;simp[F,LSeries.term,hn]
   rw[h0];exact aestronglyMeasurable_const
  ·
   have h00:Continuous (F n):=by
    simp only[F,LSeries.term,hn,↓reduceIte,K];have h1:Continuous (fun t:ℝ=>(n:ℂ)^((c:ℂ)+(t:ℂ)*I)):=by have h04:(n:ℂ)∈slitPlane:=Or.inl (by simp;exact nP hn);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>h04)
    have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=(by have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine Continuous.cpow continuous_const (by fun_prop) (fun _=>hH));have h0d:∀ t:ℝ,(n:ℂ)^((c:ℂ)+(t:ℂ)*I)≠0:=(by intro t;rw[Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)];exact Complex.exp_ne_zero _);have h0e:∀ t:ℝ,((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)≠0:=by
     intro t;refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact (continuous_const.div h1 h0d).mul (h2.div (by fun_prop) h0e)
   exact h00.aestronglyMeasurable
 have hO:Integrable (fun t:ℝ=>‖K ((c:ℂ)+(t:ℂ)*I)‖):=by
  have h06:∀ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖ =x^(c+2) * ‖(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))⁻¹‖:=by
   intro t;simp only[K,norm_div,norm_inv];rw[Complex.norm_cpow_eq_rpow_re_of_pos hG,div_eq_mul_inv];have hre:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
   have h0f:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
   rw[hre,h0f]
  simp_rw[h06];exact (qC hc0).norm.const_mul _
 have ho:(∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ)≠⊤:=by
  let M:ℝ:=∫ t:ℝ,‖K ((c:ℂ)+(t:ℂ)*I)‖;have h0a:0≤ M:=integral_nonneg fun _=>norm_nonneg _;have h02:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ =ENNReal.ofReal (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=by
   intro n;have h07:∀ t:ℝ,‖F n t‖ =‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
    intro t;simp only[F,norm_mul];congr 1
    by_cases hn:n=0
    · simp[LSeries.term,hn]
    ·
     simp only[LSeries.term,hn,↓reduceIte,norm_div]
     have h05:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (nP hn);rw[← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h05,Complex.norm_cpow_eq_rpow_re_of_pos h05];simp
   simp_rw[← ofReal_norm,h07];rw[ENNReal.ofReal_mul (norm_nonneg _)];have h1:∀ t:ℝ,ENNReal.ofReal
     (‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖) =ENNReal.ofReal ‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ *ENNReal.ofReal ‖K ((c:ℂ)+(t:ℂ)*I)‖:=fun t =>ENNReal.ofReal_mul (norm_nonneg _)
   simp_rw[h1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];congr 1;rw[← ofReal_integral_eq_lintegral_ofReal hO (Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw[h02];have h0b:Summable (fun n:ℕ =>‖LSeries.term (fun k=>(vM k:ℂ)) (c:ℂ) n‖ * M):=
   (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(c:ℂ)) (by simpa using hc)).norm.mul_right M
  rw[← ENNReal.ofReal_tsum_of_nonneg (fun n=>mul_nonneg (norm_nonneg _) h0a) h0b];exact ENNReal.ofReal_ne_top
 have hY:=integral_tsum hX ho;have hV:∀ n:ℕ,(2 * π : ℂ)⁻¹ * ∫ t:ℝ,F n t =if 1≤ n∧(n:ℝ)≤ x then
    (((1/2:ℝ)*vM n*(x-(n:ℝ))^2:ℝ):ℂ)
   else 0:=by
  intro n
  by_cases hn:n=0
  · simp[F,LSeries.term,hn]
  ·
   have hn1:1≤ n:=nP hn
   have h08:∀ t:ℝ,F n t =(vM n:ℂ) *((x:ℂ)^((c:ℂ)+2+(t:ℂ)*I) *(n:ℂ)^(-((c:ℂ)+(t:ℂ)*I)) /(((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I))):=by
    intro t;simp only[F,LSeries.term,hn,↓reduceIte,K,Complex.cpow_neg];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
    have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
    rw[h1,h2];ring
   simp_rw[h08];rw[integral_const_mul,← mul_assoc,mul_comm (2 * π : ℂ)⁻¹ _,mul_assoc,jU hc0 hG hn1]
   by_cases hnx:(n:ℝ)≤ x
   ·
    simp only[hn1,hnx,and_self,↓reduceIte]
    push_cast;ring
   · simp[hnx]
 have h03:((z2 x:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by
  have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=(by ext t;simp only[F,LSeries,tsum_mul_right]);rw[← hK,hY,← tsum_mul_left];simp_rw[hV];rw[tsum_eq_sum (s:=Finset.Icc 1 (Nat.floor x))]
  ·
   simp only[z2,Complex.ofReal_sum]
   refine Finset.sum_congr rfl fun n hn=>?_
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;simp[hn1,hnx]
  ·
   intro n hn
   simp only[Finset.mem_Icc,not_and_or,not_le] at hn
   by_cases hn1:1≤ n
   ·
    have hgt:Nat.floor x< n:=hn.resolve_left (not_lt.mpr hn1)
    have h0c:x<(n:ℝ):=(Nat.floor_lt hG.le).mp hgt;simp[not_le.mpr h0c]
   · simp[hn1]
 have h4:=jX hc hx;have h09:Integrable (fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I)‖ ≤ ‖LSeries (fun k=>(vM k:ℂ)) (c:ℂ)‖ *‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul];have hre:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   have hle:=qp (s:=(c:ℂ)+(t:ℂ)*I) (by rw[hre];exact hc);rw[hre] at hle;gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have hK:(fun t:ℝ=>∑' n:ℕ,F n t) =fun t:ℝ =>LSeries (fun k=>(vM k:ℂ)) ((c:ℂ)+(t:ℂ)*I) *K ((c:ℂ)+(t:ℂ)*I):=by ext t;simp only[F,LSeries,tsum_mul_right]
  rw[← hK];exact AEStronglyMeasurable.tsum hX
 have hZ:Integrable (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
  have hW:∀ t:ℝ,‖((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)‖ ≤ (c-1)⁻¹ * ‖K ((c:ℂ)+(t:ℂ)*I)‖:=by
   intro t;rw[norm_mul,norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
    have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
    simpa[abs_of_pos (show 0< c-1 by linarith)] using this
   gcongr
  refine (hO.const_mul _).mono' ?_ (Eventually.of_forall hW);have h00:Continuous (fun t:ℝ =>((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I)):=by
   have h1:Continuous (fun t:ℝ=>((c:ℂ)+(t:ℂ)*I-1)⁻¹):=by
    refine Continuous.inv₀ (by fun_prop) fun t=>?_
    intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h2:Continuous (fun t:ℝ=>K ((c:ℂ)+(t:ℂ)*I)):=by
    simp only[K];have hH:(x:ℂ)∈slitPlane:=Or.inl (by simp[hG]);refine (Continuous.cpow continuous_const (by fun_prop) (fun _=>hH)).div (by fun_prop) fun t=>?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
    · intro h;have:=congr_arg Complex.re h;simp at this;linarith
   exact h1.mul h2
  exact h00.aestronglyMeasurable
 have h4':(((1/6:ℝ)*(x-1)^3:ℝ):ℂ) =(2 * π : ℂ)⁻¹ * ∫ t:ℝ,((c:ℂ)+(t:ℂ)*I-1)⁻¹ * K ((c:ℂ)+(t:ℂ)*I):=by
  rw[← h4];congr 1;congr 1;ext t;simp only[K];have h1:(c:ℂ)+(t:ℂ)*I+2=(c:ℂ)+2+(t:ℂ)*I:=by ring
  have h2:(c:ℂ)+(t:ℂ)*I+1=(c:ℂ)+1+(t:ℂ)*I:=by ring
  rw[h1,h2];ring
 rw[Complex.ofReal_sub,h03,h4',← mul_sub,← integral_sub h09 hZ];congr 1;congr 1;ext t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[hc]
 rw[q6,qb hre];simp only[K];ring
lemma qU {u:ℝ} (hu:0< u) (m:ℕ) :
  Real.exp (-u)≤(m.factorial:ℝ)/u^m:=by
 have h1:u^m/(m.factorial:ℝ)≤ Real.exp u:=
  Real.pow_div_factorial_le_exp u hu.le m
 rw[Real.exp_neg,le_div_iff₀ (pow_pos hu m)];have h2:u^m≤(m.factorial:ℝ)*Real.exp u:=by
  have hf:(0:ℝ)<(m.factorial:ℝ):=by positivity
  rwa[div_le_iff₀ hf,mul_comm] at h1
 have h3:=mL h2 (inv_nonneg.mpr (eP u).le);rw[mul_left_comm,inv_mul_cancel₀ (eP u).ne',mul_one] at h3;simpa[mul_comm] using h3
private lemma qq (m:ℕ) :
  ∃ K:ℝ,0< K∧∀ {u:ℝ},0< u→ Real.exp (-u)≤ K/u^m:=
 ⟨(m.factorial:ℝ),Nat.cast_pos.mpr (Nat.factorial_pos m),fun hu=>qU hu m⟩
private lemma j1
  {c_zf C_ld:ℝ} (hc_pos:0< c_zf) (hc_le:c_zf≤1/4) (hC_pos:0< C_ld)
  (hzf:∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*(Real.log T)^9)
  {x:ℝ} (hxX0:Real.exp ((2:ℝ)^11)≤ x) :
  let u:ℝ:=(Real.log x)^((1:ℝ)/11)
  let T:ℝ:=Real.exp u
  let c:ℝ:=1+1/Real.log x
  ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 +2*(C_ld*u^9*Real.exp 1*x^3/T^3) +C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
  let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0i:2≤ X0:=by
   have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
   have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
   exact h2.trans (Real.exp_le_exp.mpr h1)
  have hx2:2≤ x:=h0i.trans hxX0;have hx1:1≤ x:=by linarith
  have hK:0< x:=by linarith
  have h09:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have hH:0< Real.log x:=by linarith
  intro u T c;have h0j:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) h09 (by positivity)
  have h0k:0< u:=by linarith
  have h0x:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul hH.le];norm_num);have h0l:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0j)
  have ho:0< T:=by linarith
  have h0h:Real.log T=u:=Real.log_exp u;have h0a:1< c:=by simp only[c];linarith[div_pos one_pos hH]
  have h0b:c≤2:=by
   simp only[c]
   have:1/Real.log x≤1:=by rw[div_le_one hH];linarith
   linarith
  let σ₁:ℝ:=1-c_zf/u^9;have hσ1_ge:3/4≤ σ₁:=by
   simp only[σ₁];have hu9:1≤ u^9:=one_le_pow₀ (by linarith);have h1g:c_zf/u^9≤1/4:=by
    calc c_zf/u^9≤ c_zf/1:=dL hc_pos.le one_pos hu9
      _=c_zf:=div_one _
      _≤1/4:=hc_le
   linarith
  have hσ1_lt_c : σ₁< c:=by
   have:0< c_zf/u^9:=by positivity
   linarith
  have hW:∀ s∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T,riemannZeta₁ s≠0∧‖q4 s‖≤ C_ld*u^9:=(by intro s hs;rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)] at hs;have h:=hzf T h0l s (by rw[h0h];exact hs.1.1) (hs.1.2.trans h0b) (abs_le.mpr hs.2);rwa[h0h] at h);have hX:DifferentiableOn ℂ (q6 x) (Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T):=by
   intro s hs;have h0e:0< s.re:=by rw[Set.uIcc_of_le hσ1_lt_c.le] at hs;linarith[hs.1.1]
   have h0y:s≠0:=by intro h;rw[h,zero_re] at h0e;linarith
   have h0z:s+1≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have h14:s+2≠0:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
   have hd1:DifferentiableAt ℂ q4 s:=
    qi (hW s hs).1
   have hd2:DifferentiableAt ℂ (fun z:ℂ=>(x:ℂ)^(z+2)) s:=
    (differentiableAt_const _).cpow (differentiableAt_id.add (differentiableAt_const _))
     (Or.inl (by simp[hK]))
   have hd3:DifferentiableAt ℂ (fun z:ℂ=>z*(z+1)*(z+2)) s:=by fun_prop
   exact ((hd1.mul hd2).div hd3 (mul_ne_zero (mul_ne_zero h0y h0z) h14)).differentiableWithinAt
  let z0:ℂ:=(σ₁:ℂ)+(-T:ℝ)*I;let w0:ℂ:=(c:ℂ)+(T:ℝ)*I;have h03:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn (q6 x) z0 w0
   (by simpa[z0,w0] using hX)
  simp only[z0,w0,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,smul_eq_mul] at h03;have h0s:∫ y:ℝ in (-T)..T,q6 x ((c:ℂ)+(y:ℂ)*I) =(∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)) +I*((∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I)) -
     (∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I))):=by
   have h1:=congr_arg (fun a:ℂ=>-I*a) h03;simp only[mul_zero,mul_sub,mul_add,neg_mul,← mul_assoc,Complex.I_mul_I] at h1
   linear_combination h1
  have h17 : ‖q4 (c:ℂ)‖≤ C_ld*(Real.log 4)^9:=by
   have h4:=hzf 4 le_rfl (c:ℂ) (by
    simp only[ofReal_re]
    have:0≤ c_zf/(Real.log 4)^9:=by positivity
    linarith) (by simpa using h0b) (by simp)
   exact h4.2
  have h0m : ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ ≤ C_ld*(Real.log 4)^9+Real.log x:=by
   have h18:LSeries (fun n=>(vM n:ℂ)) (c:ℂ) =q4 (c:ℂ)+((c:ℂ)-1)⁻¹:=by
    have h:=qb (s:=(c:ℂ)) (by simpa using h0a)
    linear_combination -h
   have h1a : ‖((c:ℂ)-1)⁻¹‖ = Real.log x:=(by rw[← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,Real.norm_eq_abs,show c-1=1/Real.log x by simp only[c];ring,abs_of_pos (by positivity),one_div,inv_inv]);rw[h18]
   calc ‖q4 (c:ℂ)+((c:ℂ)-1)⁻¹‖
       ≤ ‖q4 (c:ℂ)‖ + ‖((c:ℂ)-1)⁻¹‖:=norm_add_le _ _
     _≤ C_ld*(Real.log 4)^9+Real.log x:=by linarith
  have hO:∀ t:ℝ,‖q4 ((c:ℂ)+(t:ℂ)*I)‖ ≤ C_ld*(Real.log 4)^9+2*Real.log x:=by
   intro t;have hre:1<((c:ℂ)+(t:ℂ)*I).re:=by simp[h0a]
   rw[qb hre];have hL:=qp hre;have h0n:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
   rw[h0n] at hL;have h1b : ‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖≤ Real.log x:=by
    rw[norm_inv];have h1:c-1≤ ‖(c:ℂ)+(t:ℂ)*I-1‖:=by
     have:=Complex.abs_re_le_norm ((c:ℂ)+(t:ℂ)*I-1)
     simpa[abs_of_pos (show 0< c-1 by linarith)] using this
    have h2:(‖(c:ℂ)+(t:ℂ)*I-1‖)⁻¹≤(c-1)⁻¹:=
     inv_anti₀ (by linarith) h1
    rwa[show c-1=1/Real.log x by simp only[c];ring,one_div,inv_inv] at h2
   calc ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I) -
         ((c:ℂ)+(t:ℂ)*I-1)⁻¹‖
       ≤ ‖LSeries (fun n=>(vM n:ℂ)) ((c:ℂ)+(t:ℂ)*I)‖ +‖((c:ℂ)+(t:ℂ)*I-1)⁻¹‖:=norm_sub_le _ _
     _≤ ‖LSeries (fun n=>(vM n:ℂ)) (c:ℂ)‖ + Real.log x:=by gcongr
     _≤ C_ld*(Real.log 4)^9+2*Real.log x:=by linarith
  have hG:Integrable (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   let Mline:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*x^(c+2);refine ((qC (by linarith:0< c)).norm.const_mul Mline).mono' ?_
    (Eventually.of_forall fun t=>?_)
   ·
    have h0t:Continuous (fun t:ℝ=>q6 x ((c:ℂ)+(t:ℂ)*I)):=by
     unfold q6;have h1:Continuous (fun t:ℝ=>q4 ((c:ℂ)+(t:ℂ)*I)):=by
      rw[continuous_iff_continuousAt];intro t;have h1c:1≤((c:ℂ)+(t:ℂ)*I).re:=by simp;linarith
      have hne:riemannZeta₁ ((c:ℂ)+(t:ℂ)*I)≠0:=by
       have hs1:(c:ℂ)+(t:ℂ)*I≠1:=(by intro h;have:=congr_arg Complex.re h;simp at this;linarith);have hζ:=riemannZeta_ne_zero_of_one_le_re h1c;intro h0;rw[riemannZeta_eq_inv_sub_mul hs1,h0,mul_zero] at hζ;exact hζ rfl
      have h0o:Continuous (fun t:ℝ=>(c:ℂ)+(t:ℂ)*I):=by fun_prop
      exact (qi hne).continuousAt.comp
       (f:=fun t:ℝ=>(c:ℂ)+(t:ℂ)*I) h0o.continuousAt
     have h2:Continuous (fun t:ℝ=>(x:ℂ)^((c:ℂ)+(t:ℂ)*I+2)):=
      Continuous.cpow continuous_const (by fun_prop) (fun _=>Or.inl (by simp[hK]))
     refine (h1.mul h2).div (by fun_prop) fun t=>?_
     refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
     · intro h;have:=congr_arg Complex.re h;simp at this;linarith
    exact h0t.aestronglyMeasurable
   ·
    simp only[q6,norm_div,norm_inv]
    rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,div_eq_mul_inv];have h1d:((c:ℂ)+(t:ℂ)*I+2).re=c+2:=by simp
    have h02:((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2) =((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+1+(t:ℂ)*I) *((c:ℂ)+2+(t:ℂ)*I):=by ring
    rw[h1d,h02];have hbn:=hO t;have hxp:0≤ x^(c+2):=Real.rpow_nonneg hK.le _;have h0f:0≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+1+(t:ℂ)*I)*((c:ℂ)+2+(t:ℂ)*I)‖⁻¹:=
     inv_nonneg.mpr (norm_nonneg _)
    exact mR (mR hbn hxp) h0f
  have h00:∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I) =(∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in (-T)..T,q6 x ((c:ℂ)+(t:ℂ)*I)) +(∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)):=by
   have hu1:Set.Iic (-T)∪Set.Ioc (-T) T=Set.Iic T:=Set.Iic_union_Ioc_eq_Iic (by linarith);have hu2:Set.Iic T∪Set.Ioi T=Set.univ:=Set.Iic_union_Ioi;have hd1:Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge ht1 ht2.1
   have hd2:Disjoint (Set.Iic T) (Set.Ioi T):=
    Set.disjoint_left.mpr fun t ht1 ht2=>not_lt_of_ge (Set.mem_Iic.mp ht1) (Set.mem_Ioi.mp ht2)
   conv_lhs=>rw[← Measure.restrict_univ (μ:=volume),← hu2]
   rw[setIntegral_union hd2 measurableSet_Ioi hG.integrableOn hG.integrableOn,← hu1,setIntegral_union hd1 measurableSet_Ioc hG.integrableOn hG.integrableOn,intervalIntegral.integral_of_le (by linarith)]
  have h0p:x^(c+2)=Real.exp 1*x^3:=by
   have h1:x^(c+2)=x^(1/Real.log x)*x^(3:ℝ):=(by rw[← Real.rpow_add hK];congr 1;simp only[c];ring);have h2:x^(1/Real.log x)=Real.exp 1:=(by rw[Real.rpow_def_of_pos hK,mul_one_div_cancel hH.ne']);rw[h1,h2]
   norm_cast
  have h0g:∀ s:ℂ,T≤|s.im|→ T^3≤ ‖s*(s+1)*(s+2)‖:=by
   intro s hs;have h1:T≤ ‖s‖:=hs.trans (Complex.abs_im_le_norm s);have h2:T≤ ‖s+1‖:=by
    have:=Complex.abs_im_le_norm (s+1);simp only[add_im,one_im,add_zero] at this
    exact hs.trans this
   have h3:T≤ ‖s+2‖:=by
    have:=Complex.abs_im_le_norm (s+2);simp only[add_im,im_ofNat,add_zero] at this
    exact hs.trans this
   rw[norm_mul,norm_mul]
   calc T^3=T*T*T:=by ring
     _≤ ‖s‖ * ‖s+1‖ * ‖s+2‖:=by gcongr
  have h04 : ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on hG.norm.integrableOn (hZ.const_mul Mtail)
           measurableSet_Ioi fun t ht=>?_
         have hV:0< t:=ho.trans ht;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((c:ℂ)+(t:ℂ)*I+2).re=c+2 by simp,h0p]
         have h02:t^3≤ ‖((c:ℂ)+(t:ℂ)*I) *((c:ℂ)+(t:ℂ)*I+1)*((c:ℂ)+(t:ℂ)*I+2)‖:=by
           have h1:t≤ ‖(c:ℂ)+(t:ℂ)*I‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I)
             simpa[abs_of_pos hV] using this
           have h2:t≤ ‖(c:ℂ)+(t:ℂ)*I+1‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+1)
             simpa[abs_of_pos hV] using this
           have h3:t≤ ‖(c:ℂ)+(t:ℂ)*I+2‖:=by
             have:=Complex.abs_im_le_norm ((c:ℂ)+(t:ℂ)*I+2)
             simpa[abs_of_pos hV] using this
           rw[norm_mul,norm_mul]
           calc t^3=t*t*t:=by ring
             _≤ _:=by gcongr
         have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
         calc ‖q4 ((c:ℂ)+(t:ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+(t:ℂ)*I)*((c:ℂ)+(t:ℂ)*I+1) *((c:ℂ)+(t:ℂ)*I+2)‖
             ≤ Mtail/t^3:=by
               refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO t;simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
               nlinarith
           _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h05 : ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖ ≤ (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by
   have h1e:∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖ =∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=(by rw[← integral_comp_neg_Ioi]);have hZ:IntegrableOn (fun t:ℝ=>t^(-3:ℝ)) (Set.Ioi T):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ho
   have hY:∫ t:ℝ in Set.Ioi T,t^(-3:ℝ)=1/(2*T^2):=by
    rw[integral_Ioi_rpow_of_lt (by norm_num) ho];have h1:T^((-3:ℝ)+1)=(T^2)⁻¹:=by rw[show (-3:ℝ)+1=-(2:ℝ) by norm_num,Real.rpow_neg ho.le,Real.rpow_two]
    rw[h1];field_simp[ho.ne'];ring
   let Mtail:ℝ:=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3
   calc ‖∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I)‖
       ≤ ∫ t:ℝ in Set.Iic (-T),‖q6 x ((c:ℂ)+(t:ℂ)*I)‖:=
         norm_integral_le_integral_norm _
     _ = ∫ t:ℝ in Set.Ioi T,‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖:=h1e
     _≤∫ t:ℝ in Set.Ioi T,Mtail*t^(-3:ℝ):=by
         refine setIntegral_mono_on ?_ (hZ.const_mul Mtail) measurableSet_Ioi fun t ht=>?_
         ·
           have h1:Integrable (fun t:ℝ =>‖q6 x ((c:ℂ)+((-t:ℝ):ℂ)*I)‖):=by
             simpa using hG.norm.comp_neg
           exact h1.integrableOn
         ·
           have hV:0< t:=ho.trans ht
           simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
             show ((c:ℂ)+((-t:ℝ):ℂ)*I+2).re=c+2 by simp,h0p]
           have h02:t^3≤ ‖((c:ℂ)+((-t:ℝ):ℂ)*I) *((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖:=by
             have h1:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I)
               simpa[abs_neg,abs_of_pos hV] using this
             have h2:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+1‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+1)
               simpa[abs_neg,abs_of_pos hV] using this
             have h3:t≤ ‖(c:ℂ)+((-t:ℝ):ℂ)*I+2‖:=by
               have:=Complex.abs_im_le_norm ((c:ℂ)+((-t:ℝ):ℂ)*I+2)
               simpa[abs_neg,abs_of_pos hV] using this
             rw[norm_mul,norm_mul]
             calc t^3=t*t*t:=by ring
               _≤ _:=by gcongr
           have h0c:(t^3)⁻¹ = t^(-3:ℝ):=(by rw[Real.rpow_neg hV.le];norm_cast)
           calc ‖q4 ((c:ℂ)+((-t:ℝ):ℂ)*I)‖ * (Real.exp 1*x^3) /‖((c:ℂ)+((-t:ℝ):ℂ)*I)*((c:ℂ)+((-t:ℝ):ℂ)*I+1) *((c:ℂ)+((-t:ℝ):ℂ)*I+2)‖
               ≤ Mtail/t^3:=by
                 refine div_le_div₀ (by positivity) ?_ (by positivity) h02;have hb:=hO (-t);simp only[Mtail];have hnn:0≤ Real.exp 1*x^3:=by positivity
                 nlinarith
             _=Mtail*t^(-3:ℝ):=by rw[div_eq_mul_inv,h0c]
     _=Mtail*(1/(2*T^2)):=by rw[integral_const_mul,hY]
     _=(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2):=by simp only[Mtail];ring
  have h0d:∀ ε : ℝ,|ε| = T → ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
   intro ε hε;have h1h:|c - σ₁|≤1:=by
    rw[abs_of_pos (by linarith)]
    have:1/Real.log x≤1/4:=by rw[div_le_div_iff₀ hH (by norm_num)];linarith
    linarith
   have h0q:∀ σ∈Set.uIoc σ₁ c,‖q6 x ((σ : ℂ)+(ε : ℂ)*I)‖ ≤ C_ld*u^9*Real.exp 1*x^3/T^3:=by
    intro σ hσ;rw[Set.uIoc_of_le hσ1_lt_c.le] at hσ;have h0r:(σ : ℂ)+(ε : ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp;exact ⟨hσ.1.le,hσ.2⟩,by simp;exact abs_le.mp hε.le⟩
    have hld:=(hW _ h0r).2;have h02:=h0g ((σ : ℂ)+(ε : ℂ)*I) (by simp[hε]);have h1f : ‖(x:ℂ)^((σ : ℂ)+(ε : ℂ)*I+2)‖≤ Real.exp 1*x^3:=by
     rw[Complex.norm_cpow_eq_rpow_re_of_pos hK,
      show ((σ : ℂ)+(ε : ℂ)*I+2).re = σ + 2 by simp,← h0p]
     exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith[hσ.2])
    simp only[q6,norm_div];rw[norm_mul,show C_ld*u^9*Real.exp 1*x^3 =(C_ld*u^9)*(Real.exp 1*x^3) by ring];exact div_le_div₀ (by positivity)
     (mul_le_mul hld h1f (norm_nonneg _) (by positivity))
     (by positivity) h02
   calc ‖∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(ε : ℂ)*I)‖
       ≤ (C_ld*u^9*Real.exp 1*x^3/T^3)*|c - σ₁|:=
         intervalIntegral.norm_integral_le_of_norm_le_const h0q
     _≤(C_ld*u^9*Real.exp 1*x^3/T^3)*1:=by gcongr
     _=C_ld*u^9*Real.exp 1*x^3/T^3:=mul_one _
  have h0u : ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖ ≤ C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by
   have hxσ1:x^(σ₁+2)=x^3*Real.exp (-c_zf*u^2):=by
    have h1:x^(σ₁+2)=x^(3:ℝ)*x^(-c_zf/u^9):=(by rw[← Real.rpow_add hK];congr 1;simp only[σ₁];ring);have h2:x^(-c_zf/u^9)=Real.exp (-c_zf*u^2):=(by rw[Real.rpow_def_of_pos hK];congr 1;rw[← h0x];field_simp[h0k.ne']);rw[h1,h2];norm_cast
   have h06:∀ y:ℝ,(3/4:ℝ)*(1+y^2) ≤ ‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖:=by
    intro y;have h0:3/4≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖:=by
     have:=Complex.abs_re_le_norm ((σ₁:ℂ)+(y:ℂ)*I)
     exact hσ1_ge.trans (by simpa[abs_of_pos (show 0< σ₁ by linarith)] using this)
    have h1:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,one_re,add_im,mul_im,mul_one,zero_add,one_im];nlinarith only [hσ1_ge]);have h2:Real.sqrt (1+y^2)≤ ‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=(by rw[Complex.norm_def,Complex.normSq_apply];apply Real.sqrt_le_sqrt;simp only[add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,re_ofNat,add_im,mul_im,mul_one,zero_add,im_ofNat];nlinarith only [hσ1_ge]);rw[norm_mul,norm_mul];have hsq:1+y^2≤ ‖(σ₁:ℂ)+(y:ℂ)*I+1‖ *‖(σ₁:ℂ)+(y:ℂ)*I+2‖:=by
     calc 1+y^2=Real.sqrt (1+y^2)*Real.sqrt (1+y^2):=
           (Real.mul_self_sqrt (by positivity)).symm
       _≤ _:=mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    calc (3/4:ℝ)*(1+y^2)
        ≤ ‖(σ₁:ℂ)+(y:ℂ)*I‖ *(‖(σ₁:ℂ)+(y:ℂ)*I+1‖ * ‖(σ₁:ℂ)+(y:ℂ)*I+2‖):=
          mul_le_mul h0 hsq (by positivity) (norm_nonneg _)
      _=_:=by ring
   let Mleft:ℝ:=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2));have h07:IntervalIntegrable
     (fun y:ℝ=>‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖) volume (-T) T:=by
    apply ContinuousOn.intervalIntegrable;refine ContinuousOn.norm ?_
    have h0v:ContinuousOn (fun y:ℝ=>(σ₁:ℂ)+(y:ℂ)*I) (Set.uIcc (-T) T):=(by fun_prop);refine hX.continuousOn.comp h0v fun y hy=>?_
    rw[Set.uIcc_of_le hσ1_lt_c.le];exact ⟨by simp[hσ1_lt_c.le],by simpa using hy⟩
   have h08:IntervalIntegrable (fun y:ℝ=>Mleft*((4/3:ℝ)*(1+y^2)⁻¹)) volume (-T) T:=
    ((integrable_inv_one_add_sq.const_mul (4/3:ℝ)).const_mul Mleft).intervalIntegrable
   have h0w:∫ y:ℝ in (-T)..T,(1+y^2)⁻¹≤π:=by
    rw[intervalIntegral.integral_of_le (by linarith)]
    calc ∫ y:ℝ in Set.Ioc (-T) T,(1+y^2)⁻¹
        ≤ ∫ y:ℝ,(1+y^2)⁻¹:=
          setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _=>by positivity)
      _ = π:=integral_univ_inv_one_add_sq
   calc ‖∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖
       ≤ ∫ y:ℝ in (-T)..T,‖q6 x ((σ₁:ℂ)+(y:ℂ)*I)‖:=
         intervalIntegral.norm_integral_le_integral_norm (by linarith)
     _≤∫ y:ℝ in (-T)..T,Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
         refine intervalIntegral.integral_mono_on (by linarith) h07 h08 fun y hy=>?_
         have h0r:(σ₁:ℂ)+(y:ℂ)*I∈Set.uIcc σ₁ c ×ℂ Set.uIcc (-T) T:=(by rw[Set.uIcc_of_le hσ1_lt_c.le,Set.uIcc_of_le (by linarith : -T≤ T)];exact ⟨by simp[hσ1_lt_c.le],by simp;exact hy⟩);have hld:=(hW _ h0r).2;simp only[q6,norm_div];rw[norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hK,
           show ((σ₁:ℂ)+(y:ℂ)*I+2).re = σ₁+2 by simp,hxσ1]
         calc ‖q4 ((σ₁:ℂ)+(y:ℂ)*I)‖ *(x^3*Real.exp (-c_zf*u^2)) /‖((σ₁:ℂ)+(y:ℂ)*I)*((σ₁:ℂ)+(y:ℂ)*I+1) *((σ₁:ℂ)+(y:ℂ)*I+2)‖
             ≤ Mleft/((3/4:ℝ)*(1+y^2)):=
               div_le_div₀ (by positivity)
                 (mR hld (by positivity))
                 (by positivity) (h06 y)
           _=Mleft*((4/3:ℝ)*(1+y^2)⁻¹):=by
               have h1y:1+y^2≠0:=by positivity
               field_simp[h1y]
     _=Mleft*(4/3:ℝ) * ∫ y:ℝ in (-T)..T,(1+y^2)⁻¹:=by rw[intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring
     _≤ Mleft*(4/3:ℝ) * π:=by gcongr
     _=C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3):=by simp only[Mleft];ring
  rw[h00,h0s];have hA:=h0d (-T) (by simp[abs_of_pos ho]);have hB:=h0d T (by simp[abs_of_pos ho]);let v1:=∫ t:ℝ in Set.Iic (-T),q6 x ((c:ℂ)+(t:ℂ)*I);let v2:=∫ y:ℝ in (-T)..T,q6 x ((σ₁:ℂ)+(y:ℂ)*I);let v3:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+((-T:ℝ):ℂ)*I);let v4:=∫ σ : ℝ in σ₁..c,q6 x ((σ : ℂ)+(T:ℂ)*I);let v5:=∫ t:ℝ in Set.Ioi T,q6 x ((c:ℂ)+(t:ℂ)*I);have h1 : ‖v1+(v2+I*(v3-v4))+v5‖≤ ‖v1‖ + ‖v5‖ + ‖v2‖ + ‖v3‖ + ‖v4‖:=by
   have hI : ‖I*(v3-v4)‖≤ ‖v3‖ + ‖v4‖:=(by rw[norm_mul,Complex.norm_I,one_mul];exact norm_sub_le _ _);have ha : ‖v1+(v2+I*(v3-v4))+v5‖ ≤ ‖v1+(v2+I*(v3-v4))‖ + ‖v5‖:=norm_add_le _ _;have hb : ‖v1+(v2+I*(v3-v4))‖≤ ‖v1‖ + ‖v2+I*(v3-v4)‖:=
    norm_add_le _ _
   have hc : ‖v2+I*(v3-v4)‖≤ ‖v2‖ + ‖I*(v3-v4)‖:=norm_add_le _ _;linarith only [hI,ha,hb,hc]
  have h2t:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) +(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/(2*T^2) =(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2:=by ring
  change ‖v1+(v2+I*(v3-v4))+v5‖≤ _;linarith only [h1,h04,h05,hA,hB,h0u,h2t]
lemma zK
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ B:ℝ,0< B∧∀ x:ℝ,2≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B*x^3/(Real.log x)^33:=by
 obtain ⟨c_zf,C_ld,hc_pos,hc_le,hC_pos,hzf⟩:=hZF;obtain ⟨K363,hK363_pos,hK363⟩:=qq 363;obtain ⟨K186,hK186_pos,hK186⟩:=qq 186;obtain ⟨K33,hK33_pos,hK33⟩:=qq 33;obtain ⟨K11,hK11_pos,hK11⟩:=qq 11;obtain ⟨K9,hK9_pos,hK9⟩:=qq 9;let X0:ℝ:=Real.exp ((2:ℝ)^11);have h0a:2≤ X0:=by
  have h1:(2:ℝ)≤(2:ℝ)^11:=by norm_num
  have h2:(2:ℝ)≤ Real.exp (2:ℝ):=by linarith[aE (2:ℝ)]
  exact h2.trans (Real.exp_le_exp.mpr h1)
 have hV:∃ B_big:ℝ,0< B_big∧∀ x:ℝ,X0≤ x →
   |z2 x-(1/6:ℝ)*x^3|≤ B_big*x^3/(Real.log x)^33:=by
  let B1:ℝ:=(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363;let B2:ℝ:=2*C_ld*K9*Real.exp 1*K363;let B3:ℝ:=C_ld*(4 * π/3)*(K186/c_zf^186);let B4:ℝ:=K33;let B_big:ℝ:=B1+B2+B3+B4;refine ⟨B_big,by positivity,?_⟩;intro x hxX0;have hx2:2≤ x:=h0a.trans hxX0;have hx1:1≤ x:=by linarith
  have hG:0< x:=by linarith
  have hW:(2:ℝ)^11≤ Real.log x:=by
   have:=lL (eP _) hxX0
   simpa[X0] using this
  have ho:0< Real.log x:=by linarith
  let u:ℝ:=(Real.log x)^((1:ℝ)/11);have h0b:2≤ u:=by
   have h1:(2:ℝ)=((2:ℝ)^11)^((1:ℝ)/11):=(by rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num);rw[h1];exact Real.rpow_le_rpow (by positivity) hW (by positivity)
  have hH:0< u:=by linarith
  have h0k:u^(11:ℕ)=Real.log x:=(by rw[← Real.rpow_natCast,← Real.rpow_mul ho.le];norm_num);have h0l:u^(363:ℕ)=(Real.log x)^33:=by
   have h1:(363:ℕ)=11*33:=by norm_num
   rw[h1,pow_mul,h0k]
  let T:ℝ:=Real.exp u;have h0s:4≤ T:=by
   have h2:(4:ℝ)≤ Real.exp 2:=by
    have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
    have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
    rw[hsq];nlinarith
   exact h2.trans (Real.exp_le_exp.mpr h0b)
  have h0c:0< T:=by linarith
  let c:ℝ:=1+1/Real.log x;have h0d:1< c:=by simp only[c];linarith[div_pos one_pos ho]
  have hK:=j1 hc_pos hc_le hC_pos hzf hxX0;dsimp only at hK;have hX:Real.exp (-u)≤ K363/(Real.log x)^33:=(by rw[← h0l];exact hK363 hH);have h0e:Real.log x/T≤ K11:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h11:=hK11 hH;rw[h0k] at h11
   calc Real.log x*Real.exp (-u)≤ Real.log x*(K11/Real.log x):=by gcongr
     _=K11:=mul_div_cancel₀ _ ho.ne'
  have h0j:u^9/T≤ K9:=by
   rw[div_eq_mul_inv,show T⁻¹ = Real.exp (-u) by simp only[T,Real.exp_neg]];have h9:=hK9 hH
   calc u^9*Real.exp (-u)≤ u^9*(K9/u^9):=by gcongr
     _=K9:=mul_div_cancel₀ _ (pow_pos hH 9).ne'
  have hO:|z2 x-(1/6:ℝ)*(x-1)^3| =‖(2 * π : ℂ)⁻¹ * ∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[← j5 h0d hx1,Complex.norm_real,Real.norm_eq_abs])
  have hY : ‖(2 * π : ℂ)⁻¹‖≤1:=(by rw[norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos];exact inv_le_one_of_one_le₀ (by linarith[Real.two_le_pi]));have h06:(C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2 ≤ (C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h1:(C_ld*(Real.log 4)^9+2*Real.log x)/T ≤ C_ld*(Real.log 4)^9+2*K11:=by
    rw[add_div];have ha:C_ld*(Real.log 4)^9/T≤ C_ld*(Real.log 4)^9:=
     div_le_self (by positivity) (by linarith)
    have hb:2*Real.log x/T≤2*K11:=(by rw[mul_div_assoc];linarith);linarith
   calc (C_ld*(Real.log 4)^9+2*Real.log x)*Real.exp 1*x^3/T^2
       = ((C_ld*(Real.log 4)^9+2*Real.log x)/T)*(1/T)*(Real.exp 1*x^3):=by ring
     _≤(C_ld*(Real.log 4)^9+2*K11)*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h07:2*(C_ld*u^9*Real.exp 1*x^3/T^3) ≤ 2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=by
   have hZ:1/T≤ K363/(Real.log x)^33:=(by simpa[T,Real.exp_neg,one_div] using hX);have h0o:1/T^2≤ K363/(Real.log x)^33:=by
    calc 1/T^2=(1/T)*(1/T):=by ring
      _≤(1/T)*1:=by gcongr;rw[div_le_one h0c];linarith
      _=1/T:=mul_one _
      _≤ K363/(Real.log x)^33:=hZ
   calc 2*(C_ld*u^9*Real.exp 1*x^3/T^3)
       = 2*C_ld*(u^9/T)*(1/T^2)*(Real.exp 1*x^3):=by ring
     _≤2*C_ld*K9*(K363/(Real.log x)^33) *(Real.exp 1*x^3):=by gcongr
     _=_:=by ring
  have h08:C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3) ≤ C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=by
   have h0t:=hK186 (show 0< c_zf*u^2 by positivity);rw[show -(c_zf*u^2)=-c_zf*u^2 by ring] at h0t;have h0f:u^9*(K186/(c_zf*u^2)^186) =(K186/c_zf^186)/(Real.log x)^33:=by
    rw[← h0l,mul_pow,← pow_mul];have h0u:2*186=363+9:=by norm_num
    rw[h0u,pow_add];have h0g:u^9≠0:=(pow_pos hH 9).ne';have h00:u^363≠0:=(pow_pos hH 363).ne';have h02:c_zf^186≠0:=(pow_pos hc_pos 186).ne';field_simp[h0g,h00,h02]
   calc C_ld*u^9*(x^3*Real.exp (-c_zf*u^2))*(4 * π/3)
       ≤ C_ld*u^9*(x^3*(K186/(c_zf*u^2)^186)) *(4 * π/3):=by gcongr
     _=C_ld*(4 * π/3)*(u^9*(K186/(c_zf*u^2)^186)) *x^3:=by ring
     _=C_ld*(4 * π/3)*((K186/c_zf^186)/(Real.log x)^33) *x^3:=by rw[h0f]
     _=_:=by ring
  have h0h:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3| ≤ K33*x^3/(Real.log x)^33:=by
   have h1:|(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|≤ x^2:=(by rw[abs_le];constructor <;> nlinarith only [hx2]);have h2:1/x≤ K33/(Real.log x)^33:=(by have h33:=hK33 ho;rwa[Real.exp_neg,Real.exp_log hG,← one_div] at h33)
   calc |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|
       ≤ x^2:=h1
     _=x^3*(1/x):=by field_simp[hG.ne']
     _≤ x^3*(K33/(Real.log x)^33):=by gcongr
     _=K33*x^3/(Real.log x)^33:=by ring
  have h0v:|z2 x-(1/6:ℝ)*x^3| ≤
    |z2 x-(1/6:ℝ)*(x-1)^3| + |(1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3|:=by
   have:=abs_add_le (z2 x-(1/6:ℝ)*(x-1)^3) ((1/6:ℝ)*(x-1)^3-(1/6:ℝ)*x^3)
   simpa using this
  have h0i:|z2 x-(1/6:ℝ)*(x-1)^3| ≤ ‖∫ t:ℝ,q6 x ((c:ℂ)+(t:ℂ)*I)‖:=(by rw[hO,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hY)
  have h03:(B1*x^3/(Real.log x)^33)+(B2*x^3/(Real.log x)^33) +(B3*x^3/(Real.log x)^33)+(B4*x^3/(Real.log x)^33) =B_big*x^3/(Real.log x)^33:=(by simp only[B_big];ring);have h1:B1*x^3/(Real.log x)^33 =(C_ld*(Real.log 4)^9+2*K11)*Real.exp 1*K363 *x^3/(Real.log x)^33:=rfl;have h2:B2*x^3/(Real.log x)^33 =2*C_ld*K9*Real.exp 1*K363*x^3/(Real.log x)^33:=rfl;have h3:B3*x^3/(Real.log x)^33 =C_ld*(4 * π/3)*(K186/c_zf^186) *x^3/(Real.log x)^33:=rfl;have h4:B4*x^3/(Real.log x)^33 =K33*x^3/(Real.log x)^33:=rfl;linarith only [h0v,h0i,hK,h06,h07,h08,h0h,h03,h1,h2,h3,h4]
 obtain ⟨B_big,hB_big_pos,hbig⟩:=hV;let B_small:ℝ:=(3*(Real.log 4)+1)*((2:ℝ)^11)^33;refine ⟨max B_big B_small,lt_of_lt_of_le hB_big_pos (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxX0:X0≤ x
 ·
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ B_big*x^3/(Real.log x)^33:=hbig x hxX0
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_left B_big B_small) (by positivity))
          (by positivity)
 ·
  push Not at hxX0
  have h04:Real.log x≤(2:ℝ)^11:=by
   have:=lL hG hxX0.le
   simpa[X0] using this
  have h05:0≤ z2 x:=by
   refine Finset.sum_nonneg fun n _=>?_
   have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;positivity
  have h0m:z2 x≤(1/2:ℝ)*x^2*Chebyshev.psi x:=by
   calc z2 x
       ≤ ∑ n∈Finset.Icc 1 (Nat.floor x),(1/2:ℝ)*vM n*x^2:=by
         refine Finset.sum_le_sum fun n hn=>?_
         have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hnx:(n:ℝ)≤ x:=(Nat.le_floor_iff hG.le).mp (Finset.mem_Icc.mp hn).2;have hsq:(x-(n:ℝ))^2≤ x^2:=by nlinarith
         have h0:0≤(1/2:ℝ)*vM n:=by positivity
         exact mL hsq h0
     _=(1/2:ℝ)*x^2 * ∑ n∈Finset.Icc 1 (Nat.floor x),vM n:=by
         rw[Finset.mul_sum];refine Finset.sum_congr rfl fun n _=>by ring
     _=(1/2:ℝ)*x^2*Chebyshev.psi x:=by congr 1
  have h0p:Chebyshev.psi x≤6*Real.log 4*x:=by
   have h1:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h2:=Chebyshev.theta_le_log4_mul_x hG.le;have h3:Chebyshev.psi x≤ Chebyshev.theta x+2*Real.sqrt x*Real.log x:=(by linarith[(abs_le.mp h1).2]);have hsq:Real.sqrt x*Real.log x≤2*x:=by
    have hl:Real.log x≤2*Real.sqrt x:=by
     have h:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hG);have h0q:Real.log x=2*Real.log (Real.sqrt x):=(by rw[Real.log_sqrt hG.le];ring);linarith
    nlinarith[Real.mul_self_sqrt hG.le,Real.sqrt_nonneg x]
   have h0n:1≤ Real.log 4:=(by rw[Real.le_log_iff_exp_le (by norm_num)];linarith[Real.exp_one_lt_d9]);nlinarith
  have h09:|z2 x-(1/6:ℝ)*x^3|≤(3*Real.log 4+1)*x^3:=by
   rw[abs_le];constructor
   · nlinarith[h05,Real.log_pos (by norm_num:(1:ℝ)<4)]
   · nlinarith
  have h0r:(Real.log x)^33≤((2:ℝ)^11)^33:=
   pL ho.le h04 33
  calc |z2 x-(1/6:ℝ)*x^3|
      ≤ (3*Real.log 4+1)*x^3:=h09
    _=(3*Real.log 4+1)*(Real.log x)^33*x^3/(Real.log x)^33:=by field_simp[ho.ne']
    _≤ B_small*x^3/(Real.log x)^33:=by simp only[B_small];gcongr
    _≤ max B_big B_small*x^3/(Real.log x)^33:=
        dR
          (mR (le_max_right B_big B_small) (by positivity))
          (by positivity)
lemma zg {x h:ℝ} (hx:0≤ x) (hh:0< h) :
  h^2*Chebyshev.psi x≤ z2 (x+2*h)-2*z2 (x+h)+z2 x ∧z2 (x+2*h)-2*z2 (x+h)+z2 x≤ h^2*Chebyshev.psi (x+2*h):=by
 let N:ℕ:=Nat.floor (x+2*h);have hV:Nat.floor x≤ N:=Nat.floor_mono (by linarith);have hW:Nat.floor (x+h)≤ N:=Nat.floor_mono (by linarith);have ho:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → z2 y = ∑ n∈Finset.Icc 1 N,vM n *(if (n:ℝ)≤ y then (1/2:ℝ)*(y-(n:ℝ))^2 else 0):=by
  intro y hy hfl;unfold z2;have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[ho (x+2*h) (by linarith) le_rfl,ho (x+h) (by linarith) hW,ho x hx hV,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib];have hG:∀ y:ℝ,0≤ y→ Nat.floor y≤ N → h^2*Chebyshev.psi y = ∑ n∈Finset.Icc 1 N,vM n*(if (n:ℝ)≤ y then h^2 else 0):=by
  intro y hy hfl;unfold Chebyshev.psi;have hX:Finset.Ioc 0 (Nat.floor y)=Finset.Icc 1 (Nat.floor y):=by ext n;simp only[Finset.mem_Ioc,Finset.mem_Icc];omega
  rw[hX,Finset.mul_sum];have hO:Finset.Icc 1 (Nat.floor y)⊆Finset.Icc 1 N:=Finset.Icc_subset_Icc_right hfl;rw[← Finset.sum_subset hO]
  ·
   refine Finset.sum_congr rfl fun n hn=>?_
   have hny:(n:ℝ)≤ y:=(Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2;simp only[hny,↓reduceIte];ring
  ·
   intro n hn hnot
   have hn1:1≤ n:=(Finset.mem_Icc.mp hn).1;have hgt:Nat.floor y< n:=(by simp only[Finset.mem_Icc,not_and_or,not_le] at hnot;exact hnot.resolve_left (not_lt.mpr hn1));have hH:y<(n:ℝ):=(Nat.floor_lt hy).mp hgt;simp[not_le.mpr hH]
 rw[hG x hx hV,hG (x+2*h) (by linarith) le_rfl];constructor
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
 ·
  refine Finset.sum_le_sum fun n _=>?_
  have hΛ : 0≤ vM n:=ArithmeticFunction.vonMangoldt_nonneg;have hK:vM n *(if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
   2*(vM n *(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0)) +vM n *(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0) =vM n *((if (n:ℝ)≤ x+2*h then (1/2:ℝ)*(x+2*h-(n:ℝ))^2 else 0) -
     2*(if (n:ℝ)≤ x+h then (1/2:ℝ)*(x+h-(n:ℝ))^2 else 0) +(if (n:ℝ)≤ x then (1/2:ℝ)*(x-(n:ℝ))^2 else 0)):=by ring
  rw[hK];refine mL ?_ hΛ
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> nlinarith
lemma zR
  (hZF:∃ (c_zf C_ld:ℝ),0< c_zf∧c_zf≤1/4∧0< C_ld ∧∀ (T:ℝ),4≤ T → ∀ s:ℂ,1-c_zf/(Real.log T)^9≤ s.re→ s.re≤2→|s.im|≤ T → riemannZeta₁ s≠0 ∧‖q4 s‖≤ C_ld*(Real.log T)^9) :
  ∃ C_pnt:ℝ,0< C_pnt∧∀ x:ℝ,2≤ x →
   |Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10:=by
 obtain ⟨B,hB_pos,hpsi2⟩:=zK hZF;have hV:∃ C_psi:ℝ,0< C_psi∧∀ x:ℝ,Real.exp 2≤ x →
   |Chebyshev.psi x-x|≤ C_psi*x/(Real.log x)^11:=by
  let C_psi:ℝ:=1+1000*B;refine ⟨C_psi,by positivity,?_⟩;intro x hx;have hG:0< x:=lt_of_lt_of_le (eP 2) hx;have hO:2≤ Real.log x:=(by have:=lL (eP 2) hx;simpa using this);have ho:0< Real.log x:=by linarith
  have hx2:2≤ x:=by
   have h1:(2:ℝ)≤ Real.exp 2:=by linarith[aE (2:ℝ)]
   exact h1.trans hx
  let h:ℝ:=x/(Real.log x)^11;have h03:0< h:=by positivity
  have h0h:(2:ℝ)^11≤(Real.log x)^11:=
   pL (by norm_num) hO 11
  have h0y:h≤ x/2048:=(by simp only[h];exact dL hG.le (by norm_num) (by linarith[show (2:ℝ)^11=2048 by norm_num]));have hH:∀ a b:ℝ,(1/6:ℝ)*(a+2*b)^3-2*((1/6:ℝ)*(a+b)^3)+(1/6:ℝ)*a^3 =b^2*(a+b):=(by intro a b;ring);have hup:Chebyshev.psi x≤ x+C_psi*x/(Real.log x)^11:=by
   have hd:=(zg hG.le h03).1;have he0:=hpsi2 x hx2;have he1:=hpsi2 (x+h) (by linarith);have he2:=hpsi2 (x+2*h) (by linarith);have h0c:(Real.log x)^33≤(Real.log (x+h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0d:(Real.log x)^33≤(Real.log (x+2*h))^33:=
    pL ho.le (lL hG (by linarith)) 33
   have h0s:x+h≤2*x:=by linarith
   have h0p:x+2*h≤2*x:=by linarith
   have hb0:z2 x-(1/6:ℝ)*x^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 x-(1/6:ℝ)*x^3≤|z2 x-(1/6:ℝ)*x^3|:=le_abs_self _
      _≤ B*x^3/(Real.log x)^33:=he0
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr;linarith
   have hb1 : -((z2 (x+h)-(1/6:ℝ)*(x+h)^3))≤ B*(2*x)^3/(Real.log x)^33:=by
    calc -(z2 (x+h)-(1/6:ℝ)*(x+h)^3)
        ≤ |z2 (x+h)-(1/6:ℝ)*(x+h)^3|:=neg_le_abs _
      _≤ B*(x+h)^3/(Real.log (x+h))^33:=he1
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have hb2:z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3≤ B*(2*x)^3/(Real.log x)^33:=by
    calc z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3
        ≤ |z2 (x+2*h)-(1/6:ℝ)*(x+2*h)^3|:=le_abs_self _
      _≤ B*(x+2*h)^3/(Real.log (x+2*h))^33:=he2
      _≤ B*(2*x)^3/(Real.log x)^33:=by gcongr
   have h04:h^2*Chebyshev.psi x≤ h^2*(x+h)+4*(B*(2*x)^3/(Real.log x)^33):=(by have hcd:=hH x h;linarith);have h0e:4*(B*(2*x)^3/(Real.log x)^33)=h^2*(32*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h04;have hK:Chebyshev.psi x≤(x+h)+32*B*x/(Real.log x)^11:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 32*B*x/(Real.log x)^11=32*(B*x/(Real.log x)^11) by ring]
  have hlo:x-C_psi*x/(Real.log x)^11≤ Chebyshev.psi x:=by
   let y:ℝ:=x-2*h;have hW:x/2≤ y:=by simp only[y];linarith
   have h0f:2≤ y:=by
    have h4:(4:ℝ)≤ Real.exp 2:=by
     have h1:(2:ℝ)≤ Real.exp 1:=by linarith[aE (1:ℝ)]
     have hsq:Real.exp (2:ℝ)=Real.exp 1*Real.exp 1:=by rw[← Real.exp_add];congr 1;norm_num
     rw[hsq];nlinarith
    linarith
   have hX:0< y:=by linarith
   have h0k:(1/2:ℝ)*Real.log x≤ Real.log y:=by
    have h0z:Real.log 2≤(1/2:ℝ)*Real.log x:=by
     have h1a:Real.log 2≤1:=(by rw[Real.log_le_iff_le_exp (by norm_num)];linarith[aE (1:ℝ)]);linarith
    calc (1/2:ℝ)*Real.log x≤ Real.log x-Real.log 2:=by linarith
      _=Real.log (x/2):=(Real.log_div hG.ne' (by norm_num)).symm
      _≤ Real.log y:=lL (by positivity) hW
   have hZ:0< Real.log y:=by linarith
   have h08:x/Real.exp (1/5)≤ y:=by
    have h05:(1:ℝ)/Real.exp (1/5)≤1-1/100:=by
     rw[div_le_iff₀ (eP _)];have h1:(1:ℝ)+1/5≤ Real.exp (1/5):=by linarith[aE ((1:ℝ)/5)]
     linarith
    have h14:x/Real.exp (1/5)≤(1-1/100)*x:=(by rw[div_eq_mul_inv,mul_comm];exact mR (by simpa[one_div] using h05) hG.le);simp only[y];linarith
   have h00:(9/10:ℝ)*Real.log x≤ Real.log y:=by
    have h1:Real.log (x/Real.exp (1/5))=Real.log x-1/5:=(by rw[Real.log_div hG.ne' (eP _).ne',Real.log_exp])
    calc (9/10:ℝ)*Real.log x≤ Real.log x-1/5:=by linarith
      _=Real.log (x/Real.exp (1/5)):=h1.symm
      _≤ Real.log y:=lL (by positivity) h08
   have h0t:((9/10:ℝ)^33)*(Real.log x)^33≤(Real.log y)^33:=(by rw[← mul_pow];exact pL (by positivity) h00 33);have h0q:(1/40:ℝ)≤(9/10:ℝ)^33:=by norm_num
   have hY:∀ z:ℝ,y≤ z→ z≤ x → B*z^3/(Real.log z)^33≤40*B*x^3/(Real.log x)^33:=by
    intro z hzy hzx;have h17:(Real.log y)^33≤(Real.log z)^33:=
     pL hZ.le (lL hX hzy) 33
    have h0u:(1/40:ℝ)*(Real.log x)^33≤(Real.log z)^33:=by
     have:(1/40:ℝ)*(Real.log x)^33≤((9/10:ℝ)^33)*(Real.log x)^33:=by gcongr
     linarith
    have hz0:0≤ z:=hX.le.trans hzy
    calc B*z^3/(Real.log z)^33
        ≤ B*x^3/((1/40:ℝ)*(Real.log x)^33):=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) h0u
      _=40*B*x^3/(Real.log x)^33:=by ring
   have hd:=(zg hX.le h03).2;have h0l:y+2*h=x:=by simp only[y];ring
   rw[h0l] at hd;have he0:=(hpsi2 y h0f).trans (hY y le_rfl (by simp only[y];linarith));have he1:=(hpsi2 (y+h) (by linarith)).trans (hY (y+h) (by linarith) (by simp only[y];linarith));have he2:=(hpsi2 x hx2).trans (hY x (by simp only[y];linarith) le_rfl);have hb0 : -(z2 y-(1/6:ℝ)*y^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he0
   have hb1:z2 (y+h)-(1/6:ℝ)*(y+h)^3≤40*B*x^3/(Real.log x)^33:=
    (le_abs_self _).trans he1
   have hb2 : -(z2 x-(1/6:ℝ)*x^3)≤40*B*x^3/(Real.log x)^33:=
    (neg_le_abs _).trans he2
   have hcd:=hH y h;rw[h0l] at hcd;have h06:h^2*(y+h)-4*(40*B*x^3/(Real.log x)^33) ≤ h^2*Chebyshev.psi x:=by linarith
   have h0e:4*(40*B*x^3/(Real.log x)^33)=h^2*(160*B*x/(Real.log x)^11):=(by simp only[h];field_simp[hG.ne',ho.ne'];ring);rw[h0e] at h06;have hK:(y+h)-160*B*x/(Real.log x)^11≤ Chebyshev.psi x:=by
    have hhh:0< h^2:=by positivity
    nlinarith
   have hyh:y+h=x-h:=by simp only[y];ring
   rw[hyh] at hK;simp only[h,C_psi] at hK ⊢;have hnn:0≤ B*x/(Real.log x)^11:=by positivity
   linarith[show (1+1000*B)*x/(Real.log x)^11 =x/(Real.log x)^11+1000*(B*x/(Real.log x)^11) by ring,
    show 160*B*x/(Real.log x)^11=160*(B*x/(Real.log x)^11) by ring]
  rw[abs_le];exact ⟨by linarith,by linarith⟩
 obtain ⟨C_psi,hC_psi_pos,hpsi_big⟩:=hV;let K22:ℝ:=((22:ℕ).factorial:ℝ);let C_theta_big:ℝ:=C_psi+2*(2^22*K22);let C_theta_small:ℝ:=(Real.log 4+1)*2^10;refine ⟨max C_theta_big C_theta_small,lt_of_lt_of_le (by positivity:0< C_theta_big) (le_max_left _ _),?_⟩;intro x hx2;have hG:0< x:=by linarith
 have ho:0< Real.log x:=Real.log_pos (by linarith)
 by_cases hxe2:Real.exp 2≤ x
 ·
  have hO:2≤ Real.log x:=by
   have:=lL (eP 2) hxe2;simpa using this
  have hp:=hpsi_big x hxe2;have h18:=Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith:1≤ x);have h0b:2*Real.sqrt x*Real.log x ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
   have h22:=qU (show 0<(1/2:ℝ)*Real.log x by positivity) 22;have h09:Real.exp (-((1/2:ℝ)*Real.log x))=Real.sqrt x/x:=by
    have h0m:(0:ℝ)< x^((1/2:ℝ)):=Real.rpow_pos_of_pos hG _;have h07:x^((1/2:ℝ))*x^((1/2:ℝ))=x:=(by rw[← Real.rpow_add hG];norm_num);have h0a:x^((1/2:ℝ))/x=(x^((1/2:ℝ)))⁻¹:=(by field_simp[hG.ne',h0m.ne'];rw[sq];exact h07);rw[Real.sqrt_eq_rpow,show -((1/2:ℝ)*Real.log x)=Real.log x*(-(1/2:ℝ)) by ring,← Real.rpow_def_of_pos hG,Real.rpow_neg hG.le,h0a]
   rw[h09] at h22;have h0g:((1/2:ℝ)*Real.log x)^22=(Real.log x)^22/2^22:=by ring
   rw[h0g] at h22;have h0v:Real.sqrt x/x≤2^22*K22/(Real.log x)^22:=by
    calc Real.sqrt x/x≤ K22/((Real.log x)^22/2^22):=h22
      _=2^22*K22/(Real.log x)^22:=by ring
   have h1b:=mR h0v (show 0≤2*x*Real.log x by positivity);have h1c:Real.sqrt x/x*(2*x*Real.log x)=2*Real.sqrt x*Real.log x:=(by field_simp[hG.ne']);have h1d:2^22*K22/(Real.log x)^22*(2*x*Real.log x) ≤ 2*(2^22*K22)*x/(Real.log x)^10:=by
    have h1:2^22*K22/(Real.log x)^22*(2*x*Real.log x) =2*(2^22*K22)*x/(Real.log x)^21:=by
     have h0w:(Real.log x)^22=(Real.log x)^21*Real.log x:=by ring
     rw[h0w];field_simp[ho.ne']
    rw[h1];have h0n:(Real.log x)^10≤(Real.log x)^21:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0n
   linarith
  have h0r:C_psi*x/(Real.log x)^11≤ C_psi*x/(Real.log x)^10:=(by have h0o:(Real.log x)^10≤(Real.log x)^11:=pow_le_pow_right₀ (by linarith) (by norm_num);exact dL (by positivity) (by positivity) h0o);have h1e:|Chebyshev.theta x-x|≤|Chebyshev.psi x-x| + |Chebyshev.psi x-Chebyshev.theta x|:=by
   have h1:Chebyshev.theta x-x=(Chebyshev.psi x-x)-(Chebyshev.psi x-Chebyshev.theta x):=by ring
   rw[h1];exact abs_sub _ _
  calc |Chebyshev.theta x-x|
      ≤ C_psi*x/(Real.log x)^10+2*(2^22*K22)*x/(Real.log x)^10:=by linarith
    _=C_theta_big*x/(Real.log x)^10:=by simp only[C_theta_big];ring
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_left _ _
 ·
  push Not at hxe2
  have h02:Real.log x≤2:=(by have:=lL hG hxe2.le;simpa using this);have h0i:0≤ Chebyshev.theta x:=Chebyshev.theta_nonneg x;have h0j:Chebyshev.theta x≤ Real.log 4*x:=Chebyshev.theta_le_log4_mul_x hG.le;have h0x:|Chebyshev.theta x-x|≤(Real.log 4+1)*x:=by
   rw[abs_le];constructor
   · nlinarith[Real.log_pos (by norm_num:(1:ℝ)<4)]
   · linarith
  have h1f:(Real.log x)^10≤2^10:=pL ho.le h02 10
  calc |Chebyshev.theta x-x|
      ≤ (Real.log 4+1)*x:=h0x
    _=(Real.log 4+1)*(Real.log x)^10*x/(Real.log x)^10:=by field_simp[ho.ne']
    _≤ C_theta_small*x/(Real.log x)^10:=by simp only[C_theta_small];gcongr
    _≤ max C_theta_big C_theta_small*x/(Real.log x)^10:=by gcongr;exact le_max_right _ _
lemma q9 (t:ℝ) :
  ∑ k∈Finset.Icc 0 (Nat.floor t),(if k.Prime then Real.log (k:ℝ) else 0)=Chebyshev.theta t:=by
 rw[Chebyshev.theta_eq_sum_Icc,Finset.sum_filter]
lemma qs:(2/3:ℝ)< Real.log 2:=by
 rw[Real.lt_log_iff_exp_lt (by norm_num)];have ho:Real.exp ((2/3:ℝ))^3=Real.exp 1^2:=by rw[← Real.exp_nat_mul,← Real.exp_nat_mul];congr 1;norm_num
 have he:Real.exp 1<(272:ℝ)/100:=by linarith[Real.exp_one_lt_d9]
 have h3:Real.exp ((2/3:ℝ))^3<2^3:=(by rw[ho];nlinarith[eP 1])
 by_contra h
 push Not at h;have hG:(2:ℝ)^3≤ Real.exp ((2/3:ℝ))^3:=pL (by norm_num) h 3;linarith
lemma qN {a b:ℕ} (ha:2≤ a) (hab:a≤ b) :
  ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(1:ℝ)/(t*(Real.log t)^11) ≤ 1/(10*(Real.log (a:ℝ))^10):=by
 let G:ℝ→ ℝ:=fun t=>-1/(10*(Real.log t)^10);have hGd:∀ t∈Set.uIcc (a:ℝ) (b:ℝ),HasDerivAt G (1/(t*(Real.log t)^11)) t:=by
  intro t ht;rw[Set.uIcc_of_le (by exact_mod_cast hab)] at ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);have hW:HasDerivAt (fun u:ℝ=>10*(Real.log u)^10)
    (10*(10*(Real.log t)^9*t⁻¹)) t:=
   (((Real.hasDerivAt_log hG.ne').pow 10)).const_mul 10
  have hV:HasDerivAt (fun u:ℝ=>(-1:ℝ)*(10*(Real.log u)^10)⁻¹)
    ((-1:ℝ)*(-(10*(10*(Real.log t)^9*t⁻¹))/(10*(Real.log t)^10)^2)) t:=
   (hW.inv (mul_ne_zero (by norm_num) (pow_ne_zero 10 ho.ne'))).const_mul (-1:ℝ)
  have hH:(fun u:ℝ=>(-1:ℝ)*(10*(Real.log u)^10)⁻¹)=G:=(by ext u;simp only[G,div_eq_mul_inv]);rw[hH] at hV;have hX:(-1:ℝ)*(-(10*(10*(Real.log t)^9*t⁻¹))/(10*(Real.log t)^10)^2) =1/(t*(Real.log t)^11):=by field_simp[hG.ne',ho.ne']
  rwa[hX] at hV
 have hGi:IntervalIntegrable (fun t:ℝ=>(1:ℝ)/(t*(Real.log t)^11)) volume (a:ℝ) (b:ℝ):=by
  apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le (by exact_mod_cast hab)];intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log hG.ne').pow 11))
   (mul_ne_zero hG.ne' (pow_ne_zero 11 ho.ne'))).continuousWithinAt
 rw[← intervalIntegral.integral_of_le (by exact_mod_cast hab),intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hGi];simp only[G,neg_div];have hO:0< Real.log (b:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< b));have hnn:0≤1/(10*(Real.log (b:ℝ))^10):=by positivity
 linarith
lemma qM {a b:ℕ} (ha:2≤ a) (_hab:a≤ b) :
  IntegrableOn (fun t:ℝ=>(1:ℝ)/(t*(Real.log t)^11)) (Set.Ioc (a:ℝ) (b:ℝ)):=by
 have hH:ContinuousOn (fun t:ℝ=>(1:ℝ)/(t*(Real.log t)^11)) (Set.Icc (a:ℝ) (b:ℝ)):=by
  intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log hG.ne').pow 11))
   (mul_ne_zero hG.ne' (pow_ne_zero 11 ho.ne'))).continuousWithinAt
 exact hH.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
lemma zN
  {C_pnt:ℝ} (hC:0< C_pnt)
  (hpnt:∀ x:ℝ,2≤ x→|Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10) :
  ∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(Finset.Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ) -
    Real.log (Real.log (b:ℝ)/Real.log (a:ℝ))| ≤ (6*C_pnt)/(Real.log (a:ℝ))^9:=by
 intro a b ha hab;have hY:(0:ℝ)<(a:ℝ):=by exact_mod_cast (by omega:0< a)
 have h03:(0:ℝ)<(b:ℝ):=by exact_mod_cast (by omega:0< b)
 have hK:0< Real.log (a:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< a));have hO:0< Real.log (b:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< b));have h04:Real.log (a:ℝ)≤ Real.log (b:ℝ):=
  lL hY (by exact_mod_cast hab)
 let c:ℕ→ ℝ:=fun k=>if k.Prime then Real.log (k:ℝ) else 0;let f:ℝ→ ℝ:=fun t=>(t*Real.log t)⁻¹;let f':ℝ→ ℝ:=fun t=>-(Real.log t+1)/(t^2*(Real.log t)^2);have hZ:∀ t∈Set.Icc (a:ℝ) (b:ℝ),HasDerivAt f (f' t) t:=by
  intro t ht;have hV:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);have h0s:HasDerivAt (fun u:ℝ=>u*Real.log u) (1*Real.log t+t*t⁻¹) t:=
   (hasDerivAt_id t).mul (Real.hasDerivAt_log hG.ne')
  have h0t:=h0s.inv (mul_ne_zero hG.ne' ho.ne');have h0i : -(1*Real.log t+t*t⁻¹)/(t*Real.log t)^2=f' t:=(by simp only[f'];field_simp[hG.ne',ho.ne']);rwa[h0i] at h0t
 have h0b:∀ t∈Set.Icc (a:ℝ) (b:ℝ),DifferentiableAt ℝ f t:=
  fun t ht=>(hZ t ht).differentiableAt
 have hH:∀ t∈Set.Icc (a:ℝ) (b:ℝ),deriv f t=f' t:=
  fun t ht=>(hZ t ht).deriv
 have hW:ContinuousOn f' (Set.Icc (a:ℝ) (b:ℝ)):=by
  intro t ht;have hV:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);have h0u:ContinuousAt (fun u:ℝ=>-(Real.log u+1)) t:=
   ((Real.continuousAt_log hG.ne').add continuousAt_const).neg
  have h0v:ContinuousAt (fun u:ℝ=>u^2*(Real.log u)^2) t:=
   (continuousAt_id.pow 2).mul ((Real.continuousAt_log hG.ne').pow 2)
  exact (h0u.div h0v (mul_ne_zero (pow_ne_zero 2 hG.ne') (pow_ne_zero 2 ho.ne'))).continuousWithinAt
 have h05:IntegrableOn (deriv f) (Set.Icc (a:ℝ) (b:ℝ)):=
  hW.integrableOn_Icc.congr_fun (fun t ht=>(hH t ht).symm) measurableSet_Icc
 have h0p:=sum_mul_eq_sub_sub_integral_mul' c hab h0b h05;have h0c:∑ k∈Finset.Ioc a b,f k*c k =∑ p∈(Finset.Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ):=by
  rw[Finset.sum_filter];refine Finset.sum_congr rfl fun k _=>?_
  by_cases hp:k.Prime
  ·
   have h0j:(0:ℝ)<(k:ℝ):=by exact_mod_cast hp.pos
   have h00:0< Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast hp.one_lt);simp only[c,f,hp,↓reduceIte];field_simp[h0j.ne',h00.ne']
  · simp[c,hp]
 have h06:∑ k∈Finset.Icc 0 a,c k=Chebyshev.theta (a:ℝ):=(by simpa[Nat.floor_natCast] using q9 (a:ℝ));have h07:∑ k∈Finset.Icc 0 b,c k=Chebyshev.theta (b:ℝ):=(by simpa[Nat.floor_natCast] using q9 (b:ℝ));have h0w:f (b:ℝ)*(b:ℝ)-f (a:ℝ)*(a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*t =Real.log (Real.log (b:ℝ)/Real.log (a:ℝ)):=by
  have h02:∀ t∈Set.uIcc (a:ℝ) (b:ℝ),HasDerivAt (fun u:ℝ=>f u*u-Real.log (Real.log u)) (deriv f t*t) t:=by
   intro t ht;rw[Set.uIcc_of_le (by exact_mod_cast hab)] at ht;have hV:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
   have ho:0< Real.log t:=Real.log_pos (by linarith);have h1:HasDerivAt (fun u:ℝ=>f u*u) (f' t*t+f t*1) t:=
    (hZ t ht).mul (hasDerivAt_id t)
   have h2:HasDerivAt (fun u:ℝ=>Real.log (Real.log u)) (t⁻¹ / Real.log t) t:=
    (Real.hasDerivAt_log hG.ne').log ho.ne'
   have h0x:=h1.sub h2;have h0i:f' t*t+f t*1-t⁻¹ / Real.log t=deriv f t*t:=(by rw[hH t ht];simp only[f];field_simp[hG.ne',ho.ne'];ring);rwa[h0i] at h0x
  have h0d:IntervalIntegrable (fun t:ℝ=>deriv f t*t) volume (a:ℝ) (b:ℝ):=(by rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hab)];exact (hW.mul continuousOn_id).integrableOn_Icc.congr_fun (fun t ht=>by simp[hH t ht]) measurableSet_Icc);have h0q:=intervalIntegral.integral_eq_sub_of_hasDerivAt h02 h0d;rw[intervalIntegral.integral_of_le (by exact_mod_cast hab)] at h0q;rw[h0q,Real.log_div hO.ne' hK.ne'];ring
 let E:ℝ→ ℝ:=fun t=>Chebyshev.theta t-t;have h0g:IntegrableOn (fun t:ℝ=>deriv f t*Chebyshev.theta t) (Set.Ioc (a:ℝ) (b:ℝ)):=(by have h1:=integrableOn_mul_sum_Icc (m:=0) c (Nat.cast_nonneg a) h05;exact (h1.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _=>by dsimp only[c];rw[q9]) measurableSet_Ioc);have h0h:IntegrableOn (fun t:ℝ=>deriv f t*t) (Set.Ioc (a:ℝ) (b:ℝ)):=
  ((hW.mul continuousOn_id).integrableOn_Icc.congr_fun (fun t ht=>by simp[hH t ht]) measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
 have h0k:IntegrableOn (fun t:ℝ=>deriv f t*E t) (Set.Ioc (a:ℝ) (b:ℝ)):=
  (h0g.sub h0h).congr_fun (fun t _=>by simp only[Pi.sub_apply,E];ring) measurableSet_Ioc
 have h08:(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*Chebyshev.theta t) -
   (∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*t) =∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t:=by
  rw[← integral_sub h0g h0h];refine setIntegral_congr_fun measurableSet_Ioc fun t _=>?_;simp only[E];ring
 have h09:∑ p∈(Finset.Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ) -
   Real.log (Real.log (b:ℝ)/Real.log (a:ℝ)) =f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t:=by
  have hX:∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t * ∑ k∈Finset.Icc 0 ⌊t⌋₊,c k =∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*Chebyshev.theta t:=
   setIntegral_congr_fun measurableSet_Ioc fun t _=>by rw[q9]
  rw[← h0c,h0p,h06,h07,hX,← h0w];simp only[E] at h08 ⊢;linarith
 rw[h09];have hEa:|f (a:ℝ)*E (a:ℝ)|≤ C_pnt/(Real.log (a:ℝ))^11:=by
  rw[abs_mul,abs_of_pos (inv_pos.mpr (mul_pos hY hK))];have h1:=hpnt (a:ℝ) (by exact_mod_cast ha)
  calc (a*Real.log a)⁻¹ * |E a|
      ≤ (a*Real.log a)⁻¹ * (C_pnt*a/(Real.log a)^10):=by gcongr
    _=C_pnt/(Real.log a)^11:=by field_simp[hY.ne',hK.ne']
 have hEb:|f (b:ℝ)*E (b:ℝ)|≤ C_pnt/(Real.log (a:ℝ))^11:=by
  rw[abs_mul,abs_of_pos (inv_pos.mpr (mul_pos h03 hO))];have h1:=hpnt (b:ℝ) (by exact_mod_cast (ha.trans hab));have h0e:(Real.log (a:ℝ))^11≤(Real.log (b:ℝ))^11:=
   pL hK.le h04 11
  calc (b*Real.log b)⁻¹ * |E b|
      ≤ (b*Real.log b)⁻¹ * (C_pnt*b/(Real.log b)^10):=by gcongr
    _=C_pnt/(Real.log b)^11:=by field_simp[h03.ne',hO.ne']
    _≤ C_pnt/(Real.log a)^11:=dL hC.le (by positivity) h0e
 have h0l:|∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t| ≤ (3*C_pnt)/(10*(Real.log (a:ℝ))^10):=by
  have h0a:IntegrableOn (fun t:ℝ=>(3*C_pnt)*((1:ℝ)/(t*(Real.log t)^11)))
    (Set.Ioc (a:ℝ) (b:ℝ)):=
   (qM ha hab).const_mul (3*C_pnt)
  calc |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|
      ≤ ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),|deriv f t*E t|:=by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t:ℝ=>deriv f t*E t)
    _≤∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(3*C_pnt)*((1:ℝ)/(t*(Real.log t)^11)):=by
        refine setIntegral_mono_on h0k.abs h0a measurableSet_Ioc fun t ht=>?_
        have hV:2≤ t:=le_trans (by exact_mod_cast ha) ht.1.le;have hG:0< t:=by linarith
        have h0r:(2/3:ℝ)< Real.log t:=
          qs.trans_le (lL (by norm_num) hV)
        have ho:0< Real.log t:=by linarith
        rw[hH t (Set.Ioc_subset_Icc_self ht),abs_mul];have h0f:|f' t|≤3/(t^2*Real.log t):=by
          simp only[f',abs_div,abs_neg];rw[abs_of_pos (show 0< Real.log t+1 by linarith),abs_of_pos (show 0< t^2*(Real.log t)^2 by positivity)];have h3:Real.log t+1≤3*Real.log t:=by linarith
          calc (Real.log t+1)/(t^2*(Real.log t)^2)
              ≤ (3*Real.log t)/(t^2*(Real.log t)^2):=by gcongr
            _=3/(t^2*Real.log t):=by field_simp[hG.ne',ho.ne']
        have hEt:=hpnt t hV
        calc |f' t| * |E t|
            ≤ (3/(t^2*Real.log t))*(C_pnt*t/(Real.log t)^10):=
              mul_le_mul h0f hEt (abs_nonneg _) (by positivity)
          _=(3*C_pnt)*((1:ℝ)/(t*(Real.log t)^11)):=by field_simp[hG.ne',ho.ne']
    _=(3*C_pnt) * ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(1:ℝ)/(t*(Real.log t)^11):=
        integral_const_mul _ _
    _≤(3*C_pnt)*(1/(10*(Real.log (a:ℝ))^10)):=by gcongr;exact qN ha hab
    _=(3*C_pnt)/(10*(Real.log (a:ℝ))^10):=by ring
 have h0m:(2/3:ℝ)< Real.log (a:ℝ):=
  qs.trans_le (lL (by norm_num) (by exact_mod_cast ha))
 have h0n:C_pnt/(Real.log (a:ℝ))^11≤(9/4:ℝ)*C_pnt/(Real.log (a:ℝ))^9:=by
  have hsq:(4/9:ℝ)≤(Real.log (a:ℝ))^2:=by nlinarith
  have h0e:(4/9:ℝ)*(Real.log (a:ℝ))^9≤(Real.log (a:ℝ))^11:=by
   have:(Real.log (a:ℝ))^11=(Real.log (a:ℝ))^2*(Real.log (a:ℝ))^9:=by ring
   rw[this];gcongr
  calc C_pnt/(Real.log (a:ℝ))^11
      ≤ C_pnt/((4/9:ℝ)*(Real.log (a:ℝ))^9):=
        dL hC.le (by positivity) h0e
    _=(9/4:ℝ)*C_pnt/(Real.log (a:ℝ))^9:=by ring
 have h0o:(3*C_pnt)/(10*(Real.log (a:ℝ))^10) ≤ (1/2:ℝ)*C_pnt/(Real.log (a:ℝ))^9:=by
  have h0e:(2/3:ℝ)*(Real.log (a:ℝ))^9≤(Real.log (a:ℝ))^10:=by
   have:(Real.log (a:ℝ))^10=Real.log (a:ℝ)*(Real.log (a:ℝ))^9:=by ring
   rw[this];gcongr
  have h0y:0≤ C_pnt/(Real.log (a:ℝ))^9:=by positivity
  calc (3*C_pnt)/(10*(Real.log (a:ℝ))^10)
      ≤ (3*C_pnt)/(10*((2/3:ℝ)*(Real.log (a:ℝ))^9)):=
        dL (by positivity) (by positivity) (by linarith)
    _=(9/20:ℝ)*(C_pnt/(Real.log (a:ℝ))^9):=by ring
    _≤(1/2:ℝ)*(C_pnt/(Real.log (a:ℝ))^9):=by linarith
    _=(1/2:ℝ)*C_pnt/(Real.log (a:ℝ))^9:=by ring
 have h0z:|f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t| ≤
   |f (b:ℝ)*E (b:ℝ)| + |f (a:ℝ)*E (a:ℝ)| +
   |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=by
  calc _≤|f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ)| +
          |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=abs_sub _ _
    _≤(|f (b:ℝ)*E (b:ℝ)| + |f (a:ℝ)*E (a:ℝ)|) +
          |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=by gcongr;exact abs_sub _ _
 have h0y:0≤ C_pnt/(Real.log (a:ℝ))^9:=by positivity
 linarith[show (9/4:ℝ)*C_pnt/(Real.log (a:ℝ))^9=(9/4:ℝ)*(C_pnt/(Real.log (a:ℝ))^9) by ring,
  show (1/2:ℝ)*C_pnt/(Real.log (a:ℝ))^9=(1/2:ℝ)*(C_pnt/(Real.log (a:ℝ))^9) by ring,
  show (6*C_pnt)/(Real.log (a:ℝ))^9=6*(C_pnt/(Real.log (a:ℝ))^9) by ring]
lemma zy
  {C_pnt:ℝ} (hC:0< C_pnt)
  (hpnt:∀ x:ℝ,2≤ x→|Chebyshev.theta x-x|≤ C_pnt*x/(Real.log x)^10) :
  ∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * Real.log (a:ℝ) →
   |∑ p∈(Finset.Ioc a b).filter Nat.Prime,Real.cos (θ * Real.log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(Real.log (a:ℝ))^10:=by
 intro θ hθ a b ha hab hθa;have h03:(0:ℝ)<(a:ℝ):=by exact_mod_cast (by omega:0< a)
 have h0c:(0:ℝ)<(b:ℝ):=by exact_mod_cast (by omega:0< b)
 have hO:0< Real.log (a:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< a));have hV:0< Real.log (b:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1< b));have h02:Real.log (a:ℝ)≤ Real.log (b:ℝ):=
  lL h03 (by exact_mod_cast hab)
 let c:ℕ→ ℝ:=fun k=>if k.Prime then Real.log (k:ℝ) else 0;let f:ℝ→ ℝ:=fun t=>Real.cos (θ * Real.log t)/(t*Real.log t);let f':ℝ→ ℝ:=fun t =>(-θ * Real.sin (θ * Real.log t)*Real.log t-Real.cos (θ * Real.log t)*(Real.log t+1)) /(t^2*(Real.log t)^2);have h04:∀ t∈Set.Icc (a:ℝ) (b:ℝ),HasDerivAt f (f' t) t:=by
  intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);have h0v:HasDerivAt (fun u:ℝ=>Real.cos (θ * Real.log u))
    (-Real.sin (θ * Real.log t)*(θ * t⁻¹)) t:=
   ((Real.hasDerivAt_log hG.ne').const_mul θ).cos
  have h05:HasDerivAt (fun u:ℝ=>u*Real.log u) (1*Real.log t+t*t⁻¹) t:=
   (hasDerivAt_id t).mul (Real.hasDerivAt_log hG.ne')
  have hq:=h0v.div h05 (mul_ne_zero hG.ne' ho.ne');have h06:((-Real.sin (θ * Real.log t)*(θ * t⁻¹))*(t*Real.log t) -
    Real.cos (θ * Real.log t)*(1*Real.log t+t*t⁻¹))/(t*Real.log t)^2=f' t:=by
   simp only[f'];field_simp[hG.ne',ho.ne']
  rwa[h06] at hq
 have h07:∀ t∈Set.Icc (a:ℝ) (b:ℝ),DifferentiableAt ℝ f t:=
  fun t ht=>(h04 t ht).differentiableAt
 have hH:∀ t∈Set.Icc (a:ℝ) (b:ℝ),deriv f t=f' t:=
  fun t ht=>(h04 t ht).deriv
 have hX:ContinuousOn f' (Set.Icc (a:ℝ) (b:ℝ)):=by
  intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
  have ho:0< Real.log t:=Real.log_pos (by linarith);have hW:ContinuousAt Real.log t:=Real.continuousAt_log hG.ne';have h09:ContinuousAt (fun u:ℝ =>-θ * Real.sin (θ * Real.log u)*Real.log u-Real.cos (θ * Real.log u)*(Real.log u+1)) t:=by
   have hs:ContinuousAt (fun u:ℝ=>Real.sin (θ * Real.log u)) t:=
    Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hW)
   have hc:ContinuousAt (fun u:ℝ=>Real.cos (θ * Real.log u)) t:=
    Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hW)
   exact ((continuousAt_const.mul hs).mul hW).sub (hc.mul (hW.add continuousAt_const))
  have h05:ContinuousAt (fun u:ℝ=>u^2*(Real.log u)^2) t:=
   (continuousAt_id.pow 2).mul (hW.pow 2)
  exact (h09.div h05 (mul_ne_zero (pow_ne_zero 2 hG.ne') (pow_ne_zero 2 ho.ne'))).continuousWithinAt
 have h0d:IntegrableOn (deriv f) (Set.Icc (a:ℝ) (b:ℝ)):=
  hX.integrableOn_Icc.congr_fun (fun t ht=>(hH t ht).symm) measurableSet_Icc
 have h0w:=sum_mul_eq_sub_sub_integral_mul' c hab h07 h0d;have h0j:∑ k∈Finset.Ioc a b,f k*c k =∑ p∈(Finset.Ioc a b).filter Nat.Prime,Real.cos (θ * Real.log (p:ℝ))/(p:ℝ):=by
  rw[Finset.sum_filter];refine Finset.sum_congr rfl fun k _=>?_
  by_cases hp:k.Prime
  ·
   have h0o:(0:ℝ)<(k:ℝ):=by exact_mod_cast hp.pos
   have h0a:0< Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast hp.one_lt);simp only[c,f,hp,↓reduceIte];field_simp[h0o.ne',h0a.ne']
  · simp[c,hp]
 have h0e:∑ k∈Finset.Icc 0 a,c k=Chebyshev.theta (a:ℝ):=(by simpa[Nat.floor_natCast] using q9 (a:ℝ));have h0f:∑ k∈Finset.Icc 0 b,c k=Chebyshev.theta (b:ℝ):=(by simpa[Nat.floor_natCast] using q9 (b:ℝ));have h08:ContinuousOn f (Set.Icc (a:ℝ) (b:ℝ)):=
  fun t ht=>(h07 t ht).continuousAt.continuousWithinAt
 have h1b:f (b:ℝ)*(b:ℝ)-f (a:ℝ)*(a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*t =∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t:=by
  have h0x:∀ t∈Set.uIcc (a:ℝ) (b:ℝ),HasDerivAt (fun u:ℝ=>f u*u) (deriv f t*t+f t) t:=by
   intro t ht;rw[Set.uIcc_of_le (by exact_mod_cast hab)] at ht;have h1:HasDerivAt (fun u:ℝ=>f u*u) (f' t*t+f t*1) t:=
    (h04 t ht).mul (hasDerivAt_id t)
   have h06:f' t*t+f t*1=deriv f t*t+f t:=(by rw[hH t ht,mul_one]);rwa[h06] at h1
  have hi1:IntervalIntegrable (fun t:ℝ=>deriv f t*t) volume (a:ℝ) (b:ℝ):=(by rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hab)];exact (hX.mul continuousOn_id).integrableOn_Icc.congr_fun (fun t ht=>by simp[hH t ht]) measurableSet_Icc);have hi2:IntervalIntegrable f volume (a:ℝ) (b:ℝ):=(by rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hab)];exact h08.integrableOn_Icc);have h0p:=intervalIntegral.integral_eq_sub_of_hasDerivAt h0x (hi1.add hi2);rw[intervalIntegral.integral_add hi1 hi2,intervalIntegral.integral_of_le (by exact_mod_cast hab),intervalIntegral.integral_of_le (by exact_mod_cast hab)] at h0p;linarith
 have h0l:|∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t|≤3:=by
  let F:ℝ→ ℝ:=fun t=>Real.sin (θ * Real.log t)/(θ * Real.log t);have hFd:∀ t∈Set.uIcc (a:ℝ) (b:ℝ),HasDerivAt F (f t-Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)) t:=by
   intro t ht;rw[Set.uIcc_of_le (by exact_mod_cast hab)] at ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
   have ho:0< Real.log t:=Real.log_pos (by linarith);have h09:HasDerivAt (fun u:ℝ=>Real.sin (θ * Real.log u))
     (Real.cos (θ * Real.log t)*(θ * t⁻¹)) t:=
    ((Real.hasDerivAt_log hG.ne').const_mul θ).sin
   have h05:HasDerivAt (fun u:ℝ=>θ * Real.log u) (θ * t⁻¹) t:=
    (Real.hasDerivAt_log hG.ne').const_mul θ
   have hq:=h09.div h05 (mul_ne_zero hθ ho.ne');have h06:(Real.cos (θ * Real.log t)*(θ * t⁻¹)*(θ * Real.log t) -
     Real.sin (θ * Real.log t)*(θ * t⁻¹))/(θ * Real.log t)^2 =f t-Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2):=by
    simp only[f];field_simp[hθ,hG.ne',ho.ne']
   rwa[h06] at hq
  have hZ:ContinuousOn (fun t:ℝ=>Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2))
    (Set.Icc (a:ℝ) (b:ℝ)):=by
   intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
   have ho:0< Real.log t:=Real.log_pos (by linarith);have hW:=Real.continuousAt_log hG.ne';have h09:ContinuousAt (fun u:ℝ=>Real.sin (θ * Real.log u)) t:=
    Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hW)
   have h05:ContinuousAt (fun u:ℝ=>θ * u*(Real.log u)^2) t:=
    (continuousAt_const.mul continuousAt_id).mul (hW.pow 2)
   exact (h09.div h05 (mul_ne_zero (mul_ne_zero hθ hG.ne') (pow_ne_zero 2 ho.ne'))).continuousWithinAt
  have h0y:IntervalIntegrable f volume (a:ℝ) (b:ℝ):=(by rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hab)];exact h08.integrableOn_Icc);have h0g:IntervalIntegrable (fun t:ℝ=>Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2))
    volume (a:ℝ) (b:ℝ):=by
   rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by exact_mod_cast hab)];exact hZ.integrableOn_Icc
  have h0p:=intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (h0y.sub h0g);rw[intervalIntegral.integral_sub h0y h0g,intervalIntegral.integral_of_le (by exact_mod_cast hab),intervalIntegral.integral_of_le (by exact_mod_cast hab)] at h0p;have h0z:∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t =(F (b:ℝ)-F (a:ℝ)) +∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2):=(by linarith);have hFa:|F (a:ℝ)|≤1:=(by simp only[F,abs_div,abs_mul,abs_of_pos hO];rw[div_le_one (by positivity)];exact (Real.abs_sin_le_one _).trans hθa);have hFb:|F (b:ℝ)|≤1:=(by simp only[F,abs_div,abs_mul,abs_of_pos hV];rw[div_le_one (by positivity)];exact (Real.abs_sin_le_one _).trans (hθa.trans (mL h02 (abs_nonneg _))));have h0h:|∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)|≤1:=by
   have h0b:∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(1:ℝ)/(|θ| * t*(Real.log t)^2)≤1:=by
    let G:ℝ→ ℝ:=fun t=>-1/(|θ| * Real.log t)
    have hGd:∀ t∈Set.uIcc (a:ℝ) (b:ℝ),HasDerivAt G (1/(|θ| * t*(Real.log t)^2)) t:=by
     intro t ht;rw[Set.uIcc_of_le (by exact_mod_cast hab)] at ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
     have ho:0< Real.log t:=Real.log_pos (by linarith);have h1:HasDerivAt (fun u:ℝ=>(-1:ℝ)*(|θ| * Real.log u)⁻¹)
       ((-1:ℝ)*(-(|θ| * t⁻¹)/(|θ| * Real.log t)^2)) t:=
      (((Real.hasDerivAt_log hG.ne').const_mul |θ|).inv
       (mul_ne_zero (abs_ne_zero.mpr hθ) ho.ne')).const_mul (-1:ℝ)
     have h1c:(fun u:ℝ=>(-1:ℝ)*(|θ| * Real.log u)⁻¹)=G:=(by ext u;simp only[G,div_eq_mul_inv])
     rw[h1c] at h1;have h06:(-1:ℝ)*(-(|θ| * t⁻¹)/(|θ| * Real.log t)^2) =1/(|θ| * t*(Real.log t)^2):=by field_simp[abs_ne_zero.mpr hθ,hG.ne',ho.ne']
     rwa[h06] at h1
    have hGi:IntervalIntegrable (fun t:ℝ=>(1:ℝ)/(|θ| * t*(Real.log t)^2)) volume (a:ℝ) (b:ℝ):=by
     apply ContinuousOn.intervalIntegrable;rw[Set.uIcc_of_le (by exact_mod_cast hab)];intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
     have ho:0< Real.log t:=Real.log_pos (by linarith);exact (continuousAt_const.div
      ((continuousAt_const.mul continuousAt_id).mul ((Real.continuousAt_log hG.ne').pow 2))
      (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hθ) hG.ne') (pow_ne_zero 2 ho.ne'))).continuousWithinAt
    rw[← intervalIntegral.integral_of_le (by exact_mod_cast hab),intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hGi];simp only[G,neg_div];have h1:1/(|θ| * Real.log (a:ℝ))≤1:=by rw[div_le_one (by positivity)];exact hθa
    have h2:0≤1/(|θ| * Real.log (b:ℝ)):=by positivity
    linarith
   have hY:IntegrableOn (fun t:ℝ=>(1:ℝ)/(|θ| * t*(Real.log t)^2))
     (Set.Ioc (a:ℝ) (b:ℝ)):=by
    have h14:ContinuousOn (fun t:ℝ=>(1:ℝ)/(|θ| * t*(Real.log t)^2))
      (Set.Icc (a:ℝ) (b:ℝ)):=by
     intro t ht;have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1;have hG:0< t:=by linarith
     have ho:0< Real.log t:=Real.log_pos (by linarith);exact (continuousAt_const.div
      ((continuousAt_const.mul continuousAt_id).mul ((Real.continuousAt_log hG.ne').pow 2))
      (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hθ) hG.ne') (pow_ne_zero 2 ho.ne'))).continuousWithinAt
    exact h14.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
   calc |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)|
       ≤ ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),|Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)|:=by
         simpa only [Real.norm_eq_abs] using
           norm_integral_le_integral_norm (fun t:ℝ=>Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2))
     _≤∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(1:ℝ)/(|θ| * t*(Real.log t)^2):=by
         refine setIntegral_mono_on (hZ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).abs
           hY measurableSet_Ioc fun t ht=>?_
         have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1.le;have hG:0< t:=by linarith
         rw[abs_div,abs_mul,abs_mul,abs_of_pos hG,abs_of_nonneg (sq_nonneg (Real.log t))];exact dR (Real.abs_sin_le_one _) (by positivity)
     _≤1:=h0b
  rw[h0z]
  calc |(F (b:ℝ)-F (a:ℝ)) +∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)|
      ≤ |F (b:ℝ)-F (a:ℝ)| +
        |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),Real.sin (θ * Real.log t)/(θ * t*(Real.log t)^2)|:=
        abs_add_le _ _
    _≤(|F (b:ℝ)| + |F (a:ℝ)|)+1:=by gcongr;exact abs_sub _ _
    _≤3:=by linarith
 let E:ℝ→ ℝ:=fun t=>Chebyshev.theta t-t;have h0m:IntegrableOn (fun t:ℝ=>deriv f t*Chebyshev.theta t) (Set.Ioc (a:ℝ) (b:ℝ)):=(by have h1:=integrableOn_mul_sum_Icc (m:=0) c (Nat.cast_nonneg a) h0d;exact (h1.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _=>by dsimp only[c];rw[q9]) measurableSet_Ioc);have h0n:IntegrableOn (fun t:ℝ=>deriv f t*t) (Set.Ioc (a:ℝ) (b:ℝ)):=
  ((hX.mul continuousOn_id).integrableOn_Icc.congr_fun (fun t ht=>by simp[hH t ht]) measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
 have h0q:IntegrableOn (fun t:ℝ=>deriv f t*E t) (Set.Ioc (a:ℝ) (b:ℝ)):=
  (h0m.sub h0n).congr_fun (fun t _=>by simp only[Pi.sub_apply,E];ring) measurableSet_Ioc
 have h0i:(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*Chebyshev.theta t) -
   (∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*t) =∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t:=by
  rw[← integral_sub h0m h0n];refine setIntegral_congr_fun measurableSet_Ioc fun t _=>?_;simp only[E];ring
 have h0r:∑ p∈(Finset.Ioc a b).filter Nat.Prime,Real.cos (θ * Real.log (p:ℝ))/(p:ℝ) =(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t) +f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t:=by
  have h00:∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t * ∑ k∈Finset.Icc 0 ⌊t⌋₊,c k =∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*Chebyshev.theta t:=
   setIntegral_congr_fun measurableSet_Ioc fun t _=>by rw[q9]
  rw[← h0j,h0w,h0e,h0f,h00,← h1b];simp only[E] at h0i ⊢;linarith
 have hEa:|f (a:ℝ)*E (a:ℝ)|≤2*C_pnt/(Real.log (a:ℝ))^10:=by
  rw[abs_mul];have hfa:|f (a:ℝ)|≤1/((a:ℝ)*Real.log (a:ℝ)):=by simp only[f,abs_div,abs_of_pos (mul_pos h03 hO)];exact dR (Real.abs_cos_le_one _) (by positivity)
  have h1:=hpnt (a:ℝ) (by exact_mod_cast ha);have h17:(1/2:ℝ)< Real.log (a:ℝ):=
   (by linarith[qs]:(1/2:ℝ)< Real.log 2).trans_le
    (lL (by norm_num) (by exact_mod_cast ha))
  calc |f a| * |E a|
      ≤ (1/(a*Real.log a))*(C_pnt*a/(Real.log a)^10):=
        mul_le_mul hfa h1 (abs_nonneg _) (by positivity)
    _=C_pnt/(Real.log a)^11:=by field_simp[h03.ne',hO.ne']
    _≤2*C_pnt/(Real.log a)^10:=by
        have h0s:(1/2:ℝ)*(Real.log a)^10≤(Real.log a)^11:=by
          have:(Real.log a)^11=Real.log a*(Real.log a)^10:=by ring
          rw[this];gcongr
        calc C_pnt/(Real.log a)^11
            ≤ C_pnt/((1/2:ℝ)*(Real.log a)^10):=
              dL hC.le (by positivity) h0s
          _=2*C_pnt/(Real.log a)^10:=by ring
 have hEb:|f (b:ℝ)*E (b:ℝ)|≤2*C_pnt/(Real.log (a:ℝ))^10:=by
  rw[abs_mul];have hfb:|f (b:ℝ)|≤1/((b:ℝ)*Real.log (b:ℝ)):=by simp only[f,abs_div,abs_of_pos (mul_pos h0c hV)];exact dR (Real.abs_cos_le_one _) (by positivity)
  have h1:=hpnt (b:ℝ) (by exact_mod_cast (ha.trans hab));have h18:(1/2:ℝ)< Real.log (b:ℝ):=
   (by linarith[qs]:(1/2:ℝ)< Real.log 2).trans_le
    (lL (by norm_num) (by exact_mod_cast (ha.trans hab)))
  have h0t:(Real.log (a:ℝ))^10≤(Real.log (b:ℝ))^10:=
   pL hO.le h02 10
  calc |f b| * |E b|
      ≤ (1/(b*Real.log b))*(C_pnt*b/(Real.log b)^10):=
        mul_le_mul hfb h1 (abs_nonneg _) (by positivity)
    _=C_pnt/(Real.log b)^11:=by field_simp[h0c.ne',hV.ne']
    _≤2*C_pnt/(Real.log b)^10:=by
        have h0s:(1/2:ℝ)*(Real.log b)^10≤(Real.log b)^11:=by
          have:(Real.log b)^11=Real.log b*(Real.log b)^10:=by ring
          rw[this];gcongr
        calc C_pnt/(Real.log b)^11
            ≤ C_pnt/((1/2:ℝ)*(Real.log b)^10):=
              dL hC.le (by positivity) h0s
          _=2*C_pnt/(Real.log b)^10:=by ring
    _≤2*C_pnt/(Real.log a)^10:=
        dL (by positivity) (by positivity) h0t
 have h0u:|∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t| ≤ (C_pnt*(|θ| + 3))/(10*(Real.log (a:ℝ))^10):=by
  have hY:IntegrableOn (fun t:ℝ=>(C_pnt*(|θ| + 3))*((1:ℝ)/(t*(Real.log t)^11)))
    (Set.Ioc (a:ℝ) (b:ℝ)):=
   (qM ha hab).const_mul (C_pnt*(|θ| + 3))
  calc |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|
      ≤ ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),|deriv f t*E t|:=by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t:ℝ=>deriv f t*E t)
    _≤∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(C_pnt*(|θ| + 3))*((1:ℝ)/(t*(Real.log t)^11)):=by
        refine setIntegral_mono_on h0q.abs hY measurableSet_Ioc fun t ht=>?_
        have hK:2≤ t:=le_trans (by exact_mod_cast ha) ht.1.le;have hG:0< t:=by linarith
        have h1a:(2/3:ℝ)< Real.log t:=
          qs.trans_le (lL (by norm_num) hK)
        have ho:0< Real.log t:=by linarith
        rw[hH t (Set.Ioc_subset_Icc_self ht),abs_mul];have h0k:|f' t|≤(|θ| + 3)/(t^2*Real.log t):=by
          simp only[f',abs_div];rw[abs_of_pos (show 0< t^2*(Real.log t)^2 by positivity)];have h09:|-θ * Real.sin (θ * Real.log t)*Real.log t -
              Real.cos (θ * Real.log t)*(Real.log t+1)|≤(|θ| + 3)*Real.log t:=by
            have h1:|-θ * Real.sin (θ * Real.log t)*Real.log t|≤|θ| * Real.log t:=by
              rw[abs_mul,abs_mul,abs_neg,abs_of_pos ho];have h1d:=Real.abs_sin_le_one (θ * Real.log t)
              calc |θ| * |Real.sin (θ * Real.log t)| * Real.log t
                  ≤ |θ| * 1*Real.log t:=by gcongr
                _=|θ| * Real.log t:=by ring
            have h2:|Real.cos (θ * Real.log t)*(Real.log t+1)|≤3*Real.log t:=by
              rw[abs_mul,abs_of_pos (show 0< Real.log t+1 by linarith)];have h0v:=Real.abs_cos_le_one (θ * Real.log t)
              calc |Real.cos (θ * Real.log t)| * (Real.log t+1)
                  ≤ 1*(Real.log t+1):=by gcongr
                _≤3*Real.log t:=by linarith
            calc |-θ * Real.sin (θ * Real.log t)*Real.log t -
                  Real.cos (θ * Real.log t)*(Real.log t+1)|
                ≤ |-θ * Real.sin (θ * Real.log t)*Real.log t| +
                  |Real.cos (θ * Real.log t)*(Real.log t+1)|:=abs_sub _ _
              _≤|θ| * Real.log t+3*Real.log t:=by linarith
              _=(|θ| + 3)*Real.log t:=by ring
          calc |-θ * Real.sin (θ * Real.log t)*Real.log t -
                Real.cos (θ * Real.log t)*(Real.log t+1)| / (t^2*(Real.log t)^2)
              ≤ ((|θ| + 3)*Real.log t)/(t^2*(Real.log t)^2):=by gcongr
            _=(|θ| + 3)/(t^2*Real.log t):=by field_simp[hG.ne',ho.ne']
        have hEt:=hpnt t hK
        calc |f' t| * |E t|
            ≤ ((|θ| + 3)/(t^2*Real.log t))*(C_pnt*t/(Real.log t)^10):=
              mul_le_mul h0k hEt (abs_nonneg _) (by positivity)
          _=(C_pnt*(|θ| + 3))*((1:ℝ)/(t*(Real.log t)^11)):=by field_simp[hG.ne',ho.ne']
    _=(C_pnt*(|θ| + 3)) * ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),(1:ℝ)/(t*(Real.log t)^11):=
        integral_const_mul _ _
    _≤(C_pnt*(|θ| + 3))*(1/(10*(Real.log (a:ℝ))^10)):=by gcongr;exact qN ha hab
    _=(C_pnt*(|θ| + 3))/(10*(Real.log (a:ℝ))^10):=by ring
 rw[h0r];have h1e:|(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t) +f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ) -
   ∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t| ≤
   |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t| +
   |f (b:ℝ)*E (b:ℝ)| + |f (a:ℝ)*E (a:ℝ)| +
   |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=by
  calc _≤|(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t)+f (b:ℝ)*E (b:ℝ)-f (a:ℝ)*E (a:ℝ)| +
          |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=abs_sub _ _
    _≤(|(∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t)+f (b:ℝ)*E (b:ℝ)| + |f (a:ℝ)*E (a:ℝ)|) +
          |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=by gcongr;exact abs_sub _ _
    _≤((|∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),f t| + |f (b:ℝ)*E (b:ℝ)|)+|f (a:ℝ)*E (a:ℝ)|) +
          |∫ t:ℝ in Set.Ioc (a:ℝ) (b:ℝ),deriv f t*E t|:=by gcongr;exact abs_add_le _ _
 have h1f:0≤ C_pnt/(Real.log (a:ℝ))^10:=by positivity
 have h1g:0≤ C_pnt*|θ| / (Real.log (a:ℝ))^10:=by positivity
 linarith[show (4*C_pnt*(|θ| + 3))/(Real.log (a:ℝ))^10 =4*(C_pnt*|θ| / (Real.log (a:ℝ))^10)+12*(C_pnt/(Real.log (a:ℝ))^10) by ring,
  show (C_pnt*(|θ| + 3))/(10*(Real.log (a:ℝ))^10) =(1/10:ℝ)*(C_pnt*|θ| / (Real.log (a:ℝ))^10) +(3/10:ℝ)*(C_pnt/(Real.log (a:ℝ))^10) by ring,
  show 2*C_pnt/(Real.log (a:ℝ))^10=2*(C_pnt/(Real.log (a:ℝ))^10) by ring]
end P2
section P3
open Real Finset Filter
open scoped BigOperators Classical
noncomputable def q0 (y:ℝ) (n:ℕ):ℕ:=
 ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y),p
noncomputable def qa (y:ℝ) (n:ℕ):ℕ:=
 ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y),p^(n.factorization p)
lemma qX (y:ℝ) (n:ℕ):0< q0 y n:=by unfold q0;apply prod_pos;intro p hp;exact (pM (mem_filter.mp hp).1).pos
lemma jS (y:ℝ) (n:ℕ):0< qa y n:=by unfold qa;apply prod_pos;intro p hp;exact pow_pos (pM (mem_filter.mp hp).1).pos _
lemma qv {n:ℕ} (hn:n≠0) :
  ∏ p∈n.primeFactors,p^n.factorization p=n:=by
 have h:=Nat.prod_factorization_pow_eq_self hn;simpa only [Finsupp.prod,Nat.support_factorization] using h
lemma vq (y:ℝ) (n:ℕ):qa y n∣n:=by
 rcases eq_or_ne n 0 with rfl | hn
 · exact dvd_zero _
 unfold qa
 calc ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y),p^n.factorization p
     ∣ ∏ p∈n.primeFactors,p^n.factorization p:=
       prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
   _=n:=qv hn
lemma qS (y:ℝ) (n:ℕ):q0 y n∣qa y n:=by
 unfold q0 qa;have hG:n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y) ⊆ n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y):=by intro p hp;rcases mem_filter.mp hp with ⟨hp1,hp2⟩;exact mem_filter.mpr ⟨hp1,le_of_lt hp2⟩
 calc ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y),p
     ∣ ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y),p^n.factorization p:=by
       apply prod_dvd_prod_of_dvd;intro p hp;have ho:=(mem_filter.mp hp).1;have hH:1≤ n.factorization p:=by
         have:=Nat.Prime.dvd_iff_one_le_factorization
           (pM ho)
           (Nat.mem_primeFactors.mp ho).2.2
         exact this.mp (Nat.dvd_of_mem_primeFactors ho)
       simpa using pow_dvd_pow p hH
   _∣∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y),p^n.factorization p:=
       prod_dvd_prod_of_subset _ _ _ hG
lemma vb (y:ℝ) (n:ℕ):q0 y n∣n:=
 dvd_trans (qS y n) (vq y n)
lemma vn (y:ℝ) {n:ℕ} (_hn:n≠0) :
  q0 y n≤ qa y n:=
 Nat.le_of_dvd (jS y n) (qS y n)
lemma qF {y₁ y₂:ℝ} (hy:y₁≤ y₂) (n:ℕ) :
  q0 y₁ n∣q0 y₂ n:=by
 unfold q0;apply prod_dvd_prod_of_subset;intro p hp;rcases mem_filter.mp hp with ⟨hp1,hp2⟩;exact mem_filter.mpr ⟨hp1,lt_of_lt_of_le hp2 hy⟩
lemma jy (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  Squarefree (∏ p∈S,p):=by
 induction S using Finset.induction with
 | empty=>simp
 | @insert p s hps ih =>
  have hp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);rw[prod_insert hps];have ho:Nat.Coprime p (∏ q∈s,q):=(by apply Nat.Coprime.prod_right;intro q hq;have hne:p≠q:=fun h=>hps (h ▸ hq);exact (Nat.coprime_primes hp (hs q hq)).mpr hne);exact (Nat.squarefree_mul ho).mpr ⟨hp.squarefree,ih hs⟩
lemma zb (y:ℝ) (n:ℕ):Squarefree (q0 y n):=by unfold q0;apply jy;intro p hp;exact pM (mem_filter.mp hp).1
lemma ji (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  (∏ p∈S,p).primeFactors=S:=by
 induction S using Finset.induction with
 | empty=>simp
 | @insert p s hps ih =>
  have hp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);rw[prod_insert hps];have ho:∏ q∈s,q≠0:=(prod_pos fun q hq=>(hs q hq).pos).ne';rw[Nat.primeFactors_mul hp.ne_zero ho,hp.primeFactors,ih hs];ext q;simp
lemma vt (y:ℝ) {n:ℕ} (_hn:n≠0) :
  (q0 y n).primeFactors=n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y):=by
 unfold q0;apply ji;intro p hp;exact pM (mem_filter.mp hp).1
lemma vp (y:ℝ):qa y 1=1:=by simp[qa]
lemma vB (y:ℝ):qa y 0=1:=by simp[qa]
lemma zJ (y:ℝ) {p k:ℕ} (hp:p.Prime) (hk:1≤ k) :
  qa y (p^k)=if (p:ℝ)≤ y then p^k else 1:=by
 unfold qa;have hpf:(p^k).primeFactors = {p}:=by
  ext q;simp only[Nat.mem_primeFactors,mem_singleton];constructor
  ·
   rintro ⟨hq,hdvd,_⟩
   exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  ·
   rintro rfl
   exact ⟨hp,dvd_pow_self q (by omega),pow_ne_zero k hp.ne_zero⟩
 rw[hpf,hp.factorization_pow]
 by_cases hpy:(p:ℝ)≤ y
 ·
  rw[if_pos hpy]
  have hf:({p} : Finset ℕ).filter (fun q:ℕ=>(q:ℝ)≤ y) = {p}:=by
   ext q;simp only[mem_filter,mem_singleton];constructor
   · rintro ⟨rfl,_⟩;rfl
   · rintro rfl;exact ⟨rfl,hpy⟩
  rw[hf,prod_singleton,Finsupp.single_eq_same]
 ·
  rw[if_neg hpy]
  have hf:({p} : Finset ℕ).filter (fun q:ℕ=>(q:ℝ)≤ y) = ∅:=by
   ext q;simp only[mem_filter,mem_singleton,notMem_empty,iff_false,not_and]
   rintro rfl;exact hpy
  rw[hf,prod_empty]
lemma jc (y:ℝ) {a b:ℕ} (h:Nat.Coprime a b) :
  qa y (a*b)=qa y a*qa y b:=by
 rcases eq_or_ne a 0 with rfl | ha
 ·
  have hb1:b=1:=by simpa[Nat.Coprime] using h
  subst hb1;simp[qa]
 rcases eq_or_ne b 0 with rfl | hb
 ·
  have ha1:a=1:=by simpa[Nat.Coprime] using h
  subst ha1;simp[qa]
 unfold qa;have hpf:(a*b).primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y) =a.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y) ∪
   b.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y):=by
  rw[Nat.primeFactors_mul ha hb,filter_union]
 have ho:Disjoint (a.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y))
   (b.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤ y)):=
  Disjoint.mono (filter_subset _ _) (filter_subset _ _) h.disjoint_primeFactors
 rw[hpf,prod_union ho];congr 1
 ·
  apply prod_congr rfl
  intro p hp;have hpa:p∈a.primeFactors:=(mem_filter.mp hp).1;have hpb:p∉b.primeFactors:=disjoint_left.mp h.disjoint_primeFactors hpa;have hfb:b.factorization p=0:=by rw[← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hpb;exact hpb
  rw[Nat.factorization_mul ha hb,Finsupp.add_apply,hfb,add_zero]
 ·
  apply prod_congr rfl
  intro p hp;have hpb:p∈b.primeFactors:=(mem_filter.mp hp).1;have hpa:p∉a.primeFactors:=disjoint_right.mp h.disjoint_primeFactors hpb;have hfa:a.factorization p=0:=by rw[← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hpa;exact hpa
  rw[Nat.factorization_mul ha hb,Finsupp.add_apply,hfa,zero_add]
lemma qf (N:ℕ) :
  (Icc 1 N).filter Nat.Prime=nL N:=by
 ext p;simp only[mem_filter,mem_Icc,Nat.mem_primesLE];constructor
 · rintro ⟨⟨_,hle⟩,hp⟩;exact ⟨hle,hp⟩
 · rintro ⟨hle,hp⟩;exact ⟨⟨hp.one_lt.le,hle⟩,hp⟩
lemma zt:(2/3:ℝ)≤ log 2:=by
 have h1:exp (2/3)≤(2:ℝ):=by
  have he1:exp 1<2.72:=by linarith[exp_one_lt_d9]
  have he2:exp 2<8:=by
   have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
   nlinarith[eP 1]
  have hc:exp (2/3)^3=exp 2:=(by rw[← exp_nat_mul];congr 1;norm_num)
  by_contra hlt
  push Not at hlt
  have:(2:ℝ)^3≤ exp (2/3)^3:=pL (by norm_num) hlt.le 3
  norm_num at this;linarith
 have:=lL (eP _) h1
 rwa[log_exp] at this
lemma jE:log 4≤2:=by
 have h4:(4:ℝ)≤ exp 2:=by
  have he:(2:ℝ)< exp 1:=by linarith[exp_one_gt_d9]
  have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
  nlinarith[eP 1]
 have:=lL (by norm_num) h4
 rwa[log_exp] at this
lemma jG:exp (1/2:ℝ)≤(17:ℝ)/10:=by
 have he1:exp 1<(17/10:ℝ)^2:=by
  have:=exp_one_lt_d9
  norm_num at this ⊢;linarith
 have hsq:exp (1/2:ℝ)^2=exp 1:=(by rw[← exp_nat_mul];congr 1;norm_num)
 by_contra hlt
 push Not at hlt
 have:((17:ℝ)/10)^2≤ exp (1/2:ℝ)^2:=
  pL (by norm_num) hlt.le 2
 linarith
lemma jA {t:ℝ} (ht0:0≤ t) (ht1:t≤1/2) :
  exp t-1≤2*t:=by
 have h1:1-t≤ exp (-t):=by
  have:=aE (-t)
  linarith
 rw[exp_neg] at h1;have ho:0< exp t:=eP t;have hK:(1-t)*exp t≤1:=by
  have:=mR h1 ho.le
  rwa[inv_mul_cancel₀ ho.ne'] at this
 have hO:(1/2:ℝ)≤1-t:=by linarith
 have hH:exp t-1≤ t*exp t:=by linarith
 have hG:exp t≤2:=by nlinarith
 nlinarith
lemma vr {r:ℝ} (hr0:0≤ r) (hr1:r<1) (n:ℕ) :
  ∑ k∈range n,(k:ℝ)*r^k≤ r/(1-r)^2:=by
 have hid:∀ m:ℕ,(1-r) * ∑ k∈range m,(k:ℝ)*r^k =∑ k∈range m,r^(k+1)-(m:ℝ)*r^m:=by
  intro m
  induction m with
  | zero=>simp
  | succ j ihj =>
   rw[sum_range_succ,mul_add,ihj,sum_range_succ];push_cast;ring
 have h1:=hid n;have hV:∑ k∈range n,r^(k+1)≤ r/(1-r):=by
  have hK:∑ k∈range n,r^(k+1)=r * ∑ k∈range n,r^k:=(by rw[mul_sum];apply sum_congr rfl;intro k _;rw[pow_succ']);rw[hK,geom_sum_eq hr1.ne];have ho:0<1-r:=by linarith
  have hO:(r^n-1)/(r-1)=(1-r^n)/(1-r):=by
   have:r-1=-(1-r):=by ring
   rw[this,div_neg,neg_div',neg_sub]
  rw[hO];have hW:0≤ r^n:=pow_nonneg hr0 n;have hle:(1-r^n)/(1-r)≤1/(1-r):=
   dR (by linarith) ho.le
  calc r*((1-r^n)/(1-r))
      ≤ r*(1/(1-r)):=mL hle hr0
    _=r/(1-r):=by ring
 have hnn:0≤(n:ℝ)*r^n:=by positivity
 have ho:0<1-r:=by linarith
 have hH:(1-r) * ∑ k∈range n,(k:ℝ)*r^k≤ r/(1-r):=by linarith
 rw[le_div_iff₀ (sq_pos_of_pos ho)];have hG:=mR hH ho.le;rw[div_mul_cancel₀ _ ho.ne'] at hG;nlinarith
lemma jD {r:ℝ} (hr0:0≤ r) (hr1:r<1) (n:ℕ) :
  ∑ k∈range n,r^k≤1/(1-r):=by
 rw[geom_sum_eq hr1.ne];have ho:0<1-r:=by linarith
 have hG:(r^n-1)/(r-1)=(1-r^n)/(1-r):=by
  have:r-1=-(1-r):=by ring
  rw[this,div_neg,neg_div',neg_sub]
 rw[hG];exact dR (by linarith[pow_nonneg hr0 n]) ho.le
lemma jx {f:ℕ→ ℝ}
  (hf1:f 1=1) (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (S:Finset ℕ) (hS:∀ p∈S,p.Prime) (e:ℕ→ ℕ) :
  f (∏ p∈S,p^e p) = ∏ p∈S,f (p^e p):=by
 induction S using Finset.induction with
 | empty=>simpa using hf1
 | @insert p s hps ih =>
  have hp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);rw[prod_insert hps,prod_insert hps];have ho:Nat.Coprime (p^e p) (∏ q∈s,q^e q):=(by apply Nat.Coprime.prod_right;intro q hq;have hne:p≠q:=fun h=>hps (h ▸ hq);exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow (e p) (e q));rw[hmul _ _ ho,ih hs]
lemma vu {f:ℕ→ ℝ}
  (hf1:f 1=1) (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  {n:ℕ} (hn:n≠0) :
  f n = ∏ p∈n.primeFactors,f (p^n.factorization p):=by
 conv_lhs=>rw[← qv hn]
 exact jx hf1 hmul n.primeFactors
  (fun p hp=>pM hp) n.factorization
lemma jf {f:ℕ→ ℝ}
  (hf1:f 1=1) (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (N M:ℕ) (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
  ∑ n∈(Icc 1 N).filter
    (fun n:ℕ=>n.primeFactors⊆S∧∀ p∈S,n.factorization p≤ M),f n/(n:ℝ) ≤ ∏ p∈S,∑ k∈range (M+1),f (p^k)/(p:ℝ)^k:=by
 induction S using Finset.induction with
 | empty =>
  simp only[prod_empty];have h00:(Icc 1 N).filter
    (fun n:ℕ=>n.primeFactors⊆∅∧∀ p∈(∅ : Finset ℕ),n.factorization p≤ M)⊆{1}:=by
   intro n hn;rcases mem_filter.mp hn with ⟨hnI,hpf,_⟩;have hn0:n≠0:=by have:=(mem_Icc.mp hnI).1;omega
   have h02:n.primeFactors = ∅:=subset_empty.mp hpf;have hn1:n=1:=(by rw[← qv hn0,h02,prod_empty]);exact mem_singleton.mpr hn1
  calc ∑ n∈(Icc 1 N).filter
          (fun n:ℕ=>n.primeFactors⊆∅∧∀ p∈(∅ : Finset ℕ),n.factorization p≤ M),f n/(n:ℝ)
      ≤ ∑ n∈({1} : Finset ℕ),f n/(n:ℝ):=
        sum_le_sum_of_subset_of_nonneg h00 fun n _ _=>div_nonneg (hpos n) (Nat.cast_nonneg n)
    _=1:=by simp[hf1]
 | @insert p s hps ih =>
  have hp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);rw[prod_insert hps];set A:=(Icc 1 N).filter
   (fun n:ℕ=>n.primeFactors⊆insert p s∧∀ q∈insert p s,n.factorization q≤ M)
  set B:=(Icc 1 N).filter
   (fun m:ℕ=>m.primeFactors⊆s∧∀ q∈s,m.factorization q≤ M)
  let Φ : ℕ→ ℕ × ℕ:=fun n=>(n.factorization p,n/p^(n.factorization p));have h03:∀ n∈A,Φ n∈(range (M+1))×ˢB:=by
   intro n hn;rcases mem_filter.mp hn with ⟨hnI,hpf,hfac⟩;have hn1:1≤ n:=(mem_Icc.mp hnI).1;have hnN:n≤ N:=(mem_Icc.mp hnI).2;have hn0:n≠0:=by omega
   have hkM:n.factorization p≤ M:=hfac p (mem_insert_self p s);have hK:p^n.factorization p∣n:=Nat.ordProj_dvd n p;set m:=n/p^n.factorization p;have ho:m*p^n.factorization p=n:=Nat.div_mul_cancel hK;have hm1:1≤ m:=by
    by_contra h0
    have hm0:m=0:=Nat.eq_zero_of_not_pos (fun hpos=>h0 hpos);rw[hm0,zero_mul] at ho;omega
   have hm0:m≠0:=by omega
   have hmN:m≤ N:=le_trans (Nat.div_le_self n _) hnN;have hO:Nat.Coprime p m:=Nat.coprime_ordCompl hp hn0;have hG : ¬ p∣m:=fun hdv=>by
    have:p∣Nat.gcd p m:=Nat.dvd_gcd dvd_rfl hdv
    rw[hO.gcd_eq_one] at this;exact hp.not_dvd_one this
   have h04:m.primeFactors⊆s:=by
    intro q hq;have hqn:q∈n.primeFactors:=by have hqp:=pM hq;have hW:q∣n:=dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p^n.factorization p,ho.symm⟩;exact Nat.mem_primeFactors.mpr ⟨hqp,hW,hn0⟩
    have hX:=hpf hqn;rcases mem_insert.mp hX with rfl | hqs
    · exact absurd (Nat.dvd_of_mem_primeFactors hq) hG
    · exact hqs
   have hY:∀ q∈s,m.factorization q≤ M:=by
    intro q hqs;have hZ:m.factorization q≤ n.factorization q:=by have hH:m∣n:=⟨p^n.factorization p,ho.symm⟩;exact (Nat.factorization_le_iff_dvd hm0 hn0).mpr hH q
    exact le_trans hZ (hfac q (mem_insert_of_mem hqs))
   dsimp only[Φ];exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1,hmN⟩,h04,hY⟩⟩
  have h05:Set.InjOn Φ (A:Set ℕ):=(by intro a _ b _ hab;have h1:a.factorization p=b.factorization p:=congr_arg Prod.fst hab;have h2:a/p^a.factorization p=b/p^b.factorization p:=congr_arg Prod.snd hab;rw[← Nat.div_mul_cancel (Nat.ordProj_dvd a p),← Nat.div_mul_cancel (Nat.ordProj_dvd b p),h2,h1]);have h06:∀ n∈A,f n/(n:ℝ)=(f (p^(Φ n).1)/(p:ℝ)^(Φ n).1)*(f (Φ n).2/((Φ n).2:ℝ)):=by
   intro n hn;have hn1:1≤ n:=(mem_Icc.mp (mem_filter.mp hn).1).1;have hn0:n≠0:=by omega
   have hK:p^n.factorization p∣n:=Nat.ordProj_dvd n p;have hO:Nat.Coprime (p^n.factorization p) (n/p^n.factorization p):=
    (Nat.coprime_ordCompl hp hn0).pow_left _
   have ho:p^n.factorization p*(n/p^n.factorization p)=n:=
    Nat.mul_div_cancel' hK
   have hfn:f n=f (p^n.factorization p)*f (n/p^n.factorization p):=by
    conv_lhs=>rw[← ho]
    exact hmul _ _ hO
   have hV:(n:ℝ)=(p:ℝ)^n.factorization p*((n/p^n.factorization p:ℕ):ℝ):=(by exact_mod_cast ho.symm);dsimp only[Φ];rw[hfn,hV,mul_div_mul_comm]
  calc ∑ n∈A,f n/(n:ℝ)
      = ∑ n∈A,(f (p^(Φ n).1)/(p:ℝ)^(Φ n).1)*(f (Φ n).2/((Φ n).2:ℝ)):=
        sum_congr rfl h06
    _ = ∑ km∈A.image Φ,(f (p^km.1)/(p:ℝ)^km.1)*(f km.2/(km.2:ℝ)):=by rw[sum_image (fun a ha b hb h=>h05 ha hb h)]
    _≤∑ km∈(range (M+1))×ˢB,(f (p^km.1)/(p:ℝ)^km.1)*(f km.2/(km.2:ℝ)):=by
        apply sum_le_sum_of_subset_of_nonneg
        ·
          intro km hkm
          rcases mem_image.mp hkm with ⟨n,hn,rfl⟩
          exact h03 n hn
        ·
          intro km _ _
          exact mul_nonneg (div_nonneg (hpos _) (by positivity))
            (div_nonneg (hpos _) (Nat.cast_nonneg _))
    _=(∑ k∈range (M+1),f (p^k)/(p:ℝ)^k)*(∑ m∈B,f m/(m:ℝ)):=by rw[sum_product,sum_mul];apply sum_congr rfl;intro k _;rw[mul_sum]
    _≤(∑ k∈range (M+1),f (p^k)/(p:ℝ)^k) *∏ q∈s,∑ k∈range (M+1),f (q^k)/(q:ℝ)^k:=
        mL (ih hs)
          (sum_nonneg fun k _=>div_nonneg (hpos _) (by positivity))
lemma jH {f:ℕ→ ℝ}
  (hf1:f 1=1) (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  {N:ℕ} (_hN:1≤ N) :
  ∑ n∈Icc 1 N,f n/(n:ℝ) ≤ ∏ p∈nL N,(1 + ∑ k∈Icc 1 N,f (p^k)/(p:ℝ)^k):=by
 have hG:(Icc 1 N).filter
   (fun n:ℕ=>n.primeFactors⊆nL N ∧∀ p∈nL N,n.factorization p≤ N)=Icc 1 N:=by
  ext n;simp only[mem_filter,and_iff_left_iff_imp];intro hn;have hn1:1≤ n:=(mem_Icc.mp hn).1;have hnN:n≤ N:=(mem_Icc.mp hn).2;refine ⟨?_,?_⟩
  ·
   intro p hp
   exact Nat.mem_primesLE.mpr
    ⟨le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hnN,pM hp⟩
  ·
   intro p hp
   have hp2:2≤ p:=(Nat.mem_primesLE.mp hp).2.two_le;have hK:p^n.factorization p≤ n:=Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p);have hO:n.factorization p<2^n.factorization p:=Nat.lt_two_pow_self;have hV:2^n.factorization p≤ p^n.factorization p:=Nat.pow_le_pow_left hp2 _;omega
 have hH:=jf hf1 hpos hmul N N (nL N)
  (fun p hp=>(Nat.mem_primesLE.mp hp).2)
 rw[hG] at hH;refine hH.trans_eq (prod_congr rfl fun p _=>?_);have ho:range (N+1)=insert 0 (Icc 1 N):=by ext k;simp only[mem_range,mem_insert,mem_Icc];omega
 rw[ho,sum_insert (by simp),pow_zero,pow_zero,hf1,div_one]
lemma jk {f:ℕ→ ℝ} {L₁ L₂:ℝ}
  (hL₁:0< L₁) (hL₁_le:L₁≤4) (hL₂:0< L₂) (hL₂_le:L₂≤(17:ℝ)/10)
  (hf1:f 1=1) (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (hbound:∀ p k,p.Prime→1≤ k→ f (p^k)≤ L₁*L₂^k)
  {N:ℕ} (hN:2≤ N) :
  ∑ n∈Icc 1 N,f n/(n:ℝ) ≤ exp 48*exp (∑ p∈nL N,f p/(p:ℝ)):=by
 have hA:=jH hf1 hpos hmul (by omega:1≤ N);have hZ:∀ p∈nL N,1 + ∑ k∈Icc 1 N,f (p^k)/(p:ℝ)^k ≤ exp (f p/(p:ℝ)+L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂))):=by
  intro p hp;have hpp:p.Prime:=(Nat.mem_primesLE.mp hp).2;have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpp.two_le
  have h00:Icc 1 N=insert 1 (Icc 2 N):=(by ext k;simp only[mem_Icc,mem_insert];omega);rw[h00,sum_insert (by simp),pow_one,pow_one];have h06:∑ k∈Icc 2 N,f (p^k)/(p:ℝ)^k ≤ L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂)):=by
   let r:ℝ:=L₂/(p:ℝ);have hr0:0≤ r:=by positivity
   have hr1:r<1:=(by dsimp only[r];rw[div_lt_one (by linarith)];linarith);have hW:∀ k∈Icc 2 N,f (p^k)/(p:ℝ)^k≤ L₁*r^k:=by
    intro k hk;have hk1:1≤ k:=by have:=(mem_Icc.mp hk).1;omega
    have hb:=hbound p k hpp hk1;have h02:L₁*r^k=(L₁*L₂^k)/(p:ℝ)^k:=(by dsimp only[r];rw[div_pow];ring);rw[h02];exact dR hb (by positivity)
   have hO:∑ k∈Icc 2 N,r^k=r^2 * ∑ j∈range (N-1),r^j:=by
    rw[mul_sum];refine sum_bij (fun k _=>k-2) ?_ ?_ ?_ ?_
    · intro k hk;simp only[mem_Icc] at hk;simp only[mem_range];omega
    · intro k₁ hk₁ k₂ hk₂ h;simp only[mem_Icc] at hk₁ hk₂;omega
    ·
     intro j hj;simp only[mem_range] at hj
     exact ⟨j+2,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    ·
     intro k hk
     simp only[mem_Icc] at hk;obtain ⟨j,rfl⟩ : ∃ j,k=j+2:=⟨k-2,by omega⟩;simp only[Nat.add_sub_cancel,pow_add];ring
   calc ∑ k∈Icc 2 N,f (p^k)/(p:ℝ)^k
       ≤ ∑ k∈Icc 2 N,L₁*r^k:=sum_le_sum hW
     _=L₁ * ∑ k∈Icc 2 N,r^k:=by rw[← mul_sum]
     _=L₁*(r^2 * ∑ j∈range (N-1),r^j):=by rw[hO]
     _≤ L₁*(r^2*(1/(1-r))):=by apply mL _ hL₁.le;exact mL (jD hr0 hr1 (N-1)) (sq_nonneg r)
     _=L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂)):=by
         dsimp only[r];have hp0:(p:ℝ)≠0:=by linarith
         have hpm:(p:ℝ)-L₂≠0:=by linarith
         have h1r:1-L₂/(p:ℝ)≠0:=(by rw[show 1-L₂/(p:ℝ)=((p:ℝ)-L₂)/(p:ℝ) by field_simp[hp0]];exact div_ne_zero hpm hp0);field_simp[hp0,hpm,h1r]
  have hH:1+(f p/(p:ℝ) + ∑ k∈Icc 2 N,f (p^k)/(p:ℝ)^k) ≤ (f p/(p:ℝ)+L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂)))+1:=by linarith
  exact hH.trans (aE _)
 have hK:∏ p∈nL N,(1 + ∑ k∈Icc 1 N,f (p^k)/(p:ℝ)^k) ≤ exp (∑ p∈nL N,(f p/(p:ℝ)+L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂)))):=by
  rw[exp_sum];apply Finset.prod_le_prod
  ·
   intro p _
   have:0≤∑ k∈Icc 1 N,f (p^k)/(p:ℝ)^k:=
    sum_nonneg fun k _=>div_nonneg (hpos _) (by positivity)
   linarith
  · exact hZ
 have ho:∑ p∈nL N,L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂))≤48:=by
  have hV:L₁*L₂^2≤12:=by nlinarith
  have hG:∑ p∈nL N,(1:ℝ)/((p:ℝ)*((p:ℝ)-L₂))≤4:=by
   have hX:2∈nL N:=Nat.mem_primesLE.mpr ⟨hN,Nat.prime_two⟩;rw[← add_sum_erase _ _ hX];have h03:(1:ℝ)/(((2:ℕ):ℝ)*(((2:ℕ):ℝ)-L₂))≤2:=(by push_cast;rw[div_le_iff₀ (by linarith)];linarith);have h07:∑ p∈(nL N).erase 2,(1:ℝ)/((p:ℝ)*((p:ℝ)-L₂))≤2:=by
    have h04:(nL N).erase 2⊆Icc 2 N:=(by intro p hp;have hY:=(mem_erase.mp hp).2;exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hY).2.two_le,(Nat.mem_primesLE.mp hY).1⟩);have h05:∑ p∈(nL N).erase 2,(1:ℝ)/((p:ℝ)*((p:ℝ)-L₂)) ≤ ∑ p∈(nL N).erase 2,2*((1:ℝ)/((p:ℝ)*((p:ℝ)-1))):=by
     apply sum_le_sum;intro p hp;have h08:p≠2:=(mem_erase.mp hp).1;have hpp:p.Prime:=(Nat.mem_primesLE.mp (mem_erase.mp hp).2).2;have hp3:(3:ℝ)≤(p:ℝ):=by
      have:=hpp.two_le
      exact_mod_cast (show 3≤ p by omega)
     rw[mul_one_div,div_le_div_iff₀ (by nlinarith) (by nlinarith)];nlinarith
    have h09:∑ p∈(nL N).erase 2,(1:ℝ)/((p:ℝ)*((p:ℝ)-1))≤1:=by
     refine le_trans (sum_le_sum_of_subset_of_nonneg h04 fun n hn _=>?_)
      (qR N)
     have hn2:(2:ℝ)≤(n:ℝ):=by exact_mod_cast (mem_Icc.mp hn).1
     exact div_nonneg (by norm_num) (by nlinarith)
    rw[← mul_sum] at h05;linarith
   linarith
  calc ∑ p∈nL N,L₁*L₂^2/((p:ℝ)*((p:ℝ)-L₂))
      = (L₁*L₂^2) * ∑ p∈nL N,(1:ℝ)/((p:ℝ)*((p:ℝ)-L₂)):=by rw[mul_sum];apply sum_congr rfl;intro p _;ring
    _≤12*4:=mul_le_mul hV hG
        (sum_nonneg fun p hp=>by
          have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
          exact div_nonneg (by norm_num) (by nlinarith))
        (by norm_num)
    _=48:=by norm_num
 rw[sum_add_distrib,exp_add,mul_comm (exp (∑ p∈nL N,f p/(p:ℝ)))] at hK;exact le_trans (le_trans hA hK)
  (mR (exp_le_exp.mpr ho) (eP _).le)
lemma jB {f:ℕ→ ℝ} {L₁ L₂:ℝ}
  (hL₁:0< L₁) (hL₁_le:L₁≤4) (hL₂:0< L₂) (hL₂_le:L₂≤(17:ℝ)/10)
  (_hpos:∀ n,0≤ f n)
  (hbound:∀ p k,p.Prime→1≤ k→ f (p^k)≤ L₁*L₂^k)
  {M:ℕ} (hM:1≤ M) :
  ∑ p∈nL M,∑ k∈Icc 1 M,(if p^k≤ M then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0) ≤ 650*(M:ℝ):=by
 have hX:(0:ℝ)<(M:ℝ):=by exact_mod_cast hM
 rw[sum_comm];have h05:Icc 1 M=insert 1 (Icc 2 M):=by ext k;simp only[mem_Icc,mem_insert];omega
 rw[h05,sum_insert (by simp)];have hk1:∑ p∈nL M,(if p^1≤ M then f (p^1)*(((1:ℕ):ℝ)*log (p:ℝ)) else 0) ≤ 14*(M:ℝ):=by
  have hY:∀ p∈nL M,(if p^1≤ M then f (p^1)*(((1:ℕ):ℝ)*log (p:ℝ)) else 0) ≤ (L₁*L₂)*log (p:ℝ):=(by intro p hp;have ⟨hle,hpp⟩:=Nat.mem_primesLE.mp hp;rw[pow_one,if_pos hle,Nat.cast_one,one_mul];have hb:=hbound p 1 hpp le_rfl;rw[pow_one,pow_one] at hb;exact mR hb (log_nonneg (by exact_mod_cast hpp.one_lt.le)))
  calc ∑ p∈nL M,(if p^1≤ M then f (p^1)*(((1:ℕ):ℝ)*log (p:ℝ)) else 0)
      ≤ ∑ p∈nL M,(L₁*L₂)*log (p:ℝ):=sum_le_sum hY
    _=(L₁*L₂)*Chebyshev.theta (M:ℝ):=by rw[← mul_sum,Chebyshev.theta_eq_sum_primesLE_log]
    _≤(L₁*L₂)*(log 4*(M:ℝ)):=
        mL (Chebyshev.theta_le_log4_mul_x hX.le) (by positivity)
    _≤14*(M:ℝ):=by
        have h1:L₁*L₂≤4*(17/10):=by nlinarith
        have h2:log 4≤2:=jE;have h3:0≤ log 4:=log_nonneg (by norm_num);have h4:L₁*L₂*log 4≤14:=by nlinarith
        nlinarith
 have hk2:∑ k∈Icc 2 M,∑ p∈nL M,(if p^k≤ M then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0) ≤ 636*(M:ℝ):=by
  have hH:∀ k∈Icc 2 M,∑ p∈nL M,(if p^k≤ M then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0) ≤ (16*(M:ℝ))*((k:ℝ)*((17:ℝ)/20)^k):=by
   intro k hk;have h0a:2≤ k:=(mem_Icc.mp hk).1;rw[← sum_filter];set S:=(nL M).filter (fun p:ℕ=>p^k≤ M);rcases S.eq_empty_or_nonempty with hS | hne
   ·
    rw[hS,sum_empty]
    positivity
   ·
    set R:=S.max' hne
    have hV:R∈S:=max'_mem S hne;have hK:R.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp hV).1).2;have hZ:R^k≤ M:=(mem_filter.mp hV).2;have hR2:2≤ R:=hK.two_le;have h06:S⊆nL R:=(by intro p hp;exact Nat.mem_primesLE.mpr ⟨le_max' S p hp,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩);have hRM:(R:ℝ)≤2*(M:ℝ)/(2:ℝ)^k:=by
     have h07:R*2^(k-1)≤ M:=by
      calc R*2^(k-1)
          ≤ R*R^(k-1):=Nat.mul_le_mul_left R (Nat.pow_le_pow_left hR2 _)
        _=R^(1+(k-1)):=by rw[pow_add,pow_one]
        _=R^k:=by congr 1;omega
        _≤ M:=hZ
     have h04:(R:ℝ)*(2:ℝ)^(k-1)≤(M:ℝ):=by exact_mod_cast h07
     rw[le_div_iff₀ (by positivity)];have h00:(2:ℝ)^k=2*(2:ℝ)^(k-1):=by conv_lhs=>rw[show k=(k-1)+1 by omega,pow_succ']
     rw[h00];linarith
    have hW:∑ p∈S,f (p^k)*((k:ℝ)*log (p:ℝ)) ≤ L₁*L₂^k*(k:ℝ)*Chebyshev.theta (R:ℝ):=by
     calc ∑ p∈S,f (p^k)*((k:ℝ)*log (p:ℝ))
         ≤ ∑ p∈S,(L₁*L₂^k*(k:ℝ))*log (p:ℝ):=by
           apply sum_le_sum;intro p hp;have hpp:p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2;have hb:=hbound p k hpp (by omega);have h08:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);have h02:(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k
           calc f (p^k)*((k:ℝ)*log (p:ℝ))
               ≤ (L₁*L₂^k)*((k:ℝ)*log (p:ℝ)):=
                 mR hb (mul_nonneg h02 h08)
             _=(L₁*L₂^k*(k:ℝ))*log (p:ℝ):=by ring
       _=(L₁*L₂^k*(k:ℝ)) * ∑ p∈S,log (p:ℝ):=by rw[← mul_sum]
       _≤(L₁*L₂^k*(k:ℝ)) * ∑ p∈nL R,log (p:ℝ):=by apply mL _ (by positivity);apply sum_le_sum_of_subset_of_nonneg h06;intro p hp _;exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
       _=L₁*L₂^k*(k:ℝ)*Chebyshev.theta (R:ℝ):=by rw[Chebyshev.theta_eq_sum_primesLE_log]
    have hth:Chebyshev.theta (R:ℝ)≤ log 4*(R:ℝ):=
     Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg R)
    have hO:(L₂/2)^k≤((17:ℝ)/20)^k:=
     pL (by positivity) (by linarith) k
    calc ∑ p∈S,f (p^k)*((k:ℝ)*log (p:ℝ))
        ≤ L₁*L₂^k*(k:ℝ)*(log 4*(R:ℝ)):=
          hW.trans (mL hth (by positivity))
      _≤ L₁*L₂^k*(k:ℝ)*(log 4*(2*(M:ℝ)/(2:ℝ)^k)):=by apply mL _ (by positivity);exact mL hRM (log_nonneg (by norm_num))
      _=(2*L₁*log 4*(M:ℝ))*((k:ℝ)*(L₂/2)^k):=by rw[div_pow];ring
      _≤(16*(M:ℝ))*((k:ℝ)*((17:ℝ)/20)^k):=by
          have hA:2*L₁*log 4*(M:ℝ)≤16*(M:ℝ):=by
            have h09:=jE;have h03:0≤ log 4:=log_nonneg (by norm_num);have hA1:2*L₁*log 4≤16:=by nlinarith
            nlinarith
          have hB:(k:ℝ)*(L₂/2)^k≤(k:ℝ)*((17:ℝ)/20)^k:=
            mL hO (Nat.cast_nonneg k)
          exact mul_le_mul hA hB (by positivity) (by positivity)
  have ho:Icc 2 M⊆range (M+1):=(by intro k hk;simp only[mem_Icc] at hk;simp only[mem_range];omega);have hG:∑ k∈Icc 2 M,(k:ℝ)*((17:ℝ)/20)^k≤38:=by
   calc ∑ k∈Icc 2 M,(k:ℝ)*((17:ℝ)/20)^k
       ≤ ∑ k∈range (M+1),(k:ℝ)*((17:ℝ)/20)^k:=
         sum_le_sum_of_subset_of_nonneg ho fun k _ _=>by positivity
     _≤((17:ℝ)/20)/(1-(17:ℝ)/20)^2:=
         vr (by norm_num) (by norm_num) (M+1)
     _≤38:=by norm_num
  calc ∑ k∈Icc 2 M,∑ p∈nL M,(if p^k≤ M then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0)
      ≤ ∑ k∈Icc 2 M,(16*(M:ℝ))*((k:ℝ)*((17:ℝ)/20)^k):=sum_le_sum hH
    _=(16*(M:ℝ)) * ∑ k∈Icc 2 M,(k:ℝ)*((17:ℝ)/20)^k:=by rw[← mul_sum]
    _≤(16*(M:ℝ))*38:=mL hG (by positivity)
    _≤636*(M:ℝ):=by linarith
 linarith
lemma vo {f:ℕ→ ℝ} {L₁ L₂:ℝ}
  (hL₁:0< L₁) (hL₁_le:L₁≤4) (hL₂:0< L₂) (hL₂_le:L₂≤(17:ℝ)/10)
  (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (hbound:∀ p k,p.Prime→1≤ k→ f (p^k)≤ L₁*L₂^k)
  {N:ℕ} (_hN:1≤ N) :
  ∑ n∈Icc 1 N,f n*log (n:ℝ) ≤ 650*(N:ℝ) * ∑ m∈Icc 1 N,f m/(m:ℝ):=by
 let S₁:=(Icc 1 N).sigma (fun n=>n.primeFactors);let T:=((Icc 1 N)×ˢ(nL N)×ˢ(Icc 1 N)).filter
  (fun t=>t.1*t.2.1^t.2.2≤ N)
 let g:ℕ × (ℕ × ℕ)→ ℝ:=fun t =>f t.1*(f (t.2.1^t.2.2)*((t.2.2:ℝ)*log (t.2.1:ℝ)));let Φ : Sigma (fun _:ℕ=>ℕ)→ ℕ × (ℕ × ℕ):=fun x =>(x.1/x.2^(x.1.factorization x.2),(x.2,x.1.factorization x.2));have h05:∑ n∈Icc 1 N,f n*log (n:ℝ) = ∑ x∈S₁,g (Φ x):=by
  rw[sum_sigma];apply sum_congr rfl;intro n hn;have hn0:n≠0:=by have:=(mem_Icc.mp hn).1;omega
  have h06:log (n:ℝ) =∑ p∈n.primeFactors,((n.factorization p:ℕ):ℝ)*log (p:ℝ):=(by rw[log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]);rw[h06,mul_sum];apply sum_congr rfl;intro p hp;have hpp:p.Prime:=pM hp;have ho:p^n.factorization p∣n:=Nat.ordProj_dvd n p;have h07:Nat.Coprime (n/p^n.factorization p) (p^n.factorization p):=
   ((Nat.coprime_ordCompl hpp hn0).pow_left _).symm
  have hfn:f n=f (n/p^n.factorization p)*f (p^n.factorization p):=by
   conv_lhs=>rw[← Nat.div_mul_cancel ho]
   exact hmul _ _ h07
  dsimp only[g,Φ];rw[hfn];ring
 have h08:∀ x∈S₁,Φ x∈T:=by
  intro x hx;rcases mem_sigma.mp hx with ⟨hn,hp⟩;have hn1:1≤ x.1:=(mem_Icc.mp hn).1;have hnN:x.1≤ N:=(mem_Icc.mp hn).2;have hpp:x.2.Prime:=pM hp;have ho:x.2^x.1.factorization x.2∣x.1:=Nat.ordProj_dvd x.1 x.2;have hG:(x.1/x.2^x.1.factorization x.2)*x.2^x.1.factorization x.2=x.1:=
   Nat.div_mul_cancel ho
  have hm1:1≤ x.1/x.2^x.1.factorization x.2:=by
   by_contra hlt
   have hm0:x.1/x.2^x.1.factorization x.2=0:=
    Nat.eq_zero_of_not_pos (fun h=>hlt h)
   rw[hm0,zero_mul] at hG;omega
  have hmN:x.1/x.2^x.1.factorization x.2≤ N:=le_trans (Nat.div_le_self _ _) hnN;have hpN:x.2≤ N:=le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hnN;have hk1:1≤ x.1.factorization x.2:=by
   have:=Nat.Prime.dvd_iff_one_le_factorization hpp (by omega:x.1≠0)
   exact this.mp (Nat.dvd_of_mem_primeFactors hp)
  have hkN:x.1.factorization x.2≤ N:=by
   have h1:x.1.factorization x.2<2^x.1.factorization x.2:=Nat.lt_two_pow_self;have h2:2^x.1.factorization x.2≤ x.2^x.1.factorization x.2:=
    Nat.pow_le_pow_left hpp.two_le _
   have h3:x.2^x.1.factorization x.2≤ x.1:=Nat.le_of_dvd (by omega) ho;omega
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm1,hmN⟩,mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN,hpp⟩,mem_Icc.mpr ⟨hk1,hkN⟩⟩⟩,?_⟩;dsimp only[Φ];rw[hG];exact hnN
 have h09:Set.InjOn Φ (S₁:Set (Sigma fun _:ℕ=>ℕ)):=by
  intro x _ y _ hxy;rcases x with ⟨nx,px⟩;rcases y with ⟨ny,py⟩;dsimp only[Φ] at hxy;have hY:nx/px^nx.factorization px=ny/py^ny.factorization py:=
   congr_arg Prod.fst hxy
  have hH:px=py:=congr_arg (fun t=>t.2.1) hxy;have hZ:nx.factorization px=ny.factorization py:=congr_arg (fun t=>t.2.2) hxy;have h00:nx=ny:=(by rw[← Nat.div_mul_cancel (Nat.ordProj_dvd nx px),← Nat.div_mul_cancel (Nat.ordProj_dvd ny py),hY,hZ,hH]);subst h00;subst hH;rfl
 have hK:∑ x∈S₁,g (Φ x)≤∑ t∈T,g t:=by
  rw[← sum_image (fun a ha b hb h=>h09 ha hb h)];apply sum_le_sum_of_subset_of_nonneg
  ·
   intro t ht
   rcases mem_image.mp ht with ⟨x,hx,rfl⟩
   exact h08 x hx
  ·
   intro t ht _
   have ht':=(mem_filter.mp ht).1;have hp:t.2.1.Prime:=(Nat.mem_primesLE.mp (mem_product.mp (mem_product.mp ht').2).1).2;dsimp only[g];exact mul_nonneg (hpos _) (mul_nonneg (hpos _)
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hp.one_lt.le))))
 have h0a:∑ t∈T,g t = ∑ m∈Icc 1 N,f m *∑ p∈nL (N/m),∑ k∈Icc 1 (N/m),(if p^k≤ N/m then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0):=by
  dsimp only[T];rw[sum_filter];simp_rw[sum_product];apply sum_congr rfl;intro m hm;have hm1:1≤ m:=(mem_Icc.mp hm).1;have hO:N/m≤ N:=Nat.div_le_self N m;have h02:∑ p∈nL N,∑ k∈Icc 1 N,(if m*p^k≤ N then g (m,p,k) else 0) =f m * ∑ p∈nL N,∑ k∈Icc 1 N,(if p^k≤ N/m then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0):=by
   rw[mul_sum];apply sum_congr rfl;intro p _;rw[mul_sum];apply sum_congr rfl;intro k _;have h03:m*p^k≤ N↔p^k≤ N/m:=by rw[Nat.le_div_iff_mul_le (by omega),mul_comm]
   by_cases hc:m*p^k≤ N
   · rw[if_pos hc,if_pos (h03.mp hc)]
   · rw[if_neg hc,if_neg (fun h=>hc (h03.mpr h)),mul_zero]
  rw[h02];congr 1;have hV:nL (N/m)⊆nL N:=by intro p hp;exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.mem_primesLE.mp hp).1 hO,(Nat.mem_primesLE.mp hp).2⟩
  rw[← sum_subset hV]
  ·
   apply sum_congr rfl
   intro p hp;have hpp:p.Prime:=(Nat.mem_primesLE.mp hp).2;have hW:Icc 1 (N/m)⊆Icc 1 N:=by intro k hk;simp only[mem_Icc] at hk ⊢;omega
   rw[← sum_subset hW];intro k hk hknot;have hk1:1≤ k:=(mem_Icc.mp hk).1;have h0c:N/m< k:=by simp only[mem_Icc,not_and,not_le] at hknot;exact hknot hk1
   have hX : ¬ p^k≤ N/m:=(by have h1:k<2^k:=Nat.lt_two_pow_self;have h2:2^k≤ p^k:=Nat.pow_le_pow_left hpp.two_le k;omega);exact if_neg hX
  ·
   intro p hp hpnot
   have hpp:p.Prime:=(Nat.mem_primesLE.mp hp).2;have h0d:N/m< p:=by
    simp only[Nat.mem_primesLE,not_and] at hpnot
    by_contra hle
    exact hpnot (by omega) hpp
   apply sum_eq_zero;intro k hk;have hk1:1≤ k:=(mem_Icc.mp hk).1;have hX : ¬ p^k≤ N/m:=by
    have:p≤ p^k:=Nat.le_self_pow (by omega) p
    omega
   exact if_neg hX
 calc ∑ n∈Icc 1 N,f n*log (n:ℝ)
     ≤ ∑ m∈Icc 1 N,f m *∑ p∈nL (N/m),∑ k∈Icc 1 (N/m),(if p^k≤ N/m then f (p^k)*((k:ℝ)*log (p:ℝ)) else 0):=by rw[h05,← h0a];exact hK
   _≤∑ m∈Icc 1 N,f m*(650*((N/m:ℕ):ℝ)):=by
       apply sum_le_sum;intro m hm;have hm1:1≤ m:=(mem_Icc.mp hm).1;have hmN:m≤ N:=(mem_Icc.mp hm).2;have h0b:1≤ N/m:=Nat.div_pos hmN (by omega);exact mL
         (jB hL₁ hL₁_le hL₂ hL₂_le hpos hbound h0b) (hpos m)
   _≤∑ m∈Icc 1 N,f m*(650*((N:ℝ)/(m:ℝ))):=by
       apply sum_le_sum;intro m hm;have h04:(0:ℝ)<(m:ℝ):=by exact_mod_cast (mem_Icc.mp hm).1
       apply mL _ (hpos m);apply mL _ (by norm_num);rw[le_div_iff₀ h04];exact_mod_cast Nat.div_mul_le_self N m
   _=650*(N:ℝ) * ∑ m∈Icc 1 N,f m/(m:ℝ):=by rw[mul_sum];apply sum_congr rfl;intro m _;ring
def qJ:ℝ:=(10:ℝ)^27
lemma vC:0< qJ:=by unfold qJ;norm_num
lemma v8 {f:ℕ→ ℝ} {L₁ L₂:ℝ}
  (hL₁:0< L₁) (hL₁_le:L₁≤4) (hL₂:0< L₂) (hL₂_le:L₂≤(17:ℝ)/10)
  (hf1:f 1=1) (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (hbound:∀ p k,p.Prime→1≤ k→ f (p^k)≤ L₁*L₂^k)
  {N:ℕ} (hN:2≤ N) :
  ∑ n∈Icc 1 N,f n ≤ qJ*(N:ℝ)/log (N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,f p/(p:ℝ)):=by
 have hG:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have ho:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));set S_div:=∑ n∈Icc 1 N,f n/(n:ℝ);have hH:0≤ S_div:=sum_nonneg fun n _=>div_nonneg (hpos n) (Nat.cast_nonneg n);have hV:S_div≤ exp 48*exp (∑ p∈nL N,f p/(p:ℝ)):=
  jk hL₁ hL₁_le hL₂ hL₂_le hf1 hpos hmul hbound hN
 have hW:∑ n∈Icc 1 N,f n*log (n:ℝ)≤650*(N:ℝ)*S_div:=
  vo hL₁ hL₁_le hL₂ hL₂_le hpos hmul hbound (by omega)
 have hY:∑ n∈Icc 1 N,f n =∑ n∈(Icc 1 N).filter (fun n:ℕ=>(n:ℝ)≤ sqrt (N:ℝ)),f n +∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n:=
  (sum_filter_add_sum_filter_not _ _ _).symm
 have h04:∑ n∈(Icc 1 N).filter (fun n:ℕ=>(n:ℝ)≤ sqrt (N:ℝ)),f n ≤ 2*(N:ℝ)/log (N:ℝ)*S_div:=by
  have hK:sqrt (N:ℝ)≤2*(N:ℝ)/log (N:ℝ):=by
   have h02:log (N:ℝ)≤2*sqrt (N:ℝ):=(by have h:=log_le_rpow_div hG.le (show (0:ℝ)<1/2 by norm_num);rw[← sqrt_eq_rpow] at h;linarith);rw[le_div_iff₀ ho];have hsq:sqrt (N:ℝ)*sqrt (N:ℝ)=(N:ℝ):=mul_self_sqrt hG.le;nlinarith[sqrt_nonneg (N:ℝ)]
  calc ∑ n∈(Icc 1 N).filter (fun n:ℕ=>(n:ℝ)≤ sqrt (N:ℝ)),f n
      ≤ ∑ n∈(Icc 1 N).filter (fun n:ℕ=>(n:ℝ)≤ sqrt (N:ℝ)),sqrt (N:ℝ)*(f n/(n:ℝ)):=by
        apply sum_le_sum;intro n hn;rcases mem_filter.mp hn with ⟨hnI,hnsq⟩;have hO:(0:ℝ)<(n:ℝ):=by exact_mod_cast (mem_Icc.mp hnI).1
        have heq:f n=(n:ℝ)*(f n/(n:ℝ)):=by field_simp[hO.ne']
        conv_lhs=>rw[heq]
        exact mR hnsq (div_nonneg (hpos n) hO.le)
    _=sqrt (N:ℝ) *∑ n∈(Icc 1 N).filter (fun n:ℕ=>(n:ℝ)≤ sqrt (N:ℝ)),f n/(n:ℝ):=by rw[← mul_sum]
    _≤ sqrt (N:ℝ)*S_div:=by apply mL _ (sqrt_nonneg _);exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>div_nonneg (hpos n) (Nat.cast_nonneg n)
    _≤(2*(N:ℝ)/log (N:ℝ))*S_div:=
        mR hK hH
 have h05:∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n ≤ 1300*(N:ℝ)/log (N:ℝ)*S_div:=by
  have h00:((1/2:ℝ)*log (N:ℝ)) *∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n ≤ 650*(N:ℝ)*S_div:=by
   calc ((1/2:ℝ)*log (N:ℝ)) *∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n
       = ∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n*((1/2:ℝ)*log (N:ℝ)):=by rw[mul_sum];apply sum_congr rfl;intro n _;ring
     _≤∑ n∈(Icc 1 N).filter (fun n:ℕ=>¬ (n:ℝ)≤ sqrt (N:ℝ)),f n*log (n:ℝ):=by
         apply sum_le_sum;intro n hn;have hgt:sqrt (N:ℝ)<(n:ℝ):=not_le.mp (mem_filter.mp hn).2;have hX:(1/2:ℝ)*log (N:ℝ)≤ log (n:ℝ):=by
           have h1:log (sqrt (N:ℝ))≤ log (n:ℝ):=
             lL (sqrt_pos.mpr hG) hgt.le
           rw[log_sqrt hG.le] at h1;linarith
         exact mL hX (hpos n)
     _≤∑ n∈Icc 1 N,f n*log (n:ℝ):=by apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _);intro n hn _;exact mul_nonneg (hpos n) (log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1))
     _≤650*(N:ℝ)*S_div:=hW
  rw[div_mul_eq_mul_div,le_div_iff₀ ho];linarith
 have hZ:1302*exp 48≤ qJ:=by
  have h06:exp 48≤(3:ℝ)^48:=by
   have h1:exp 48=(exp 1)^48:=(by rw[← exp_nat_mul];norm_num);rw[h1];exact pL (eP 1).le exp_one_lt_three.le 48
  unfold qJ;have h07:(1302:ℝ)*(3:ℝ)^48≤(10:ℝ)^27:=by norm_num
  nlinarith
 rw[qf];have h03:2*(N:ℝ)/log (N:ℝ)*S_div +1300*(N:ℝ)/log (N:ℝ)*S_div=1302*(N:ℝ)/log (N:ℝ)*S_div:=by ring
 calc ∑ n∈Icc 1 N,f n
     ≤ 1302*(N:ℝ)/log (N:ℝ)*S_div:=by rw[hY];linarith
   _≤1302*(N:ℝ)/log (N:ℝ) *(exp 48*exp (∑ p∈nL N,f p/(p:ℝ))):=
       mL hV (by positivity)
   _=(1302*exp 48)*((N:ℝ)/log (N:ℝ) *exp (∑ p∈nL N,f p/(p:ℝ))):=by ring
   _≤ qJ*((N:ℝ)/log (N:ℝ) *exp (∑ p∈nL N,f p/(p:ℝ))):=
       mR hZ (by positivity)
   _=qJ*(N:ℝ)/log (N:ℝ) *exp (∑ p∈nL N,f p/(p:ℝ)):=by ring
def qg:ℝ:=(10:ℝ)^43
lemma zq:0< qg:=by unfold qg;norm_num
lemma qQ {f:ℕ→ ℝ} {L₁ L₂:ℝ}
  (hL₁:0< L₁) (hL₁_le:L₁≤4) (hL₂:0< L₂) (hL₂_le:L₂≤(17:ℝ)/10)
  (hf1:f 1=1) (hpos:∀ n,0≤ f n)
  (hmul:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b)
  (hbound:∀ p k,p.Prime→1≤ k→ f (p^k)≤ L₁*L₂^k)
  {N:ℕ} (hN:2≤ N) :
  ∑ n∈Icc 1 N,f n ≤ qg*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)):=by
 have hHR:=v8 hL₁ hL₁_le hL₂ hL₂_le hf1 hpos hmul hbound hN;rw[qf] at hHR ⊢;have ho:0< log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1< N));have hm2:=(abs_le.mp (z5 N hN)).2;have hH:∑ p∈nL N,f p/(p:ℝ) =(∑ p∈nL N,(f p-1)/(p:ℝ)) +(∑ p∈nL N,(1:ℝ)/(p:ℝ)):=(by rw[← sum_add_distrib];apply sum_congr rfl;intro p _;ring);have hG:exp (∑ p∈nL N,(1:ℝ)/(p:ℝ)) ≤ exp 32*log (N:ℝ):=by
  calc exp (∑ p∈nL N,(1:ℝ)/(p:ℝ))
      ≤ exp (log (log (N:ℝ))+32):=exp_le_exp.mpr (by linarith)
    _=exp 32*log (N:ℝ):=by rw[exp_add,exp_log ho];ring
 have hK:qJ*exp 32≤ qg:=by
  have hO:exp 32≤(3:ℝ)^32:=by
   have h1:exp 32=(exp 1)^32:=(by rw[← exp_nat_mul];norm_num);rw[h1];exact pL (eP 1).le exp_one_lt_three.le 32
  unfold qJ qg;have hV:(10:ℝ)^27*(3:ℝ)^32≤(10:ℝ)^43:=by norm_num
  nlinarith
 calc ∑ n∈Icc 1 N,f n
     ≤ qJ*(N:ℝ)/log (N:ℝ) *(exp (∑ p∈nL N,(f p-1)/(p:ℝ)) *exp (∑ p∈nL N,(1:ℝ)/(p:ℝ))):=by rw[hH,exp_add] at hHR;exact hHR
   _≤ qJ*(N:ℝ)/log (N:ℝ) *(exp (∑ p∈nL N,(f p-1)/(p:ℝ)) *(exp 32*log (N:ℝ))):=by apply mL _ (by have:=vC;positivity);exact mL hG (eP _).le
   _=(qJ*exp 32)*(N:ℝ) *exp (∑ p∈nL N,(f p-1)/(p:ℝ)):=by field_simp[ho.ne']
   _≤ qg*(N:ℝ) *exp (∑ p∈nL N,(f p-1)/(p:ℝ)):=by apply mR _ (eP _).le;exact mR hK (Nat.cast_nonneg N)
def za:ℝ:=(10:ℝ)^51
lemma vD:0< za:=by unfold za;norm_num
lemma vd {N:ℕ} (hN:2≤ N) {u v:ℝ} (hu:2≤ u) (huv:u≤ v) (_hvx:v≤ N) :
  (((Icc 1 N).filter (fun n:ℕ=>v≤(qa u n:ℝ))).card:ℝ) ≤ za*(N:ℝ)*exp (-(1/2:ℝ)*(log v/log u)):=by
 have hY:0< u:=by linarith
 have hO:0< v:=by linarith
 have hG:0< log u:=log_pos (by linarith);set β : ℝ:=1/(2*log u);have hβ_pos:0< β:=by positivity
 let f:ℕ→ ℝ:=fun n=>(qa u n:ℝ) ^ β;have hf1:f 1=1:=(by dsimp only[f];rw[vp];norm_num);have h02:∀ n,0≤ f n:=fun n=>rpow_nonneg (Nat.cast_nonneg _) β;have h07:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b:=(by intro a b hab;dsimp only[f];rw[jc u hab,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]);have hZ:∀ p k,p.Prime→1≤ k→ f (p^k)≤1*((17:ℝ)/10)^k:=by
  intro p k hp hk;dsimp only[f];rw[one_mul,zJ u hp hk]
  split_ifs with hpu
  ·
   have ho:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
   have hrp:(((p^k:ℕ):ℝ)) ^ β = ((p:ℝ) ^ β)^k:=(by rw[Nat.cast_pow,← rpow_natCast (p:ℝ) k,← rpow_mul ho.le,mul_comm (k:ℝ) β,rpow_mul ho.le,rpow_natCast]);rw[hrp];apply pL (rpow_nonneg ho.le β);have h03:log (p:ℝ)≤ log u:=lL ho hpu;have hpb:(p:ℝ) ^ β≤ exp (1/2:ℝ):=by
    rw[rpow_def_of_pos ho];apply exp_le_exp.mpr;have h1:log (p:ℝ) * β≤ log u * β:=
     mR h03 hβ_pos.le
    have h2:log u * β = 1/2:=(by dsimp only[β];field_simp[hG.ne']);linarith
   exact hpb.trans jG
  ·
   rw[Nat.cast_one,one_rpow]
   exact one_le_pow₀ (by norm_num)
 have hHR:=qQ (show (0:ℝ)<1 by norm_num) (by norm_num)
  (show (0:ℝ)<17/10 by norm_num) le_rfl hf1 h02 h07 hZ hN
 rw[qf] at hHR;have hK:∑ p∈nL N,(f p-1)/(p:ℝ)≤15:=by
  have h04:∀ p∈nL N,(f p-1)/(p:ℝ) ≤ if (p:ℝ)≤ u then (2 * β)*(log (p:ℝ)/(p:ℝ)) else 0:=by
   intro p hp;have hpp:p.Prime:=(Nat.mem_primesLE.mp hp).2;have ho:(0:ℝ)<(p:ℝ):=by exact_mod_cast hpp.pos
   have hfp:f p=if (p:ℝ)≤ u then (p:ℝ) ^ β else 1:=by
    have h1:=zJ u hpp le_rfl;rw[pow_one] at h1;dsimp only[f];rw[h1]
    split_ifs <;> simp
   rw[hfp]
   split_ifs with hpu
   ·
    rw[rpow_def_of_pos ho]
    have hV:0≤ log (p:ℝ):=log_nonneg (by exact_mod_cast hpp.one_lt.le);have ht0:0≤ log (p:ℝ) * β:=mul_nonneg hV hβ_pos.le;have ht1:log (p:ℝ) * β≤1/2:=by
     have hle:log (p:ℝ)≤ log u:=lL ho hpu;have h1:log (p:ℝ) * β≤ log u * β:=
      mR hle hβ_pos.le
     have h2:log u * β = 1/2:=(by dsimp only[β];field_simp[hG.ne']);linarith
    have hex:=jA ht0 ht1
    calc (exp (log (p:ℝ) * β)-1)/(p:ℝ)
        ≤ (2*(log (p:ℝ) * β))/(p:ℝ):=
          dR hex ho.le
      _=(2 * β)*(log (p:ℝ)/(p:ℝ)):=by ring
   · simp
  set U:=Nat.floor u;have hU2:2≤ U:=Nat.le_floor (by exact_mod_cast hu);have h05:(U:ℝ)≤ u:=Nat.floor_le hY.le;have h08:(nL N).filter (fun p:ℕ=>(p:ℝ)≤ u)⊆nL U:=by intro p hp;rcases mem_filter.mp hp with ⟨hp1,hp2⟩;exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp2,(Nat.mem_primesLE.mp hp1).2⟩
  have hm1:=(abs_le.mp (jZ U (by omega))).2;have h09:log (U:ℝ)≤ log u:=
   lL (by exact_mod_cast (by omega:0< U)) h05
  have h06:(2/3:ℝ)≤ log u:=
   zt.trans (lL (by norm_num) hu)
  calc ∑ p∈nL N,(f p-1)/(p:ℝ)
      ≤ ∑ p∈nL N,(if (p:ℝ)≤ u then (2 * β)*(log (p:ℝ)/(p:ℝ)) else 0):=
        sum_le_sum h04
    _ = ∑ p∈(nL N).filter (fun p:ℕ=>(p:ℝ)≤ u),(2 * β)*(log (p:ℝ)/(p:ℝ)):=by rw[← sum_filter]
    _=(2 * β) * ∑ p∈(nL N).filter (fun p:ℕ=>(p:ℝ)≤ u),log (p:ℝ)/(p:ℝ):=by rw[← mul_sum]
    _≤(2 * β) * ∑ p∈nL U,log (p:ℝ)/(p:ℝ):=by
        apply mL _ (by positivity);apply sum_le_sum_of_subset_of_nonneg h08;intro p hp _;exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
          (Nat.cast_nonneg p)
    _≤(2 * β)*(log u+9):=
        mL (by linarith) (by positivity)
    _=1+9/log u:=by dsimp only[β];field_simp[hG.ne']
    _≤15:=by
        have:9/log u≤14:=by rw[div_le_iff₀ hG];linarith
        linarith
 set S:=(Icc 1 N).filter (fun n:ℕ=>v≤(qa u n:ℝ));have hW:(S.card:ℝ)*v ^ β≤∑ n∈Icc 1 N,f n:=by
  calc (S.card:ℝ)*v ^ β
      = ∑ _n∈S,v ^ β:=by rw[sum_const,nsmul_eq_mul]
    _≤∑ n∈S,f n:=by apply sum_le_sum;intro n hn;exact rpow_le_rpow hO.le (mem_filter.mp hn).2 hβ_pos.le
    _≤∑ n∈Icc 1 N,f n:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _=>h02 n)
 have hvβ_eq:v ^ β = exp ((1/2:ℝ)*(log v/log u)):=(by rw[rpow_def_of_pos hO];congr 1;dsimp only[β];ring);have hvβ_pos:0< v ^ β:=by rw[hvβ_eq];exact eP _
 have h00:qg*exp 15≤ za:=by
  have h0a:exp 15≤(3:ℝ)^15:=by
   have h1:exp 15=(exp 1)^15:=(by rw[← exp_nat_mul];norm_num);rw[h1];exact pL (eP 1).le exp_one_lt_three.le 15
  unfold qg za;have h0b:(10:ℝ)^43*(3:ℝ)^15≤(10:ℝ)^51:=by norm_num
  nlinarith
 have hH:(S.card:ℝ)*v ^ β≤ za*(N:ℝ):=by
  calc (S.card:ℝ)*v ^ β
      ≤ ∑ n∈Icc 1 N,f n:=hW
    _≤ qg*(N:ℝ)*exp (∑ p∈nL N,(f p-1)/(p:ℝ)):=hHR
    _≤ qg*(N:ℝ)*exp 15:=
        mL (exp_le_exp.mpr hK)
          (by have:=zq;positivity)
    _=(qg*exp 15)*(N:ℝ):=by ring
    _≤ za*(N:ℝ):=mR h00 (Nat.cast_nonneg N)
 have hX:exp (-(1/2:ℝ)*(log v/log u))=(v ^ β)⁻¹:=(by rw[hvβ_eq,← exp_neg];congr 1;ring);rw[hX,← div_eq_mul_inv,le_div_iff₀ hvβ_pos];exact hH
noncomputable def q2 (y:ℝ) (n:ℕ):ℕ:=
 (n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y)).card
lemma jV (N d:ℕ) (hd:0< d) :
  ((Icc 1 N).filter (fun n:ℕ=>d∣n)).card=N/d:=by
 have ho:((Icc 1 N).filter (fun n:ℕ=>d∣n)).card=(Icc 1 (N/d)).card:=by
  symm;refine card_bij (fun k _=>d*k) ?_ ?_ ?_
  ·
   intro k hk
   rcases mem_Icc.mp hk with ⟨hk1,hk2⟩
   refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,dvd_mul_right d k⟩
   · exact Nat.mul_le_mul hd hk1
   · exact (Nat.le_div_iff_mul_le hd).mp hk2 |> fun h=>by rwa[mul_comm] at h
  ·
   intro k₁ _ k₂ _ h
   exact Nat.eq_of_mul_eq_mul_left hd h
  ·
   intro n hn
   rcases mem_filter.mp hn with ⟨hnI,hdvd⟩
   rcases mem_Icc.mp hnI with ⟨hn1,hnN⟩
   refine ⟨n/d,mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_div_cancel' hdvd⟩
   ·
    by_contra h0
    have hq0:n/d=0:=Nat.eq_zero_of_not_pos (fun hpos=>h0 hpos)
    have:=Nat.mul_div_cancel' hdvd
    rw[hq0,mul_zero] at this;omega
   · exact (Nat.le_div_iff_mul_le hd).mpr (by rw[Nat.div_mul_cancel hdvd];exact hnN)
 rw[ho,Nat.card_Icc,Nat.add_sub_cancel]
lemma jM {N:ℕ} (_hN:2≤ N) {y:ℝ} (hy2:2≤ y) (_hyN:y≤ N) :
  ∑ n∈Icc 1 N,((q2 y n:ℝ) -
    ∑ p∈(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y),(1:ℝ)/(p:ℝ))^2 ≤ (N:ℝ)*(∑ p∈(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y),(1:ℝ)/(p:ℝ)) +2*(∑ p∈(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y),(1:ℝ)/(p:ℝ))*y:=by
 let P:=(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y);set S:ℝ:=∑ p∈P,(1:ℝ)/(p:ℝ);have h09:0≤ S:=sum_nonneg fun p _=>by positivity
 let ind:ℕ→ ℕ→ ℝ:=fun p n=>if p∣n then 1 else 0;have hH:∀ n∈Icc 1 N,(q2 y n:ℝ) = ∑ p∈P,ind p n:=by
  intro n hn;have hn1:1≤ n:=(mem_Icc.mp hn).1;have hnN:n≤ N:=(mem_Icc.mp hn).2;have h02:n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y)=P.filter (fun p:ℕ=>p∣n):=by
   ext p;simp only[mem_filter,Nat.mem_primeFactors,P,mem_Icc];constructor
   ·
    rintro ⟨⟨hp,hdvd,_⟩,hpy⟩
    exact ⟨⟨⟨hp.one_lt.le,le_trans (Nat.le_of_dvd (by omega) hdvd) hnN⟩,hp,hpy⟩,hdvd⟩
   ·
    rintro ⟨⟨⟨_,_⟩,hp,hpy⟩,hdvd⟩
    exact ⟨⟨hp,hdvd,by omega⟩,hpy⟩
  unfold q2;rw[h02];simp only[ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
 have h00:∑ n∈Icc 1 N,((q2 y n:ℝ)-S)^2 =(∑ n∈Icc 1 N,(∑ p∈P,ind p n)^2) -
   2*S*(∑ n∈Icc 1 N,∑ p∈P,ind p n) +(N:ℝ)*S^2:=by
  have h1:∑ n∈Icc 1 N,((q2 y n:ℝ)-S)^2 =∑ n∈Icc 1 N,((∑ p∈P,ind p n)^2-2*S*(∑ p∈P,ind p n)+S^2):=(by apply sum_congr rfl;intro n hn;rw[hH n hn];ring);rw[h1,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,Nat.card_Icc];simp only[Nat.add_sub_cancel,nsmul_eq_mul]
 have ho:∀ d:ℕ,0< d → ∑ n∈Icc 1 N,ind d n=((N/d:ℕ):ℝ):=(by intro d hd;simp only[ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast jV N d hd);have h03:∑ n∈Icc 1 N,(∑ p∈P,ind p n)^2≤(N:ℝ)*S+(N:ℝ)*S^2:=by
  have hsq:∑ n∈Icc 1 N,(∑ p∈P,ind p n)^2 =∑ p∈P,∑ q∈P,∑ n∈Icc 1 N,ind p n*ind q n:=by
   have h0:∀ n,(∑ p∈P,ind p n)^2 = ∑ p∈P,∑ q∈P,ind p n*ind q n:=(by intro n;rw[sq,sum_mul];apply sum_congr rfl;intro p _;rw[mul_sum]);simp_rw[h0];rw[sum_comm];apply sum_congr rfl;intro p _;rw[sum_comm]
  rw[hsq];have hY:∀ p∈P,∀ q∈P,∑ n∈Icc 1 N,ind p n*ind q n ≤ (if q=p then (N:ℝ)/(p:ℝ) else 0)+(N:ℝ)*((1:ℝ)/(p:ℝ))*((1:ℝ)/(q:ℝ)):=by
   intro p hp q hq;have hpp:p.Prime:=(mem_filter.mp hp).2.1;have hqp:q.Prime:=(mem_filter.mp hq).2.1;have hG:(0:ℝ)<(p:ℝ):=by exact_mod_cast hpp.pos
   have hK:(0:ℝ)<(q:ℝ):=by exact_mod_cast hqp.pos
   by_cases hpq:q=p
   ·
    subst hpq
    rw[if_pos rfl];have hZ:∀ n,ind q n*ind q n=ind q n:=by intro n;dsimp only[ind];split_ifs <;> norm_num
    simp_rw[hZ];rw[ho q hqp.pos];have h04:((N/q:ℕ):ℝ)≤(N:ℝ)/(q:ℝ):=by rw[le_div_iff₀ hK];exact_mod_cast Nat.div_mul_le_self N q
    have hnn:0≤(N:ℝ)*((1:ℝ)/(q:ℝ))*((1:ℝ)/(q:ℝ)):=by positivity
    linarith
   ·
    rw[if_neg hpq,zero_add]
    have h05:Nat.Coprime p q:=(Nat.coprime_primes hpp hqp).mpr (Ne.symm hpq);have hO:∀ n,ind p n*ind q n=ind (p*q) n:=by
     intro n;dsimp only[ind];have hV:p*q∣n↔p∣n∧q∣n:=
      ⟨fun h=>⟨dvd_trans (dvd_mul_right p q) h,dvd_trans (dvd_mul_left q p) h⟩,fun ⟨h1,h2⟩=>h05.mul_dvd_of_dvd_of_dvd h1 h2⟩
     by_cases h1:p∣n <;> by_cases h2:q∣n
     · rw[if_pos h1,if_pos h2,if_pos (hV.mpr ⟨h1,h2⟩),mul_one]
     · rw[if_pos h1,if_neg h2,if_neg (fun h=>h2 (hV.mp h).2),mul_zero]
     · rw[if_neg h1,if_pos h2,if_neg (fun h=>h1 (hV.mp h).1),zero_mul]
     · rw[if_neg h1,if_neg h2,if_neg (fun h=>h1 (hV.mp h).1),zero_mul]
    simp_rw[hO];rw[ho (p*q) (Nat.mul_pos hpp.pos hqp.pos)];have h04:((N/(p*q):ℕ):ℝ)≤(N:ℝ)/((p:ℝ)*(q:ℝ)):=by rw[le_div_iff₀ (mul_pos hG hK)];exact_mod_cast Nat.div_mul_le_self N (p*q)
    have heq:(N:ℝ)/((p:ℝ)*(q:ℝ)) =(N:ℝ)*((1:ℝ)/(p:ℝ))*((1:ℝ)/(q:ℝ)):=by ring
    linarith
  calc ∑ p∈P,∑ q∈P,∑ n∈Icc 1 N,ind p n*ind q n
      ≤ ∑ p∈P,∑ q∈P,((if q=p then (N:ℝ)/(p:ℝ) else 0) +(N:ℝ)*((1:ℝ)/(p:ℝ))*((1:ℝ)/(q:ℝ))):=
        sum_le_sum fun p hp=>sum_le_sum fun q hq=>hY p hp q hq
    _=(∑ p∈P,∑ q∈P,if q=p then (N:ℝ)/(p:ℝ) else 0) +(∑ p∈P,∑ q∈P,(N:ℝ)*((1:ℝ)/(p:ℝ))*((1:ℝ)/(q:ℝ))):=by simp_rw[sum_add_distrib]
    _=(N:ℝ)*S+(N:ℝ)*S^2:=by
        congr 1
        ·
          calc ∑ p∈P,∑ q∈P,(if q=p then (N:ℝ)/(p:ℝ) else 0)
              = ∑ p∈P,(N:ℝ)/(p:ℝ):=by apply sum_congr rfl;intro p hp;simp[hp]
            _=(N:ℝ)*S:=by dsimp only[S];rw[mul_sum];apply sum_congr rfl;intro p _;ring
        ·
          calc ∑ p∈P,∑ q∈P,(N:ℝ)*((1:ℝ)/(p:ℝ))*((1:ℝ)/(q:ℝ))
              = ∑ p∈P,((N:ℝ)*((1:ℝ)/(p:ℝ)))*S:=by apply sum_congr rfl;intro p _;rw[← mul_sum]
            _=(N:ℝ)*S^2:=by rw[← sum_mul,← mul_sum];dsimp only[S];ring
 have hW:(N:ℝ)*S-(P.card:ℝ)≤∑ n∈Icc 1 N,∑ p∈P,ind p n:=by
  rw[sum_comm];have h06:∀ p∈P,(N:ℝ)/(p:ℝ)-1≤∑ n∈Icc 1 N,ind p n:=by
   intro p hp;have hpp:p.Prime:=(mem_filter.mp hp).2.1;rw[ho p hpp.pos];have hlt:N<(N/p)*p+p:=Nat.lt_div_mul_add hpp.pos;have hG:(0:ℝ)<(p:ℝ):=by exact_mod_cast hpp.pos
   have h0a:(N:ℝ)<((N/p:ℕ):ℝ)*(p:ℝ)+(p:ℝ):=by exact_mod_cast hlt
   rw[div_sub_one hG.ne',div_le_iff₀ hG];linarith
  calc (N:ℝ)*S-(P.card:ℝ)
      = ∑ p∈P,((N:ℝ)/(p:ℝ)-1):=by rw[sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one];congr 1;dsimp only[S];rw[mul_sum];apply sum_congr rfl;intro p _;ring
    _≤∑ p∈P,∑ n∈Icc 1 N,ind p n:=sum_le_sum h06
 have hX:(P.card:ℝ)≤ y:=by
  have h07:P⊆Icc 1 (Nat.floor y):=(by intro p hp;rcases mem_filter.mp hp with ⟨hpI,_,hpy⟩;exact mem_Icc.mpr ⟨(mem_Icc.mp hpI).1,Nat.le_floor hpy.le⟩);have hc:P.card≤ Nat.floor y:=(by have h1:=card_le_card h07;rw[Nat.card_Icc,Nat.add_sub_cancel] at h1;exact h1);exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
 have h08 : -2*S*(∑ n∈Icc 1 N,∑ p∈P,ind p n) ≤ -2*(N:ℝ)*S^2+2*S*y:=by
  have h1:2*S*((N:ℝ)*S-(P.card:ℝ))≤2*S*(∑ n∈Icc 1 N,∑ p∈P,ind p n):=
   mL hW (by positivity)
  have h2:2*S*(P.card:ℝ)≤2*S*y:=
   mL hX (by positivity)
  linarith
 linarith
lemma zF {N k:ℕ} (hk:1≤ k)
  (hyN:exp (exp (k:ℝ))≤(N:ℝ)) :
  |∑ p∈(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< exp (exp (k:ℝ))),
    (1:ℝ)/(p:ℝ)-(k:ℝ)|≤33:=by
 set y:ℝ:=exp (exp (k:ℝ));have hO:(2:ℝ)≤ exp (k:ℝ):=by
  have hk1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have he1:(2:ℝ)≤ exp 1:=by linarith[exp_one_gt_d9]
  exact he1.trans (exp_le_exp.mpr hk1)
 have hW:(7:ℝ)≤ y:=by
  have he1:(2.7:ℝ)≤ exp 1:=by linarith[exp_one_gt_d9]
  have he2:(7:ℝ)≤ exp 2:=by
   have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
   nlinarith
  exact he2.trans (exp_le_exp.mpr hO)
 set M:ℕ:=Nat.ceil y-1;have hX:7≤ Nat.ceil y:=by have hle:(7:ℝ)≤(Nat.ceil y:ℝ):=hW.trans (Nat.le_ceil y);exact_mod_cast hle
 have hM2:2≤ M:=by omega
 have hK:(M:ℝ)< y:=by
  have:M< Nat.ceil y:=by omega
  exact Nat.lt_ceil.mp this
 have h05:y-1≤(M:ℝ):=by
  have h1:y≤(Nat.ceil y:ℝ):=Nat.le_ceil y;have h2:(M:ℝ)=(Nat.ceil y:ℝ)-1:=(by dsimp only[M];rw[Nat.cast_sub (by omega:1≤ Nat.ceil y),Nat.cast_one]);linarith
 have hG:M≤ N:=by
  have:(M:ℝ)≤(N:ℝ):=hK.le.trans hyN
  exact_mod_cast this
 have hH:(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y)=nL M:=by
  ext p;simp only[mem_filter,mem_Icc,Nat.mem_primesLE];constructor
  ·
   rintro ⟨⟨_,_⟩,hp,hpy⟩
   have hY:p< Nat.ceil y:=Nat.lt_ceil.mpr hpy;exact ⟨by omega,hp⟩
  ·
   rintro ⟨hpM,hp⟩
   have hY:p< Nat.ceil y:=by omega
   exact ⟨⟨hp.one_lt.le,le_trans hpM hG⟩,hp,Nat.lt_ceil.mp hY⟩
 rw[hH];have hm2:=abs_le.mp (z5 M hM2);have hZ:log (log (M:ℝ))≤(k:ℝ):=by
  have h1:log (M:ℝ)≤ log y:=
   lL (by exact_mod_cast (by omega:0< M)) hK.le
  have h00:log y=exp (k:ℝ):=log_exp _;have ho:0< log (M:ℝ):=log_pos (by exact_mod_cast (by omega:1< M));have h2:=lL ho (h00 ▸ h1);rwa[log_exp] at h2
 have h02:(k:ℝ)-1≤ log (log (M:ℝ)):=by
  have hV:y/2≤(M:ℝ):=by linarith
  have h1:log (y/2)≤ log (M:ℝ):=
   lL (by positivity) hV
  have h03:log (y/2)=exp (k:ℝ)-log 2:=(by rw[log_div (by positivity) (by norm_num),log_exp]);have h04:log 2≤1:=(by have:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);have h2:(1/2:ℝ)*exp (k:ℝ)≤ log (M:ℝ):=by linarith
  have h3:=lL (by positivity) h2;have h4:log ((1/2:ℝ)*exp (k:ℝ))=(k:ℝ)-log 2:=(by rw[log_mul (by norm_num) (eP _).ne',log_exp,one_div,log_inv];ring);linarith
 rw[abs_le];constructor <;> linarith
lemma zC {N k:ℕ} (hN:2≤ N) (hk:1≤ k)
  {ε : ℝ} (hε : 0< ε) (hε1 : ε≤1) (hεk:66≤ ε * (k:ℝ))
  (hyN:exp (exp (k:ℝ))≤(N:ℝ)) :
  (((Icc 1 N).filter (fun n:ℕ =>(q2 (exp (exp (k:ℝ))) n:ℝ)<(1 - ε)*(k:ℝ) ∨2*(k:ℝ)<(q2 (exp (exp (k:ℝ))) n:ℝ))).card:ℝ) ≤ 24*(N:ℝ)/(ε ^ 2*(k:ℝ)):=by
 set y:ℝ:=exp (exp (k:ℝ));have hy2:2≤ y:=by
  have hk0:(0:ℝ)≤(k:ℝ):=Nat.cast_nonneg k;have h1:(1:ℝ)≤ exp (k:ℝ):=one_le_exp hk0;have h2:(2:ℝ)≤ exp 1:=by linarith[exp_one_gt_d9]
  exact h2.trans (exp_le_exp.mpr h1)
 have hTK:=jM hN hy2 hyN;set S:ℝ:=∑ p∈(Icc 1 N).filter (fun p:ℕ=>p.Prime∧(p:ℝ)< y),(1:ℝ)/(p:ℝ);have hX:0≤ S:=sum_nonneg fun p _=>by positivity
 have hSk:=abs_le.mp (zF hk hyN);have hK:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
 have ho:(66:ℝ)≤(k:ℝ):=by nlinarith
 have hG:S≤2*(k:ℝ):=by linarith
 have hO:(N:ℝ)*S+2*S*y≤6*(N:ℝ)*(k:ℝ):=by
  have h1:2*S*y≤2*S*(N:ℝ):=
   mL hyN (by positivity)
  have h2:3*(N:ℝ)*S≤3*(N:ℝ)*(2*(k:ℝ)):=
   mL hG (by positivity)
  linarith
 set B:=(Icc 1 N).filter (fun n:ℕ =>(q2 y n:ℝ)<(1 - ε)*(k:ℝ)∨2*(k:ℝ)<(q2 y n:ℝ));have hV:∀ n∈B,((ε / 2)*(k:ℝ))^2≤((q2 y n:ℝ)-S)^2:=by
  intro n hn;have hH:=(mem_filter.mp hn).2;have hW:(ε / 2)*(k:ℝ)≤|(q2 y n:ℝ)-S|:=by
   rcases hH with hlow | hhigh
   ·
    have h1:(ε / 2)*(k:ℝ)≤ S-(q2 y n:ℝ):=by linarith
    exact h1.trans (by rw[abs_sub_comm];exact le_abs_self _)
   ·
    have h1:(ε / 2)*(k:ℝ)≤(q2 y n:ℝ)-S:=by nlinarith
    exact h1.trans (le_abs_self _)
  rw[← sq_abs ((q2 y n:ℝ)-S)];exact pL (by positivity) hW 2
 have hY:(B.card:ℝ)*((ε / 2)*(k:ℝ))^2≤6*(N:ℝ)*(k:ℝ):=by
  calc (B.card:ℝ)*((ε / 2)*(k:ℝ))^2
      = ∑ _n∈B,((ε / 2)*(k:ℝ))^2:=by rw[sum_const,nsmul_eq_mul]
    _≤∑ n∈B,((q2 y n:ℝ)-S)^2:=sum_le_sum hV
    _≤∑ n∈Icc 1 N,((q2 y n:ℝ)-S)^2:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>sq_nonneg _
    _≤(N:ℝ)*S+2*S*y:=hTK
    _≤6*(N:ℝ)*(k:ℝ):=hO
 rw[le_div_iff₀ (by positivity)];have h1:(B.card:ℝ)*(ε ^ 2*(k:ℝ))*(k:ℝ)≤24*(N:ℝ)*(k:ℝ):=by nlinarith
 nlinarith
lemma vs :
  (1/1000:ℝ)≤((19:ℝ)/20)*log ((19:ℝ)/20)-(19:ℝ)/20+1:=by
 let t:ℝ:=(1:ℝ)/19-(1:ℝ)/800;have ht0:0≤ t:=by dsimp only[t];norm_num
 have hG:∑ i∈range 3,t^i/(i.factorial:ℝ)≤ exp t:=
  sum_le_exp_of_nonneg ht0 3
 have hH:(20:ℝ)/19≤∑ i∈range 3,t^i/(i.factorial:ℝ):=(by simp only[sum_range_succ,sum_range_zero,Nat.factorial];dsimp only[t];norm_num);have hK:log ((20:ℝ)/19)≤ t:=by
  have:=lL (by norm_num) (hH.trans hG)
  rwa[log_exp] at this
 have ho:log ((19:ℝ)/20)=-log ((20:ℝ)/19):=(by rw[← log_inv];congr 1;norm_num);rw[ho];dsimp only[t] at hK;linarith
noncomputable def qr (y₁ y₂:ℝ) (n:ℕ):ℕ:=
 (n.primeFactors.filter (fun p:ℕ=>y₁≤(p:ℝ)∧(p:ℝ)< y₂)).card
lemma zS {y₁ y₂:ℝ} (hy:y₁≤ y₂) (n:ℕ) :
  (q2 y₂ n:ℝ)-(q2 y₁ n:ℝ)=(qr y₁ y₂ n:ℝ):=by
 have ho:n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y₂) =n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y₁) ∪
   n.primeFactors.filter (fun p:ℕ=>y₁≤(p:ℝ)∧(p:ℝ)< y₂):=by
  ext p;simp only[mem_filter,mem_union];constructor
  ·
   rintro ⟨hp,h2⟩
   rcases lt_or_ge (p:ℝ) y₁ with h1 | h1
   · exact Or.inl ⟨hp,h1⟩
   · exact Or.inr ⟨hp,h1,h2⟩
  ·
   rintro (⟨hp,h1⟩ | ⟨hp,_,h2⟩)
   · exact ⟨hp,lt_of_lt_of_le h1 hy⟩
   · exact ⟨hp,h2⟩
 have hG:Disjoint (n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y₁))
   (n.primeFactors.filter (fun p:ℕ=>y₁≤(p:ℝ)∧(p:ℝ)< y₂)):=by
  rw[disjoint_left];intro p hp1 hp2;have hlt:=(mem_filter.mp hp1).2;have hge:=(mem_filter.mp hp2).2.1;linarith
 have hH:q2 y₂ n=q2 y₁ n+qr y₁ y₂ n:=(by unfold q2 qr;rw[ho,card_union_of_disjoint hG]);have hK:(q2 y₂ n:ℝ)=(q2 y₁ n:ℝ)+(qr y₁ y₂ n:ℝ):=(by exact_mod_cast hH);linarith
lemma vx (y₁ y₂:ℝ):qr y₁ y₂ 1=0:=by simp[qr]
lemma jj (y₁ y₂:ℝ) {a b:ℕ} (h:Nat.Coprime a b) :
  qr y₁ y₂ (a*b)=qr y₁ y₂ a+qr y₁ y₂ b:=by
 rcases eq_or_ne a 0 with rfl | ha
 ·
  have hb1:b=1:=by simpa[Nat.Coprime] using h
  subst hb1;simp[qr]
 rcases eq_or_ne b 0 with rfl | hb
 ·
  have ha1:a=1:=by simpa[Nat.Coprime] using h
  subst ha1;simp[qr]
 unfold qr;rw[Nat.primeFactors_mul ha hb,filter_union,card_union_of_disjoint];exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) h.disjoint_primeFactors
lemma vk (y₁ y₂:ℝ) {p:ℕ} (hp:p.Prime) :
  qr y₁ y₂ p=if y₁≤(p:ℝ)∧(p:ℝ)< y₂ then 1 else 0:=by
 unfold qr;rw[hp.primeFactors]
 by_cases hc:y₁≤(p:ℝ)∧(p:ℝ)< y₂
 ·
  rw[if_pos hc]
  have hf:({p} : Finset ℕ).filter (fun q:ℕ=>y₁≤(q:ℝ)∧(q:ℝ)< y₂) = {p}:=by
   ext q;simp only[mem_filter,mem_singleton];constructor
   · rintro ⟨rfl,_⟩;rfl
   · rintro rfl;exact ⟨rfl,hc⟩
  rw[hf,card_singleton]
 ·
  rw[if_neg hc]
  have hf:({p} : Finset ℕ).filter (fun q:ℕ=>y₁≤(q:ℝ)∧(q:ℝ)< y₂) = ∅:=by
   ext q;simp only[mem_filter,mem_singleton,notMem_empty,iff_false,not_and]
   rintro rfl h1 h2;exact hc ⟨h1,h2⟩
  rw[hf,card_empty]
def zl:ℝ:=(10:ℝ)^47
lemma vE:0< zl:=by unfold zl;norm_num
lemma vc {N k s₀:ℕ} (hN:2≤ N) (hk:1≤ k) (_hs₀:1≤ s₀) (hs₀k:s₀≤ k)
  (hyN:exp (exp (k:ℝ))≤(N:ℝ)) :
  (((Icc 1 N).filter (fun n:ℕ =>∃ s∈Icc s₀ k,(q2 (exp (exp (k:ℝ))) n:ℝ) -
     (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))).card:ℝ) ≤ zl*(N:ℝ)*exp (-(1/1000:ℝ)*(s₀:ℝ)):=by
 set y₂:ℝ:=exp (exp (k:ℝ));let B:ℕ→ Finset ℕ:=fun s =>(Icc 1 N).filter (fun n:ℕ =>(q2 y₂ n:ℝ) -
   (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))
 have h06:∀ s∈Icc s₀ k,((B s).card:ℝ)≤(qg*exp (31/20))*(N:ℝ) *exp (-(1/1000:ℝ)*(s:ℝ)):=by
  intro s hs;have hsk:s≤ k:=(mem_Icc.mp hs).2;set y₁:ℝ:=exp (exp ((k-s:ℕ):ℝ));have h0r:y₁≤ y₂:=by apply exp_le_exp.mpr;apply exp_le_exp.mpr;exact_mod_cast Nat.sub_le k s
  have h07:(2:ℝ)< y₁:=by
   have h0:(1:ℝ)≤ exp ((k-s:ℕ):ℝ):=one_le_exp (Nat.cast_nonneg _);have he1:(2:ℝ)< exp 1:=by linarith[exp_one_gt_d9]
   exact lt_of_lt_of_le he1 (exp_le_exp.mpr h0)
  have h0c:(2:ℝ)≤ exp (k:ℝ):=by
   have hk1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
   have he1:(2:ℝ)≤ exp 1:=by linarith[exp_one_gt_d9]
   exact he1.trans (exp_le_exp.mpr hk1)
  have h0d:(7:ℝ)≤ y₂:=by
   have he1:(2.7:ℝ)≤ exp 1:=by linarith[exp_one_gt_d9]
   have he2:(7:ℝ)≤ exp 2:=by
    have:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
    nlinarith
   exact he2.trans (exp_le_exp.mpr h0c)
  set M₁:ℕ:=Nat.ceil y₁-1;set M₂:ℕ:=Nat.ceil y₂-1;have h0o:3≤ Nat.ceil y₁:=by
   have hlt:(2:ℝ)<(Nat.ceil y₁:ℝ):=lt_of_lt_of_le h07 (Nat.le_ceil y₁);have h0s:2< Nat.ceil y₁:=by exact_mod_cast hlt
   omega
  have h0p:7≤ Nat.ceil y₂:=(by have hle:(7:ℝ)≤(Nat.ceil y₂:ℝ):=h0d.trans (Nat.le_ceil y₂);exact_mod_cast hle);have hZ:2≤ M₁:=by omega
  have h0w:M₁≤ M₂:=by
   have:Nat.ceil y₁≤ Nat.ceil y₂:=Nat.ceil_mono h0r
   omega
  have h0e:(M₁:ℝ)< y₁:=Nat.lt_ceil.mp (by omega);have h0f:(M₂:ℝ)< y₂:=Nat.lt_ceil.mp (by omega);have h00:M₂≤ N:=by
   have:(M₂:ℝ)≤(N:ℝ):=h0f.le.trans hyN
   exact_mod_cast this
  have h0g:y₂/2≤(M₂:ℝ):=by
   have h1:y₂≤(Nat.ceil y₂:ℝ):=Nat.le_ceil y₂;have h2:(M₂:ℝ)=(Nat.ceil y₂:ℝ)-1:=(by dsimp only[M₂];rw[Nat.cast_sub (by omega:1≤ Nat.ceil y₂),Nat.cast_one]);linarith
  let f:ℕ→ ℝ:=fun n=>((19:ℝ)/20)^(qr y₁ y₂ n);have hf1:f 1=1:=by dsimp only[f];rw[vx,pow_zero]
  have h08:∀ n,0≤ f n:=fun n=>pow_nonneg (by norm_num) _;have h0x:∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b:=(by intro a b hab;dsimp only[f];rw[jj y₁ y₂ hab,pow_add]);have h0h:∀ p ν,p.Prime→1≤ ν→ f (p ^ ν)≤1*(1:ℝ) ^ ν:=(by intro p ν _ _;rw[one_pow,mul_one];exact pow_le_one₀ (by norm_num) (by norm_num));have hHR:=qQ (show (0:ℝ)<1 by norm_num) (by norm_num)
   (show (0:ℝ)<1 by norm_num) (by norm_num) hf1 h08 h0x h0h hN
  rw[qf] at hHR;have h09:(s:ℝ)-31 ≤ ∑ p∈(nL M₂).filter (fun p:ℕ=>M₁< p),(1:ℝ)/(p:ℝ):=by
   have hm:=(abs_le.mp (zf hZ h0w)).1;have h0q:(2/3:ℝ)≤ log (M₁:ℝ):=
    zt.trans (lL (by norm_num) (by exact_mod_cast hZ))
   have ho:0< log (M₁:ℝ):=by linarith
   have h17:20/log (M₁:ℝ)≤30:=(by rw[div_le_iff₀ ho];linarith);have hW:log (M₁:ℝ)≤ exp ((k-s:ℕ):ℝ):=(by have h1:=lL (by exact_mod_cast (by omega:0< M₁)) h0e.le;rwa[log_exp] at h1);have hX:(1/2:ℝ)*exp (k:ℝ)≤ log (M₂:ℝ):=by
    have h1:log (y₂/2)≤ log (M₂:ℝ):=
     lL (by positivity) h0g
    have h2:log (y₂/2)=exp (k:ℝ)-log 2:=(by rw[log_div (by positivity) (by norm_num),log_exp]);have h02:log 2≤1:=(by have:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);linarith
   have h0i:(1/2:ℝ)*exp (s:ℝ)≤ log (M₂:ℝ)/log (M₁:ℝ):=by
    have h0a:exp (k:ℝ)/exp ((k-s:ℕ):ℝ)=exp (s:ℝ):=(by rw[← exp_sub];congr 1;rw[Nat.cast_sub hsk];ring)
    calc (1/2:ℝ)*exp (s:ℝ)
        = ((1/2:ℝ)*exp (k:ℝ))/exp ((k-s:ℕ):ℝ):=by rw[mul_div_assoc,h0a]
      _≤ log (M₂:ℝ)/exp ((k-s:ℕ):ℝ):=
          dR hX (eP _).le
      _≤ log (M₂:ℝ)/log (M₁:ℝ):=
          dL (by linarith[eP (k:ℝ)]) ho hW
   have h0j:(s:ℝ)-1≤ log (log (M₂:ℝ)/log (M₁:ℝ)):=by
    have h1:=lL (by positivity) h0i;have h2:log ((1/2:ℝ)*exp (s:ℝ))=(s:ℝ)-log 2:=(by rw[log_mul (by norm_num) (eP _).ne',log_exp,one_div,log_inv];ring);have h02:log 2≤1:=(by have:=log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);linarith);linarith
   linarith
  have hG:∑ p∈nL N,(f p-1)/(p:ℝ) =-(1/20:ℝ) * ∑ p∈(nL M₂).filter (fun p:ℕ=>M₁< p),(1:ℝ)/(p:ℝ):=by
   have h0t:∀ p∈nL N,(f p-1)/(p:ℝ) =if y₁≤(p:ℝ)∧(p:ℝ)< y₂ then -(1/20:ℝ)*((1:ℝ)/(p:ℝ)) else 0:=by
    intro p hp;have hpp:p.Prime:=(Nat.mem_primesLE.mp hp).2;dsimp only[f];rw[vk y₁ y₂ hpp]
    split_ifs
    · ring
    · simp
   rw[sum_congr rfl h0t,← sum_filter,← mul_sum];congr 1;apply sum_congr _ (fun _ _=>rfl);ext p;simp only[mem_filter,Nat.mem_primesLE];constructor
   ·
    rintro ⟨⟨_,hpp⟩,h0l,h0k⟩
    have h0y:p< Nat.ceil y₂:=Nat.lt_ceil.mpr h0k;have h0v : ¬ p< Nat.ceil y₁:=fun h=>not_lt.mpr h0l (Nat.lt_ceil.mp h);exact ⟨⟨by omega,hpp⟩,by omega⟩
   ·
    rintro ⟨⟨hpM2,hpp⟩,hM1p⟩
    have h0k:(p:ℝ)< y₂:=Nat.lt_ceil.mp (by omega);have h0l:y₁≤(p:ℝ):=by
     by_contra hlt
     have:p< Nat.ceil y₁:=Nat.lt_ceil.mpr (not_le.mp hlt)
     omega
    exact ⟨⟨le_trans hpM2 h00,hpp⟩,h0l,h0k⟩
  have hH:∑ p∈nL N,(f p-1)/(p:ℝ) ≤ -(1/20:ℝ)*(s:ℝ)+31/20:=(by rw[hG];linarith);set thr:ℝ:=((19:ℝ)/20)^(((19:ℝ)/20)*(s:ℝ));have h03:0< thr:=rpow_pos_of_pos (by norm_num) _;have h0b:((B s).card:ℝ)*thr≤∑ n∈Icc 1 N,f n:=by
   calc ((B s).card:ℝ)*thr
       = ∑ _n∈B s,thr:=by rw[sum_const,nsmul_eq_mul]
     _≤∑ n∈B s,f n:=by
         apply sum_le_sum;intro n hn;have hlt:(qr y₁ y₂ n:ℝ)<((19:ℝ)/20)*(s:ℝ):=by rw[← zS h0r];exact (mem_filter.mp hn).2
         dsimp only[f,thr];rw[← rpow_natCast];exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlt.le
     _≤∑ n∈Icc 1 N,f n:=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _=>h08 n)
  have h04:thr=exp (((19:ℝ)/20)*(s:ℝ)*log ((19:ℝ)/20)):=(by dsimp only[thr];rw[rpow_def_of_pos (by norm_num)];congr 1;ring);have h05:exp (-(1/20:ℝ)*(s:ℝ)+31/20)/thr ≤ exp (31/20)*exp (-(1/1000:ℝ)*(s:ℝ)):=by
   rw[h04,← exp_sub,← exp_add];apply exp_le_exp.mpr;have hQ:=vs;have h14:(0:ℝ)≤(s:ℝ):=Nat.cast_nonneg s;have hid : -(1/20:ℝ)*(s:ℝ)+31/20 -
     ((19:ℝ)/20)*(s:ℝ)*log ((19:ℝ)/20) =31/20-(s:ℝ)*(((19:ℝ)/20)*log ((19:ℝ)/20)-(19:ℝ)/20+1):=by
    ring
   rw[hid];nlinarith
  have hK:((B s).card:ℝ)*thr ≤ qg*(N:ℝ)*exp (-(1/20:ℝ)*(s:ℝ)+31/20):=
   h0b.trans (hHR.trans
    (mL (exp_le_exp.mpr hH)
     (by have:=zq;positivity)))
  rw[← le_div_iff₀ h03] at hK
  calc ((B s).card:ℝ)
      ≤ qg*(N:ℝ)*exp (-(1/20:ℝ)*(s:ℝ)+31/20)/thr:=hK
    _=qg*(N:ℝ)*(exp (-(1/20:ℝ)*(s:ℝ)+31/20)/thr):=by ring
    _≤ qg*(N:ℝ)*(exp (31/20)*exp (-(1/1000:ℝ)*(s:ℝ))):=
        mL h05 (by have:=zq;positivity)
    _=(qg*exp (31/20))*(N:ℝ)*exp (-(1/1000:ℝ)*(s:ℝ)):=by ring
 have hV:(Icc 1 N).filter (fun n:ℕ =>∃ s∈Icc s₀ k,(q2 y₂ n:ℝ) -
    (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))⊆(Icc s₀ k).biUnion B:=by
  intro n hn;rcases mem_filter.mp hn with ⟨hnI,s,hs,hlt⟩;exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hnI,hlt⟩⟩
 have hO:(((Icc 1 N).filter (fun n:ℕ =>∃ s∈Icc s₀ k,(q2 y₂ n:ℝ) -
    (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))).card:ℝ) ≤ ∑ s∈Icc s₀ k,((B s).card:ℝ):=by
  have h0s:=le_trans (card_le_card hV) (card_biUnion_le);exact_mod_cast h0s
 have hY:∑ s∈Icc s₀ k,exp (-(1/1000:ℝ)*(s:ℝ)) ≤ 1001*exp (-(1/1000:ℝ)*(s₀:ℝ)):=by
  set r:ℝ:=exp (-(1/1000:ℝ));have hr0:0≤ r:=(eP _).le;have h0u:r≤(1000:ℝ)/1001:=by
   have h1:(1001:ℝ)/1000≤ exp (1/1000:ℝ):=(by have:=aE (1/1000:ℝ);linarith);have h08:0< exp (1/1000:ℝ):=eP _;dsimp only[r];rw[exp_neg,inv_eq_one_div,div_le_div_iff₀ h08 (by norm_num)];linarith
  have hr1:r<1:=lt_of_le_of_lt h0u (by norm_num);have h0m:∑ s∈Icc s₀ k,exp (-(1/1000:ℝ)*(s:ℝ)) =exp (-(1/1000:ℝ)*(s₀:ℝ)) * ∑ j∈range (k-s₀+1),r^j:=by
   rw[mul_sum];refine sum_bij (fun s _=>s-s₀) ?_ ?_ ?_ ?_
   · intro s hs;simp only[mem_Icc] at hs;simp only[mem_range];omega
   · intro s₁ hs₁ s₂ hs₂ h;simp only[mem_Icc] at hs₁ hs₂;omega
   ·
    intro j hj;simp only[mem_range] at hj
    exact ⟨j+s₀,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
   ·
    intro s hs
    simp only[mem_Icc] at hs;obtain ⟨j,rfl⟩ : ∃ j,s=s₀+j:=⟨s-s₀,by omega⟩;simp only[Nat.add_sub_cancel_left];dsimp only[r];rw[← exp_nat_mul,← exp_add];congr 1;push_cast;ring
  rw[h0m];have hgs:=jD hr0 hr1 (k-s₀+1);have h0z:1/(1-r)≤1001:=by rw[div_le_iff₀ (by linarith)];linarith
  have hle:exp (-(1/1000:ℝ)*(s₀:ℝ)) * ∑ j∈range (k-s₀+1),r^j ≤ exp (-(1/1000:ℝ)*(s₀:ℝ))*1001:=
   mL (hgs.trans h0z) (eP _).le
  linarith
 have h0n:qg*exp (31/20)*1001≤ zl:=by
  have he2:exp (31/20)≤9:=by
   have h1:exp (31/20)≤ exp 2:=exp_le_exp.mpr (by norm_num);have h2:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
   have h3:=exp_one_lt_three;nlinarith[eP 1]
  unfold qg zl;nlinarith
 calc (((Icc 1 N).filter (fun n:ℕ =>∃ s∈Icc s₀ k,(q2 y₂ n:ℝ) -
         (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))).card:ℝ)
     ≤ ∑ s∈Icc s₀ k,((B s).card:ℝ):=hO
   _≤∑ s∈Icc s₀ k,(qg*exp (31/20))*(N:ℝ)*exp (-(1/1000:ℝ)*(s:ℝ)):=
       sum_le_sum h06
   _=((qg*exp (31/20))*(N:ℝ)) *∑ s∈Icc s₀ k,exp (-(1/1000:ℝ)*(s:ℝ)):=by rw[← mul_sum]
   _≤((qg*exp (31/20))*(N:ℝ)) *(1001*exp (-(1/1000:ℝ)*(s₀:ℝ))):=
       mL hY (by have:=zq;positivity)
   _=(qg*exp (31/20)*1001)*(N:ℝ) *exp (-(1/1000:ℝ)*(s₀:ℝ)):=by ring
   _≤ zl*(N:ℝ)*exp (-(1/1000:ℝ)*(s₀:ℝ)):=by apply mR _ (eP _).le;exact mR h0n (Nat.cast_nonneg N)
end P3
section P4
open Real Finset Filter MeasureTheory
open scoped BigOperators Classical
def q5 (m:ℕ):Finset (ℕ × ℕ):=
 (m.divisors×ˢm.divisors).filter (fun p=>p.1*p.2∣m)
noncomputable def q1 (θ : ℝ) (m:ℕ):ℝ:=
 ∏ p∈m.primeFactors,(1+2*cos (θ * log (p:ℝ)))
noncomputable def q8 (η : ℝ) (m:ℕ) (z:ℝ):ℝ:=
 (((q5 m).filter (fun p =>
  |log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η)).card:ℝ)
lemma qu {m:ℕ} (hm:Squarefree m) {p:ℕ × ℕ}
  (hp:p∈q5 m):Nat.Coprime p.1 p.2∧1≤ p.1∧1≤ p.2:=by
 have hm0:m≠0:=hm.ne_zero;rcases mem_filter.mp hp with ⟨hprod,hdvd⟩;rcases mem_product.mp hprod with ⟨h1,h2⟩;have ho:p.1≠0:=(Nat.mem_divisors.mp h1).1 |> fun h=>by
  intro h0;rw[h0,zero_dvd_iff] at h;exact hm0 h
 have hG:p.2≠0:=(Nat.mem_divisors.mp h2).1 |> fun h=>by
  intro h0;rw[h0,zero_dvd_iff] at h;exact hm0 h
 refine ⟨?_,nP ho,nP hG⟩;rw[Nat.coprime_iff_gcd_eq_one];have hg1:Nat.gcd p.1 p.2∣p.1:=Nat.gcd_dvd_left p.1 p.2;have hg2:Nat.gcd p.1 p.2∣p.2:=Nat.gcd_dvd_right p.1 p.2;have hgg:Nat.gcd p.1 p.2*Nat.gcd p.1 p.2∣m:=
  (mul_dvd_mul hg1 hg2).trans hdvd
 exact Nat.isUnit_iff.mp (hm (Nat.gcd p.1 p.2) hgg)
lemma js:q5 1 = {(1,1)}:=by ext ⟨a,b⟩;simp[q5]
private lemma z3 {α : Type*} [AddCommMonoid α]
  {q m':ℕ} (hq:q.Prime) (hm':Squarefree m') (hnot : ¬ q∣m')
  (F:ℕ × ℕ→ α) :
  ∑ p∈q5 (q*m'),F p =∑ p∈q5 m',(F (p.1,p.2)+F (q*p.1,p.2)+F (p.1,q*p.2)):=by
 have hH:m'≠0:=hm'.ne_zero;have hG:q*m'≠0:=mul_ne_zero hq.ne_zero hH;let S₀:Finset (ℕ × ℕ):=(q5 m').image (fun p=>(p.1,p.2));let S₁:Finset (ℕ × ℕ):=(q5 m').image (fun p=>(q*p.1,p.2));let S₂:Finset (ℕ × ℕ):=(q5 m').image (fun p=>(p.1,q*p.2));have ho:∀ p∈q5 m',¬ q∣p.1∧¬ q∣p.2:=(by intro p hp;rcases mem_filter.mp hp with ⟨hprod,_⟩;rcases mem_product.mp hprod with ⟨h1,h2⟩;exact ⟨fun h=>hnot (h.trans (Nat.mem_divisors.mp h1).1),fun h=>hnot (h.trans (Nat.mem_divisors.mp h2).1)⟩);have hV:q5 (q*m')=S₀∪S₁∪S₂:=by
  ext ⟨a,b⟩;simp only[mem_union,S₀,S₁,S₂,mem_image,q5,mem_filter,mem_product,Nat.mem_divisors];constructor
  ·
   rintro ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,hab⟩
   by_cases hqa:q∣a
   ·
    rcases hqa with ⟨a',rfl⟩
    left;right
    refine ⟨(a',b),⟨⟨⟨?_,hH⟩,⟨?_,hH⟩⟩,?_⟩,rfl⟩
    · exact (mul_dvd_mul_iff_left hq.ne_zero).mp ha
    ·
     have hK:a'*b∣m':=by
      have:q*(a'*b)∣q*m':=by simpa[mul_assoc] using hab
      exact (mul_dvd_mul_iff_left hq.ne_zero).mp this
     exact (dvd_mul_left b a').trans hK
    ·
     have:q*(a'*b)∣q*m':=by simpa[mul_assoc] using hab
     exact (mul_dvd_mul_iff_left hq.ne_zero).mp this
   ·
    by_cases hqb:q∣b
    ·
     rcases hqb with ⟨b',rfl⟩
     right
     refine ⟨(a,b'),⟨⟨⟨?_,hH⟩,⟨?_,hH⟩⟩,?_⟩,rfl⟩
     ·
      have hK:a*b'∣m':=by
       have:q*(a*b')∣q*m':=by
        have heq:a*(q*b')=q*(a*b'):=by ring
        simpa[heq] using hab
       exact (mul_dvd_mul_iff_left hq.ne_zero).mp this
      exact (dvd_mul_right a b').trans hK
     · exact (mul_dvd_mul_iff_left hq.ne_zero).mp hb
     ·
      have:q*(a*b')∣q*m':=by
       have heq:a*(q*b')=q*(a*b'):=by ring
       simpa[heq] using hab
      exact (mul_dvd_mul_iff_left hq.ne_zero).mp this
    ·
     left;left
     have hY : ¬ q∣a*b:=fun h=>(hq.dvd_mul.mp h).elim hqa hqb;have hX:Nat.Coprime (a*b) q:=(hq.coprime_iff_not_dvd.mpr hY).symm;have hK:a*b∣m':=hX.dvd_of_dvd_mul_left hab;refine ⟨(a,b),⟨⟨⟨(dvd_mul_right a b).trans hK,hH⟩,⟨(dvd_mul_left b a).trans hK,hH⟩⟩,hK⟩,rfl⟩
  ·
   rintro ((⟨p,⟨⟨⟨h1,_⟩,⟨h2,_⟩⟩,h12⟩,hEq⟩ |
    ⟨p,⟨⟨⟨h1,_⟩,⟨h2,_⟩⟩,h12⟩,hEq⟩) |
    ⟨p,⟨⟨⟨h1,_⟩,⟨h2,_⟩⟩,h12⟩,hEq⟩)
   ·
    rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩
    exact ⟨⟨⟨h1.trans (dvd_mul_left m' q),hG⟩,⟨h2.trans (dvd_mul_left m' q),hG⟩⟩,h12.trans (dvd_mul_left m' q)⟩
   ·
    rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩
    refine ⟨⟨⟨mul_dvd_mul_left q h1,hG⟩,⟨h2.trans (dvd_mul_left m' q),hG⟩⟩,?_⟩;rw[mul_assoc];exact mul_dvd_mul_left q h12
   ·
    rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩
    refine ⟨⟨⟨h1.trans (dvd_mul_left m' q),hG⟩,⟨mul_dvd_mul_left q h2,hG⟩⟩,?_⟩;have heq:p.1*(q*p.2)=q*(p.1*p.2):=by ring
    rw[heq];exact mul_dvd_mul_left q h12
 have hW:Disjoint S₀ S₁:=(by rw[disjoint_left];intro x hx0 hx1;rcases mem_image.mp hx0 with ⟨p,hp,rfl⟩;rcases mem_image.mp hx1 with ⟨p',hp',hEq⟩;have h1:q*p'.1=p.1:=congrArg Prod.fst hEq;exact (ho p hp).1 ⟨p'.1,h1.symm⟩);have hO:Disjoint (S₀∪S₁) S₂:=by
  rw[disjoint_left];intro x hx01 hx2;rcases mem_image.mp hx2 with ⟨p',hp',rfl⟩;rcases mem_union.mp hx01 with hx0 | hx1
  ·
   rcases mem_image.mp hx0 with ⟨p,hp,hEq⟩
   have h2:p.2=q*p'.2:=congrArg Prod.snd hEq;exact (ho p hp).2 ⟨p'.2,h2⟩
  ·
   rcases mem_image.mp hx1 with ⟨p,hp,hEq⟩
   have h2:p.2=q*p'.2:=congrArg Prod.snd hEq;exact (ho p hp).2 ⟨p'.2,h2⟩
 rw[hV,sum_union hO,sum_union hW];have hS0:∑ x∈S₀,F x = ∑ p∈q5 m',F (p.1,p.2):=by apply sum_image;intro p₁ _ p₂ _ h;exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
 have hS1:∑ x∈S₁,F x = ∑ p∈q5 m',F (q*p.1,p.2):=(by apply sum_image;intro p₁ _ p₂ _ h;rcases Prod.mk.inj h with ⟨h1,h2⟩;exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq.pos h1) h2);have hS2:∑ x∈S₂,F x = ∑ p∈q5 m',F (p.1,q*p.2):=(by apply sum_image;intro p₁ _ p₂ _ h;rcases Prod.mk.inj h with ⟨h1,h2⟩;exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hq.pos h2));rw[hS0,hS1,hS2,← sum_add_distrib,← sum_add_distrib]
private lemma zw {m:ℕ} (hm:Squarefree m) (hm1:m≠1) :
  ∃ q m':ℕ,q.Prime∧Squarefree m'∧¬ q∣m'∧m=q*m'∧m'< m ∧m.primeFactors=insert q m'.primeFactors∧q∉m'.primeFactors:=by
 have hm0:m≠0:=hm.ne_zero;obtain ⟨q,hq_prime,hq_dvd⟩:=Nat.exists_prime_and_dvd hm1;let m':=m/q;have hG:m=q*m':=(Nat.mul_div_cancel' hq_dvd).symm;have hm':Squarefree m':=hm.squarefree_of_dvd (Nat.div_dvd_of_dvd hq_dvd);have hO:m'≠0:=hm'.ne_zero;have hK : ¬ q∣m':=by
  intro hqd;have hqq:q*q∣m:=by rw[hG];exact mul_dvd_mul_left q hqd
  exact hq_prime.ne_one (Nat.isUnit_iff.mp (hm q hqq))
 have hH:m'< m:=Nat.div_lt_self (nP hm0) hq_prime.one_lt;have hpf:m.primeFactors=insert q m'.primeFactors:=(by rw[hG,Nat.primeFactors_mul hq_prime.ne_zero hO,hq_prime.primeFactors,singleton_union]);have ho:q∉m'.primeFactors:=(by intro hmem;exact hK (Nat.dvd_of_mem_primeFactors hmem));exact ⟨q,m',hq_prime,hm',hK,hG,hH,hpf,ho⟩
lemma zr {m:ℕ} (hm:Squarefree m) :
  (q5 m).card=3^m.primeFactors.card:=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  by_cases hm1:m=1
  ·
   subst hm1
   simp[js]
  ·
   obtain ⟨q,m',hq,hm',hnot,hm_eq,hm'_lt,hpf,hq_not_mem⟩:=
    zw hm hm1
   rw[hm_eq];have ho:=z3 hq hm' hnot (fun _=>(1:ℕ));simp only[sum_const,smul_eq_mul,mul_one] at ho;rw[ho,ih m' hm'_lt hm',← hm_eq,hpf,card_insert_of_notMem hq_not_mem,pow_succ]
lemma zd (θ : ℝ) (m:ℕ):q1 (-θ) m=q1 θ m:=by
 unfold q1;refine prod_congr rfl fun p _=>?_
 rw[neg_mul,cos_neg]
lemma jJ (θ : ℝ) (m:ℕ) :
  |q1 θ m|≤(3:ℝ)^m.primeFactors.card:=by
 unfold q1;rw[abs_prod]
 calc ∏ p∈m.primeFactors,|1+2*cos (θ * log (p:ℝ))|
     ≤ ∏ _p∈m.primeFactors,(3:ℝ):=by
       refine Finset.prod_le_prod (fun _ _=>abs_nonneg _) fun p _=>?_
       have hc:|cos (θ * log (p:ℝ))|≤1:=abs_cos_le_one _
       calc |1+2*cos (θ * log (p:ℝ))|
           ≤ |1| + |2*cos (θ * log (p:ℝ))|:=abs_add_le _ _
         _=1+2*|cos (θ * log (p:ℝ))|:=by rw[abs_one,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
         _≤1+2*1:=by linarith
         _=3:=by norm_num
   _=(3:ℝ)^m.primeFactors.card:=by rw[prod_const]
lemma jI {m:ℕ} (hm:Squarefree m) (θ : ℝ) :
  ∑ p∈q5 m,Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)) =(q1 θ m:ℂ):=by
 induction m using Nat.strong_induction_on with
 | h m ih =>
  by_cases hm1:m=1
  ·
   subst hm1
   simp[js,q1]
  ·
   obtain ⟨q,m',hq,hm',hnot,hm_eq,hm'_lt,hpf,hq_not_mem⟩:=
    zw hm hm1
   have hH:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq.pos
   have hX:=z3 hq hm' hnot
    (fun p=>Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)))
   rw[hm_eq,hX];have hO:∀ p∈q5 m',Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)) +Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/((q*p.1:ℕ):ℝ)):ℂ)) +Complex.exp (Complex.I*(θ : ℂ)*(log (((q*p.2:ℕ):ℝ)/(p.1:ℝ)):ℂ)) =((1+2*cos (θ * log (q:ℝ)):ℝ):ℂ) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)):=by
    intro p hp;obtain ⟨_,hp1,hp2⟩:=qu hm' hp;have ho:(0:ℝ)<(p.1:ℝ):=by exact_mod_cast hp1
    have hG:(0:ℝ)<(p.2:ℝ):=by exact_mod_cast hp2
    have hV:log ((p.2:ℝ)/((q*p.1:ℕ):ℝ)) =log ((p.2:ℝ)/(p.1:ℝ))-log (q:ℝ):=(by push_cast;rw[log_div hG.ne' (mul_pos hH ho).ne',log_mul hH.ne' ho.ne',log_div hG.ne' ho.ne'];ring);have hW:log (((q*p.2:ℕ):ℝ)/(p.1:ℝ)) =log ((p.2:ℝ)/(p.1:ℝ))+log (q:ℝ):=(by push_cast;rw[log_div (mul_pos hH hG).ne' ho.ne',log_mul hH.ne' hG.ne',log_div hG.ne' ho.ne'];ring);rw[hV,hW];have he1:Complex.exp (Complex.I*(θ : ℂ)*((log ((p.2:ℝ)/(p.1:ℝ))-log (q:ℝ):ℝ):ℂ)) =Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)):=by rw[← Complex.exp_add];congr 1;push_cast;ring
    have he2:Complex.exp (Complex.I*(θ : ℂ)*((log ((p.2:ℝ)/(p.1:ℝ))+log (q:ℝ):ℝ):ℂ)) =Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)):=(by rw[← Complex.exp_add];congr 1;push_cast;ring);rw[he1,he2];have hK:(1:ℂ)+Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) +Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) =((1+2*cos (θ * log (q:ℝ)):ℝ):ℂ):=by
     have hc:Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) +Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) =2*Complex.cos ((θ * log (q:ℝ):ℝ):ℂ):=by
      rw[Complex.cos];have h1:((θ * log (q:ℝ):ℝ):ℂ)*Complex.I =Complex.I*((θ * log (q:ℝ):ℝ):ℂ):=by ring
      have h2 : -((θ * log (q:ℝ):ℝ):ℂ)*Complex.I =-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ)):=by ring
      rw[h1,h2];ring
     rw[show (1:ℂ)+Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) +Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) =1+(Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) +Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ)))) by ring,hc,← Complex.ofReal_cos];push_cast;rfl
    calc Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)) +Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)) +Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ)) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ))
        = (1+Complex.exp (-(Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) +Complex.exp (Complex.I*((θ * log (q:ℝ):ℝ):ℂ))) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)):=by ring
      _=((1+2*cos (θ * log (q:ℝ)):ℝ):ℂ) *Complex.exp (Complex.I*(θ : ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ)):=by rw[hK]
   rw[sum_congr rfl hO,← mul_sum,ih m' hm'_lt hm'];unfold q1;rw[← hm_eq,hpf,prod_insert hq_not_mem];push_cast;rfl
lemma jQ {m:ℕ} (hm:Squarefree m) (θ z:ℝ) :
  ∑ p∈q5 m,cos (θ * (z-log ((p.2:ℝ)/(p.1:ℝ)))) =q1 θ m*cos (θ * z):=by
 have h1:=jI hm (-θ);have hG:Complex.exp (Complex.I*(θ : ℂ)*(z:ℂ)) *(∑ p∈q5 m,Complex.exp (Complex.I*((-θ : ℝ):ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ))) =Complex.exp (Complex.I*(θ : ℂ)*(z:ℂ))*(q1 (-θ) m:ℂ):=(by rw[h1]);have hre:=congrArg Complex.re hG;rw[mul_sum,Complex.re_sum] at hre;have hH:∀ p∈q5 m,(Complex.exp (Complex.I*(θ : ℂ)*(z:ℂ)) *Complex.exp (Complex.I*((-θ : ℝ):ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ))).re =cos (θ * (z-log ((p.2:ℝ)/(p.1:ℝ)))):=by
  intro p _;rw[← Complex.exp_add];have ho:Complex.I*(θ : ℂ)*(z:ℂ) +Complex.I*((-θ : ℝ):ℂ)*(log ((p.2:ℝ)/(p.1:ℝ)):ℂ) =((θ * (z-log ((p.2:ℝ)/(p.1:ℝ))):ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[ho,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
 rw[sum_congr rfl hH] at hre;have hK:(Complex.exp (Complex.I*(θ : ℂ)*(z:ℂ))*(q1 (-θ) m:ℂ)).re =q1 θ m*cos (θ * z):=by
  rw[zd];have ho:Complex.I*(θ : ℂ)*(z:ℂ)=((θ * z:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[ho,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
 rw[hK] at hre;exact hre
lemma jN (η : ℝ) (m:ℕ) (z:ℝ):q8 η m (-z)=q8 η m z:=by
 unfold q8;congr 1;refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
 ·
  intro p hp
  rcases mem_filter.mp hp with ⟨hp_mem,hdist⟩
  rcases mem_filter.mp hp_mem with ⟨hprod,hdvd⟩
  rcases mem_product.mp hprod with ⟨h1,h2⟩
  have hm0:m≠0:=(Nat.mem_divisors.mp h1).2;have ho:(0:ℝ)<(p.1:ℝ):=by
   have:p.1≠0:=fun h0=>by
    have h1':=(Nat.mem_divisors.mp h1).1;rw[h0,zero_dvd_iff] at h1';exact hm0 h1'
   exact_mod_cast nP this
  have hG:(0:ℝ)<(p.2:ℝ):=by
   have:p.2≠0:=fun h0=>by
    have h2':=(Nat.mem_divisors.mp h2).1;rw[h0,zero_dvd_iff] at h2';exact hm0 h2'
   exact_mod_cast nP this
  refine mem_filter.mpr ⟨mem_filter.mpr
   ⟨mem_product.mpr ⟨h2,h1⟩,by simpa[mul_comm] using hdvd⟩,?_⟩
  have hH:log ((p.1:ℝ)/(p.2:ℝ))=-log ((p.2:ℝ)/(p.1:ℝ)):=(by rw[log_div ho.ne' hG.ne',log_div hG.ne' ho.ne'];ring);rw[hH];have hK:|-log ((p.2:ℝ)/(p.1:ℝ))-z| =
    |log ((p.2:ℝ)/(p.1:ℝ))-(-z)|:=by
   rw[← abs_neg];congr 1;ring
  rw[hK];exact hdist
 ·
  intro p₁ _ p₂ _ h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
 ·
  intro p hp
  rcases mem_filter.mp hp with ⟨hp_mem,hdist⟩
  rcases mem_filter.mp hp_mem with ⟨hprod,hdvd⟩
  rcases mem_product.mp hprod with ⟨h1,h2⟩
  have hm0:m≠0:=(Nat.mem_divisors.mp h1).2;have ho:(0:ℝ)<(p.1:ℝ):=by
   have:p.1≠0:=fun h0=>by
    have h1':=(Nat.mem_divisors.mp h1).1;rw[h0,zero_dvd_iff] at h1';exact hm0 h1'
   exact_mod_cast nP this
  have hG:(0:ℝ)<(p.2:ℝ):=by
   have:p.2≠0:=fun h0=>by
    have h2':=(Nat.mem_divisors.mp h2).1;rw[h0,zero_dvd_iff] at h2';exact hm0 h2'
   exact_mod_cast nP this
  refine ⟨(p.2,p.1),mem_filter.mpr ⟨mem_filter.mpr
   ⟨mem_product.mpr ⟨h2,h1⟩,by simpa[mul_comm] using hdvd⟩,?_⟩,rfl⟩
  have hH:log ((p.1:ℝ)/(p.2:ℝ))=-log ((p.2:ℝ)/(p.1:ℝ)):=(by rw[log_div ho.ne' hG.ne',log_div hG.ne' ho.ne'];ring);rw[hH];have hK:|-log ((p.2:ℝ)/(p.1:ℝ))-(-z)| =
    |log ((p.2:ℝ)/(p.1:ℝ))-z|:=by
   rw[← abs_neg];congr 1;ring
  rw[hK];exact hdist
noncomputable def qB (η u:ℝ):ℝ:=
 η * ∫ θ : ℝ in (-(1 / η))..(1 / η),(1-|θ| * η)*cos (θ * u)
private lemma zu {f:ℝ→ ℝ} (hf_cont:Continuous f)
  (hf_even:∀ x,f (-x)=f x) (a:ℝ) :
  ∫ x in (-a)..a,f x=2 * ∫ x in (0:ℝ)..a,f x:=by
 rw[← intervalIntegral.integral_add_adjacent_intervals
  (hf_cont.intervalIntegrable (-a) 0) (hf_cont.intervalIntegrable 0 a)]
 have h1:∫ x in (-a)..0,f x = ∫ x in (0:ℝ)..a,f x:=(by have ho:=intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=a) f;simp only[neg_zero] at ho;rw[← ho];exact intervalIntegral.integral_congr fun x _=>hf_even x);linarith
private lemma zo {η : ℝ} (hη : 0< η) (u:ℝ) :
  qB η u=2 * η * ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*cos (θ * u):=by
 unfold qB;have hG:Continuous (fun θ : ℝ=>(1-|θ| * η)*cos (θ * u)):=by fun_prop
 have hH:∀ θ : ℝ,(1-|-θ| * η)*cos ((-θ)*u)=(1-|θ| * η)*cos (θ * u):=(by intro θ;rw[abs_neg,neg_mul,cos_neg])
 rw[zu hG hH (1 / η)];have ho:∫ θ : ℝ in (0:ℝ)..(1 / η),(1-|θ| * η)*cos (θ * u) =∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*cos (θ * u):=by
  refine intervalIntegral.integral_congr fun θ hθ=>?_
  rw[Set.uIcc_of_le (by positivity:(0:ℝ)≤1 / η)] at hθ;rw[abs_of_nonneg hθ.1]
 rw[ho];ring
private lemma zI {η : ℝ} (hη : 0< η) :
  ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)=1/(2 * η):=by
 have ho:∀ θ∈Set.uIcc (0:ℝ) (1 / η),HasDerivAt (fun t:ℝ=>t - η * t^2/2) (1 - θ * η) θ:=by
  intro θ _;have h1:HasDerivAt (fun t:ℝ=>t) 1 θ:=hasDerivAt_id θ;have h2:HasDerivAt (fun t:ℝ=>t^2) (2 * θ ^ (2-1)) θ:=hasDerivAt_pow 2 θ;have h3:HasDerivAt (fun t:ℝ=>η * t^2/2) (η * (2 * θ ^ (2-1))/2) θ:=
   (h2.const_mul η).div_const 2
  have hEq:(1 - η * (2 * θ ^ (2-1))/2:ℝ)=1 - θ * η:=(by simp only[Nat.reduceSub,pow_one];ring);rw[← hEq];exact h1.sub h3
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt ho
  ((continuous_const.sub (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
 have hη0 : η≠0:=hη.ne';field_simp[hη0];ring
lemma v7 {η : ℝ} (hη : 0< η) (u:ℝ):0≤ qB η u:=by
 rw[zo hη u]
 by_cases hu:u=0
 ·
  subst hu
  simp only[mul_zero,cos_zero,mul_one,zI hη];positivity
 ·
  let F:ℝ→ ℝ:=fun θ=>(1 - θ * η)*sin (θ * u)/u - η * cos (θ * u)/u^2
  have ho:∀ θ∈Set.uIcc (0:ℝ) (1 / η),HasDerivAt F ((1 - θ * η)*cos (θ * u)) θ:=by
   intro θ _;have hO:HasDerivAt (fun t:ℝ=>1-t * η) (-η) θ:=by
    have hEq:(0-1 * η : ℝ)=-η:=by ring
    rw[← hEq];exact (hasDerivAt_const θ (1:ℝ)).sub ((hasDerivAt_id θ).mul_const η)
   have htu:HasDerivAt (fun t:ℝ=>t*u) u θ:=(by simpa using (hasDerivAt_id θ).mul_const u);have hV:HasDerivAt (fun t:ℝ=>sin (t*u)) (cos (θ * u)*u) θ:=
    htu.sin
   have hW:HasDerivAt (fun t:ℝ=>cos (t*u)) (-(sin (θ * u)*u)) θ:=(by simpa[neg_mul] using htu.cos);have hG:=(hO.mul hV).div_const u;have hH:=(hW.const_mul η).div_const (u^2);have hEq:(-η * sin (θ * u)+(1 - θ * η)*(cos (θ * u)*u))/u -
     η * -(sin (θ * u)*u)/u^2=(1 - θ * η)*cos (θ * u):=by
    field_simp[hu];ring
   rw[← hEq];exact hG.sub hH
  have hX:IntervalIntegrable (fun θ : ℝ=>(1 - θ * η)*cos (θ * u)) volume 0 (1 / η):=
   (by fun_prop:Continuous fun θ : ℝ=>(1 - θ * η)*cos (θ * u)).intervalIntegrable _ _
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt ho hX];have hY:F (1 / η)-F 0 = η * (1-cos (1 / η * u))/u^2:=by simp only[F,one_div_mul_cancel hη.ne',sub_self,zero_mul,sin_zero,cos_zero,zero_div,sub_zero,mul_one];ring
  rw[hY];have hK:cos (1 / η * u)≤1:=cos_le_one _;have hZ:0≤ η * (1-cos (1 / η * u)):=mul_nonneg hη.le (by linarith);exact mul_nonneg (by positivity) (div_nonneg hZ (sq_nonneg u))
lemma jW {η u:ℝ} (hη : 0< η) (hu:|u|≤ η) :
  (1/2:ℝ)≤ qB η u:=by
 rw[zo hη u];have ho:∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*(1/2:ℝ) ≤ ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*cos (θ * u):=by
  refine intervalIntegral.integral_mono_on (by positivity)
   ((by fun_prop:Continuous fun θ : ℝ=>(1 - θ * η)*(1/2:ℝ)).intervalIntegrable _ _)
   ((by fun_prop:Continuous fun θ : ℝ=>(1 - θ * η)*cos (θ * u)).intervalIntegrable _ _)
   fun θ hθ=>?_
  have h1:0≤1 - θ * η:=(by have : θ * η≤(1 / η) * η:=mR hθ.2 hη.le;rw[one_div_mul_cancel hη.ne'] at this;linarith);have hG:|θ * u|≤π/3:=by
   rw[abs_mul,abs_of_nonneg hθ.1]
   calc θ * |u|≤(1 / η) * η:=mul_le_mul hθ.2 hu (abs_nonneg u) (by positivity)
     _=1:=one_div_mul_cancel hη.ne'
     _≤π/3:=by linarith[pi_gt_three]
  have hH:(1/2:ℝ)≤ cos (θ * u):=by
   rw[← cos_abs (θ * u),← cos_pi_div_three];exact strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _,hG.trans (by linarith[pi_pos])⟩
    ⟨by positivity,by linarith[pi_pos]⟩
    hG
  exact mL hH h1
 have hK:2 * η * ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*(1/2:ℝ)=1/2:=(by rw[intervalIntegral.integral_mul_const,zI hη];have hη0 : η≠0:=hη.ne';field_simp[hη0])
 calc (1/2:ℝ)
     = 2 * η * ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*(1/2:ℝ):=hK.symm
   _≤2 * η * ∫ θ : ℝ in (0:ℝ)..(1 / η),(1 - θ * η)*cos (θ * u):=
       mL ho (by positivity)
lemma zD {m:ℕ} (hm:Squarefree m) {η : ℝ} (hη : 0< η) (z:ℝ) :
  q8 η m z ≤ 2 * η * ∫ θ : ℝ in (-(1 / η))..(1 / η),(1-|θ| * η)*q1 θ m*cos (θ * z):=by
 have h1:q8 η m z ≤ ∑ p∈q5 m,2*qB η (z-log ((p.2:ℝ)/(p.1:ℝ))):=by
  unfold q8;rw[card_eq_sum_ones,Nat.cast_sum];simp only[Nat.cast_one]
  calc ∑ _p∈(q5 m).filter (fun p=>|log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η),(1:ℝ)
      ≤ ∑ p∈(q5 m).filter (fun p=>|log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η),2*qB η (z-log ((p.2:ℝ)/(p.1:ℝ))):=by
        refine sum_le_sum fun p hp=>?_
        have ho:|z-log ((p.2:ℝ)/(p.1:ℝ))|≤ η:=(by rw[abs_sub_comm];exact (mem_filter.mp hp).2);linarith[jW hη ho]
    _≤∑ p∈q5 m,2*qB η (z-log ((p.2:ℝ)/(p.1:ℝ))):=by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro p _ _;exact mul_nonneg (by norm_num) (v7 hη _)
 have h2:∑ p∈q5 m,2*qB η (z-log ((p.2:ℝ)/(p.1:ℝ))) =2 * η * ∫ θ : ℝ in (-(1 / η))..(1 / η),(1-|θ| * η)*q1 θ m*cos (θ * z):=by
  unfold qB;have hG:∑ p∈q5 m,2*(η * ∫ θ : ℝ in (-(1 / η))..(1 / η),(1-|θ| * η)*cos (θ * (z-log ((p.2:ℝ)/(p.1:ℝ))))) =2 * η * ∑ p∈q5 m,∫ θ : ℝ in (-(1 / η))..(1 / η),(1-|θ| * η)*cos (θ * (z-log ((p.2:ℝ)/(p.1:ℝ)))):=by
   rw[mul_sum];refine sum_congr rfl fun p _=>by ring
  rw[hG];congr 1;rw[← intervalIntegral.integral_finsetSum]
  ·
   refine intervalIntegral.integral_congr fun θ _=>?_
   rw[← mul_sum,jQ hm θ z,mul_assoc]
  ·
   intro p _
   exact (by fun_prop:Continuous fun θ : ℝ =>(1-|θ| * η)*cos (θ * (z-log ((p.2:ℝ)/(p.1:ℝ))))).intervalIntegrable _ _
 linarith
private lemma qG {κ : ℝ} (hκ : 0< κ) (u:ℝ) :
  ∫ z:ℝ,exp (-κ * z^2)*cos (u*z) =sqrt (π / κ)*exp (-u^2/(4 * κ)):=by
 have hκre:0<((κ : ℂ)).re:=by simpa using hκ
 have hf:=fourierIntegral_gaussian hκre (u:ℂ);have hG:Integrable (fun z:ℝ =>Complex.exp (Complex.I*(u:ℂ)*(z:ℂ))*Complex.exp (-(κ : ℂ)*(z:ℂ)^2)):=(by have hq:=integrable_cexp_quadratic hκre (Complex.I*(u:ℂ)) 0;refine hq.congr (Filter.Eventually.of_forall fun z=>?_);dsimp only;rw[← Complex.exp_add];congr 1;ring);have hre:=congrArg Complex.re hf;have ho:(∫ z:ℝ,Complex.exp (Complex.I*(u:ℂ)*(z:ℂ)) *Complex.exp (-(κ : ℂ)*(z:ℂ)^2)).re =∫ z:ℝ,(Complex.exp (Complex.I*(u:ℂ)*(z:ℂ)) *Complex.exp (-(κ : ℂ)*(z:ℂ)^2)).re:=(by simpa using (integral_re hG).symm);rw[ho] at hre;have hH:(fun z:ℝ =>(Complex.exp (Complex.I*(u:ℂ)*(z:ℂ)) *Complex.exp (-(κ : ℂ)*(z:ℂ)^2)).re) =fun z:ℝ=>exp (-κ * z^2)*cos (u*z):=by
  ext z;have h1:Complex.exp (Complex.I*(u:ℂ)*(z:ℂ)) =Complex.exp (((u*z:ℝ):ℂ)*Complex.I):=by congr 1;push_cast;ring
  have h2:Complex.exp (-(κ : ℂ)*(z:ℂ)^2)=((exp (-κ * z^2):ℝ):ℂ):=(by rw[Complex.ofReal_exp];congr 1;push_cast;ring);rw[h1,h2,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
 rw[hH] at hre;have hK:(((π : ℂ)/(κ : ℂ))^(1/2:ℂ) *Complex.exp (-(u:ℂ)^2/(4*(κ : ℂ)))).re =sqrt (π / κ)*exp (-u^2/(4 * κ)):=by
  have hO:((π : ℂ)/(κ : ℂ))^(1/2:ℂ)=((sqrt (π / κ):ℝ):ℂ):=by
   rw[sqrt_eq_rpow,← Complex.ofReal_div,
    show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,← Complex.ofReal_cpow (by positivity:(0:ℝ)≤π / κ)]
  have hV:Complex.exp (-(u:ℂ)^2/(4*(κ : ℂ))) =((exp (-u^2/(4 * κ)):ℝ):ℂ):=(by rw[Complex.ofReal_exp];congr 1;push_cast;ring);rw[hO,hV,← Complex.ofReal_mul,Complex.ofReal_re]
 rw[hK] at hre;exact hre
lemma jl {h:ℝ→ ℝ} (hh_cont:Continuous h)
  (hh_even:∀ θ,h (-θ)=h θ) {A R:ℝ} (hA:0< A) (hR:0< R) :
  ∫ z:ℝ in (-R)..R,(∫ θ : ℝ in (-A)..A,h θ * cos (θ * z))^2 ≤ 4 * π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=by
 let _:=hh_even;let κ : ℝ:=1/(2*R^2);have hκ : 0< κ:=by positivity
 let μ : Measure ℝ:=volume.restrict (Set.Ioc (-A) A);have hμ_fin:IsFiniteMeasure μ:=⟨by
  rw[Measure.restrict_apply_univ,volume_Ioc];exact ENNReal.ofReal_lt_top⟩
 have h07 : -A≤ A:=by linarith
 have h08 : -R≤ R:=by linarith
 obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn
  (hh_cont.continuousOn (s:=Set.Icc (-A) A))
 let M₀:ℝ:=max M 1;have hK:0< M₀:=lt_of_lt_of_le zero_lt_one (le_max_right M 1);have hH:∀ θ∈Set.Ioc (-A) A,|h θ|≤ M₀:=fun θ hθ =>le_trans (by simpa[norm_eq_abs] using hM θ ⟨hθ.1.le,hθ.2⟩) (le_max_left M 1);let g:ℝ→ ℝ:=fun z=>∫ θ : ℝ in (-A)..A,h θ * cos (θ * z);have hX:∀ z:ℝ,g z = ∫ θ,h θ * cos (θ * z) ∂μ:=fun z =>intervalIntegral.integral_of_le h07;have h00:Continuous g:=by
  have h0bμ : Continuous (fun z:ℝ=>∫ θ,h θ * cos (θ * z) ∂μ):=by
   refine continuous_of_dominated (bound:=fun _=>M₀) ?_ ?_
    (integrable_const M₀) ?_
   ·
    intro z
    exact (hh_cont.mul (continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
   ·
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw[norm_eq_abs,abs_mul]
    calc |h θ| * |cos (θ * z)|≤ M₀*1:=
          mul_le_mul (hH θ hθ) (abs_cos_le_one _) (abs_nonneg _) hK.le
      _=M₀:=mul_one M₀
   · exact Filter.Eventually.of_forall fun θ =>continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  exact h0bμ.congr fun z=>(hX z).symm
 have hO:∀ z:ℝ,|g z|≤(2*A)*M₀:=by
  intro z;rw[hX z,← norm_eq_abs];have hle : ‖∫ θ,h θ * cos (θ * z) ∂μ‖≤∫ _θ,M₀ ∂μ:=by
   refine norm_integral_le_of_norm_le (integrable_const M₀) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
   rw[norm_eq_abs,abs_mul]
   calc |h θ| * |cos (θ * z)|≤ M₀*1:=
         mul_le_mul (hH θ hθ) (abs_cos_le_one _) (abs_nonneg _) hK.le
     _=M₀:=mul_one M₀
  refine hle.trans ?_
  rw[integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,volume_Ioc,ENNReal.toReal_ofReal (by linarith)];nlinarith
 have hY:∀ z∈Set.Icc (-R) R,(1/2:ℝ)≤ exp (-κ * z^2):=by
  intro z hz;have h0q:z^2≤ R^2:=by nlinarith[hz.1,hz.2]
  have h02:exp (1/2:ℝ)≤2:=by
   have hsq:(exp (1/2:ℝ))^2=exp 1:=(by rw[sq,← exp_add];norm_num);have he1:exp 1<4:=by linarith[exp_one_lt_d9]
   nlinarith[eP (1/2:ℝ)]
  have h12:(1/2:ℝ)≤ exp (-(1/2:ℝ)):=(by rw[exp_neg,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num];exact inv_anti₀ (eP _) (by simpa[one_div] using h02));refine h12.trans (exp_le_exp.mpr ?_);have hκz : κ * z^2≤1/2:=by
   calc κ * z^2≤ κ * R^2:=mL h0q hκ.le
     _=1/2:=by simp only[κ];field_simp[hR.ne']
  linarith
 have h03:Integrable (fun z:ℝ=>exp (-κ * z^2)*(g z)^2):=by
  refine ((integrable_exp_neg_mul_sq hκ).mul_const (((2*A)*M₀)^2)).mono'
   (by fun_prop) (Filter.Eventually.of_forall fun z=>?_)
  rw[norm_eq_abs,abs_of_nonneg (mul_nonneg (eP _).le (sq_nonneg _))];refine mL ?_ (eP _).le;rw[← sq_abs];exact sq_le_sq' (by linarith[abs_nonneg (g z),hO z]) (hO z)
 have h0c:(1/2:ℝ) * ∫ z:ℝ in (-R)..R,(g z)^2 ≤ ∫ z:ℝ,exp (-κ * z^2)*(g z)^2:=by
  rw[← intervalIntegral.integral_const_mul];have h0k:=intervalIntegral.integral_mono_on h08
   ((continuous_const.mul (h00.pow 2)).intervalIntegrable (μ:=volume) (-R) R)
   ((by fun_prop:Continuous fun z:ℝ=>exp (-κ * z^2)*(g z)^2).intervalIntegrable
    (μ:=volume) (-R) R)
   fun z hz=>mR (hY z hz) (sq_nonneg _)
  refine h0k.trans ?_
  rw[intervalIntegral.integral_of_le h08];exact setIntegral_le_integral h03
   (Filter.Eventually.of_forall fun z=>mul_nonneg (eP _).le (sq_nonneg _))
 have hW:∀ᵐ p:ℝ × ℝ ∂((volume:Measure ℝ).prod μ),p.2∈Set.Ioc (-A) A:=by
  have heq:(volume:Measure ℝ).prod μ =((volume:Measure ℝ).prod (volume:Measure ℝ)).restrict (Set.univ×ˢSet.Ioc (-A) A):=by
   calc (volume:Measure ℝ).prod μ
       = ((volume:Measure ℝ).restrict (Set.univ:Set ℝ)).prod
           ((volume:Measure ℝ).restrict (Set.Ioc (-A) A)):=by
         rw[Measure.restrict_univ]
     _=((volume:Measure ℝ).prod (volume:Measure ℝ)).restrict (Set.univ×ˢSet.Ioc (-A) A):=
         Measure.prod_restrict _ _
  rw[heq]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with p hp
  exact hp.2
 have h0d:∫ z:ℝ,exp (-κ * z^2)*(g z)^2 =∫ θ₁,∫ z:ℝ,exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*g z ∂volume ∂μ:=by
  have hrw:(fun z:ℝ=>exp (-κ * z^2)*(g z)^2) =fun z:ℝ=>∫ θ₁,exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*g z ∂μ:=(by ext z;rw[sq (g z),← mul_assoc,hX z,← integral_const_mul];congr 1;ext θ₁;ring);rw[hrw];refine integral_integral_swap ?_
  refine ((integrable_exp_neg_mul_sq hκ).smul_prod
   (integrable_const (M₀*((2*A)*M₀)))).mono' ?_ ?_
  · exact (by fun_prop:Continuous fun p:ℝ × ℝ =>exp (-κ * p.1^2)*(h p.2*cos (p.2*p.1))*g p.1).aestronglyMeasurable
  ·
   filter_upwards [hW] with p hp
   rcases p with ⟨z,θ₁⟩
   simp only[Function.uncurry_apply_pair,smul_eq_mul,norm_eq_abs,abs_mul,abs_of_pos (eP _)];have h1:|h θ₁| * |cos (θ₁*z)|≤ M₀:=by
    calc |h θ₁| * |cos (θ₁*z)|≤ M₀*1:=
          mul_le_mul (hH θ₁ hp) (abs_cos_le_one _) (abs_nonneg _) hK.le
      _=M₀:=mul_one M₀
   have h2:|h θ₁| * |cos (θ₁*z)| * |g z|≤ M₀*((2*A)*M₀):=
    mul_le_mul h1 (hO z) (abs_nonneg _) hK.le
   rw[mul_assoc];exact mL h2 (eP _).le
 let K:ℝ→ ℝ→ ℝ:=fun θ₁ θ₂ =>(sqrt (π / κ)/2) *(exp (-(θ₁ - θ₂)^2/(4 * κ))+exp (-(θ₁ + θ₂)^2/(4 * κ)));have h04:∀ θ₁ θ₂:ℝ,∫ z:ℝ,exp (-κ * z^2)*(cos (θ₁*z)*cos (θ₂*z))=K θ₁ θ₂:=by
  intro θ₁ θ₂;have h0l:∀ z:ℝ,exp (-κ * z^2)*(cos (θ₁*z)*cos (θ₂*z)) =(1/2:ℝ)*(exp (-κ * z^2)*cos ((θ₁ - θ₂)*z) +exp (-κ * z^2)*cos ((θ₁ + θ₂)*z)):=by
   intro z;have h0e:=cos_sub (θ₁*z) (θ₂*z);have h0f:=cos_add (θ₁*z) (θ₂*z);have h1:(θ₁ - θ₂)*z = θ₁*z - θ₂*z:=by ring
   have h2:(θ₁ + θ₂)*z = θ₁*z + θ₂*z:=by ring
   have h05:cos (θ₁*z)*cos (θ₂*z) =(1/2:ℝ)*(cos ((θ₁ - θ₂)*z)+cos ((θ₁ + θ₂)*z)):=(by rw[h1,h2,h0e,h0f];ring);rw[h05];ring
  simp_rw[h0l];rw[integral_const_mul,integral_add]
  ·
   rw[qG hκ (θ₁ - θ₂),qG hκ (θ₁ + θ₂)]
   simp only[K];ring
  ·
   refine (integrable_exp_neg_mul_sq hκ).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z=>?_)
   rw[norm_eq_abs,abs_mul,abs_of_pos (eP _)];exact mul_le_of_le_one_right (eP _).le (abs_cos_le_one _)
  ·
   refine (integrable_exp_neg_mul_sq hκ).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z=>?_)
   rw[norm_eq_abs,abs_mul,abs_of_pos (eP _)];exact mul_le_of_le_one_right (eP _).le (abs_cos_le_one _)
 have h0g:∀ θ₁:ℝ,∫ z:ℝ,exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*g z =∫ θ₂,h θ₁*h θ₂*K θ₁ θ₂ ∂μ:=by
  intro θ₁;have hrw:(fun z:ℝ=>exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*g z) =fun z:ℝ=>∫ θ₂,exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*(h θ₂*cos (θ₂*z)) ∂μ:=by ext z;rw[hX z,← integral_const_mul]
  rw[hrw];rw[integral_integral_swap]
  ·
   refine integral_congr_ae (Filter.Eventually.of_forall fun θ₂=>?_)
   dsimp only;have h0r:(fun z:ℝ =>exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*(h θ₂*cos (θ₂*z))) =fun z:ℝ=>(h θ₁*h θ₂) *(exp (-κ * z^2)*(cos (θ₁*z)*cos (θ₂*z))):=by ext z;ring
   rw[h0r,integral_const_mul,h04 θ₁ θ₂]
  ·
   refine ((integrable_exp_neg_mul_sq hκ).smul_prod
    (integrable_const (|h θ₁| * M₀))).mono' ?_ ?_
   · exact (by fun_prop:Continuous fun p:ℝ × ℝ =>exp (-κ * p.1^2)*(h θ₁*cos (θ₁*p.1)) *(h p.2*cos (p.2*p.1))).aestronglyMeasurable
   ·
    filter_upwards [hW] with p hp
    rcases p with ⟨z,θ₂⟩
    simp only[Function.uncurry_apply_pair,smul_eq_mul,norm_eq_abs,abs_mul,abs_of_pos (eP _)];have h1:|h θ₁| * |cos (θ₁*z)|≤|h θ₁|:=
     mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have h2:|h θ₂| * |cos (θ₂*z)|≤ M₀:=
     (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hH θ₂ hp)
    have h3:(|h θ₁| * |cos (θ₁*z)|)*(|h θ₂| * |cos (θ₂*z)|) ≤
      |h θ₁| * M₀:=mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
    rw[mul_assoc];exact mL h3 (eP _).le
 have hZ:∀ θ₁ θ₂,0≤ K θ₁ θ₂:=fun θ₁ θ₂=>by
  simp only[K];positivity
 have h06:∀ θ₁ θ₂,K θ₁ θ₂=K θ₂ θ₁:=fun θ₁ θ₂=>by
  simp only[K];have h1:(θ₁ - θ₂)^2=(θ₂ - θ₁)^2:=by ring
  have h2:(θ₁ + θ₂)^2=(θ₂ + θ₁)^2:=by ring
  rw[h1,h2]
 have h0h:∀ θ₁:ℝ,∫ θ₂,K θ₁ θ₂ ∂μ≤2 * π:=by
  intro θ₁;have h4κ : 0<1/(4 * κ):=by positivity
  have h09:Integrable (fun θ₂:ℝ=>exp (-(θ₁ - θ₂)^2/(4 * κ))):=(by have h0e:=(integrable_exp_neg_mul_sq h4κ).comp_sub_left θ₁;refine h0e.congr (Filter.Eventually.of_forall fun θ₂=>?_);dsimp only;congr 1;ring);have h0a:Integrable (fun θ₂:ℝ=>exp (-(θ₁ + θ₂)^2/(4 * κ))):=(by have h0f:=(integrable_exp_neg_mul_sq h4κ).comp_add_left θ₁;refine h0f.congr (Filter.Eventually.of_forall fun θ₂=>?_);dsimp only;congr 1;ring);have h0s:∫ θ₂,exp (-(θ₁ - θ₂)^2/(4 * κ)) ∂μ≤ sqrt (4 * π * κ):=by
   refine (setIntegral_le_integral h09
    (Filter.Eventually.of_forall fun _=>(eP _).le)).trans_eq ?_
   have hrw:(fun θ₂:ℝ=>exp (-(θ₁ - θ₂)^2/(4 * κ))) =fun θ₂:ℝ=>exp (-(1/(4 * κ))*(θ₁ - θ₂)^2):=(by ext θ₂;congr 1;ring);rw[hrw,integral_sub_left_eq_self
    (fun u:ℝ=>exp (-(1/(4 * κ))*u^2)) volume θ₁,integral_gaussian (1/(4 * κ))]
   congr 1;field_simp[hκ.ne']
  have h0t:∫ θ₂,exp (-(θ₁ + θ₂)^2/(4 * κ)) ∂μ≤ sqrt (4 * π * κ):=by
   refine (setIntegral_le_integral h0a
    (Filter.Eventually.of_forall fun _=>(eP _).le)).trans_eq ?_
   have hrw:(fun θ₂:ℝ=>exp (-(θ₁ + θ₂)^2/(4 * κ))) =fun θ₂:ℝ=>exp (-(1/(4 * κ))*(θ₁ + θ₂)^2):=(by ext θ₂;congr 1;ring);rw[hrw,integral_add_left_eq_self
    (fun u:ℝ=>exp (-(1/(4 * κ))*u^2)) θ₁,integral_gaussian (1/(4 * κ))]
   congr 1;field_simp[hκ.ne']
  simp only[K];rw[integral_const_mul,integral_add h09.integrableOn h0a.integrableOn]
  calc (sqrt (π / κ)/2) *((∫ θ₂,exp (-(θ₁ - θ₂)^2/(4 * κ)) ∂μ) +∫ θ₂,exp (-(θ₁ + θ₂)^2/(4 * κ)) ∂μ)
      ≤ (sqrt (π / κ)/2) *(sqrt (4 * π * κ)+sqrt (4 * π * κ)):=by refine mL (add_le_add h0s h0t) (by positivity)
    _=sqrt (π / κ)*sqrt (4 * π * κ):=by ring
    _=sqrt ((π / κ)*(4 * π * κ)):=
        (sqrt_mul (by positivity) _).symm
    _=sqrt ((2 * π)^2):=by congr 1;field_simp[hκ.ne'];ring
    _=2 * π:=sqrt_sq (by positivity)
 have h0p:Continuous (Function.uncurry K):=by
  unfold Function.uncurry K
  fun_prop
 have hV:∀ (F:ℝ→ ℝ→ ℝ),Continuous (Function.uncurry F) → Integrable (Function.uncurry F) (μ.prod μ):=by
  intro F hF;have h0m:IsCompact (Set.Icc (-A) A×ˢSet.Icc (-A) A):=isCompact_Icc.prod isCompact_Icc;obtain ⟨C,hC⟩:=h0m.exists_bound_of_continuousOn hF.continuousOn;refine (integrable_const (max C 0)).mono' hF.aestronglyMeasurable ?_
  have heq : μ.prod μ = (volume.prod volume).restrict (Set.Ioc (-A) A×ˢSet.Ioc (-A) A):=(by simp only[μ,Measure.prod_restrict]);rw[heq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact (hC p ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩).trans (le_max_left C 0)
 have hG:∀ (F:ℝ→ ℝ→ ℝ),Continuous (Function.uncurry F) → ∀ θ₁,Integrable (F θ₁) μ:=fun F hF θ₁ =>((hF.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
   Set.Ioc_subset_Icc_self
 have ho:∀ (F:ℝ→ ℝ→ ℝ),Continuous (Function.uncurry F) → Integrable (fun θ₁=>∫ θ₂,F θ₁ θ₂ ∂μ) μ:=fun F hF =>(hV F hF).integral_prod_left;have h0i:∫ θ₁,∫ θ₂,h θ₁*h θ₂*K θ₁ θ₂ ∂μ ∂μ ≤ 2 * π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=by
  have hF1:Continuous (Function.uncurry fun θ₁ θ₂=>h θ₁*h θ₂*K θ₁ θ₂):=(by unfold Function.uncurry K;fun_prop);have hF2:Continuous (Function.uncurry fun θ₁ θ₂=>(h θ₁)^2/2*K θ₁ θ₂):=(by unfold Function.uncurry K;fun_prop);have hF3:Continuous (Function.uncurry fun θ₁ θ₂=>(h θ₂)^2/2*K θ₁ θ₂):=(by unfold Function.uncurry K;fun_prop);have h0n:Continuous (Function.uncurry fun θ₁ θ₂ =>(h θ₁)^2/2*K θ₁ θ₂+(h θ₂)^2/2*K θ₁ θ₂):=hF2.add hF3;have hpt:∫ θ₁,∫ θ₂,h θ₁*h θ₂*K θ₁ θ₂ ∂μ ∂μ ≤ ∫ θ₁,∫ θ₂,((h θ₁)^2/2*K θ₁ θ₂+(h θ₂)^2/2*K θ₁ θ₂) ∂μ ∂μ:=by
   refine integral_mono (ho _ hF1) (ho _ h0n) fun θ₁=>?_
   refine integral_mono (hG _ hF1 θ₁) (hG _ h0n θ₁) fun θ₂=>?_
   have hab:h θ₁*h θ₂≤(h θ₁)^2/2+(h θ₂)^2/2:=(by nlinarith[sq_nonneg (h θ₁-h θ₂)]);nlinarith[hZ θ₁ θ₂]
  have h0u:∫ θ₁,∫ θ₂,((h θ₁)^2/2*K θ₁ θ₂+(h θ₂)^2/2*K θ₁ θ₂) ∂μ ∂μ =(∫ θ₁,∫ θ₂,(h θ₁)^2/2*K θ₁ θ₂ ∂μ ∂μ) +(∫ θ₁,∫ θ₂,(h θ₂)^2/2*K θ₁ θ₂ ∂μ ∂μ):=(by simp_rw[integral_add (hG _ hF2 _) (hG _ hF3 _)];exact integral_add (ho _ hF2) (ho _ hF3));have h0o:∫ θ₁,∫ θ₂,(h θ₂)^2/2*K θ₁ θ₂ ∂μ ∂μ =∫ θ₁,∫ θ₂,(h θ₁)^2/2*K θ₁ θ₂ ∂μ ∂μ:=(by rw[integral_integral_swap (hV _ hF3)];refine integral_congr_ae (Filter.Eventually.of_forall fun θ₂=>?_);refine integral_congr_ae (Filter.Eventually.of_forall fun θ₁=>?_);dsimp only;rw[h06]);have h0j:∫ θ₁,∫ θ₂,(h θ₁)^2/2*K θ₁ θ₂ ∂μ ∂μ ≤ π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=by
   simp_rw[integral_const_mul]
   calc ∫ θ₁,(h θ₁)^2/2 * ∫ θ₂,K θ₁ θ₂ ∂μ ∂μ
       ≤ ∫ θ₁,(h θ₁)^2/2*(2 * π) ∂μ:=by
         refine integral_mono ?_ ?_ fun θ₁ =>mL (h0h θ₁) (by positivity)
         ·
           have:=ho _ hF2
           simpa only [integral_const_mul] using this
         ·
           exact (((hh_cont.pow 2).div_const 2).mul continuous_const).integrableOn_Icc.mono_set
             Set.Ioc_subset_Icc_self
     _ = π * ∫ θ₁,(h θ₁)^2 ∂μ:=by
         have hrw:(fun θ₁=>(h θ₁)^2/2*(2 * π)) =fun θ₁=>π*(h θ₁)^2:=by ext θ₁;ring
         rw[hrw,integral_const_mul]
     _ = π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=by rw[intervalIntegral.integral_of_le h07]
  linarith
 have h0v:(1/2:ℝ) * ∫ z:ℝ in (-R)..R,(g z)^2 ≤ 2 * π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=by
  calc (1/2:ℝ) * ∫ z:ℝ in (-R)..R,(g z)^2
      ≤ ∫ z:ℝ,exp (-κ * z^2)*(g z)^2:=h0c
    _ = ∫ θ₁,∫ z:ℝ,exp (-κ * z^2)*(h θ₁*cos (θ₁*z))*g z ∂volume ∂μ:=
        h0d
    _ = ∫ θ₁,∫ θ₂,h θ₁*h θ₂*K θ₁ θ₂ ∂μ ∂μ:=by refine integral_congr_ae (Filter.Eventually.of_forall h0g)
    _≤2 * π * ∫ θ : ℝ in (-A)..A,(h θ)^2:=h0i
 linarith
private lemma qY (η : ℝ) (m:ℕ) (z:ℝ) :
  q8 η m z =∑ p∈q5 m,(Set.Icc (log ((p.2:ℝ)/(p.1:ℝ)) - η)
     (log ((p.2:ℝ)/(p.1:ℝ)) + η)).indicator (fun _=>(1:ℝ)) z:=by
 unfold q8;rw[card_eq_sum_ones,Nat.cast_sum,sum_filter];refine sum_congr rfl fun p _=>?_
 simp only[Nat.cast_one,Set.indicator_apply,Set.mem_Icc];have ho:|log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η ↔
   log ((p.2:ℝ)/(p.1:ℝ)) - η≤ z∧z≤ log ((p.2:ℝ)/(p.1:ℝ)) + η:=by
  rw[abs_le];constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
 by_cases h:|log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η
 · rw[if_pos h,if_pos (ho.mp h)]
 · rw[if_neg h,if_neg (fun h'=>h (ho.mpr h'))]
private lemma zs (η : ℝ) (m:ℕ):Measurable (q8 η m):=by
 have heq:q8 η m=fun z =>∑ p∈q5 m,(Set.Icc (log ((p.2:ℝ)/(p.1:ℝ)) - η)
     (log ((p.2:ℝ)/(p.1:ℝ)) + η)).indicator (fun _=>(1:ℝ)) z:=by
  ext z;exact qY η m z
 rw[heq];exact measurable_sum _ fun p _=>measurable_const.indicator measurableSet_Icc
private lemma qn {f:ℝ→ ℝ} {C a b:ℝ}
  (hf:AEStronglyMeasurable f volume) (hb:∀ z,|f z|≤ C) :
  IntervalIntegrable f volume a b:=by
 constructor <;>
  exact (integrableOn_const (C:=C) (hs:=measure_Ioc_lt_top.ne)).mono' hf.restrict
   (Filter.Eventually.of_forall fun z=>by simpa[norm_eq_abs] using hb z)
private lemma zH (η : ℝ) (m:ℕ) (a b:ℝ) :
  IntervalIntegrable (q8 η m) volume a b:=by
 refine qn (zs η m).aestronglyMeasurable
  (C:=((q5 m).card:ℝ)) fun z=>?_
 rw[abs_of_nonneg (by unfold q8;positivity)];unfold q8;exact_mod_cast card_le_card (filter_subset _ _)
private lemma qE (η : ℝ) (m:ℕ) (a b:ℝ) :
  IntervalIntegrable (fun z=>(q8 η m z)^2) volume a b:=by
 refine qn ((zs η m).pow_const 2).aestronglyMeasurable
  (C:=(((q5 m).card:ℝ))^2) fun z=>?_
 rw[abs_of_nonneg (sq_nonneg _)];have hle:q8 η m z≤((q5 m).card:ℝ):=by unfold q8;exact_mod_cast card_le_card (filter_subset _ _)
 have hnn:0≤ q8 η m z:=by unfold q8;positivity
 exact sq_le_sq' (by linarith) hle
lemma vl {m:ℕ} (hm:Squarefree m) {η R:ℝ} (hη : 0< η) (hR:0< R) :
  ∫ z:ℝ in (-R)..R,(q8 η m z)^2 ≤ 16 * π * η ^ 2 * ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2:=by
 let h:ℝ→ ℝ:=fun θ=>(1-|θ| * η)*q1 θ m
 have ho:Continuous h:=by
  unfold h q1
  fun_prop
 have hG:∀ θ : ℝ,h (-θ)=h θ:=fun θ=>by
  simp only[h,abs_neg,zd]
 have hA:0<1 / η:=by positivity
 let g:ℝ→ ℝ:=fun z=>∫ θ : ℝ in (-(1 / η))..(1 / η),h θ * cos (θ * z);have hH:Continuous g:=by
  let μ:=volume.restrict (Set.Ioc (-(1 / η)) (1 / η))
  have:IsFiniteMeasure μ:=⟨by
   rw[Measure.restrict_apply_univ,volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn
   (ho.continuousOn (s:=Set.Icc (-(1 / η)) (1 / η)))
  have hKμ : Continuous (fun z:ℝ=>∫ θ,h θ * cos (θ * z) ∂μ):=by
   refine continuous_of_dominated (bound:=fun _=>max M 1) ?_ ?_
    (integrable_const _) ?_
   ·
    intro z
    exact (ho.mul (continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
   ·
    intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw[norm_eq_abs,abs_mul];have h1:|h θ|≤ max M 1:=
     le_trans (by simpa[norm_eq_abs] using hM θ ⟨hθ.1.le,hθ.2⟩) (le_max_left M 1)
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h1
   · exact Filter.Eventually.of_forall fun θ =>continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  exact hKμ.congr fun z=>(intervalIntegral.integral_of_le (by linarith : -(1 / η)≤1 / η)).symm
 have h1:∫ z:ℝ in (-R)..R,(q8 η m z)^2 ≤ 4 * η ^ 2 * ∫ z:ℝ in (-R)..R,(g z)^2:=by
  rw[← intervalIntegral.integral_const_mul];refine intervalIntegral.integral_mono_on (by linarith)
   (qE η m (-R) R)
   ((continuous_const.mul (hH.pow 2)).intervalIntegrable _ _)
   fun z _=>?_
  have hcc:=zD hm hη z;have hnn:0≤ q8 η m z:=by unfold q8;positivity
  have hsq:(q8 η m z)^2≤(2 * η * g z)^2:=(by exact sq_le_sq' (by linarith) hcc);linarith
 have h2:=jl ho hG hA hR;have h3:∫ θ : ℝ in (-(1 / η))..(1 / η),(h θ)^2 ≤ ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2:=by
  refine intervalIntegral.integral_mono_on (by linarith)
   ((ho.pow 2).intervalIntegrable _ _)
   ((by unfold q1;fun_prop:Continuous fun θ=>(q1 θ m)^2).intervalIntegrable _ _)
   fun θ hθ=>?_
  simp only[h,mul_pow];have hO:|θ|≤1 / η:=abs_le.mpr hθ;have h01:0≤1-|θ| * η∧1-|θ| * η≤1:=by
   have hV:|θ| * η≤1:=by
    calc |θ| * η≤(1 / η) * η:=mR hO hη.le
      _=1:=one_div_mul_cancel hη.ne'
   exact ⟨by linarith,by nlinarith[abs_nonneg θ]⟩
  have hW:(1-|θ| * η)^2≤1:=by nlinarith
  nlinarith[sq_nonneg (q1 θ m)]
 calc ∫ z:ℝ in (-R)..R,(q8 η m z)^2
     ≤ 4 * η ^ 2 * ∫ z:ℝ in (-R)..R,(g z)^2:=h1
   _≤4 * η ^ 2*(4 * π * ∫ θ : ℝ in (-(1 / η))..(1 / η),(h θ)^2):=
       mL h2 (by positivity)
   _≤4 * η ^ 2*(4 * π * ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2):=
       mL (mL h3 (by positivity)) (by positivity)
   _=16 * π * η ^ 2 * ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2:=by ring
private lemma zk {l₁ l₂:List ℝ}
  (h₁:l₁.Pairwise (· < ·)) (h₂:l₂.Pairwise (· < ·))
  (hmem:∀ x,x∈l₁↔x∈l₂):l₁=l₂:=by
 induction l₁ generalizing l₂ with
 | nil =>
  cases l₂ with
  | nil=>rfl
  | cons b t₂ =>
   have:b∈([]:List ℝ):=(hmem b).mpr List.mem_cons_self
   simp at this
 | cons a t₁ ih =>
  cases l₂ with
  | nil =>
   have:a∈([]:List ℝ):=(hmem a).mp List.mem_cons_self
   simp at this
  | cons b t₂ =>
   rcases List.pairwise_cons.mp h₁ with ⟨ha_lt,ht₁⟩
   rcases List.pairwise_cons.mp h₂ with ⟨hb_lt,ht₂⟩
   have hab:a=b:=by
    have hG:a∈b :: t₂:=(hmem a).mp List.mem_cons_self;have hH:b∈a :: t₁:=(hmem b).mpr List.mem_cons_self;rcases List.mem_cons.mp hG with rfl | ha_t₂
    · rfl
    ·
     rcases List.mem_cons.mp hH with rfl | hb_t₁
     · rfl
     ·
      exfalso
      linarith[hb_lt a ha_t₂,ha_lt b hb_t₁]
   subst hab;congr 1;apply ih ht₁ ht₂;intro x;have hK:x∈t₁→ x≠a:=fun hx hxa=>by
    subst hxa;exact (lt_irrefl x) (ha_lt x hx)
   have ho:x∈t₂→ x≠a:=fun hx hxa=>by
    subst hxa;exact (lt_irrefl x) (hb_lt x hx)
   constructor
   ·
    intro hx
    have:=(hmem x).mp (List.mem_cons_of_mem a hx)
    rcases List.mem_cons.mp this with rfl | hxt₂
    · exact absurd rfl (hK hx)
    · exact hxt₂
   ·
    intro hx
    have:=(hmem x).mpr (List.mem_cons_of_mem a hx)
    rcases List.mem_cons.mp this with rfl | hxt₁
    · exact absurd rfl (ho hx)
    · exact hxt₁
private lemma j9 (a b:ℝ) :
  ∀ᵐ z:ℝ ∂volume.restrict (Set.Ioc a b),z∈Set.Ioo a b:=by
 rw[ae_restrict_iff' measurableSet_Ioc];refine measure_mono_null (t:=({b} : Set ℝ)) ?_ volume_singleton;intro z hz;simp only[Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_Ioc,Set.mem_Ioo] at hz
 by_contra hne
 exact hz fun ⟨h1,h2⟩=>⟨h1,lt_of_le_of_ne h2 hne⟩
private lemma zc {a b c d:ℝ}
  (hac:a≤ c) (hcd:c≤ d) (hdb:d≤ b) :
  ∫ z:ℝ in a..b,(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=d-c:=by
 have ho:∀ x y:ℝ,IntervalIntegrable ((Set.Icc c d).indicator (fun _=>(1:ℝ))) volume x y:=by
  intro x y;refine qn
   (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (C:=1) fun z=>?_
  by_cases hz:z∈Set.Icc c d <;> simp[hz]
 rw[← intervalIntegral.integral_add_adjacent_intervals (ho a c) (ho c b),← intervalIntegral.integral_add_adjacent_intervals (ho c d) (ho d b)];have h1:∫ z:ℝ in a..c,(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=0:=by
  rw[intervalIntegral.integral_of_le hac];have hae:∀ᵐ z:ℝ ∂volume.restrict (Set.Ioc a c),(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=0:=by
   filter_upwards [j9 a c] with z hz
   exact Set.indicator_of_notMem (fun h=>not_lt_of_ge h.1 hz.2) _
  rw[integral_congr_ae hae,integral_zero]
 have h2:∫ z:ℝ in c..d,(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=d-c:=by
  have hG:∫ z:ℝ in c..d,(Set.Icc c d).indicator (fun _=>(1:ℝ)) z =∫ _z:ℝ in c..d,(1:ℝ):=by
   refine intervalIntegral.integral_congr fun z hz=>?_
   rw[Set.uIcc_of_le hcd] at hz;exact Set.indicator_of_mem hz _
  rw[hG,intervalIntegral.integral_const,smul_eq_mul,mul_one]
 have h3:∫ z:ℝ in d..b,(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=0:=by
  rw[intervalIntegral.integral_of_le hdb];have hae:∀ᵐ z:ℝ ∂volume.restrict (Set.Ioc d b),(Set.Icc c d).indicator (fun _=>(1:ℝ)) z=0:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
   exact Set.indicator_of_notMem (fun h=>not_lt_of_ge h.2 hz.1) _
  rw[integral_congr_ae hae,integral_zero]
 linarith
private lemma vm {m:ℕ} (hm:Squarefree m) {η : ℝ} (hη_pos:0< η) :
  let R:ℝ:=log (m:ℝ) + η
  ∃ (r:ℕ) (pt:ℕ→ ℝ),1≤ r ∧r≤2*3^m.primeFactors.card+2 ∧pt 0=-R ∧pt r=R ∧(∀ i j:ℕ,i< j→ j≤ r→ pt i< pt j) ∧(∀ k≤ r,pt (r-k)=-pt k) ∧(∀ j< r,0≤ pt j∨pt (j+1)≤0) ∧(∀ p∈q5 m,-log (m:ℝ)≤ log ((p.2:ℝ)/(p.1:ℝ)) ∧log ((p.2:ℝ)/(p.1:ℝ))≤ log (m:ℝ)) ∧(∀ j< r,(∀ z∈Set.Ioo (pt j) (pt (j+1)),q8 η m z=q8 η m ((pt j+pt (j+1))/2)) ∧(∀ z∈Set.Icc (pt j) (pt (j+1)),q8 η m ((pt j+pt (j+1))/2)≤ q8 η m z)):=by
 intro R;have h00:1≤ m:=nP hm.ne_zero;have h0o:0≤ log (m:ℝ):=log_nonneg (by exact_mod_cast h00);have h14:0< R:=by linarith
 have hY:∀ p∈q5 m,-log (m:ℝ)≤ log ((p.2:ℝ)/(p.1:ℝ)) ∧log ((p.2:ℝ)/(p.1:ℝ))≤ log (m:ℝ):=by
  intro p hp;obtain ⟨_,hp1,hp2⟩:=qu hm hp;rcases mem_filter.mp hp with ⟨hprod,_⟩;rcases mem_product.mp hprod with ⟨h1,h2⟩;have h0g:p.1≤ m:=Nat.le_of_dvd h00 (Nat.mem_divisors.mp h1).1;have h0h:p.2≤ m:=Nat.le_of_dvd h00 (Nat.mem_divisors.mp h2).1;have hG:(0:ℝ)<(p.1:ℝ):=by exact_mod_cast hp1
  have hH:(0:ℝ)<(p.2:ℝ):=by exact_mod_cast hp2
  have h0p:0≤ log (p.1:ℝ):=log_nonneg (by exact_mod_cast hp1);have h0q:0≤ log (p.2:ℝ):=log_nonneg (by exact_mod_cast hp2);have h0r:log (p.1:ℝ)≤ log (m:ℝ):=
   lL hG (by exact_mod_cast h0g)
  have h0s:log (p.2:ℝ)≤ log (m:ℝ):=
   lL hH (by exact_mod_cast h0h)
  rw[log_div hH.ne' hG.ne'];exact ⟨by linarith,by linarith⟩
 let pts:Finset ℝ:=
  ({-R,0,R} : Finset ℝ) ∪
  (q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) - η) ∪
  (q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) + η)
 have h0m:pts.card≤2*3^m.primeFactors.card+3:=by
  have h1:({-R,0,R} : Finset ℝ).card≤3:=by
   calc ({-R,0,R} : Finset ℝ).card
       ≤ ({0,R} : Finset ℝ).card+1:=card_insert_le _ _
     _≤({R} : Finset ℝ).card+1+1:=by linarith[card_insert_le (0:ℝ) {R}]
     _=3:=by simp
  have h2:((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) - η)).card ≤ 3^m.primeFactors.card:=
   (card_image_le).trans_eq (zr hm)
  have h3:((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) + η)).card ≤ 3^m.primeFactors.card:=
   (card_image_le).trans_eq (zr hm)
  calc pts.card
      ≤ ({-R,0,R}∪(q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) - η)).card +((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) + η)).card:=
        card_union_le _ _
    _≤({-R,0,R} : Finset ℝ).card +((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) - η)).card +((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) + η)).card:=by
        linarith[card_union_le ({-R,0,R} : Finset ℝ)
          ((q5 m).image (fun p=>log ((p.2:ℝ)/(p.1:ℝ)) - η))]
    _≤2*3^m.primeFactors.card+3:=by omega
 have h02 : -R∈pts:=by simp[pts]
 have h03:(0:ℝ)∈pts:=by simp[pts]
 have h0i:R∈pts:=by simp[pts]
 have hX:∀ x∈pts,-R≤ x∧x≤ R:=by
  intro x hx;simp only[pts,mem_union,mem_insert,mem_singleton,mem_image] at hx;rcases hx with ((rfl | rfl | rfl) | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩
  · exact ⟨le_rfl,by linarith⟩
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨by linarith,le_rfl⟩
  ·
   obtain ⟨hl,hu⟩:=hY p hp
   exact ⟨by linarith,by linarith⟩
  ·
   obtain ⟨hl,hu⟩:=hY p hp
   exact ⟨by linarith,by linarith⟩
 have hZ:∀ x∈pts,-x∈pts:=by
  intro x hx;simp only[pts,mem_union,mem_insert,mem_singleton,mem_image] at hx ⊢;rcases hx with ((rfl | rfl | rfl) | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩
  · left;left;right;right;ring
  · left;left;right;left;ring
  · left;left;left;rfl
  ·
   obtain ⟨_,hp1,hp2⟩:=qu hm hp
   have hG:(0:ℝ)<(p.1:ℝ):=by exact_mod_cast hp1
   have hH:(0:ℝ)<(p.2:ℝ):=by exact_mod_cast hp2
   have hV:(p.2,p.1)∈q5 m:=by
    rcases mem_filter.mp hp with ⟨hprod,hdvd⟩
    rcases mem_product.mp hprod with ⟨h1,h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,by simpa[mul_comm] using hdvd⟩
   right
   refine ⟨(p.2,p.1),hV,?_⟩;rw[log_div hG.ne' hH.ne',log_div hH.ne' hG.ne'];ring
  ·
   obtain ⟨_,hp1,hp2⟩:=qu hm hp
   have hG:(0:ℝ)<(p.1:ℝ):=by exact_mod_cast hp1
   have hH:(0:ℝ)<(p.2:ℝ):=by exact_mod_cast hp2
   have hV:(p.2,p.1)∈q5 m:=by
    rcases mem_filter.mp hp with ⟨hprod,hdvd⟩
    rcases mem_product.mp hprod with ⟨h1,h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,by simpa[mul_comm] using hdvd⟩
   left;right
   refine ⟨(p.2,p.1),hV,?_⟩;rw[log_div hG.ne' hH.ne',log_div hH.ne' hG.ne'];ring
 let L:List ℝ:=pts.sort (·≤ ·);have h0j:L.length=pts.card:=length_sort _;have hW:∀ x:ℝ,x∈L↔x∈pts:=fun x=>mem_sort _;have h04:L.Nodup:=sort_nodup _ _;have h0e:L.Pairwise (·≤ ·):=pairwise_sort _ _;have h05:L.Pairwise (· < ·):=by
  rw[List.pairwise_iff_getElem] at h0e ⊢;intro i j hi hj hij;have hle:=h0e i j hi hj hij;have hne:L[i]≠L[j]:=by
   intro heq;have hnd:=(List.nodup_iff_injective_getElem.mp h04)
   have:(⟨i,hi⟩ : Fin L.length)=⟨j,hj⟩:=hnd heq
   exact (Nat.ne_of_lt hij) (congrArg Fin.val this)
  exact lt_of_le_of_ne hle hne
 have h0n:2≤ L.length:=by
  rw[h0j];have h17:({-R,R} : Finset ℝ)⊆pts:=by intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl <;> assumption
  have h18:({-R,R} : Finset ℝ).card=2:=(by rw[card_pair (by linarith)]);linarith[card_le_card h17]
 let r:ℕ:=L.length-1;have h0k:1≤ r:=by omega
 have h1a:r+1=L.length:=by omega
 have h09:r≤2*3^m.primeFactors.card+2:=by omega
 let pt:ℕ→ ℝ:=fun k=>if hk:k< L.length then L[k] else R;have hK:∀ i j:ℕ,i< j→ j< L.length→ pt i< pt j:=(by intro i j hij hj;have hi:i< L.length:=lt_trans hij hj;simp only[pt,dif_pos hi,dif_pos hj];exact (List.pairwise_iff_getElem.mp h05) i j hi hj hij);have hO:∀ i j:ℕ,i≤ j→ j< L.length→ pt i≤ pt j:=by
  intro i j hij hj;rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hK i j hlt hj).le
 have h06:pt 0=-R:=by
  have h0t:0< L.length:=by omega
  have h0u:pt 0∈pts:=(by rw[← hW];simp only[pt,dif_pos h0t];exact List.getElem_mem h0t);obtain ⟨k,hk,hLk⟩:=List.mem_iff_getElem.mp ((hW (-R)).mpr h02);have h1b : -R≤ pt 0:=(hX _ h0u).1;have h1c:pt 0≤-R:=by
   rw[← hLk]
   have:pt 0≤ pt k:=hO 0 k (Nat.zero_le k) hk
   simpa[pt,dif_pos hk] using this
  linarith
 have h0a:pt r=R:=by
  have h0l:r< L.length:=by omega
  have h0v:pt r∈pts:=(by rw[← hW];simp only[pt,dif_pos h0l];exact List.getElem_mem h0l);obtain ⟨k,hk,hLk⟩:=List.mem_iff_getElem.mp ((hW R).mpr h0i);have h1b:pt r≤ R:=(hX _ h0v).2;have h1c:R≤ pt r:=by
   rw[← hLk]
   have:pt k≤ pt r:=hO k r (by omega) h0l
   simpa[pt,dif_pos hk] using this
  linarith
 have ho:∀ j< r,∀ x∈pts,x≤ pt j∨pt (j+1)≤ x:=by
  intro j hj x hx;obtain ⟨k,hk,hLk⟩:=List.mem_iff_getElem.mp ((hW x).mpr hx)
  by_cases hkj:k≤ j
  ·
   left
   rw[← hLk]
   have:=hO k j hkj (by omega)
   simpa[pt,dif_pos hk] using this
  ·
   right
   rw[← hLk]
   have:=hO (j+1) k (by omega) hk
   simpa[pt,dif_pos hk] using this
 have h0b:(L.map (fun x=>-x)).reverse=L:=by
  apply zk
  ·
   rw[List.pairwise_reverse,List.pairwise_map]
   exact h05.imp fun h=>neg_lt_neg h
  · exact h05
  ·
   intro x
   simp only[List.mem_reverse,List.mem_map,hW];constructor
   ·
    rintro ⟨y,hy,rfl⟩
    exact hZ y hy
   ·
    intro hx
    exact ⟨-x,hZ x hx,neg_neg x⟩
 have h07:∀ k≤ r,pt (r-k)=-pt k:=by
  intro k hk;have h1d:k< L.length:=by omega
  have h0f:r-k< L.length:=by omega
  simp only[pt,dif_pos h1d,dif_pos h0f];have h0w:=congrArg (fun l=>l[r-k]?) h0b;have h1e:((L.map (fun x=>-x)).reverse)[r-k]? = some (-L[k]):=by
   have h0x:(L.map (fun x=>-x)).reverse.length=L.length:=by simp
   rw[List.getElem?_eq_getElem (by omega:r-k<(L.map (fun x=>-x)).reverse.length)];rw[List.getElem_reverse];simp only[List.length_map,List.getElem_map];congr 2;have h1f:L.length-1-(r-k)=k:=by omega
   simp only[h1f]
  have h1g:L[r-k]? = some (L[r-k]):=List.getElem?_eq_getElem h0f;rw[h1e,h1g] at h0w;exact (Option.some.inj h0w).symm
 refine ⟨r,pt,h0k,h09,h06,h0a,fun i j hij hj=>hK i j hij (by omega),h07,fun j hj=>ho j hj 0 h03,hY,?_⟩;intro j hj;set mid:=(pt j+pt (j+1))/2;have hlt:pt j< pt (j+1):=hK j (j+1) (Nat.lt_succ_self j) (by omega);have h0y:pt j< mid:=by simp only[mid];linarith
 have h0z:mid< pt (j+1):=by simp only[mid];linarith
 have h08:∀ p∈q5 m,(|log ((p.2:ℝ)/(p.1:ℝ))-mid|≤ η → ∀ z∈Set.Icc (pt j) (pt (j+1)),|log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η) ∧(¬ |log ((p.2:ℝ)/(p.1:ℝ))-mid|≤ η → ∀ z∈Set.Ioo (pt j) (pt (j+1)),¬ |log ((p.2:ℝ)/(p.1:ℝ))-z|≤ η):=by
  intro p hp;set u:=log ((p.2:ℝ)/(p.1:ℝ));have h0c:u - η∈pts:=by
   simp only[pts,mem_union,mem_image]
   left;right;exact ⟨p,hp,rfl⟩
  have h0d:u + η∈pts:=by
   simp only[pts,mem_union,mem_image]
   right;exact ⟨p,hp,rfl⟩
  have hlo:=ho j hj (u - η) h0c;have hhi:=ho j hj (u + η) h0d;constructor
  ·
   intro hmid z hz
   rw[abs_le] at hmid ⊢;have h1h:u - η≤ pt j:=hlo.resolve_right (by linarith);have h1i:pt (j+1)≤ u + η:=hhi.resolve_left (by linarith);exact ⟨by linarith[hz.1,hz.2],by linarith[hz.1,hz.2]⟩
  ·
   intro hnot z hz hdist
   rw[abs_le] at hdist;rw[abs_le,not_and_or,not_le,not_le] at hnot;rcases hnot with h1 | h2
   ·
    have h1j:u + η≤ pt j:=hhi.resolve_right (by linarith)
    linarith[hz.1]
   ·
    have h1k:pt (j+1)≤ u - η:=hlo.resolve_left (by linarith)
    linarith[hz.2]
 constructor
 ·
  intro z hz
  unfold q8;congr 1;apply congrArg card;ext p;simp only[mem_filter];constructor
  ·
   rintro ⟨hp,hd⟩
   refine ⟨hp,?_⟩
   by_contra hnot
   exact (h08 p hp).2 hnot z hz hd
  ·
   rintro ⟨hp,hd⟩
   exact ⟨hp,(h08 p hp).1 hd z ⟨hz.1.le,hz.2.le⟩⟩
 ·
  intro z hz
  unfold q8;exact_mod_cast card_le_card fun p hp=>by
   rcases mem_filter.mp hp with ⟨hpm,hd⟩
   exact mem_filter.mpr ⟨hpm,(h08 p hpm).1 hd z hz⟩
lemma jP {m:ℕ} (hm:Squarefree m) {η E_bound V:ℝ}
  (hη_pos:0< η) (hη_le : η≤1)
  (hE_ge:1≤ E_bound) (hlogm:log (m:ℝ)≤ E_bound)
  (hV_pos:0< V)
  (hL2:∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2 ≤ 3*(3:ℝ)^(2*m.primeFactors.card)*V) :
  ∃ I:Finset (ℝ × ℝ),I.card≤2*3^m.primeFactors.card+2 ∧(∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧iv.2≤ log (m:ℝ) + η) ∧(∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) ∧(∀ iv∈I,∀ z:ℝ,iv.1< z→ z≤ iv.2 → η * (3:ℝ)^m.primeFactors.card/(4*E_bound)≤ q8 η m z) ∧1/(96 * π*V)≤∑ iv∈I,(iv.2-iv.1):=by
 have h06:1≤ m:=nP hm.ne_zero;have h0d:0≤ log (m:ℝ):=log_nonneg (by exact_mod_cast h06);set R:ℝ:=log (m:ℝ) + η;have h07:0< R:=by linarith
 have h08:2*R≤4*E_bound:=by linarith
 obtain ⟨r,pt,hr_pos,hr_card,hpt_zero,hpt_end,hpt_strict,hpt_symm,hzero_split,hu_bound,hconst_interval⟩:=vm hm hη_pos;have hH:∀ i j:ℕ,i≤ j→ j≤ r→ pt i≤ pt j:=by
  intro i j hij hj;rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hpt_strict i j hlt hj).le
 let c:ℕ→ ℝ:=fun j=>q8 η m ((pt j+pt (j+1))/2);have h0p:∑ j∈range r,c j*(pt (j+1)-pt j) =2 * η * (3:ℝ)^m.primeFactors.card:=by
  have hG:∀ j∈range r,c j*(pt (j+1)-pt j) = ∫ z:ℝ in pt j..pt (j+1),q8 η m z:=by
   intro j hj;have hjr:j< r:=mem_range.mp hj;have hlt:pt j< pt (j+1):=hpt_strict j (j+1) (Nat.lt_succ_self j) (by omega);rw[intervalIntegral.integral_of_le hlt.le];have hae:∀ᵐ z:ℝ ∂volume.restrict (Set.Ioc (pt j) (pt (j+1))),q8 η m z=c j:=by
    filter_upwards [j9 (pt j) (pt (j+1))] with z hz
    exact (hconst_interval j hjr).1 z hz
   rw[integral_congr_ae hae,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,volume_Ioc,ENNReal.toReal_ofReal (by linarith)];ring
  rw[sum_congr rfl hG,intervalIntegral.sum_integral_adjacent_intervals (fun j _=>zH η m _ _),hpt_zero,hpt_end];have h09:∫ z:ℝ in (-R)..R,q8 η m z =∫ z:ℝ in (-R)..R,∑ p∈q5 m,(Set.Icc (log ((p.2:ℝ)/(p.1:ℝ)) - η)
      (log ((p.2:ℝ)/(p.1:ℝ)) + η)).indicator (fun _=>(1:ℝ)) z:=by
   refine intervalIntegral.integral_congr fun z _=>qY η m z
  rw[h09,intervalIntegral.integral_finsetSum]
  ·
   have h0e:∀ p∈q5 m,∫ z:ℝ in (-R)..R,(Set.Icc (log ((p.2:ℝ)/(p.1:ℝ)) - η)
       (log ((p.2:ℝ)/(p.1:ℝ)) + η)).indicator (fun _=>(1:ℝ)) z=2 * η:=by
    intro p hp;obtain ⟨hl,hu⟩:=hu_bound p hp;rw[zc (by linarith) (by linarith) (by linarith)];ring
   rw[sum_congr rfl h0e,sum_const,nsmul_eq_mul,zr hm];push_cast;ring
  ·
   intro p _
   refine qn
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (C:=1) fun z=>?_
   by_cases hz:z∈Set.Icc (log ((p.2:ℝ)/(p.1:ℝ)) - η)
     (log ((p.2:ℝ)/(p.1:ℝ)) + η) <;> simp[hz]
 have h00:∑ j∈range r,(c j)^2*(pt (j+1)-pt j) ≤ 48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V:=by
  have hG:∀ j∈range r,(c j)^2*(pt (j+1)-pt j) = ∫ z:ℝ in pt j..pt (j+1),(q8 η m z)^2:=by
   intro j hj;have hjr:j< r:=mem_range.mp hj;have hlt:pt j< pt (j+1):=hpt_strict j (j+1) (Nat.lt_succ_self j) (by omega);rw[intervalIntegral.integral_of_le hlt.le];have hae:∀ᵐ z:ℝ ∂volume.restrict (Set.Ioc (pt j) (pt (j+1))),(q8 η m z)^2=(c j)^2:=by
    filter_upwards [j9 (pt j) (pt (j+1))] with z hz
    rw[(hconst_interval j hjr).1 z hz]
   rw[integral_congr_ae hae,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,volume_Ioc,ENNReal.toReal_ofReal (by linarith)];ring
  rw[sum_congr rfl hG,intervalIntegral.sum_integral_adjacent_intervals
    (fun j _=>qE η m _ _),hpt_zero,hpt_end]
  calc ∫ z:ℝ in (-R)..R,(q8 η m z)^2
      ≤ 16 * π * η ^ 2 * ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2:=
        vl hm hη_pos h07
    _≤16 * π * η ^ 2*(3*(3:ℝ)^(2*m.primeFactors.card)*V):=
        mL hL2 (by positivity)
    _=48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V:=by ring
 let M:ℝ:=η * (3:ℝ)^m.primeFactors.card/(4*E_bound);have hW:0< M:=by positivity
 let G:Finset ℕ:=(range r).filter (fun j=>M≤ c j);let Gc:Finset ℕ:=(range r).filter (fun j=>¬ M≤ c j);have hX:∑ j∈range r,(pt (j+1)-pt j)=2*R:=(by rw[sum_range_sub pt r,hpt_end,hpt_zero];ring);have ho:∀ j∈range r,0< pt (j+1)-pt j:=fun j hj=>by
  have hjr:j< r:=mem_range.mp hj;linarith[hpt_strict j (j+1) (Nat.lt_succ_self j) (by omega)]
 have h0r:∑ j∈Gc,c j*(pt (j+1)-pt j)≤ η * (3:ℝ)^m.primeFactors.card:=by
  calc ∑ j∈Gc,c j*(pt (j+1)-pt j)
      ≤ ∑ j∈Gc,M*(pt (j+1)-pt j):=by
        refine sum_le_sum fun j hj=>?_
        have hlt:c j< M:=not_le.mp (mem_filter.mp hj).2;exact mR hlt.le (ho j (mem_filter.mp hj).1).le
    _≤∑ j∈range r,M*(pt (j+1)-pt j):=by refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ =>mul_nonneg hW.le (ho j hj).le
    _=M * ∑ j∈range r,(pt (j+1)-pt j):=(mul_sum _ _ _).symm
    _=M*(2*R):=by rw[hX]
    _≤ M*(4*E_bound):=mL h08 hW.le
    _ = η * (3:ℝ)^m.primeFactors.card:=by
        simp only[M];have h4E:(4*E_bound:ℝ)≠0:=by linarith
        field_simp[h4E]
 have h0f : η * (3:ℝ)^m.primeFactors.card≤∑ j∈G,c j*(pt (j+1)-pt j):=by
  have h0g:=sum_filter_add_sum_filter_not (range r) (fun j=>M≤ c j)
   (fun j=>c j*(pt (j+1)-pt j))
  change (∑ j∈G,c j*(pt (j+1)-pt j))+(∑ j∈Gc,c j*(pt (j+1)-pt j)) =∑ j∈range r,c j*(pt (j+1)-pt j) at h0g;linarith
 have hcs:(∑ j∈G,c j*(pt (j+1)-pt j))^2 ≤ (∑ j∈G,(c j)^2*(pt (j+1)-pt j))*(∑ j∈G,(pt (j+1)-pt j)):=by
  have hsq:=sum_mul_sq_le_sq_mul_sq G
   (fun j=>c j*sqrt (pt (j+1)-pt j))
   (fun j=>sqrt (pt (j+1)-pt j))
  have h0s:∑ j∈G,(c j*sqrt (pt (j+1)-pt j))*sqrt (pt (j+1)-pt j) =∑ j∈G,c j*(pt (j+1)-pt j):=by
   refine sum_congr rfl fun j hj=>?_
   have hnn:=(ho j (mem_filter.mp hj).1).le;rw[mul_assoc,mul_self_sqrt hnn]
  have h0h:∑ j∈G,(c j*sqrt (pt (j+1)-pt j))^2 =∑ j∈G,(c j)^2*(pt (j+1)-pt j):=by
   refine sum_congr rfl fun j hj=>?_
   have hnn:=(ho j (mem_filter.mp hj).1).le;rw[mul_pow,sq_sqrt hnn]
  have h0i:∑ j∈G,(sqrt (pt (j+1)-pt j))^2 =∑ j∈G,(pt (j+1)-pt j):=by
   refine sum_congr rfl fun j hj=>?_
   exact sq_sqrt (ho j (mem_filter.mp hj).1).le
  rw[h0s,h0h,h0i] at hsq;exact hsq
 have h0j:∑ j∈G,(c j)^2*(pt (j+1)-pt j) ≤ 48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V:=by
  calc ∑ j∈G,(c j)^2*(pt (j+1)-pt j)
      ≤ ∑ j∈range r,(c j)^2*(pt (j+1)-pt j):=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ =>mul_nonneg (sq_nonneg _) (ho j hj).le
    _≤48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V:=h00
 have h0c:1/(48 * π*V)≤∑ j∈G,(pt (j+1)-pt j):=by
  have h0k:0≤∑ j∈G,(pt (j+1)-pt j):=
   sum_nonneg fun j hj=>(ho j (mem_filter.mp hj).1).le
  have h02:(η * (3:ℝ)^m.primeFactors.card)^2 ≤ (∑ j∈G,c j*(pt (j+1)-pt j))^2:=
   sq_le_sq' (by linarith[show (0:ℝ)< η * (3:ℝ)^m.primeFactors.card by positivity]) h0f
  have h0q : η ^ 2*(3:ℝ)^(2*m.primeFactors.card) ≤ (48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V) *(∑ j∈G,(pt (j+1)-pt j)):=by
   have h03:(η * (3:ℝ)^m.primeFactors.card)^2 =η ^ 2*(3:ℝ)^(2*m.primeFactors.card):=(by rw[mul_pow,← pow_mul,mul_comm m.primeFactors.card 2])
   calc η ^ 2*(3:ℝ)^(2*m.primeFactors.card)
       = (η * (3:ℝ)^m.primeFactors.card)^2:=h03.symm
     _≤(∑ j∈G,c j*(pt (j+1)-pt j))^2:=h02
     _≤(∑ j∈G,(c j)^2*(pt (j+1)-pt j))*(∑ j∈G,(pt (j+1)-pt j)):=hcs
     _≤(48 * π * η ^ 2*(3:ℝ)^(2*m.primeFactors.card)*V) *(∑ j∈G,(pt (j+1)-pt j)):=
         mR h0j h0k
  rw[div_le_iff₀ (by positivity:(0:ℝ)<48 * π*V)];have h0l:0< η ^ 2*(3:ℝ)^(2*m.primeFactors.card):=by positivity
  nlinarith
 let G_pos:Finset ℕ:=G.filter (fun j=>0≤ pt j);let G_neg:Finset ℕ:=G.filter (fun j=>¬ 0≤ pt j);have h04:∑ j∈G_neg,(pt (j+1)-pt j) = ∑ j∈G_pos,(pt (j+1)-pt j):=by
  refine sum_bij (fun j _=>r-1-j) ?_ ?_ ?_ ?_
  ·
   intro j hj
   rcases mem_filter.mp hj with ⟨hjG,hj_neg⟩
   rcases mem_filter.mp hjG with ⟨hjr_mem,hjM⟩
   have hjr:j< r:=mem_range.mp hjr_mem;have h0m:pt (j+1)≤0:=(hzero_split j hjr).resolve_left hj_neg;have h05:r-1-j< r:=by omega
   have hO:pt (r-1-j)=-pt (j+1):=by
    have:=hpt_symm (j+1) (by omega)
    rwa[show r-(j+1)=r-1-j by omega] at this
   have hK:pt (r-1-j+1)=-pt j:=by
    have:=hpt_symm j (by omega)
    rwa[show r-1-j+1=r-j by omega]
   have h0a:c (r-1-j)=c j:=by
    simp only[c,hO,hK]
    have:(-pt (j+1) + -pt j)/2=-((pt j+pt (j+1))/2):=by ring
    rw[this,jN]
   refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr h05,h0a ▸ hjM⟩,?_⟩
   linarith
  ·
   intro j₁ hj₁ j₂ hj₂ heq
   have h1:j₁< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₁).1).1;have h2:j₂< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₂).1).1;omega
  ·
   intro k hk
   rcases mem_filter.mp hk with ⟨hkG,hk_pos⟩
   rcases mem_filter.mp hkG with ⟨hkr_mem,hkM⟩
   have hkr:k< r:=mem_range.mp hkr_mem;let j:=r-1-k;have hjr:j< r:=by omega
   have h0x:pt k< pt (k+1):=hpt_strict k (k+1) (Nat.lt_succ_self k) (by omega);have h0n:pt j=-pt (k+1):=by
    have:=hpt_symm (k+1) (by omega)
    rwa[show r-(k+1)=j by omega] at this
   have h0b:pt (j+1)=-pt k:=by
    have:=hpt_symm k (by omega)
    rwa[show j+1=r-k by omega]
   have h0t:c j=c k:=by
    simp only[c,h0n,h0b]
    have:(-pt (k+1) + -pt k)/2=-((pt k+pt (k+1))/2):=by ring
    rw[this,jN]
   have hY : ¬ 0≤ pt j:=by linarith
   refine ⟨j,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hjr,h0t ▸ hkM⟩,hY⟩,by omega⟩
  ·
   intro j hj
   have hjr:j< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1;have hO:pt (r-1-j)=-pt (j+1):=by
    have:=hpt_symm (j+1) (by omega)
    rwa[show r-(j+1)=r-1-j by omega] at this
   have hK:pt (r-1-j+1)=-pt j:=by
    have:=hpt_symm j (by omega)
    rwa[show r-1-j+1=r-j by omega]
   rw[hO,hK];ring
 have hV:1/(96 * π*V)≤∑ j∈G_pos,(pt (j+1)-pt j):=by
  have hZ:=sum_filter_add_sum_filter_not G (fun j=>0≤ pt j)
   (fun j=>pt (j+1)-pt j)
  change (∑ j∈G_pos,(pt (j+1)-pt j))+(∑ j∈G_neg,(pt (j+1)-pt j)) =∑ j∈G,(pt (j+1)-pt j) at hZ;rw[h04] at hZ;have h0y:1/(96 * π*V)=(1/(48 * π*V))/2:=by ring
  linarith
 let I:Finset (ℝ × ℝ):=G_pos.image (fun j=>(pt j,pt (j+1)));have h0u:Set.InjOn (fun j:ℕ=>(pt j,pt (j+1))) (G_pos:Set ℕ):=by
  intro j₁ hj₁ j₂ hj₂ heq;have h1:j₁< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₁).1).1;have h2:j₂< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₂).1).1;have h0o:pt j₁=pt j₂:=congrArg Prod.fst heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (hpt_strict j₁ j₂ hlt (by omega)) h0o
  · exact ne_of_gt (hpt_strict j₂ j₁ hgt (by omega)) h0o
 refine ⟨I,?_,?_,?_,?_,?_⟩
 ·
  calc I.card≤ G_pos.card:=card_image_le
    _≤(range r).card:=
      card_le_card ((filter_subset _ _).trans (filter_subset _ _))
    _=r:=card_range r
    _≤2*3^m.primeFactors.card+2:=hr_card
 ·
  intro iv hiv
  rcases mem_image.mp hiv with ⟨j,hj,rfl⟩
  have hjr:j< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1;have hj0:0≤ pt j:=(mem_filter.mp hj).2;have hlt:pt j< pt (j+1):=hpt_strict j (j+1) (Nat.lt_succ_self j) (by omega);have h0v:pt (j+1)≤ log (m:ℝ) + η:=(by rw[← hpt_end];exact hH (j+1) r (by omega) le_rfl);exact ⟨hj0,hlt,h0v⟩
 ·
  intro iv₁ hiv₁ iv₂ hiv₂ hne
  rcases mem_image.mp hiv₁ with ⟨j₁,hj₁,rfl⟩
  rcases mem_image.mp hiv₂ with ⟨j₂,hj₂,rfl⟩
  have h1:j₁< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₁).1).1;have h2:j₂< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj₂).1).1;have h0w:j₁≠j₂:=fun h=>hne (by rw[h]);rcases lt_or_gt_of_ne h0w with hlt | hgt
  · left;exact hH (j₁+1) j₂ (by omega) (by omega)
  · right;exact hH (j₂+1) j₁ (by omega) (by omega)
 ·
  intro iv hiv z hz1 hz2
  rcases mem_image.mp hiv with ⟨j,hj,rfl⟩
  have hjr:j< r:=mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1;have hjM:M≤ c j:=(mem_filter.mp (mem_filter.mp hj).1).2;exact hjM.trans ((hconst_interval j hjr).2 z ⟨hz1.le,hz2⟩)
 ·
  rw[sum_image h0u]
  exact hV
lemma qj (y:ℝ) (n:ℕ) :
  (q0 y n).primeFactors=n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y):=by
 unfold q0;rw[Nat.primeFactors_prod];intro p hp;exact pM (mem_filter.mp hp).1
lemma qH (y:ℝ) (n:ℕ) :
  (q0 y n).primeFactors.card=q2 y n:=by
 rw[qj];rfl
private noncomputable def qe (g:ℕ→ ℝ) (n:ℕ):ℝ:=
 if n=0 then 0 else ∏ p∈n.primeFactors,g p
private lemma jF (g:ℕ→ ℝ):qe g 1=1:=by simp[qe]
private lemma qt {g:ℕ→ ℝ} (hg:∀ p,0≤ g p) (n:ℕ) :
  0≤ qe g n:=by
 unfold qe
 split_ifs
 · exact le_rfl
 · exact prod_nonneg fun p _=>hg p
private lemma zi (g:ℕ→ ℝ) {a b:ℕ} (hcop:Nat.Coprime a b) :
  qe g (a*b)=qe g a*qe g b:=by
 by_cases ha:a=0
 · subst ha;simp[qe]
 ·
  by_cases hb:b=0
  · subst hb;simp[qe]
  ·
   have hab:a*b≠0:=mul_ne_zero ha hb
   simp only[qe,if_neg ha,if_neg hb,if_neg hab];rw[Nat.primeFactors_mul ha hb,prod_union hcop.disjoint_primeFactors]
private lemma qV {g:ℕ→ ℝ} {p k:ℕ} (hp:p.Prime) (hk:1≤ k) :
  qe g (p^k)=g p:=by
 have hne:p^k≠0:=pow_ne_zero k hp.ne_zero;simp only[qe,if_neg hne];rw[Nat.primeFactors_pow p (by omega),hp.primeFactors,prod_singleton]
private lemma qD {g:ℕ→ ℝ} {p:ℕ} (hp:p.Prime) :
  qe g p=g p:=by
 simpa using qV (g:=g) hp le_rfl
private lemma qx (x:ℝ) :
  (1/3:ℝ)*(1+2*cos x)^2-1 =(4/3:ℝ)*cos x+(2/3:ℝ)*cos (2*x):=by
 rw[cos_two_mul];ring
private lemma qd (x:ℝ) :
  0≤(1/3:ℝ)*(1+2*cos x)^2 ∧(1/3:ℝ)*(1+2*cos x)^2≤3:=by
 have hc:=abs_le.mp (abs_cos_le_one x);constructor <;> nlinarith
private lemma qm (x:ℝ) :
  0≤(1/9:ℝ)*(1+2*cos x)^2 ∧(1/9:ℝ)*(1+2*cos x)^2≤1:=by
 have hc:=abs_le.mp (abs_cos_le_one x);constructor <;> nlinarith
private lemma z9:(1:ℝ)<(19/20:ℝ)*log 3:=by
 have hO:exp 1<2.72:=by linarith[exp_one_lt_d9]
 have hH:exp (1/19:ℝ)≤19/18:=by
  have h:=aE (-(1/19:ℝ));have hG:(18/19:ℝ)≤ exp (-(1/19:ℝ)):=by linarith
  rw[exp_neg] at hG;have hK:=inv_anti₀ (by norm_num:(0:ℝ)<18/19) hG;rw[inv_inv] at hK;linarith
 have ho:exp (20/19:ℝ)<3:=by
  have heq:(20/19:ℝ)=1+1/19:=by norm_num
  rw[heq,exp_add];have hV:0< exp (1/19:ℝ):=eP _;nlinarith
 have hW:(20/19:ℝ)< log 3:=(by rw[← log_exp (20/19:ℝ)];exact log_lt_log (eP _) ho);linarith
private lemma jq
  {qJ:ℝ} (hCHR:0< qJ)
  (hHR:∀ (f:ℕ→ ℝ),f 1=1→(∀ n,0≤ f n) → (∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b) → (∀ p k,p.Prime→1≤ k→ f (p^k)≤3) → ∀ (N:ℕ),2≤ N → ∑ n∈Icc 1 N,f n ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)))
  {C_pnt:ℝ} (hCpnt_pos:0< C_pnt)
  (hOsc:∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * log (a:ℝ) →
   |∑ p∈(Ioc a b).filter Nat.Prime,cos (θ * log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10)
  {N k s₀:ℕ} {w θ : ℝ} {B:Finset ℕ}
  (hN:2≤ N) (hk:1≤ k) (hs₀:1≤ s₀) (hs₀k:s₀≤ k)
  (hw_exp:exp ((s₀:ℝ)+2)≤ w)
  (hNk:exp (exp (k:ℝ))≤(N:ℝ))
  (hB_sub:B⊆Icc 1 N)
  (hB_band:∀ n∈B,∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 (exp (exp (k:ℝ))) n:ℝ) -
    (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ))
  (hθ_gt:exp (-(k:ℝ))*w< θ) (hθ_le : θ≤1) :
  ∑ n∈B,(3:ℝ)^(-(2*(q2 (exp (exp (k:ℝ))) n:ℝ))) *(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ (3:ℝ)^((19:ℝ)/10)*qJ*exp (6+35*C_pnt)*(N:ℝ) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)):=by
 let _:=hs₀;set r_k:ℝ:=exp (exp (k:ℝ));have hθ_pos:0< θ:=lt_trans (mul_pos (eP _) (lt_of_lt_of_le (eP _) hw_exp)) hθ_gt;have h0dθ_ge1:(1:ℝ)≤1 / θ:=(one_le_div hθ_pos).mpr hθ_le;let a:ℕ:=Nat.ceil (exp (1 / θ));have h00θ_gt2:(2:ℝ)< exp (1 / θ):=by
  have h1:(2:ℝ)< exp 1:=by
   have:=add_one_lt_exp (by norm_num:(1:ℝ)≠0)
   linarith
  exact lt_of_lt_of_le h1 (exp_le_exp.mpr h0dθ_ge1)
 have h02:2≤ a:=by
  have:(2:ℝ)<(a:ℝ):=lt_of_lt_of_le h00θ_gt2 (Nat.le_ceil _)
  have:2< a:=by exact_mod_cast this
  omega
 have h1e:(0:ℝ)<(a:ℝ):=by positivity
 have hK:1 / θ≤ log (a:ℝ):=(by rw[← log_exp (1 / θ)];exact lL (eP _) (Nat.le_ceil _));have hY:(1:ℝ)≤ log (a:ℝ):=h0dθ_ge1.trans hK;have hθloga_ge1:1≤|θ| * log (a:ℝ):=by
  rw[abs_of_pos hθ_pos]
  calc (1:ℝ) = θ * (1 / θ):=(mul_one_div_cancel hθ_pos.ne').symm
    _≤ θ * log (a:ℝ):=mL hK hθ_pos.le
 have h2θloga_ge1:1≤|2 * θ| * log (a:ℝ):=by
  rw[abs_of_pos (by linarith)]
  have:1≤ θ * log (a:ℝ):=by simpa[abs_of_pos hθ_pos] using hθloga_ge1
  linarith
 let g:ℕ→ ℝ:=fun p =>if (p:ℝ)< r_k then
   (if p≤ a then (1/9:ℝ) else (1/3:ℝ))*(1+2*cos (θ * log (p:ℝ)))^2
  else 1
 have ho:∀ p,0≤ g p:=by
  intro p;simp only[g]
  split_ifs
  · exact (qm _).1
  · exact (qd _).1
  · norm_num
 have h0e:∀ p,g p≤3:=by
  intro p;simp only[g]
  split_ifs
  · exact (qm _).2.trans (by norm_num)
  · exact (qd _).2
  · norm_num
 let f:ℕ→ ℝ:=qe g;have h0o:=hHR f (jF g) (qt ho)
  (fun x y hxy=>zi g hxy)
  (fun p j hp hj=>by dsimp only[f];rw[qV hp hj];exact h0e p) N hN
 have h07:(2:ℝ)< r_k:=by
  have h1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have h2:(2:ℝ)< exp (k:ℝ):=by
   have:=add_one_lt_exp (by norm_num:(1:ℝ)≠0)
   exact lt_of_lt_of_le (by linarith) (exp_le_exp.mpr h1)
  have:=add_one_lt_exp (by linarith:exp (k:ℝ)≠0)
  linarith
 let b:ℕ:=Nat.ceil r_k-1;have h18:b+1=Nat.ceil r_k:=by
  have h0m:2≤ Nat.ceil r_k:=by
   have:(2:ℝ)<(Nat.ceil r_k:ℝ):=lt_of_lt_of_le h07 (Nat.le_ceil _)
   have:2< Nat.ceil r_k:=by exact_mod_cast this
   omega
  omega
 have hW:∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ) ≤ 6+35*C_pnt:=by
  let S:Finset ℕ:=(Icc 1 N).filter Nat.Prime;let T:Finset ℕ:=(Ioc a b).filter Nat.Prime;have h0f:T⊆S:=by
   intro p hp;rcases mem_filter.mp hp with ⟨hp_ioc,hH⟩;rcases mem_Ioc.mp hp_ioc with ⟨_,hpb⟩;have h0g:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by omega);have h0h:p< N:=by exact_mod_cast lt_of_lt_of_le h0g hNk
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hH.one_le,h0h.le⟩,hH⟩
  have h0p:∑ p∈S,(f p-1)/(p:ℝ) =(∑ p∈S \ T,(f p-1)/(p:ℝ)) + ∑ p∈T,(f p-1)/(p:ℝ):=
   (sum_sdiff h0f).symm
  have h08:∑ p∈S \ T,(f p-1)/(p:ℝ)≤0:=by
   refine sum_nonpos fun p hp=>?_
   rcases mem_sdiff.mp hp with ⟨hpS,hpnotT⟩
   have hH:p.Prime:=(mem_filter.mp hpS).2;dsimp only[f];rw[qD hH];refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity);simp only[g]
   by_cases h03:(p:ℝ)< r_k
   ·
    rw[if_pos h03]
    have hpa:p≤ a:=by
     by_contra hgt
     have h1f:a< p:=not_le.mp hgt;have hpb:p≤ b:=by
      have:p< Nat.ceil r_k:=Nat.lt_ceil.mpr h03
      omega
     exact hpnotT (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1f,hpb⟩,hH⟩)
    rw[if_pos hpa];linarith[(qm (θ * log (p:ℝ))).2]
   · rw[if_neg h03];linarith
  have h0q:∑ p∈T,(f p-1)/(p:ℝ)≤6+35*C_pnt:=by
   by_cases hab:a≤ b
   ·
    have h0r:∑ p∈T,(f p-1)/(p:ℝ) =(4/3:ℝ)*(∑ p∈T,cos (θ * log (p:ℝ))/(p:ℝ)) +(2/3:ℝ)*(∑ p∈T,cos ((2 * θ)*log (p:ℝ))/(p:ℝ)):=by
     rw[mul_sum,mul_sum,← sum_add_distrib];refine sum_congr rfl fun p hp=>?_
     rcases mem_filter.mp hp with ⟨hp_ioc,hH⟩
     rcases mem_Ioc.mp hp_ioc with ⟨hpa,hpb⟩
     have h03:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by omega);dsimp only[f];rw[qD hH];simp only[g,if_pos h03,if_neg (not_le.mpr hpa)];rw[qx];have h1g:2*(θ * log (p:ℝ))=(2 * θ)*log (p:ℝ):=by ring
     rw[h1g];ring
    rw[h0r];have h0s:=hOsc hθ_pos.ne' h02 hab hθloga_ge1;have h0t:=hOsc (by linarith:2 * θ≠0) h02 hab h2θloga_ge1;have hO:(1:ℝ)≤(log (a:ℝ))^10:=one_le_pow₀ hY;have h1:∑ p∈T,cos (θ * log (p:ℝ))/(p:ℝ)≤3+16*C_pnt:=by
     have hle:=(abs_le.mp h0s).2;have h0i:4*C_pnt*(|θ| + 3)≤16*C_pnt:=(by rw[abs_of_pos hθ_pos];nlinarith)
     have h1h:(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10≤16*C_pnt:=
      (div_le_self (by positivity) hO).trans h0i
     linarith
    have h2:∑ p∈T,cos ((2 * θ)*log (p:ℝ))/(p:ℝ)≤3+20*C_pnt:=by
     have hle:=(abs_le.mp h0t).2;have h0i:4*C_pnt*(|2 * θ| + 3)≤20*C_pnt:=(by rw[abs_of_pos (by linarith)];nlinarith)
     have h1h:(4*C_pnt*(|2 * θ| + 3))/(log (a:ℝ))^10≤20*C_pnt:=
      (div_le_self (by positivity) hO).trans h0i
     linarith
    linarith
   ·
    have h04:T = ∅:=by
     simp only[T,Ioc_eq_empty (by omega : ¬ a< b),filter_empty]
    rw[h04,sum_empty];linarith
  linarith
 have h0j:∑ n∈Icc 1 N,f n≤ qJ*exp (6+35*C_pnt)*(N:ℝ):=by
  calc ∑ n∈Icc 1 N,f n
      ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)):=h0o
    _≤ qJ*(N:ℝ)*exp (6+35*C_pnt):=
        mL (exp_le_exp.mpr hW) (by positivity)
    _=qJ*exp (6+35*C_pnt)*(N:ℝ):=by ring
 let t:ℕ:=Nat.ceil (log (1 / θ))+1;have hV:0≤ log (1 / θ):=log_nonneg h0dθ_ge1;have h0b:log (1 / θ)<(k:ℝ)-((s₀:ℝ)+2):=by
  have h1:1 / θ < exp ((k:ℝ)-((s₀:ℝ)+2)):=by
   rw[exp_sub,div_lt_div_iff₀ hθ_pos (eP _)];have h1i:exp (-(k:ℝ))*exp ((s₀:ℝ)+2)< θ:=
    lt_of_le_of_lt (mL hw_exp (eP _).le) hθ_gt
   have h1n:=mul_lt_mul_of_pos_left h1i (eP (k:ℝ));have h1a:exp (k:ℝ)*(exp (-(k:ℝ))*exp ((s₀:ℝ)+2)) =exp ((s₀:ℝ)+2):=(by rw[← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]);linarith
  calc log (1 / θ)
      < log (exp ((k:ℝ)-((s₀:ℝ)+2))):=log_lt_log (by positivity) h1
    _=(k:ℝ)-((s₀:ℝ)+2):=log_exp _
 have h0u:2≤ k-s₀:=by
  have h1o:(2:ℝ)<(k:ℝ)-(s₀:ℝ):=by linarith
  have h1j:(2:ℝ)<((k-s₀:ℕ):ℝ):=(by rwa[Nat.cast_sub hs₀k])
  have:2< k-s₀:=by exact_mod_cast h1j
  omega
 have h1p:t≤ k-s₀:=by
  have h0v:Nat.ceil (log (1 / θ))≤ k-s₀-2:=by
   rw[Nat.ceil_le];have h1q:((k-s₀-2:ℕ):ℝ)=(k:ℝ)-((s₀:ℝ)+2):=by rw[Nat.cast_sub (by omega:2≤ k-s₀),Nat.cast_sub hs₀k];push_cast;ring
   linarith
  omega
 let s:ℕ:=k-t;have h0k:s∈Icc s₀ k:=mem_Icc.mpr ⟨by omega,Nat.sub_le k t⟩;have h0l:k-s=t:=by omega
 have hZ:(a:ℝ)< exp (exp ((k-s:ℕ):ℝ)):=by
  rw[h0l];have h0w:log (1 / θ)+1≤(t:ℝ):=by
   have:=Nat.le_ceil (log (1 / θ))
   simp only[t,Nat.cast_add,Nat.cast_one];linarith
  have h05:1 / θ + 1≤ exp (t:ℝ):=by
   have h1:exp (log (1 / θ)+1)≤ exp (t:ℝ):=exp_le_exp.mpr h0w;rw[exp_add,exp_log (by positivity:(0:ℝ)<1 / θ)] at h1;have he1:(2:ℝ)≤ exp 1:=by
    have:=aE (1:ℝ)
    linarith
   nlinarith
  have h0c:2*exp (1 / θ)≤ exp (exp (t:ℝ)):=by
   have h1:exp (1 / θ + 1)≤ exp (exp (t:ℝ)):=exp_le_exp.mpr h05;rw[exp_add] at h1;have he1:(2:ℝ)≤ exp 1:=by
    have:=aE (1:ℝ)
    linarith
   nlinarith[eP (1 / θ)]
  have h1t:(a:ℝ)< exp (1 / θ)+1:=Nat.ceil_lt_add_one (eP _).le;linarith
 have h0x:log (exp (k:ℝ) * θ)-2<(s:ℝ):=by
  have h1u:(t:ℝ)< log (1 / θ)+2:=by
   have:=Nat.ceil_lt_add_one hV
   simp only[t,Nat.cast_add,Nat.cast_one];linarith
  have h1b:log (exp (k:ℝ) * θ)=(k:ℝ)-log (1 / θ):=(by rw[log_mul (eP _).ne' hθ_pos.ne',log_exp,log_div one_ne_zero hθ_pos.ne',log_one];ring);have h1c:(s:ℝ)=(k:ℝ)-(t:ℝ):=Nat.cast_sub (by omega:t≤ k);linarith
 have h06:∀ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2 ≤ (3:ℝ)^((19:ℝ)/10)*(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3))*f n:=by
  intro n hn;have h1k:1≤ n:=(mem_Icc.mp (hB_sub hn)).1;have hn0:n≠0:=by omega
  let P_k:Finset ℕ:=n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< r_k);let P_le:Finset ℕ:=P_k.filter (fun p:ℕ=>p≤ a);let P_gt:Finset ℕ:=P_k.filter (fun p:ℕ=>¬ p≤ a);have hG:P_le.card+P_gt.card=q2 r_k n:=(by have h:=sum_filter_add_sum_filter_not P_k (fun p:ℕ=>p≤ a) (fun _=>(1:ℕ));simp only[sum_const,smul_eq_mul,mul_one] at h;exact h);have h0y:f n=(1/9:ℝ)^P_le.card*(1/3:ℝ)^P_gt.card *(q1 θ (q0 r_k n))^2:=by
   simp only[f,qe,if_neg hn0];rw[← prod_filter_mul_prod_filter_not n.primeFactors (fun p:ℕ=>(p:ℝ)< r_k)];have h1l:∏ p∈n.primeFactors.filter (fun p:ℕ=>¬ (p:ℝ)< r_k),g p=1:=by
    refine prod_eq_one fun p hp=>?_
    simp only[g,if_neg (mem_filter.mp hp).2]
   rw[h1l,mul_one];have hlo:∏ p∈P_k,g p =(∏ p∈P_k,(if p≤ a then (1/9:ℝ) else (1/3:ℝ))) *(∏ p∈P_k,(1+2*cos (θ * log (p:ℝ)))^2):=by
    rw[← prod_mul_distrib];refine prod_congr rfl fun p hp=>?_
    simp only[g,if_pos (mem_filter.mp hp).2]
   rw[hlo];have h0z:∏ p∈P_k,(if p≤ a then (1/9:ℝ) else (1/3:ℝ)) =(1/9:ℝ)^P_le.card*(1/3:ℝ)^P_gt.card:=by
    rw[← prod_filter_mul_prod_filter_not P_k (fun p:ℕ=>p≤ a)];congr 1
    · rw[prod_congr rfl (fun p hp=>if_pos (mem_filter.mp hp).2),prod_const]
    · rw[prod_congr rfl (fun p hp=>if_neg (mem_filter.mp hp).2),prod_const]
   have h14:∏ p∈P_k,(1+2*cos (θ * log (p:ℝ)))^2 =(q1 θ (q0 r_k n))^2:=(by unfold q1;rw[qj,prod_pow]);rw[h0z,h14]
  have hX:(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2 =(3:ℝ)^(-(P_gt.card:ℝ))*f n:=by
   rw[h0y,← mul_assoc];congr 1;have h19:(1/9:ℝ)^P_le.card=(3:ℝ)^(-(2*(P_le.card:ℝ))):=by rw[show (1/9:ℝ)=(3:ℝ)^(-(2:ℝ)) by norm_num,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤3)];congr 1;ring
   have h13:(1/3:ℝ)^P_gt.card=(3:ℝ)^(-(P_gt.card:ℝ)):=(by rw[show (1/3:ℝ)=(3:ℝ)^(-(1:ℝ)) by norm_num,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤3)];congr 1;ring);rw[h19,h13,← rpow_add (by norm_num:(0:ℝ)<3),← rpow_add (by norm_num:(0:ℝ)<3)];congr 1;have hcs:(P_le.card:ℝ)+(P_gt.card:ℝ)=(q2 r_k n:ℝ):=by exact_mod_cast hG
   linarith
  rw[hX];have h09:P_le.card≤ q2 (exp (exp ((k-s:ℕ):ℝ))) n:=by
   refine card_le_card fun p hp=>?_
   rcases mem_filter.mp hp with ⟨hpPk,hpa⟩
   have hpf:p∈n.primeFactors:=(mem_filter.mp hpPk).1;have h0g:(p:ℝ)< exp (exp ((k-s:ℕ):ℝ)):=
    lt_of_le_of_lt (by exact_mod_cast hpa) hZ
   exact mem_filter.mpr ⟨hpf,h0g⟩
  have h1d:(19:ℝ)/20*log (exp (k:ℝ) * θ)-(19:ℝ)/10≤(P_gt.card:ℝ):=by
   have h1v:=hB_band n hn s h0k;have hcs:(P_le.card:ℝ)+(P_gt.card:ℝ)=(q2 r_k n:ℝ):=(by exact_mod_cast hG);have h0n:(P_le.card:ℝ)≤(q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ):=(by exact_mod_cast h09);linarith
  have h17:(3:ℝ)^(-(P_gt.card:ℝ)) ≤ (3:ℝ)^((19:ℝ)/10)*(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)):=by
   have h0a:(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)) =(3:ℝ)^(-((19:ℝ)/20*log (exp (k:ℝ) * θ))):=(by have h1m:0< exp (k:ℝ) * θ:=mul_pos (eP _) hθ_pos;rw[rpow_def_of_pos h1m,rpow_def_of_pos (by norm_num:(0:ℝ)<3)];congr 1;ring);rw[h0a,← rpow_add (by norm_num:(0:ℝ)<3)];exact rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤3) (by linarith)
  exact mR h17 (qt ho n)
 calc ∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2
     ≤ ∑ n∈B,(3:ℝ)^((19:ℝ)/10) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3))*f n:=
       sum_le_sum h06
   _=(3:ℝ)^((19:ℝ)/10) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)) * ∑ n∈B,f n:=
       (mul_sum _ _ _).symm
   _≤(3:ℝ)^((19:ℝ)/10) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)) *∑ n∈Icc 1 N,f n:=by refine mL ?_ (by positivity);exact sum_le_sum_of_subset_of_nonneg hB_sub fun n _ _=>qt ho n
   _≤(3:ℝ)^((19:ℝ)/10) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)) *(qJ*exp (6+35*C_pnt)*(N:ℝ)):=
       mL h0j (by positivity)
   _=(3:ℝ)^((19:ℝ)/10)*qJ*exp (6+35*C_pnt)*(N:ℝ) *(exp (k:ℝ) * θ)^(-((19:ℝ)/20*log 3)):=by ring
private lemma jo
  (hMertens2:∀ N:ℕ,2≤ N →
   |∑ p∈(Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32)
  {qJ:ℝ} (hCHR:0< qJ)
  (hHR:∀ (f:ℕ→ ℝ),f 1=1→(∀ n,0≤ f n) → (∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b) → (∀ p k,p.Prime→1≤ k→ f (p^k)≤3) → ∀ (N:ℕ),2≤ N → ∑ n∈Icc 1 N,f n ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)))
  {C_pnt:ℝ} (hCpnt_pos:0< C_pnt)
  (hOsc:∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * log (a:ℝ) →
   |∑ p∈(Ioc a b).filter Nat.Prime,cos (θ * log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10)
  {N k:ℕ} {ε₁ θ : ℝ} {B:Finset ℕ}
  (hN:2≤ N) (hk:1≤ k)
  (hNk:exp (exp (k:ℝ))≤(N:ℝ))
  (hB_sub:B⊆Icc 1 N)
  (hB_om:∀ n∈B,(1 - ε₁)*(k:ℝ)≤(q2 (exp (exp (k:ℝ))) n:ℝ))
  (hθ_gt:1< θ) :
  ∑ n∈B,(3:ℝ)^(-(2*(q2 (exp (exp (k:ℝ))) n:ℝ))) *(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ (3:ℝ)^(-((1 - ε₁)*(k:ℝ)))*qJ*exp (72+35*C_pnt)*(N:ℝ) *θ ^ ((1:ℝ)/5):=by
 set r_k:ℝ:=exp (exp (k:ℝ));have hθ_pos:0< θ:=lt_trans zero_lt_one hθ_gt;have hθ10_ge1:(1:ℝ)≤ θ ^ ((1:ℝ)/10):=
  one_le_rpow hθ_gt.le (by norm_num)
 let a:ℕ:=Nat.ceil (exp (θ ^ ((1:ℝ)/10)));have hK:(2:ℝ)< exp (θ ^ ((1:ℝ)/10)):=by
  have h1:(2:ℝ)< exp 1:=by
   have:=add_one_lt_exp (by norm_num:(1:ℝ)≠0)
   linarith
  exact lt_of_lt_of_le h1 (exp_le_exp.mpr hθ10_ge1)
 have hV:2≤ a:=by
  have:(2:ℝ)<(a:ℝ):=lt_of_lt_of_le hK (Nat.le_ceil _)
  have:2< a:=by exact_mod_cast this
  omega
 have h06:(0:ℝ)<(a:ℝ):=by positivity
 have hO : θ ^ ((1:ℝ)/10)≤ log (a:ℝ):=(by rw[← log_exp (θ ^ ((1:ℝ)/10))];exact lL (eP _) (Nat.le_ceil _));have h0d:(1:ℝ)≤ log (a:ℝ):=hθ10_ge1.trans hO;have hH : θ≤(log (a:ℝ))^10:=by
  have h1:(θ ^ ((1:ℝ)/10))^(10:ℕ)≤(log (a:ℝ))^10:=
   pL (by positivity) hO 10
  have h2:(θ ^ ((1:ℝ)/10))^(10:ℕ) = θ:=(by rw[← rpow_natCast,← rpow_mul hθ_pos.le];norm_num);linarith
 have hθloga_ge1:1≤|θ| * log (a:ℝ):=(by rw[abs_of_pos hθ_pos];nlinarith)
 have h2θloga_ge1:1≤|2 * θ| * log (a:ℝ):=(by rw[abs_of_pos (by linarith)];nlinarith)
 let g:ℕ→ ℝ:=fun p =>if (p:ℝ)< r_k then (1/3:ℝ)*(1+2*cos (θ * log (p:ℝ)))^2 else 1;have hG:∀ p,0≤ g p:=by
  intro p;simp only[g];split_ifs
  · exact (qd _).1
  · norm_num
 have hZ:∀ p,g p≤3:=by
  intro p;simp only[g];split_ifs
  · exact (qd _).2
  · norm_num
 let f:ℕ→ ℝ:=qe g;have h0h:=hHR f (jF g) (qt hG)
  (fun x y hxy=>zi g hxy)
  (fun p j hp hj=>by dsimp only[f];rw[qV hp hj];exact hZ p) N hN
 have h04:(2:ℝ)< r_k:=by
  have h1:(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have h2:(2:ℝ)< exp (k:ℝ):=by
   have:=add_one_lt_exp (by norm_num:(1:ℝ)≠0)
   exact lt_of_lt_of_le (by linarith) (exp_le_exp.mpr h1)
  have:=add_one_lt_exp (by linarith:exp (k:ℝ)≠0)
  linarith
 let b:ℕ:=Nat.ceil r_k-1;have h0r:b+1=Nat.ceil r_k:=by
  have h0e:2≤ Nat.ceil r_k:=by
   have:(2:ℝ)<(Nat.ceil r_k:ℝ):=lt_of_lt_of_le h04 (Nat.le_ceil _)
   have:2< Nat.ceil r_k:=by exact_mod_cast this
   omega
  omega
 have hW:∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ) ≤ 72+35*C_pnt+(1/5:ℝ)*log θ:=by
  let S:Finset ℕ:=(Icc 1 N).filter Nat.Prime;let S₁:Finset ℕ:=S.filter (fun p=>p≤ a);let S₂:Finset ℕ:=S.filter (fun p=>¬ p≤ a);have h0i:∑ p∈S,(f p-1)/(p:ℝ) =(∑ p∈S₁,(f p-1)/(p:ℝ)) + ∑ p∈S₂,(f p-1)/(p:ℝ):=
   (sum_filter_add_sum_filter_not S (fun p=>p≤ a) _).symm
  have h0f:∑ p∈S₁,(f p-1)/(p:ℝ)≤66+(1/5:ℝ)*log θ:=by
   have h0s:S₁⊆(Icc 1 a).filter Nat.Prime:=(by intro p hp;rcases mem_filter.mp hp with ⟨hpS,hpa⟩;rcases mem_filter.mp hpS with ⟨hpIcc,ho⟩;exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpIcc).1,hpa⟩,ho⟩);have h0j:∑ p∈S₁,(f p-1)/(p:ℝ) ≤ 2 * ∑ p∈(Icc 1 a).filter Nat.Prime,(1:ℝ)/(p:ℝ):=by
    rw[mul_sum]
    calc ∑ p∈S₁,(f p-1)/(p:ℝ)
        ≤ ∑ p∈S₁,2*((1:ℝ)/(p:ℝ)):=by
          refine sum_le_sum fun p hp=>?_
          have ho:p.Prime:=(mem_filter.mp (mem_filter.mp hp).1).2;dsimp only[f];rw[qD ho];have h0t:g p-1≤2:=by linarith[hZ p]
          have h07:(0:ℝ)<(p:ℝ):=by exact_mod_cast ho.pos
          rw[mul_one_div];exact dR h0t h07.le
      _≤∑ p∈(Icc 1 a).filter Nat.Prime,2*((1:ℝ)/(p:ℝ)):=
          sum_le_sum_of_subset_of_nonneg h0s fun _ _ _=>by positivity
   have hm2:=(abs_le.mp (hMertens2 a hV)).2;have h00:log (a:ℝ)≤2 * θ ^ ((1:ℝ)/10):=by
    have h14:(a:ℝ)< exp (θ ^ ((1:ℝ)/10))+1:=
     Nat.ceil_lt_add_one (eP _).le
    have h1:(a:ℝ)≤ exp (θ ^ ((1:ℝ)/10)+1):=by
     rw[exp_add];have he1:(2:ℝ)≤ exp 1:=by
      have:=aE (1:ℝ)
      linarith
     nlinarith[hK]
    have h2:log (a:ℝ)≤ θ ^ ((1:ℝ)/10)+1:=by
     calc log (a:ℝ)
         ≤ log (exp (θ ^ ((1:ℝ)/10)+1)):=lL h06 h1
       _ = θ ^ ((1:ℝ)/10)+1:=log_exp _
    linarith
   have h0k:log (log (a:ℝ))≤1+(1/10:ℝ)*log θ:=by
    have h1:log (log (a:ℝ))≤ log (2 * θ ^ ((1:ℝ)/10)):=
     lL (by linarith) h00
    rw[log_mul (by norm_num) (by positivity),log_rpow hθ_pos] at h1;have h17:log 2≤1:=by rw[← log_exp 1];exact lL (by norm_num) (by linarith[aE (1:ℝ)])
    linarith
   linarith
  have h0g:∑ p∈S₂,(f p-1)/(p:ℝ)≤6+35*C_pnt:=by
   let T:Finset ℕ:=(Ioc a b).filter Nat.Prime;have h08:T⊆S₂:=by
    intro p hp;rcases mem_filter.mp hp with ⟨hp_ioc,ho⟩;rcases mem_Ioc.mp hp_ioc with ⟨hpa,hpb⟩;have h0u:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by omega);have h09:p< N:=by exact_mod_cast lt_of_lt_of_le h0u hNk
    exact mem_filter.mpr ⟨mem_filter.mpr
     ⟨mem_Icc.mpr ⟨ho.one_le,h09.le⟩,ho⟩,not_le.mpr hpa⟩
   have h0a:∑ p∈S₂,(f p-1)/(p:ℝ) = ∑ p∈T,(f p-1)/(p:ℝ):=by
    rw[← sum_sdiff h08];have h0l:∑ p∈S₂ \ T,(f p-1)/(p:ℝ)=0:=by
     refine sum_eq_zero fun p hp=>?_
     rcases mem_sdiff.mp hp with ⟨hpS2,hpnotT⟩
     rcases mem_filter.mp hpS2 with ⟨hpS,hpa_gt⟩
     have ho:p.Prime:=(mem_filter.mp hpS).2;have h05 : ¬ (p:ℝ)< r_k:=by
      intro hlt;have hpb:p≤ b:=by
       have:p< Nat.ceil r_k:=Nat.lt_ceil.mpr hlt
       omega
      exact hpnotT (mem_filter.mpr ⟨mem_Ioc.mpr ⟨not_le.mp hpa_gt,hpb⟩,ho⟩)
     dsimp only[f];rw[qD ho];simp[g,if_neg h05]
    rw[h0l,zero_add]
   rw[h0a]
   by_cases hab:a≤ b
   ·
    have h0m:∑ p∈T,(f p-1)/(p:ℝ) =(4/3:ℝ)*(∑ p∈T,cos (θ * log (p:ℝ))/(p:ℝ)) +(2/3:ℝ)*(∑ p∈T,cos ((2 * θ)*log (p:ℝ))/(p:ℝ)):=by
     rw[mul_sum,mul_sum,← sum_add_distrib];refine sum_congr rfl fun p hp=>?_
     rcases mem_filter.mp hp with ⟨hp_ioc,ho⟩
     rcases mem_Ioc.mp hp_ioc with ⟨_,hpb⟩
     have h0v:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by omega);dsimp only[f];rw[qD ho];simp only[g,if_pos h0v];rw[qx];have h0w:2*(θ * log (p:ℝ))=(2 * θ)*log (p:ℝ):=by ring
     rw[h0w];ring
    rw[h0m];have h0n:=hOsc hθ_pos.ne' hV hab hθloga_ge1;have h0o:=hOsc (by linarith:2 * θ≠0) hV hab h2θloga_ge1;have h1:∑ p∈T,cos (θ * log (p:ℝ))/(p:ℝ)≤3+16*C_pnt:=by
     have hle:=(abs_le.mp h0n).2;have h0b:4*C_pnt*(|θ| + 3)≤16*C_pnt * θ:=(by rw[abs_of_pos hθ_pos];nlinarith)
     have h0x:(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10≤16*C_pnt:=by
      calc (4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10
          ≤ (16*C_pnt * θ) / θ:=
            div_le_div₀ (by positivity) h0b hθ_pos hH
        _=16*C_pnt:=mul_div_cancel_right₀ _ hθ_pos.ne'
     linarith
    have h2:∑ p∈T,cos ((2 * θ)*log (p:ℝ))/(p:ℝ)≤3+20*C_pnt:=by
     have hle:=(abs_le.mp h0o).2;have h0b:4*C_pnt*(|2 * θ| + 3)≤20*C_pnt * θ:=(by rw[abs_of_pos (by linarith)];nlinarith)
     have h0x:(4*C_pnt*(|2 * θ| + 3))/(log (a:ℝ))^10≤20*C_pnt:=by
      calc (4*C_pnt*(|2 * θ| + 3))/(log (a:ℝ))^10
          ≤ (20*C_pnt * θ) / θ:=
            div_le_div₀ (by positivity) h0b hθ_pos hH
        _=20*C_pnt:=mul_div_cancel_right₀ _ hθ_pos.ne'
     linarith
    linarith
   ·
    have h02:T = ∅:=by
     simp only[T,Ioc_eq_empty (by omega : ¬ a< b),filter_empty]
    rw[h02,sum_empty];linarith
  linarith
 have h0c:∑ n∈Icc 1 N,f n ≤ qJ*exp (72+35*C_pnt)*(N:ℝ) * θ ^ ((1:ℝ)/5):=by
  have hX:exp (72+35*C_pnt+(1/5:ℝ)*log θ) =exp (72+35*C_pnt) * θ ^ ((1:ℝ)/5):=(by rw[exp_add,rpow_def_of_pos hθ_pos];congr 2;ring)
  calc ∑ n∈Icc 1 N,f n
      ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)):=h0h
    _≤ qJ*(N:ℝ)*exp (72+35*C_pnt+(1/5:ℝ)*log θ):=
        mL (exp_le_exp.mpr hW) (by positivity)
    _=qJ*exp (72+35*C_pnt)*(N:ℝ) * θ ^ ((1:ℝ)/5):=by rw[hX];ring
 have h03:∀ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2 ≤ (3:ℝ)^(-((1 - ε₁)*(k:ℝ)))*f n:=by
  intro n hn;have h0y:1≤ n:=(mem_Icc.mp (hB_sub hn)).1;have hn0:n≠0:=by omega
  let P_k:Finset ℕ:=n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< r_k);have h0p:f n=(1/3:ℝ)^(q2 r_k n) *(q1 θ (q0 r_k n))^2:=by
   simp only[f,qe,if_neg hn0];rw[← prod_filter_mul_prod_filter_not n.primeFactors (fun p:ℕ=>(p:ℝ)< r_k)];have h0z:∏ p∈n.primeFactors.filter (fun p:ℕ=>¬ (p:ℝ)< r_k),g p=1:=by
    refine prod_eq_one fun p hp=>?_
    simp only[g,if_neg (mem_filter.mp hp).2]
   rw[h0z,mul_one];have hlo:∏ p∈P_k,g p =(∏ _p∈P_k,(1/3:ℝ))*(∏ p∈P_k,(1+2*cos (θ * log (p:ℝ)))^2):=by
    rw[← prod_mul_distrib];refine prod_congr rfl fun p hp=>?_
    simp only[g,if_pos (mem_filter.mp hp).2]
   rw[hlo,prod_const];unfold q1 q2;rw[qj,prod_pow]
  have hY:(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2 =(3:ℝ)^(-(q2 r_k n:ℝ))*f n:=by
   rw[h0p,← mul_assoc];congr 1;have h13:(1/3:ℝ)^(q2 r_k n)=(3:ℝ)^(-(q2 r_k n:ℝ)):=by rw[show (1/3:ℝ)=(3:ℝ)^(-(1:ℝ)) by norm_num,← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤3)];congr 1;ring
   rw[h13,← rpow_add (by norm_num:(0:ℝ)<3)];congr 1;ring
  rw[hY];have h0q:(3:ℝ)^(-(q2 r_k n:ℝ))≤(3:ℝ)^(-((1 - ε₁)*(k:ℝ))):=
   rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤3) (by linarith[hB_om n hn])
  exact mR h0q (qt hG n)
 calc ∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2
     ≤ ∑ n∈B,(3:ℝ)^(-((1 - ε₁)*(k:ℝ)))*f n:=sum_le_sum h03
   _=(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * ∑ n∈B,f n:=(mul_sum _ _ _).symm
   _≤(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * ∑ n∈Icc 1 N,f n:=by refine mL ?_ (by positivity);exact sum_le_sum_of_subset_of_nonneg hB_sub fun n _ _=>qt hG n
   _≤(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) *(qJ*exp (72+35*C_pnt)*(N:ℝ) * θ ^ ((1:ℝ)/5)):=
       mL h0c (by positivity)
   _=(3:ℝ)^(-((1 - ε₁)*(k:ℝ)))*qJ*exp (72+35*C_pnt)*(N:ℝ) *θ ^ ((1:ℝ)/5):=by ring
lemma jb
  (hMertens2:∀ N:ℕ,2≤ N →
   |∑ p∈(Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32)
  {qJ:ℝ} (hCHR:0< qJ)
  (hHR:∀ (f:ℕ→ ℝ),f 1=1→(∀ n,0≤ f n) → (∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b) → (∀ p k,p.Prime→1≤ k→ f (p^k)≤3) → ∀ (N:ℕ),2≤ N → ∑ n∈Icc 1 N,f n ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)))
  {C_pnt:ℝ} (hCpnt_pos:0< C_pnt)
  (hOsc:∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * log (a:ℝ) →
   |∑ p∈(Ioc a b).filter Nat.Prime,cos (θ * log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10) :
  ∃ C_L5:ℝ,0< C_L5 ∧∀ {N k s₀:ℕ} {w η ε₁:ℝ} {B:Finset ℕ},2≤ N→1≤ k→1≤ s₀→ s₀≤ k → 2≤ w→ exp ((s₀:ℝ)+2)≤ w → 0< η→ η≤1 → 0< ε₁→ ε₁≤1/4 → exp (exp (k:ℝ))≤(N:ℝ) → B⊆Icc 1 N → (∀ n∈B,(1 - ε₁)*(k:ℝ)≤(q2 (exp (exp (k:ℝ))) n:ℝ) ∧∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 (exp (exp (k:ℝ))) n:ℝ) -
      (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ)) → ∑ n∈B,(3:ℝ)^(-(2*(q2 (exp (exp (k:ℝ))) n:ℝ))) *∫ θ : ℝ in Set.Ioc (exp (-(k:ℝ))*w) (1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ C_L5*(N:ℝ) *(exp (-(k:ℝ)) +(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))):=by
 let β : ℝ:=(19:ℝ)/20*log 3;have hβ_gt1:1< β:=z9;let C_A:ℝ:=(3:ℝ)^((19:ℝ)/10)*qJ*exp (6+35*C_pnt)/(β - 1);let C_B:ℝ:=qJ*exp (72+35*C_pnt)*(5/6:ℝ);let C_L5:ℝ:=max C_A C_B;have hZ:0< C_A:=by
  simp only[C_A]
  have:0< β - 1:=by linarith
  positivity
 have h0f:0< C_B:=by simp only[C_B];positivity
 refine ⟨C_L5,lt_of_lt_of_le hZ (le_max_left _ _),?_⟩;intro N k s₀ w η ε₁ B hN hk hs₀ hs₀k hw2 hw_exp hη_pos hη_le hε₁_pos hε₁_le hNk hB_sub hB_prop;let _:=hε₁_pos;let _:=hε₁_le;set r_k:ℝ:=exp (exp (k:ℝ));set A₁:ℝ:=exp (-(k:ℝ))*w;set A₂:ℝ:=1 / η;have hK:0< A₁:=mul_pos (eP _) (by linarith);have h00:(1:ℝ)≤ A₂:=(one_le_div hη_pos).mpr hη_le;let F:ℝ→ ℝ:=fun θ =>∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2;have h02:Continuous F:=by
  refine continuous_finsetSum B fun n _=>?_
  unfold q1
  fun_prop
 have hO:∀ θ : ℝ,0≤ F θ:=fun θ =>sum_nonneg fun n _=>mul_nonneg (by positivity) (sq_nonneg _);have ho:∀ a b:ℝ,IntegrableOn F (Set.Ioc a b) volume:=fun a b =>(h02.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self;have h0c:∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2 =∫ θ : ℝ in Set.Ioc A₁ A₂,F θ:=by
  have h06:∀ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2 =∫ θ : ℝ in Set.Ioc A₁ A₂,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2:=fun n _ =>(integral_const_mul _ _).symm;rw[sum_congr rfl h06];symm;refine integral_finsetSum B fun n _=>?_
  have hcn:Continuous (fun θ : ℝ =>(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(q1 θ (q0 r_k n))^2):=(by unfold q1;fun_prop);exact hcn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
 rw[h0c];have h0i:∫ θ : ℝ in Set.Ioc A₁ A₂,F θ ≤ (∫ θ : ℝ in Set.Ioc A₁ 1,F θ)+(∫ θ : ℝ in Set.Ioc 1 A₂,F θ):=by
  have h0j:Set.Ioc A₁ A₂⊆Set.Ioc A₁ 1∪Set.Ioc 1 A₂:=by
   intro θ ⟨h1,h2⟩
   by_cases hθ1 : θ≤1
   · exact Or.inl ⟨h1,hθ1⟩
   · exact Or.inr ⟨not_le.mp hθ1,h2⟩
  have h0d:Disjoint (Set.Ioc A₁ 1) (Set.Ioc 1 A₂):=
   Set.Ioc_disjoint_Ioc_of_le le_rfl
  calc ∫ θ : ℝ in Set.Ioc A₁ A₂,F θ
      ≤ ∫ θ : ℝ in Set.Ioc A₁ 1∪Set.Ioc 1 A₂,F θ:=
        setIntegral_mono_set ((ho A₁ 1).union (ho 1 A₂))
          (Filter.Eventually.of_forall hO) (Filter.Eventually.of_forall h0j)
    _=(∫ θ : ℝ in Set.Ioc A₁ 1,F θ)+(∫ θ : ℝ in Set.Ioc 1 A₂,F θ):=
        setIntegral_union h0d measurableSet_Ioc (ho A₁ 1) (ho 1 A₂)
 have h0g:∫ θ : ℝ in Set.Ioc A₁ 1,F θ≤ C_A*(N:ℝ)*exp (-(k:ℝ)):=by
  by_cases hA1_lt:A₁<1
  ·
   let K_A:ℝ:=(3:ℝ)^((19:ℝ)/10)*qJ*exp (6+35*C_pnt)*(N:ℝ)
   have h07:0≤ K_A:=by simp only[K_A];positivity
   have hG:ContinuousOn (fun θ : ℝ=>K_A*(exp (k:ℝ) * θ)^(-β))
     (Set.Icc A₁ 1):=by
    refine continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) ?_);intro θ hθ
    left
    exact (mul_pos (eP _) (lt_of_lt_of_le hK hθ.1)).ne'
   have hH:IntegrableOn (fun θ : ℝ=>K_A*(exp (k:ℝ) * θ)^(-β))
     (Set.Ioc A₁ 1) volume:=
    (hG.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
   have hX:∫ θ : ℝ in Set.Ioc A₁ 1,F θ ≤ ∫ θ : ℝ in Set.Ioc A₁ 1,K_A*(exp (k:ℝ) * θ)^(-β):=by
    refine setIntegral_mono_on (ho A₁ 1) hH measurableSet_Ioc fun θ hθ=>?_
    exact jq hCHR hHR hCpnt_pos hOsc hN hk hs₀ hs₀k hw_exp hNk hB_sub
     (fun n hn=>(hB_prop n hn).2) hθ.1 hθ.2
   have hY:∫ θ : ℝ in Set.Ioc A₁ 1,K_A*(exp (k:ℝ) * θ)^(-β) ≤ K_A*(exp (-(k:ℝ))/(β - 1)):=by
    rw[← intervalIntegral.integral_of_le hA1_lt.le,intervalIntegral.integral_const_mul];refine mL ?_ h07;have h08:∫ θ : ℝ in A₁..1,(exp (k:ℝ) * θ)^(-β) =(exp (k:ℝ))^(-β) * ∫ θ : ℝ in A₁..1,θ ^ (-β):=by
     rw[← intervalIntegral.integral_const_mul];refine intervalIntegral.integral_congr fun θ hθ=>?_
     rw[Set.uIcc_of_le hA1_lt.le] at hθ;exact mul_rpow (eP _).le (lt_of_lt_of_le hK hθ.1).le
    rw[h08];have hV:∫ θ : ℝ in A₁..1,θ ^ (-β)=(A₁^(1 - β)-1)/(β - 1):=by
     rw[integral_rpow (Or.inr ⟨by linarith,fun h0=>by
      rw[Set.uIcc_of_le hA1_lt.le] at h0;linarith[h0.1]⟩)]
     rw[one_rpow];have h2 : -β + 1=1 - β:=by ring
     rw[h2];have hne : β - 1≠0:=by linarith
     have h0k:1 - β≠0:=by linarith
     field_simp[hne,h0k];ring
    rw[hV];have h03:(A₁^(1 - β)-1)/(β - 1)≤ A₁^(1 - β)/(β - 1):=
     dR (by linarith) (by linarith)
    have h0e:(exp (k:ℝ))^(-β)*A₁^(1 - β)≤ exp (-(k:ℝ)):=by
     have h04:A₁^(1 - β)=(exp (-(k:ℝ)))^(1 - β)*w^(1 - β):=
      mul_rpow (eP _).le (by linarith)
     rw[h04,← mul_assoc];have hW:(exp (k:ℝ))^(-β)*(exp (-(k:ℝ)))^(1 - β) =exp (-(k:ℝ)):=by rw[← exp_mul,← exp_mul,← exp_add];congr 1;ring
     rw[hW];have h09:w^(1 - β)≤1:=
      rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
     exact mul_le_of_le_one_right (eP _).le h09
    calc (exp (k:ℝ))^(-β)*((A₁^(1 - β)-1)/(β - 1))
        ≤ (exp (k:ℝ))^(-β)*(A₁^(1 - β)/(β - 1)):=
          mL h03 (by positivity)
      _=((exp (k:ℝ))^(-β)*A₁^(1 - β))/(β - 1):=by ring
      _≤ exp (-(k:ℝ))/(β - 1):=
          dR h0e (by linarith)
   calc ∫ θ : ℝ in Set.Ioc A₁ 1,F θ
       ≤ K_A*(exp (-(k:ℝ))/(β - 1)):=hX.trans hY
     _=C_A*(N:ℝ)*exp (-(k:ℝ)):=by simp only[K_A,C_A];ring
  ·
   have h0a:Set.Ioc A₁ 1 = ∅:=Set.Ioc_eq_empty hA1_lt
   rw[h0a,setIntegral_empty];positivity
 have h0h:∫ θ : ℝ in Set.Ioc 1 A₂,F θ ≤ C_B*(N:ℝ)*((3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))):=by
  let K_B:ℝ:=(3:ℝ)^(-((1 - ε₁)*(k:ℝ)))*qJ*exp (72+35*C_pnt)*(N:ℝ);have h0b:0≤ K_B:=by simp only[K_B];positivity
  have hG:ContinuousOn (fun θ : ℝ=>K_B * θ ^ ((1:ℝ)/5)) (Set.Icc 1 A₂):=by
   refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id ?_);intro θ hθ
   left;linarith[hθ.1]
  have hH:IntegrableOn (fun θ : ℝ=>K_B * θ ^ ((1:ℝ)/5)) (Set.Ioc 1 A₂) volume:=
   (hG.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hX:∫ θ : ℝ in Set.Ioc 1 A₂,F θ ≤ ∫ θ : ℝ in Set.Ioc 1 A₂,K_B * θ ^ ((1:ℝ)/5):=by
   refine setIntegral_mono_on (ho 1 A₂) hH measurableSet_Ioc fun θ hθ=>?_
   exact jo hMertens2 hCHR hHR hCpnt_pos hOsc hN hk hNk hB_sub
    (fun n hn=>(hB_prop n hn).1) hθ.1
  have hY:∫ θ : ℝ in Set.Ioc 1 A₂,K_B * θ ^ ((1:ℝ)/5) ≤ K_B*((5/6:ℝ) * η ^ (-(6/5:ℝ))):=by
   rw[← intervalIntegral.integral_of_le h00,intervalIntegral.integral_const_mul];refine mL ?_ h0b;rw[integral_rpow (Or.inl (by norm_num:(-1:ℝ)<1/5)),one_rpow];have h15:(1:ℝ)/5+1=6/5:=by norm_num
   rw[h15];have h05:A₂^((6:ℝ)/5) = η ^ (-(6/5:ℝ)):=by simp only[A₂,one_div];rw[inv_rpow hη_pos.le,rpow_neg hη_pos.le]
   rw[h05];linarith
  calc ∫ θ : ℝ in Set.Ioc 1 A₂,F θ
      ≤ K_B*((5/6:ℝ) * η ^ (-(6/5:ℝ))):=hX.trans hY
    _=C_B*(N:ℝ)*((3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))):=by simp only[K_B,C_B];ring
 have h1:C_A*(N:ℝ)*exp (-(k:ℝ))≤ C_L5*(N:ℝ)*exp (-(k:ℝ)):=
  mR (mR (le_max_left C_A C_B) (by positivity))
   (eP _).le
 have h2:C_B*(N:ℝ)*((3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))) ≤ C_L5*(N:ℝ)*((3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))):=
  mR (mR (le_max_right C_A C_B) (by positivity))
   (by positivity)
 linarith
lemma zA
  {C_L5:ℝ} {N k:ℕ} {w η ε₁:ℝ} {B:Finset ℕ}
  (hCL5:0< C_L5) (hw_pos:0< w) (hη_pos:0< η)
  (hcond:(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)))
  (havg:∑ n∈B,(3:ℝ)^(-(2*(q2 (exp (exp (k:ℝ))) n:ℝ))) *∫ θ : ℝ in Set.Ioc (exp (-(k:ℝ))*w) (1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ C_L5*(N:ℝ) *(exp (-(k:ℝ)) +(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ)))) :
  ((B.filter (fun n =>3*(3:ℝ)^(2*(q0 (exp (exp (k:ℝ))) n).primeFactors.card) *(exp (-(k:ℝ))*w) < ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2)).card:ℝ) ≤ 4*C_L5*(N:ℝ)/w:=by
 set r_k:ℝ:=exp (exp (k:ℝ));set A₁:ℝ:=exp (-(k:ℝ))*w;set A₂:ℝ:=1 / η;have hW:0< A₁:=mul_pos (eP _) hw_pos;have hX:0< A₂:=by positivity
 let B_bad:Finset ℕ:=B.filter (fun n =>3*(3:ℝ)^(2*(q0 r_k n).primeFactors.card)*A₁ < ∫ θ : ℝ in (-A₂)..A₂,(q1 θ (q0 r_k n))^2);have hH:∀ n∈B_bad,(1/2:ℝ)*A₁ ≤ (3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2:=by
  intro n hn;have hlt:=(mem_filter.mp hn).2;let m:=q0 r_k n;have ho:Continuous (fun θ : ℝ=>(q1 θ m)^2):=by unfold q1;fun_prop
  have h02:∀ θ : ℝ,(q1 (-θ) m)^2=(q1 θ m)^2:=fun θ=>by
   rw[zd]
  have h09:∫ θ : ℝ in (-A₂)..A₂,(q1 θ m)^2 =2 * ∫ θ : ℝ in (0:ℝ)..A₂,(q1 θ m)^2:=
   zu ho h02 A₂
  let c:=min A₁ A₂;have h03:0≤ c:=le_min hW.le hX.le;have h05:∫ θ : ℝ in (0:ℝ)..A₂,(q1 θ m)^2 =(∫ θ : ℝ in (0:ℝ)..c,(q1 θ m)^2) +(∫ θ : ℝ in c..A₂,(q1 θ m)^2):=
   (intervalIntegral.integral_add_adjacent_intervals
    (ho.intervalIntegrable 0 c) (ho.intervalIntegrable c A₂)).symm
  have h0a:∫ θ : ℝ in (0:ℝ)..c,(q1 θ m)^2 ≤ (3:ℝ)^(2*m.primeFactors.card)*A₁:=by
   have h00:∫ θ : ℝ in (0:ℝ)..c,(q1 θ m)^2 ≤ ∫ _θ : ℝ in (0:ℝ)..c,(3:ℝ)^(2*m.primeFactors.card):=by
    refine intervalIntegral.integral_mono_on h03 (ho.intervalIntegrable 0 c)
     intervalIntegrable_const fun θ _=>?_
    have h06:=jJ θ m;rw[← sq_abs (q1 θ m)]
    calc |q1 θ m| ^ 2
        ≤ ((3:ℝ)^m.primeFactors.card)^2:=
          sq_le_sq' (by linarith[abs_nonneg (q1 θ m)]) h06
      _=(3:ℝ)^(2*m.primeFactors.card):=by rw[← pow_mul,mul_comm]
   rw[intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h00
   calc ∫ θ : ℝ in (0:ℝ)..c,(q1 θ m)^2
       ≤ c*(3:ℝ)^(2*m.primeFactors.card):=h00
     _≤ A₁*(3:ℝ)^(2*m.primeFactors.card):=
         mR (min_le_left A₁ A₂) (by positivity)
     _=(3:ℝ)^(2*m.primeFactors.card)*A₁:=by ring
  have h08:∫ θ : ℝ in c..A₂,(q1 θ m)^2 =∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ m)^2:=by
   by_cases hle:A₁≤ A₂
   ·
    have hK:c=A₁:=min_eq_left hle
    rw[hK,intervalIntegral.integral_of_le hle]
   ·
    have hK:c=A₂:=min_eq_right (le_of_not_ge hle)
    rw[hK,intervalIntegral.integral_same,Set.Ioc_eq_empty (by linarith),setIntegral_empty]
  have hG:(3:ℝ)^(2*m.primeFactors.card)*A₁ < 2 * ∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ m)^2:=(by linarith);have hO:m.primeFactors.card=q2 r_k n:=qH r_k n;have hV:(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *(3:ℝ)^(2*m.primeFactors.card)=1:=by
   rw[hO,← rpow_natCast,← rpow_add (by norm_num:(0:ℝ)<3)];push_cast;have : -(2*(q2 r_k n:ℝ))+2*(q2 r_k n:ℝ)=0:=by ring
   rw[this,rpow_zero]
  have h0b:=mL hG.le
   (by positivity:(0:ℝ)≤(3:ℝ)^(-(2*(q2 r_k n:ℝ))))
  have h0c:(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *((3:ℝ)^(2*m.primeFactors.card)*A₁)=A₁:=(by rw[← mul_assoc,hV,one_mul]);linarith
 have hY:(B_bad.card:ℝ)*((1/2:ℝ)*A₁) ≤ ∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2:=by
  calc (B_bad.card:ℝ)*((1/2:ℝ)*A₁)
      = ∑ _n∈B_bad,(1/2:ℝ)*A₁:=by rw[sum_const,nsmul_eq_mul]
    _≤∑ n∈B_bad,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2:=
        sum_le_sum hH
    _≤∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2:=by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _=>?_
        exact mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioc fun _ _=>sq_nonneg _)
 have hZ:∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2 ≤ 2*C_L5*(N:ℝ)*exp (-(k:ℝ)):=by
  calc ∑ n∈B,(3:ℝ)^(-(2*(q2 r_k n:ℝ))) *∫ θ : ℝ in Set.Ioc A₁ A₂,(q1 θ (q0 r_k n))^2
      ≤ C_L5*(N:ℝ) *(exp (-(k:ℝ)) +(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))):=havg
    _≤ C_L5*(N:ℝ)*(exp (-(k:ℝ))+exp (-(k:ℝ))):=
        mL (by linarith) (by positivity)
    _=2*C_L5*(N:ℝ)*exp (-(k:ℝ)):=by ring
 have h07:(B_bad.card:ℝ)*((1/2:ℝ)*(exp (-(k:ℝ))*w)) ≤ 2*C_L5*(N:ℝ)*exp (-(k:ℝ)):=hY.trans hZ;rw[le_div_iff₀ hw_pos];have h04:0< exp (-(k:ℝ)):=eP _;nlinarith
lemma vh
  (hMertens2:∀ N:ℕ,2≤ N →
   |∑ p∈(Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ)-log (log (N:ℝ))|≤32)
  {qJ:ℝ} (hCHR:0< qJ)
  (hHR:∀ (f:ℕ→ ℝ),f 1=1→(∀ n,0≤ f n) → (∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b) → (∀ p k,p.Prime→1≤ k→ f (p^k)≤3) → ∀ (N:ℕ),2≤ N → ∑ n∈Icc 1 N,f n ≤ qJ*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)))
  {C_pnt:ℝ} (hCpnt_pos:0< C_pnt)
  (hOsc:∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * log (a:ℝ) →
   |∑ p∈(Ioc a b).filter Nat.Prime,cos (θ * log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10) :
  ∃ C_L5_bad:ℝ,0< C_L5_bad ∧∀ {N k s₀:ℕ} {w η ε₁:ℝ} {B:Finset ℕ},2≤ N→1≤ k→1≤ s₀→ s₀≤ k → 2≤ w→ exp ((s₀:ℝ)+2)≤ w → 0< η→ η≤1 → 0< ε₁→ ε₁≤1/4 → exp (exp (k:ℝ))≤(N:ℝ) → B⊆Icc 1 N → (∀ n∈B,(1 - ε₁)*(k:ℝ)≤(q2 (exp (exp (k:ℝ))) n:ℝ) ∧∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 (exp (exp (k:ℝ))) n:ℝ) -
      (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ)) → (3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)) → ((B.filter (fun n =>3*(3:ℝ)^(2*(q0 (exp (exp (k:ℝ))) n).primeFactors.card) *(exp (-(k:ℝ))*w) < ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2)).card:ℝ) ≤ C_L5_bad*(N:ℝ)/w:=by
 obtain ⟨C_L5,hCL5_pos,hL5⟩:=jb hMertens2 hCHR hHR hCpnt_pos hOsc;refine ⟨4*C_L5,by positivity,?_⟩;intro N k s₀ w η ε₁ B hN hk hs₀ hs₀k hw2 hw_exp hη_pos hη_le hε₁_pos hε₁_le hNk hB_sub hB_prop hcond;exact zA hCL5_pos (by linarith) hη_pos hcond
  (hL5 hN hk hs₀ hs₀k hw2 hw_exp hη_pos hη_le hε₁_pos hε₁_le hNk hB_sub hB_prop)
end P4
section P5
open Real Finset Filter Topology
def qy (N:ℕ) (P:Finset ℕ):Finset ℕ:=
 (Icc 1 N).filter (fun n=>∀ p∈P,¬ p∣n)
lemma zp (m r:ℕ) :
  ∑ k∈range (r+1),(-1:ℝ)^k*(Nat.choose (m+1) k:ℝ) =(-1:ℝ)^r*(Nat.choose m r:ℝ):=by
 induction r with
 | zero=>simp
 | succ r ih =>
  rw[sum_range_succ,ih,Nat.choose_succ_succ];push_cast;ring
lemma z4 (A:Finset ℕ) (D:ℕ) :
  (∑ S∈A.powerset.filter (fun S=>S.card≤2*D+1),(-1:ℝ)^S.card) ≤ (if A = ∅ then (1:ℝ) else 0) ∧(if A = ∅ then (1:ℝ) else 0) ≤ (∑ S∈A.powerset.filter (fun S=>S.card≤2*D),(-1:ℝ)^S.card):=by
 have ho:∀ r:ℕ,∑ S∈A.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card =∑ k∈range (r+1),(-1:ℝ)^k*(Nat.choose A.card k:ℝ):=by
  intro r;have hK:A.powerset.filter (fun S=>S.card≤ r) =(range (r+1)).biUnion (fun k=>A.powersetCard k):=by
   ext S;simp only[mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard];constructor
   · intro ⟨hsub,hle⟩;exact ⟨S.card,by omega,hsub,rfl⟩
   · rintro ⟨k,hlt,hsub,hcard⟩;exact ⟨hsub,by omega⟩
  have hG:Set.PairwiseDisjoint (↑(range (r+1)):Set ℕ) (fun k=>A.powersetCard k):=(by intro k₁ _ k₂ _ hne;change Disjoint _ _;rw[disjoint_left];intro S h1 h2;rw[mem_powersetCard] at h1 h2;exact hne (h1.2.symm.trans h2.2));rw[hK,sum_biUnion hG];refine sum_congr rfl fun k _=>?_
  calc ∑ S∈A.powersetCard k,(-1:ℝ)^S.card
      = ∑ _S∈A.powersetCard k,(-1:ℝ)^k:=
        sum_congr rfl fun S hS=>by rw[(mem_powersetCard.mp hS).2]
    _=((A.powersetCard k).card:ℝ)*(-1:ℝ)^k:=by simp[nsmul_eq_mul]
    _=(-1:ℝ)^k*(Nat.choose A.card k:ℝ):=by rw[card_powersetCard,mul_comm]
 rw[ho (2*D+1),ho (2*D)]
 by_cases hA:A = ∅
 ·
  subst hA
  simp only[card_empty,↓reduceIte];have h0:∀ r:ℕ,∑ k∈range (r+1),(-1:ℝ)^k*(Nat.choose 0 k:ℝ)=1:=by
   intro r;rw[sum_range_succ'];simp only[pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one];have hz:∑ k∈range r,(-1:ℝ)^(k+1)*(Nat.choose 0 (k+1):ℝ)=0:=
    sum_eq_zero fun k _=>by simp
   linarith
  rw[h0,h0];exact ⟨le_rfl,le_rfl⟩
 ·
  have hV:0< A.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hA)
  obtain ⟨m,hm⟩ : ∃ m:ℕ,A.card=m+1:=⟨A.card-1,by omega⟩;simp only[hA,↓reduceIte,hm];rw[zp m (2*D+1),zp m (2*D)];constructor
  ·
   have hO:(-1:ℝ)^(2*D+1)=-1:=by rw[pow_succ,pow_mul];norm_num
   have hnn:(0:ℝ)≤(Nat.choose m (2*D+1):ℝ):=by positivity
   rw[hO];linarith
  ·
   have hH:(-1:ℝ)^(2*D)=1:=by rw[pow_mul];norm_num
   rw[hH];positivity
lemma zX {S:Finset ℕ} (hS:∀ p∈S,p.Prime) {n:ℕ} :
  (∏ p∈S,p)∣n↔∀ p∈S,p∣n:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | insert p s hp ih =>
  have hpp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);rw[prod_insert hp];have hG:Nat.Coprime p (∏ q∈s,q):=by
   refine Nat.Coprime.prod_right fun q hq=>?_
   have hqp:q.Prime:=hs q hq;have hne:p≠q:=fun h=>hp (h ▸ hq);exact (Nat.coprime_primes hpp hqp).mpr hne
  have ho:p*(∏ q∈s,q)∣n↔p∣n∧(∏ q∈s,q)∣n:=
   ⟨fun h=>⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,fun ⟨h1,h2⟩=>hG.mul_dvd_of_dvd_of_dvd h1 h2⟩
  rw[ho];simp only[mem_insert,forall_eq_or_imp,ih hs]
lemma jK (N d:ℕ) (hd:0< d) :
  ((Icc 1 N).filter (fun n=>d∣n)).card=N/d:=by
 have ho:(Icc 1 N).filter (fun n=>d∣n) =(Icc 1 (N/d)).image (fun k=>d*k):=by
  ext n;simp only[mem_filter,mem_Icc,mem_image];constructor
  ·
   rintro ⟨⟨hn1,hnN⟩,⟨k,rfl⟩⟩
   refine ⟨k,⟨?_,?_⟩,rfl⟩
   ·
    by_contra hk0
    have:k=0:=by omega
    subst this;simp at hn1
   · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
  ·
   rintro ⟨k,⟨hk1,hkN⟩,rfl⟩
   refine ⟨⟨?_,?_⟩,dvd_mul_right d k⟩
   · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (by omega))
   · have:=(Nat.le_div_iff_mul_le hd).mp hkN;linarith
 rw[ho,card_image_of_injective _ (fun a b hab=>Nat.eq_of_mul_eq_mul_left hd hab),Nat.card_Icc];exact Nat.add_sub_cancel (N/d) 1
lemma v9 (P:Finset ℕ) (r:ℕ) :
  ((P.powerset.filter (fun S=>S.card≤ r)).card:ℝ)≤((P.card:ℝ)+1)^r:=by
 induction r with
 | zero =>
  have hG:P.powerset.filter (fun S=>S.card≤0) = {∅}:=(by ext S;simp only[mem_filter,mem_powerset,mem_singleton,Nat.le_zero,card_eq_zero];exact ⟨fun h=>h.2,fun h=>⟨h ▸ empty_subset P,h⟩⟩);rw[hG];simp
 | succ r ih =>
  have hG:P.powerset.filter (fun S=>S.card≤ r+1) ⊆ (P.powerset.filter (fun S=>S.card≤ r)) ∪
    (P.biUnion fun p=>(P.powerset.filter (fun S=>S.card≤ r)).image (fun S=>insert p S)):=by
   intro S hS;rw[mem_filter,mem_powerset] at hS;rw[mem_union]
   by_cases hle:S.card≤ r
   · exact Or.inl (mem_filter.mpr ⟨mem_powerset.mpr hS.1,hle⟩)
   ·
    right
    have hne:S.Nonempty:=card_pos.mp (by omega);obtain ⟨p,hpS⟩:=hne;rw[mem_biUnion];refine ⟨p,hS.1 hpS,mem_image.mpr ?_⟩;refine ⟨S.erase p,mem_filter.mpr ⟨mem_powerset.mpr
     ((erase_subset p S).trans hS.1),?_⟩,insert_erase hpS⟩
    have hc:=card_erase_of_mem hpS;omega
  have hH:(P.powerset.filter (fun S=>S.card≤ r+1)).card ≤ (P.card+1)*(P.powerset.filter (fun S=>S.card≤ r)).card:=by
   calc (P.powerset.filter (fun S=>S.card≤ r+1)).card
       ≤ ((P.powerset.filter (fun S=>S.card≤ r)) ∪
           (P.biUnion fun p=>(P.powerset.filter (fun S=>S.card≤ r)).image (fun S=>insert p S))).card:=
         card_le_card hG
     _≤(P.powerset.filter (fun S=>S.card≤ r)).card +(P.biUnion fun p=>(P.powerset.filter (fun S=>S.card≤ r)).image (fun S=>insert p S)).card:=
         card_union_le _ _
     _≤(P.powerset.filter (fun S=>S.card≤ r)).card +∑ p∈P,((P.powerset.filter (fun S=>S.card≤ r)).image (fun S=>insert p S)).card:=by gcongr;exact card_biUnion_le
     _≤(P.powerset.filter (fun S=>S.card≤ r)).card +∑ _p∈P,(P.powerset.filter (fun S=>S.card≤ r)).card:=
         Nat.add_le_add_left (sum_le_sum fun _ _=>card_image_le) _
     _=(P.card+1)*(P.powerset.filter (fun S=>S.card≤ r)).card:=by simp[sum_const,smul_eq_mul];ring
  have ho:((P.powerset.filter (fun S=>S.card≤ r+1)).card:ℝ) ≤ ((P.card:ℝ)+1)*((P.powerset.filter (fun S=>S.card≤ r)).card:ℝ):=(by exact_mod_cast hH)
  calc ((P.powerset.filter (fun S=>S.card≤ r+1)).card:ℝ)
      ≤ ((P.card:ℝ)+1)*((P.powerset.filter (fun S=>S.card≤ r)).card:ℝ):=ho
    _≤((P.card:ℝ)+1)*((P.card:ℝ)+1)^r:=by gcongr
    _=((P.card:ℝ)+1)^(r+1):=by rw[pow_succ']
lemma zP (P:Finset ℕ) (_hP:∀ p∈P,0< p) (k:ℕ) :
  (k.factorial:ℝ) * ∑ S∈P.powersetCard k,(1:ℝ)/(∏ p∈S,(p:ℝ)) ≤ (∑ p∈P,(1:ℝ)/(p:ℝ))^k:=by
 classical
 induction k with
 | zero=>simp
 | succ k ih =>
  have hG:((k+1:ℕ):ℝ) * ∑ S∈P.powersetCard (k+1),(1:ℝ)/(∏ p∈S,(p:ℝ)) ≤ (∑ p∈P,(1:ℝ)/(p:ℝ)) * ∑ T∈P.powersetCard k,(1:ℝ)/(∏ p∈T,(p:ℝ)):=by
   have h1:((k+1:ℕ):ℝ) * ∑ S∈P.powersetCard (k+1),(1:ℝ)/(∏ p∈S,(p:ℝ)) =∑ S∈P.powersetCard (k+1),∑ p∈S,(1:ℝ)/(p:ℝ)*((1:ℝ)/(∏ q∈S.erase p,(q:ℝ))):=by
    rw[mul_sum];refine sum_congr rfl fun S hS=>?_
    have hH:S.card=k+1:=(mem_powersetCard.mp hS).2;have hK:∀ p∈S,(1:ℝ)/(p:ℝ)*((1:ℝ)/(∏ q∈S.erase p,(q:ℝ))) =(1:ℝ)/(∏ q∈S,(q:ℝ)):=(by intro p hpS;rw[← mul_prod_erase S (fun q=>(q:ℝ)) hpS];ring);rw[sum_congr rfl hK,sum_const,hH,nsmul_eq_mul]
   rw[h1];let LHS:=(P.powersetCard (k+1)).sigma (fun S=>S);let RHS:=(P.powersetCard k).sigma (fun _T=>P);let φ : (Σ _:Finset ℕ,ℕ)→(Σ _:Finset ℕ,ℕ):=fun x=>⟨x.1.erase x.2,x.2⟩;have hV:∑ S∈P.powersetCard (k+1),∑ p∈S,(1:ℝ)/(p:ℝ)*((1:ℝ)/(∏ q∈S.erase p,(q:ℝ))) =∑ x∈LHS,(1:ℝ)/(x.2:ℝ)*((1:ℝ)/(∏ q∈x.1.erase x.2,(q:ℝ))):=by rw[sum_sigma]
   have hW:(∑ p∈P,(1:ℝ)/(p:ℝ)) * ∑ T∈P.powersetCard k,(1:ℝ)/(∏ q∈T,(q:ℝ)) =∑ y∈RHS,(1:ℝ)/(y.2:ℝ)*((1:ℝ)/(∏ q∈y.1,(q:ℝ))):=by
    rw[sum_sigma,mul_comm,sum_mul];refine sum_congr rfl fun T _=>?_
    rw[mul_sum];refine sum_congr rfl fun p _=>by ring
   rw[hV,hW];have hX:∀ x∈LHS,φ x∈RHS:=by intro x hx;rcases x with ⟨S,p⟩;simp only[LHS,mem_sigma,mem_powersetCard] at hx;simp only[RHS,φ,mem_sigma,mem_powersetCard];refine ⟨⟨(erase_subset p S).trans hx.1.1,?_⟩,hx.1.1 hx.2⟩;have hc:=card_erase_of_mem hx.2;omega
   have hY:∀ x₁∈LHS,∀ x₂∈LHS,φ x₁ = φ x₂→ x₁=x₂:=by
    intro ⟨S₁,p₁⟩ hx₁ ⟨S₂,p₂⟩ hx₂ hφ;simp only[LHS,mem_sigma] at hx₁ hx₂;simp only[φ,Sigma.mk.inj_iff] at hφ;have hp:p₁=p₂:=by simpa using hφ.2
    subst hp;have hS:S₁.erase p₁=S₂.erase p₁:=hφ.1;have h1':S₁=insert p₁ (S₁.erase p₁):=(insert_erase hx₁.2).symm;have h2':S₂=insert p₁ (S₂.erase p₁):=(insert_erase hx₂.2).symm;rw[h1',h2',hS]
   have ho:∑ x∈LHS,(1:ℝ)/(x.2:ℝ)*((1:ℝ)/(∏ q∈x.1.erase x.2,(q:ℝ))) =∑ y∈LHS.image φ,(1:ℝ)/(y.2:ℝ)*((1:ℝ)/(∏ q∈y.1,(q:ℝ))):=(by rw[sum_image hY]);rw[ho];refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hX) ?_
   intro y _ _;positivity
  have hZ:((k+1).factorial:ℝ)=((k+1:ℕ):ℝ)*(k.factorial:ℝ):=(by rw[Nat.factorial_succ];push_cast;ring);have hO:0≤∑ p∈P,(1:ℝ)/(p:ℝ):=sum_nonneg fun _ _=>by positivity
  calc ((k+1).factorial:ℝ) * ∑ S∈P.powersetCard (k+1),(1:ℝ)/(∏ p∈S,(p:ℝ))
      = (k.factorial:ℝ)*(((k+1:ℕ):ℝ) * ∑ S∈P.powersetCard (k+1),(1:ℝ)/(∏ p∈S,(p:ℝ))):=by rw[hZ];ring
    _≤(k.factorial:ℝ)*((∑ p∈P,(1:ℝ)/(p:ℝ)) * ∑ T∈P.powersetCard k,(1:ℝ)/(∏ p∈T,(p:ℝ))):=
        mL hG (by positivity)
    _=(∑ p∈P,(1:ℝ)/(p:ℝ))*((k.factorial:ℝ) * ∑ T∈P.powersetCard k,(1:ℝ)/(∏ p∈T,(p:ℝ))):=by ring
    _≤(∑ p∈P,(1:ℝ)/(p:ℝ))*(∑ p∈P,(1:ℝ)/(p:ℝ))^k:=
        mL ih hO
    _=(∑ p∈P,(1:ℝ)/(p:ℝ))^(k+1):=by rw[pow_succ']
lemma zM (P:Finset ℕ) :
  ∏ p∈P,(1-(1:ℝ)/(p:ℝ)) =∑ S∈P.powerset,(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ)):=by
 classical
 induction P using Finset.induction_on with
 | empty=>simp
 | insert p s hp ih =>
  rw[prod_insert hp,ih,powerset_insert,sum_union (disjoint_left.mpr fun S h1 h2=>by
    obtain ⟨T,_,rfl⟩:=mem_image.mp h2;exact hp (mem_powerset.mp h1 (mem_insert_self p T)))]
  rw[sum_image (fun T₁ hT₁ T₂ hT₂ heq=>by
   have h1:p∉T₁:=fun h=>hp (mem_powerset.mp hT₁ h);have h2:p∉T₂:=fun h=>hp (mem_powerset.mp hT₂ h)
   have:=congr_arg (fun U=>U.erase p) heq
   simpa[erase_insert h1,erase_insert h2] using this)]
  rw[sub_mul,one_mul,mul_sum,sub_eq_add_neg,← sum_neg_distrib];congr 1;refine sum_congr rfl fun T hT=>?_
  have hpT:p∉T:=fun h=>hp (mem_powerset.mp hT h);rw[card_insert_of_notMem hpT,prod_insert hpT,pow_succ];ring
lemma qZ (P:Finset ℕ) (hP:∀ p∈P,0< p)
  {r:ℕ} {M:ℝ} (hM_nn:0≤ M) (hsumM:∑ p∈P,(1:ℝ)/(p:ℝ)≤ M)
  (hrM:6*M≤(r+1:ℝ)) :
  |∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ)) -
   ∏ p∈P,(1-(1:ℝ)/(p:ℝ))|≤(1/2:ℝ)^r:=by
 rw[zM];have hO:∑ S∈P.powerset,(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ)) =(∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))) +(∑ S∈P.powerset.filter (fun S=>r< S.card),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))):=by
  have hV:P.powerset=(P.powerset.filter (fun S=>S.card≤ r)) ∪
    (P.powerset.filter (fun S=>r< S.card)):=by
   ext S;simp only[mem_union,mem_filter];constructor
   ·
    intro hS
    by_cases hle:S.card≤ r
    · exact Or.inl ⟨hS,hle⟩
    · exact Or.inr ⟨hS,by omega⟩
   · rintro (⟨hS,_⟩ | ⟨hS,_⟩) <;> exact hS
  have hG:Disjoint (P.powerset.filter (fun S=>S.card≤ r))
    (P.powerset.filter (fun S=>r< S.card)):=
   disjoint_filter.mpr fun _ _ h1 h2=>by omega
  conv_lhs=>rw[hV]
  exact sum_union hG
 rw[hO,show (∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))) -
   ((∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))) +(∑ S∈P.powerset.filter (fun S=>r< S.card),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ)))) =-(∑ S∈P.powerset.filter (fun S=>r< S.card),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))) by ring,abs_neg]
 have hW:P.powerset.filter (fun S=>r< S.card) =(Icc (r+1) P.card).biUnion (fun k=>P.powersetCard k):=by
  ext S;simp only[mem_filter,mem_powerset,mem_biUnion,mem_Icc,mem_powersetCard];constructor
  ·
   intro ⟨hsub,hgt⟩
   exact ⟨S.card,⟨by omega,card_le_card hsub⟩,hsub,rfl⟩
  ·
   rintro ⟨k,⟨h1,_⟩,hsub,hcard⟩
   exact ⟨hsub,by omega⟩
 have hG:Set.PairwiseDisjoint (↑(Icc (r+1) P.card):Set ℕ) (fun k=>P.powersetCard k):=(by intro k₁ _ k₂ _ hne;change Disjoint _ _;rw[disjoint_left];intro S h1 h2;rw[mem_powersetCard] at h1 h2;exact hne (h1.2.symm.trans h2.2));have hK:∀ k:ℕ,r+1≤ k → ∑ S∈P.powersetCard k,(1:ℝ)/(∏ p∈S,(p:ℝ))≤(1/2:ℝ)^k:=by
  intro k hk;have h1:=zP P hP k;have h2:(∑ p∈P,(1:ℝ)/(p:ℝ))^k≤ M^k:=
   pL (sum_nonneg fun _ _=>by positivity) hsumM k
  have h03:((k:ℝ)/exp 1)^k≤(k.factorial:ℝ):=by
   have h04:=pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k;have h05:(0:ℝ)<(k.factorial:ℝ):=by positivity
   have hX:exp (k:ℝ)=(exp 1)^k:=(by rw[← exp_nat_mul,mul_one]);rw[hX,div_le_iff₀ h05] at h04;rw[div_pow,div_le_iff₀ (pow_pos (eP 1) k)];linarith
  have h06:(0:ℝ)<(k:ℝ):=by exact_mod_cast (by omega:0< k)
  have h00:M≤(k:ℝ)/(2*exp 1):=by
   have h0a:(r+1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
   have he:exp 1<3:=by linarith[exp_one_lt_d9]
   rw[le_div_iff₀ (by positivity)];nlinarith
  have hY:M^k≤((k:ℝ)/(2*exp 1))^k:=
   pL hM_nn h00 k
  have hZ:((k:ℝ)/(2*exp 1))^k=(1/2:ℝ)^k*((k:ℝ)/exp 1)^k:=(by rw[← mul_pow];congr 1;ring);have hH:(0:ℝ)<(k.factorial:ℝ):=by positivity
  rw[← mul_le_mul_iff_right₀ hH]
  calc (k.factorial:ℝ) * ∑ S∈P.powersetCard k,(1:ℝ)/(∏ p∈S,(p:ℝ))
      ≤ M^k:=h1.trans h2
    _≤((k:ℝ)/(2*exp 1))^k:=hY
    _=(1/2:ℝ)^k*((k:ℝ)/exp 1)^k:=hZ
    _≤(1/2:ℝ)^k*(k.factorial:ℝ):=by gcongr
    _=(k.factorial:ℝ)*(1/2:ℝ)^k:=mul_comm _ _
 calc |∑ S∈P.powerset.filter (fun S=>r< S.card),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))|
     ≤ ∑ S∈P.powerset.filter (fun S=>r< S.card),|(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))|:=
       abs_sum_le_sum_abs _ _
   _ = ∑ S∈P.powerset.filter (fun S=>r< S.card),(1:ℝ)/(∏ p∈S,(p:ℝ)):=by
       refine sum_congr rfl fun S hS=>?_
       have ho:(0:ℝ)<∏ p∈S,(p:ℝ):=
         prod_pos fun p hp=>by exact_mod_cast hP p (mem_powerset.mp (mem_filter.mp hS).1 hp)
       rw[abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos ho]
   _ = ∑ k∈Icc (r+1) P.card,∑ S∈P.powersetCard k,(1:ℝ)/(∏ p∈S,(p:ℝ)):=by rw[hW,sum_biUnion hG]
   _≤∑ k∈Icc (r+1) P.card,(1/2:ℝ)^k:=
       sum_le_sum fun k hk=>hK k (mem_Icc.mp hk).1
   _≤(1/2:ℝ)^r:=by
       by_cases hle:r+1≤ P.card
       ·
         have h02:∀ m:ℕ,∑ j∈range m,(1/2:ℝ)^(r+1+j)≤(1/2:ℝ)^r:=by
           intro m;have h1:∑ j∈range m,(1/2:ℝ)^(r+1+j) =(1/2:ℝ)^(r+1) * ∑ j∈range m,(1/2:ℝ)^j:=by
             rw[mul_sum];refine sum_congr rfl fun j _=>by rw[pow_add]
           rw[h1,geom_sum_eq (by norm_num)];have hnn:0≤(1/2:ℝ)^m:=by positivity
           have h07:((1/2:ℝ)^m-1)/((1/2:ℝ)-1)≤2:=by
             have:((1/2:ℝ)^m-1)/((1/2:ℝ)-1)=2*(1-(1/2:ℝ)^m):=by ring
             rw[this];linarith
           calc (1/2:ℝ)^(r+1)*(((1/2:ℝ)^m-1)/((1/2:ℝ)-1))
               ≤ (1/2:ℝ)^(r+1)*2:=mL h07 (by positivity)
             _=(1/2:ℝ)^r:=by rw[pow_succ];ring
         have h08:Icc (r+1) P.card =(range (P.card-r)).image (fun j=>r+1+j):=by
           ext k;simp only[mem_Icc,mem_image,mem_range];constructor
           · intro ⟨h1,h2⟩;exact ⟨k-(r+1),by omega,by omega⟩
           · rintro ⟨j,hj,rfl⟩;omega
         rw[h08,sum_image (fun a _ b _ hab=>by omega)];exact h02 (P.card-r)
       ·
         have h09:Icc (r+1) P.card = ∅:=Icc_eq_empty (by omega)
         rw[h09,sum_empty];positivity
lemma jr (N:ℕ) (P:Finset ℕ) (hP:∀ p∈P,p.Prime) (D:ℕ)
  {M:ℝ} (hM_nn:0≤ M) (hsumM:∑ p∈P,(1:ℝ)/(p:ℝ)≤ M)
  (hDM:6*M≤(2*D+1:ℝ)) :
  (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))-(1/2:ℝ)^(2*D+1)) -
   ((P.card:ℝ)+1)^(2*D+1)≤((qy N P).card:ℝ) ∧((qy N P).card:ℝ) ≤ (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D)) +((P.card:ℝ)+1)^(2*D):=by
 have hK:∀ p∈P,0< p:=fun p hp=>(hP p hp).pos;have hG:((qy N P).card:ℝ) =∑ n∈Icc 1 N,(if P.filter (fun p=>p∣n) = ∅ then (1:ℝ) else 0):=by
  rw[qy,card_filter,Nat.cast_sum];refine sum_congr rfl fun n _=>?_
  have hY:(∀ p∈P,¬ p∣n)↔P.filter (fun p=>p∣n) = ∅:=(by simp[filter_eq_empty_iff])
  by_cases h:∀ p∈P,¬ p∣n
  · simp only[if_pos h,if_pos (hY.mp h),Nat.cast_one]
  · simp only[if_neg h,if_neg (mt hY.mpr h),Nat.cast_zero]
 have hV:∀ r:ℕ,∑ n∈Icc 1 N,∑ S∈(P.filter (fun p=>p∣n)).powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card =∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card*((N/(∏ p∈S,p):ℕ):ℝ):=by
  intro r;have hW:∀ n∈Icc 1 N,∑ S∈(P.filter (fun p=>p∣n)).powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card =∑ S∈P.powerset.filter (fun S=>S.card≤ r),if (∏ p∈S,p)∣n then (-1:ℝ)^S.card else 0:=by
   intro n _;rw[← sum_filter];refine sum_congr ?_ (fun _ _=>rfl);ext S;simp only[mem_filter,mem_powerset];constructor
   ·
    rintro ⟨hsub,hcard⟩
    have hSP:S⊆P:=fun p hp=>(mem_filter.mp (hsub hp)).1;have hX:∀ p∈S,p∣n:=fun p hp=>(mem_filter.mp (hsub hp)).2;exact ⟨⟨hSP,hcard⟩,(zX (fun p hp=>hP p (hSP hp))).mpr hX⟩
   ·
    rintro ⟨⟨hSP,hcard⟩,hX⟩
    have h03:=(zX (fun p hp=>hP p (hSP hp))).mp hX;exact ⟨fun p hp=>mem_filter.mpr ⟨hSP hp,h03 p hp⟩,hcard⟩
  rw[sum_congr rfl hW,sum_comm];refine sum_congr rfl fun S hS=>?_
  have hSP:S⊆P:=mem_powerset.mp (mem_filter.mp hS).1;have ho:0<∏ p∈S,p:=prod_pos fun p hp=>hK p (hSP hp);rw[← sum_filter,sum_const,nsmul_eq_mul,mul_comm,jK N _ ho]
 have hO:∀ (d:ℕ),0< d →
   |((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ)|≤1:=by
  intro d hd;have ho:(0:ℝ)<(d:ℝ):=by positivity
  have h1:((N/d:ℕ):ℝ)*(d:ℝ)≤(N:ℝ):=(by exact_mod_cast Nat.div_mul_le_self N d);have h2:(N:ℝ)<(((N/d:ℕ):ℝ)+1)*(d:ℝ):=by
   have h04:=Nat.lt_div_mul_add (a:=N) hd;have h3:(N:ℝ)<((N/d:ℕ):ℝ)*(d:ℝ)+(d:ℝ):=by exact_mod_cast h04
   linarith
  have hlo:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=(by rw[sub_le_iff_le_add,div_le_iff₀ ho];linarith);have hhi:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=(le_div_iff₀ ho).mpr h1;rw[abs_le];constructor <;> linarith
 have hH:∀ r:ℕ,
   |∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card*((N/(∏ p∈S,p):ℕ):ℝ) -
    (N:ℝ) * ∑ S∈P.powerset.filter (fun S=>S.card≤ r),(-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))| ≤ ((P.card:ℝ)+1)^r:=by
  intro r;rw[mul_sum,← sum_sub_distrib]
  calc |∑ S∈P.powerset.filter (fun S=>S.card≤ r),((-1:ℝ)^S.card*((N/(∏ p∈S,p):ℕ):ℝ) -
           (N:ℝ)*((-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))))|
      ≤ ∑ S∈P.powerset.filter (fun S=>S.card≤ r),
          |(-1:ℝ)^S.card*((N/(∏ p∈S,p):ℕ):ℝ) -
           (N:ℝ)*((-1:ℝ)^S.card/(∏ p∈S,(p:ℝ)))|:=abs_sum_le_sum_abs _ _
    _≤∑ _S∈P.powerset.filter (fun S=>S.card≤ r),(1:ℝ):=by
        refine sum_le_sum fun S hS=>?_
        have hSP:S⊆P:=mem_powerset.mp (mem_filter.mp hS).1;have ho:0<∏ p∈S,p:=prod_pos fun p hp=>hK p (hSP hp);have hZ:((∏ p∈S,p:ℕ):ℝ) = ∏ p∈S,(p:ℝ):=by push_cast;rfl
        have heq:(-1:ℝ)^S.card*((N/(∏ p∈S,p):ℕ):ℝ) -
            (N:ℝ)*((-1:ℝ)^S.card/(∏ p∈S,(p:ℝ))) =(-1:ℝ)^S.card*(((N/(∏ p∈S,p):ℕ):ℝ)-(N:ℝ)/((∏ p∈S,p:ℕ):ℝ)):=by
          rw[hZ];ring
        rw[heq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact hO _ ho
    _=((P.powerset.filter (fun S=>S.card≤ r)).card:ℝ):=by simp
    _≤((P.card:ℝ)+1)^r:=v9 P r
 constructor
 ·
  have h05:∑ n∈Icc 1 N,∑ S∈(P.filter (fun p=>p∣n)).powerset.filter (fun S=>S.card≤2*D+1),(-1:ℝ)^S.card ≤ ((qy N P).card:ℝ):=by
   rw[hG];exact sum_le_sum fun n _=>(z4 _ D).1
  rw[hV (2*D+1)] at h05;have h00:=(abs_le.mp (hH (2*D+1))).1;have htr:=(abs_le.mp (qZ P hK (r:=2*D+1) hM_nn hsumM
   (by push_cast;linarith))).1
  have h02:(0:ℝ)≤(N:ℝ):=Nat.cast_nonneg N;nlinarith
 ·
  have h06:((qy N P).card:ℝ)≤∑ n∈Icc 1 N,∑ S∈(P.filter (fun p=>p∣n)).powerset.filter (fun S=>S.card≤2*D),(-1:ℝ)^S.card:=by
   rw[hG];exact sum_le_sum fun n _=>(z4 _ D).2
  rw[hV (2*D)] at h06;have h00:=(abs_le.mp (hH (2*D))).2;have htr:=(abs_le.mp (qZ P hK (r:=2*D) hM_nn hsumM
   (by push_cast;linarith))).2
  have h02:(0:ℝ)≤(N:ℝ):=Nat.cast_nonneg N;nlinarith
noncomputable def q3 (η : ℝ) (n:ℕ):Finset (ℕ × ℕ):=
 (n.divisors×ˢn.divisors).filter (fun p =>p.1< p.2∧Nat.Coprime p.1 p.2∧log ((p.2:ℝ)/(p.1:ℝ))≤ η)
lemma vj {η : ℝ} {m n:ℕ} (hmn:m∣n) (hn:n≠0) :
  q3 η m⊆q3 η n:=by
 intro p hp;simp only[q3,mem_filter,mem_product,Nat.mem_divisors] at hp ⊢;exact ⟨⟨⟨hp.1.1.1.trans hmn,hn⟩,⟨hp.1.2.1.trans hmn,hn⟩⟩,hp.2⟩
lemma vi {η₁ η₂:ℝ} (hη : η₁≤ η₂) (n:ℕ) :
  q3 η₁ n⊆q3 η₂ n:=by
 intro p hp;simp only[q3,mem_filter] at hp ⊢;exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hη⟩
lemma qI
  {m p q n:ℕ} {η : ℝ}
  (hm:Squarefree m) (hp:p.Prime) (hq:q.Prime) (hpq:p< q)
  (hpm : ¬ p∣m) (hqm : ¬ q∣m) (hdvd:m*p*q∣n) (hn:n≠0) :
  q8 η m (log (q:ℝ)-log (p:ℝ)) ≤ ((q3 η n).card:ℝ):=by
 unfold q8
 norm_cast
 let S:=(q5 m).filter (fun r =>
  |log ((r.2:ℝ)/(r.1:ℝ))-(log (q:ℝ)-log (p:ℝ))|≤ η)
 let Φ : ℕ × ℕ→ ℕ × ℕ:=fun r=>(min (p*r.2) (q*r.1),max (p*r.2) (q*r.1));have hm0:m≠0:=hm.ne_zero;have hO:(0:ℝ)<(p:ℝ):=by exact_mod_cast hp.pos
 have hV:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq.pos
 have h08:∀ r∈S,Φ r∈q3 η n:=by
  intro r hr;simp only[S,q5,mem_filter,mem_product,Nat.mem_divisors] at hr;obtain ⟨⟨⟨⟨hr1_dvd,_⟩,⟨hr2_dvd,_⟩⟩,hr_prod⟩,hlog⟩:=hr;have h00:0< r.1:=Nat.pos_of_dvd_of_pos hr1_dvd (nP hm0);have h02:0< r.2:=Nat.pos_of_dvd_of_pos hr2_dvd (nP hm0);have h04:Nat.Coprime r.1 r.2:=by have hsq:Squarefree (r.1*r.2):=hm.squarefree_of_dvd hr_prod;exact Nat.coprime_of_squarefree_mul hsq
  have hW:Nat.Coprime p q:=(Nat.coprime_primes hp hq).mpr hpq.ne;have hH:Nat.Coprime p r.1:=
   hp.coprime_iff_not_dvd.mpr fun h=>hpm (h.trans hr1_dvd)
  have hK:Nat.Coprime q r.2:=
   hq.coprime_iff_not_dvd.mpr fun h=>hqm (h.trans hr2_dvd)
  have h03:Nat.Coprime (p*r.2) (q*r.1):=
   (hW.mul_right hH).mul_left (hK.symm.mul_right h04.symm)
  have ho:p*r.2≠q*r.1:=by
   intro heq;have hpd:p∣q*r.1:=heq ▸ dvd_mul_right p r.2;have hnd : ¬ p∣q*r.1:=by
    intro h;rcases hp.dvd_mul.mp h with h1 | h2
    · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
    · exact hpm (h2.trans hr1_dvd)
   exact hnd hpd
  have hd1:p*r.2∣n:=by
   have h1:p*r.2∣m*p*q:=by
    calc p*r.2=r.2*p:=mul_comm _ _
      _∣m*p:=mul_dvd_mul_right hr2_dvd p
      _∣m*p*q:=dvd_mul_right _ _
   exact h1.trans hdvd
  have hd2:q*r.1∣n:=by
   have h1:q*r.1∣m*p*q:=by
    calc q*r.1=r.1*q:=mul_comm _ _
      _∣m*q:=mul_dvd_mul_right hr1_dvd q
      _∣m*q*p:=dvd_mul_right _ _
      _=m*p*q:=by ring
   exact h1.trans hdvd
  have hG:log ((max (p*r.2) (q*r.1):ℝ)/(min (p*r.2) (q*r.1):ℝ)) =
    |log ((r.2:ℝ)/(r.1:ℝ))-(log (q:ℝ)-log (p:ℝ))|:=by
   have h05:(0:ℝ)<(r.1:ℝ):=by exact_mod_cast h00
   have h06:(0:ℝ)<(r.2:ℝ):=by exact_mod_cast h02
   have h09:log ((r.2:ℝ)/(r.1:ℝ))-(log (q:ℝ)-log (p:ℝ)) =log (((p:ℝ)*(r.2:ℝ))/((q:ℝ)*(r.1:ℝ))):=(by rw[log_div h06.ne' h05.ne',log_div (mul_pos hO h06).ne' (mul_pos hV h05).ne',log_mul hO.ne' h06.ne',log_mul hV.ne' h05.ne'];ring);rw[h09];rcases lt_or_gt_of_ne ho with hlt | hgt
   ·
    have hX:(p:ℝ)*(r.2:ℝ)<(q:ℝ)*(r.1:ℝ):=by exact_mod_cast hlt
    rw[min_eq_left hX.le,max_eq_right hX.le];have h0b:log (((p:ℝ)*(r.2:ℝ))/((q:ℝ)*(r.1:ℝ)))<0:=
     log_neg (by positivity) ((div_lt_one (by positivity)).mpr hX)
    rw[abs_of_neg h0b,← log_inv,inv_div]
   ·
    have hY:(q:ℝ)*(r.1:ℝ)<(p:ℝ)*(r.2:ℝ):=by exact_mod_cast hgt
    rw[min_eq_right hY.le,max_eq_left hY.le];have h07:0≤ log (((p:ℝ)*(r.2:ℝ))/((q:ℝ)*(r.1:ℝ))):=
     log_nonneg ((one_le_div (by positivity)).mpr hY.le)
    rw[abs_of_nonneg h07]
  simp only[q3,Φ,mem_filter,mem_product,Nat.mem_divisors];rcases lt_or_gt_of_ne ho with hlt | hgt
  ·
   refine ⟨⟨⟨by rwa[min_eq_left hlt.le],hn⟩,⟨by rwa[max_eq_right hlt.le],hn⟩⟩,by rwa[min_eq_left hlt.le,max_eq_right hlt.le],by rwa[min_eq_left hlt.le,max_eq_right hlt.le],?_⟩
   have hZ:((max (p*r.2) (q*r.1):ℕ):ℝ)/((min (p*r.2) (q*r.1):ℕ):ℝ) =(max (p*r.2) (q*r.1):ℝ)/(min (p*r.2) (q*r.1):ℝ):=(by simp[Nat.cast_max,Nat.cast_min]);rw[hZ,hG];exact hlog
  ·
   refine ⟨⟨⟨by rwa[min_eq_right hgt.le],hn⟩,⟨by rwa[max_eq_left hgt.le],hn⟩⟩,by rwa[min_eq_right hgt.le,max_eq_left hgt.le],by rwa[min_eq_right hgt.le,max_eq_left hgt.le,Nat.coprime_comm],?_⟩
   have hZ:((max (p*r.2) (q*r.1):ℕ):ℝ)/((min (p*r.2) (q*r.1):ℕ):ℝ) =(max (p*r.2) (q*r.1):ℝ)/(min (p*r.2) (q*r.1):ℝ):=(by simp[Nat.cast_max,Nat.cast_min]);rw[hZ,hG];exact hlog
 have h0c:Set.InjOn Φ S:=by
  intro r₁ hr₁ r₂ hr₂ hΦ;simp only[S,q5,mem_coe,mem_filter,mem_product,Nat.mem_divisors] at hr₁ hr₂;simp only[Φ,Prod.mk.injEq] at hΦ;have h0a:(p*r₁.2=p*r₂.2∧q*r₁.1=q*r₂.1) ∨(p*r₁.2=q*r₂.1∧q*r₁.1=p*r₂.2):=by
   rcases le_total (p*r₁.2) (q*r₁.1) with h1 | h1 <;>
   rcases le_total (p*r₂.2) (q*r₂.1) with h2 | h2
   ·
    rw[min_eq_left h1,min_eq_left h2,max_eq_right h1,max_eq_right h2] at hΦ
    exact Or.inl hΦ
   ·
    rw[min_eq_left h1,min_eq_right h2,max_eq_right h1,max_eq_left h2] at hΦ
    exact Or.inr hΦ
   ·
    rw[min_eq_right h1,min_eq_left h2,max_eq_left h1,max_eq_right h2] at hΦ
    exact Or.inr ⟨hΦ.2,hΦ.1⟩
   ·
    rw[min_eq_right h1,min_eq_right h2,max_eq_left h1,max_eq_left h2] at hΦ
    exact Or.inl ⟨hΦ.2,hΦ.1⟩
  rcases h0a with ⟨he2,he1⟩ | ⟨himp,_⟩
  · exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq.pos he1) (Nat.eq_of_mul_eq_mul_left hp.pos he2)
  ·
   exfalso
   have hpd:p∣q*r₂.1:=himp ▸ dvd_mul_right p r₁.2;rcases hp.dvd_mul.mp hpd with h1 | h2
   · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
   · exact hpm (h2.trans hr₂.1.1.1.1)
 exact card_le_card_of_injOn Φ (fun r hr=>h08 r hr) h0c
lemma j0 {m:ℕ} (hm:Squarefree m) :
  ∑ t∈m.divisors,(1:ℝ)/(t:ℝ) = ∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)):=by
 have hm0:m≠0:=hm.ne_zero;have hH:m = ∏ p∈m.primeFactors,p:=by
  have h:=Nat.prod_primeFactorsList hm0;have ho:m.primeFactorsList.Nodup:=
   (Nat.squarefree_iff_nodup_primeFactorsList hm0).mp hm
  have h1:=List.prod_toFinset id ho;rw[List.map_id,h] at h1;exact h1.symm
 have hG:m.divisors=m.primeFactors.powerset.image (fun S=>∏ p∈S,p):=by
  ext t;simp only[Nat.mem_divisors,mem_image,mem_powerset];constructor
  ·
   rintro ⟨ht_dvd,_⟩
   have ht0:t≠0:=fun h=>hm0 (zero_dvd_iff.mp (h ▸ ht_dvd));have hK:Squarefree t:=hm.squarefree_of_dvd ht_dvd;refine ⟨t.primeFactors,Nat.primeFactors_mono ht_dvd hm0,?_⟩;have h:=Nat.prod_primeFactorsList ht0;have ho:=(Nat.squarefree_iff_nodup_primeFactorsList ht0).mp hK;have h1:=List.prod_toFinset id ho;rw[List.map_id,h] at h1;exact h1
  ·
   rintro ⟨S,hS,rfl⟩
   refine ⟨?_,hm0⟩;rw[hH];exact prod_dvd_prod_of_subset _ _ _ hS
 have hV:Set.InjOn (fun S:Finset ℕ=>∏ p∈S,p) m.primeFactors.powerset:=by
  intro S₁ hS₁ S₂ hS₂ heq;have hp1:∀ p∈S₁,p.Prime:=fun p hp=>pM (mem_powerset.mp hS₁ hp);have hp2:∀ p∈S₂,p.Prime:=fun p hp=>pM (mem_powerset.mp hS₂ hp);have hpf:∀ S:Finset ℕ,(∀ p∈S,p.Prime)→(∏ p∈S,p).primeFactors=S:=by
   intro S hS
   classical
   induction S using Finset.induction_on with
   | empty=>simp
   | insert p s hp ih =>
    have hpp:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);have hne:∏ q∈s,q≠0:=prod_ne_zero_iff.mpr fun q hq=>(hs q hq).ne_zero;rw[prod_insert hp,Nat.primeFactors_mul hpp.ne_zero hne,hpp.primeFactors,ih hs];simp
  dsimp only at heq;rw[← hpf S₁ hp1,← hpf S₂ hp2,heq]
 rw[hG,sum_image hV];have hW:∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)) =∑ S∈m.primeFactors.powerset,∏ p∈S,((1:ℝ)/(p:ℝ)):=by
  have hO:∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)) =∏ p∈m.primeFactors,((1:ℝ)/(p:ℝ)+1):=
   prod_congr rfl fun _ _=>add_comm _ _
  rw[hO,prod_add];refine sum_congr rfl fun S _=>by simp
 rw[hW];refine sum_congr rfl fun S _=>?_
 rw[Nat.cast_prod,prod_div_distrib,prod_const_one]
lemma z1
  (hProdSq:∀ S:Finset ℕ,(∀ p∈S,p.Prime)→(1/2:ℝ)≤∏ p∈S,(1-(1:ℝ)/(p:ℝ)^2))
  {m:ℕ} (hm:Squarefree m) :
  (1:ℝ)/(2*(Nat.totient m:ℝ))≤∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ)):=by
 have hm0:m≠0:=hm.ne_zero;have hK:(0:ℝ)<(m:ℝ):=Nat.cast_pos.mpr (nP hm0);have hO:(0:ℝ)<(Nat.totient m:ℝ):=Nat.cast_pos.mpr (Nat.totient_pos.mpr (nP hm0));have hH:(Nat.totient m:ℝ)=(m:ℝ) * ∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ)):=by
  have hq:((Nat.totient m : ℚ):ℝ) =(((m : ℚ) * ∏ p∈m.primeFactors,(1-(p : ℚ)⁻¹) : ℚ):ℝ):=(by congr 1;exact Nat.totient_eq_mul_prod_factors m);simpa[one_div] using hq
 have hW:∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ)) =(1/(m:ℝ)) * ∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)):=by
  rw[← j0 hm,mul_sum];refine sum_congr rfl fun t _=>by ring
 rw[hW];have hG:(∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ))) *(∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ))) =∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ)^2):=by
  rw[← prod_mul_distrib];refine prod_congr rfl fun p _=>by ring
 have hV:=hProdSq m.primeFactors (fun p hp=>pM hp);have ho:0<∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ)):=by
  refine prod_pos fun p hp=>?_
  have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (pM hp).two_le
  have:(1:ℝ)/(p:ℝ)≤1/2:=by rw[div_le_div_iff₀ (by linarith) (by norm_num)];linarith
  linarith
 have h1:(1/2:ℝ)/(∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ))) ≤ ∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)):=(by rw[div_le_iff₀ ho,mul_comm,hG];exact hV)
 calc (1:ℝ)/(2*(Nat.totient m:ℝ))
     = (1/(m:ℝ))*((1/2:ℝ)/(∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ)))):=by rw[hH];field_simp[hK.ne',ho.ne']
   _≤(1/(m:ℝ)) * ∏ p∈m.primeFactors,(1+(1:ℝ)/(p:ℝ)):=by gcongr
lemma zQ
  {C_P2:ℝ} (hCP2:0< C_P2)
  (hP2:∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ) -
    log (log (b:ℝ)/log (a:ℝ))| ≤ C_P2/(log (a:ℝ))^9)
  {p:ℕ} {U_lo U_hi L_tot:ℝ} {I:Finset (ℝ × ℝ)}
  (hUlo_ge:4≤ U_lo) (hUlo_le_p:U_lo≤ log (p:ℝ)) (hUhi:U_lo≤ U_hi)
  (hI_bounds:∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧log (p:ℝ)+iv.2≤ U_hi)
  (hI_disj:∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1)
  (hI_len:L_tot≤∑ iv∈I,(iv.2-iv.1))
  (hErr:(I.card:ℝ)*(C_P2/(U_lo-1)^9+4/exp U_lo)≤ L_tot/(2*U_hi)) :
  let Q:=((Icc 1 (Nat.floor (exp U_hi))).filter (fun q:ℕ =>q.Prime∧∃ iv∈I,exp (log (p:ℝ)+iv.1)<(q:ℝ) ∧(q:ℝ)≤ exp (log (p:ℝ)+iv.2)))
  L_tot/(2*U_hi)≤∑ q∈Q,(1:ℝ)/(q:ℝ):=by
 intro Q;have h0k:(0:ℝ)<(p:ℝ):=by
  by_contra h
  push Not at h;have hp0:p=0:=by
   have:(p:ℝ)≤0:=h
   exact_mod_cast le_antisymm this (Nat.cast_nonneg p)
  subst hp0;simp at hUlo_le_p;linarith
 let Q_iv:ℝ × ℝ→ Finset ℕ:=fun iv =>(Ioc (Nat.floor (exp (log (p:ℝ)+iv.1)))
   (Nat.floor (exp (log (p:ℝ)+iv.2)))).filter Nat.Prime
 have h09:I.biUnion Q_iv⊆Q:=by
  intro q hq;rw[mem_biUnion] at hq;obtain ⟨iv,hiv,hqiv⟩:=hq;obtain ⟨hiv0,hiv_lt,hiv_hi⟩:=hI_bounds iv hiv;simp only[Q_iv,mem_filter,mem_Ioc] at hqiv;have hgt:exp (log (p:ℝ)+iv.1)<(q:ℝ):=
   (Nat.floor_lt (eP _).le).mp hqiv.1.1
  have hle:(q:ℝ)≤ exp (log (p:ℝ)+iv.2):=
   (Nat.le_floor_iff (eP _).le).mp hqiv.1.2
  have h06:(q:ℝ)≤ exp U_hi:=hle.trans (exp_le_exp.mpr hiv_hi);simp only[Q,mem_filter,mem_Icc];refine ⟨⟨hqiv.2.pos,(Nat.le_floor_iff (eP _).le).mpr h06⟩,hqiv.2,iv,hiv,hgt,hle⟩
 have h07:Set.PairwiseDisjoint (↑I:Set (ℝ × ℝ)) Q_iv:=by
  intro iv₁ hiv₁ iv₂ hiv₂ hne;change Disjoint _ _;rw[disjoint_left];intro q h1 h2;simp only[Q_iv,mem_filter,mem_Ioc] at h1 h2;have h0v:exp (log (p:ℝ)+iv₁.1)<(q:ℝ):=
   (Nat.floor_lt (eP _).le).mp h1.1.1
  have h0w:(q:ℝ)≤ exp (log (p:ℝ)+iv₁.2):=
   (Nat.le_floor_iff (eP _).le).mp h1.1.2
  have h0x:exp (log (p:ℝ)+iv₂.1)<(q:ℝ):=
   (Nat.floor_lt (eP _).le).mp h2.1.1
  have h0y:(q:ℝ)≤ exp (log (p:ℝ)+iv₂.2):=
   (Nat.le_floor_iff (eP _).le).mp h2.1.2
  rcases hI_disj iv₁ hiv₁ iv₂ hiv₂ hne with h12 | h21
  ·
   have:exp (log (p:ℝ)+iv₁.2)≤ exp (log (p:ℝ)+iv₂.1):=
    exp_le_exp.mpr (by linarith)
   linarith
  ·
   have:exp (log (p:ℝ)+iv₂.2)≤ exp (log (p:ℝ)+iv₁.1):=
    exp_le_exp.mpr (by linarith)
   linarith
 have hK:0< U_hi:=by linarith
 have hX:∀ iv∈I,(iv.2-iv.1)/U_hi-(C_P2/(U_lo-1)^9+4/exp U_lo) ≤ ∑ q∈Q_iv iv,(1:ℝ)/(q:ℝ):=by
  intro iv hiv;obtain ⟨hiv0,hiv_lt,hiv_hi⟩:=hI_bounds iv hiv;let A:ℕ:=Nat.floor (exp (log (p:ℝ)+iv.1));let B:ℕ:=Nat.floor (exp (log (p:ℝ)+iv.2));have hAB:A≤ B:=Nat.floor_mono (exp_le_exp.mpr (by linarith));have h0l:exp U_lo≤ exp (log (p:ℝ)+iv.1):=
   exp_le_exp.mpr (by linarith)
  have h08:(16:ℝ)≤ exp U_lo:=by
   have h1:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   have h4:exp (4:ℝ)=exp 1^4:=(by rw[← exp_nat_mul];congr 1;norm_num);have h16:(16:ℝ)≤ exp 4:=by
    rw[h4]
    calc (16:ℝ)=2^4:=by norm_num
      _≤ exp 1^4:=pL (by norm_num) h1 4
   exact h16.trans (exp_le_exp.mpr hUlo_ge)
  have h0a:2≤ A:=Nat.le_floor (by norm_num;linarith);have hO:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0< A)
  have hZ:(0:ℝ)<(B:ℝ):=by exact_mod_cast (by omega:0< B)
  have h0p:exp (log (p:ℝ)+iv.1)-1<(A:ℝ):=
   sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have h0d:(A:ℝ)≤ exp (log (p:ℝ)+iv.1):=Nat.floor_le (eP _).le;have h0e:exp (log (p:ℝ)+iv.2)-1<(B:ℝ):=
   sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
  have h0f:(B:ℝ)≤ exp (log (p:ℝ)+iv.2):=Nat.floor_le (eP _).le;have h00:U_lo-1≤ log (A:ℝ):=by
   have h1:exp (U_lo-1)≤(A:ℝ):=by
    have h0q:exp (U_lo-1)=exp U_lo/exp 1:=(by rw[exp_sub]);have h2:exp U_lo/exp 1≤ exp U_lo-1:=by
     have he:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
     have h0r:exp U_lo/exp 1≤ exp U_lo/2:=
      dL (eP _).le (by norm_num) he
     linarith
    linarith
   have:=lL (eP _) h1
   rwa[log_exp] at this
  have h0g:log (A:ℝ)≤ log (p:ℝ)+iv.1:=(by have:=lL hO h0d;rwa[log_exp] at this);have h0h:log (p:ℝ)+iv.2-2/exp U_lo≤ log (B:ℝ):=by
   have hG:0< exp (log (p:ℝ)+iv.2):=eP _;have h0b:exp U_lo≤ exp (log (p:ℝ)+iv.2):=
    exp_le_exp.mpr (by linarith)
   have h0m:1-1/exp U_lo≤(B:ℝ)/exp (log (p:ℝ)+iv.2):=by
    have h1:1-1/exp (log (p:ℝ)+iv.2) ≤ (B:ℝ)/exp (log (p:ℝ)+iv.2):=by
     have:=dR h0e.le hG.le
     rwa[sub_div,div_self hG.ne'] at this
    have h2:1/exp (log (p:ℝ)+iv.2)≤1/exp U_lo:=
     one_div_le_one_div_of_le (eP _) h0b
    linarith
   have h02 : -(2/exp U_lo)≤ log ((B:ℝ)/exp (log (p:ℝ)+iv.2)):=by
    have hV:0<1-1/exp U_lo:=by
     have:1/exp U_lo≤1/16:=one_div_le_one_div_of_le (by norm_num) h08
     linarith
    have h0s:1-(1-1/exp U_lo)⁻¹≤ log (1-1/exp U_lo):=
     one_sub_inv_le_log_of_pos hV
    have h0i:(1-1/exp U_lo)⁻¹ - 1≤2/exp U_lo:=by
     have h16:1/exp U_lo≤1/2:=by
      have:1/exp U_lo≤1/16:=one_div_le_one_div_of_le (by norm_num) h08
      linarith
     have h0c:0<1-1/exp U_lo:=hV;have h0t:1≤(1-1/exp U_lo)*(1+2/exp U_lo):=by
      have hE0:1/exp U_lo≤1/2:=h16;have hsq:(1/exp U_lo)^2≤(1/2)*(1/exp U_lo):=(by nlinarith[div_pos one_pos (eP U_lo)]);nlinarith[show (1-1/exp U_lo)*(1+2/exp U_lo) =1+1/exp U_lo-2*(1/exp U_lo)^2 by ring]
     have h0j:(1-1/exp U_lo)⁻¹≤1+2/exp U_lo:=(by rw[inv_le_iff_one_le_mul₀ h0c];rwa[mul_comm]);linarith
    have h0u:log (1-1/exp U_lo) ≤ log ((B:ℝ)/exp (log (p:ℝ)+iv.2)):=
     lL hV h0m
    linarith
   rw[log_div hZ.ne' hG.ne',log_exp] at h02;linarith
  have h05:(iv.2-iv.1)/U_hi-4/exp U_lo ≤ log (log (B:ℝ)/log (A:ℝ)):=by
   have hY:0< log (A:ℝ):=by linarith
   have ho:0< log (B:ℝ):=by
    have:log (A:ℝ)≤ log (B:ℝ):=lL hO (by exact_mod_cast hAB)
    linarith
   have hH:log (B:ℝ)≤ U_hi:=by
    calc log (B:ℝ)≤ log (exp (log (p:ℝ)+iv.2)):=
          lL hZ h0f
      _=log (p:ℝ)+iv.2:=log_exp _
      _≤ U_hi:=hiv_hi
   have h1:1-log (A:ℝ)/log (B:ℝ) ≤ log (log (B:ℝ)/log (A:ℝ)):=by
    have:=one_sub_inv_le_log_of_pos (div_pos ho hY)
    rwa[inv_div] at this
   have h2:(log (B:ℝ)-log (A:ℝ))/U_hi ≤ 1-log (A:ℝ)/log (B:ℝ):=by
    have h09:1-log (A:ℝ)/log (B:ℝ) =(log (B:ℝ)-log (A:ℝ))/log (B:ℝ):=(by field_simp[ho.ne']);rw[h09];have h03:0≤ log (B:ℝ)-log (A:ℝ):=
     sub_nonneg.mpr (lL hO (by exact_mod_cast hAB))
    exact dL h03 ho hH
   have h3:(iv.2-iv.1-2/exp U_lo)/U_hi≤(log (B:ℝ)-log (A:ℝ))/U_hi:=(by exact dR (by linarith) hK.le);have h4:(2/exp U_lo)/U_hi≤4/exp U_lo:=by
    have h04:1≤ U_hi:=by linarith
    have h2a:(2/exp U_lo)/U_hi≤2/exp U_lo:=
     div_le_self (by positivity) h04
    have h2b:2/exp U_lo≤4/exp U_lo:=
     dR (by norm_num) (eP U_lo).le
    exact h2a.trans h2b
   rw[sub_div] at h3;linarith
  have h0z:=(abs_le.mp (hP2 h0a hAB)).1;have h0n:C_P2/(log (A:ℝ))^9≤ C_P2/(U_lo-1)^9:=by
   have hW:0< U_lo-1:=by linarith
   have h0o:(U_lo-1)^9≤(log (A:ℝ))^9:=
    pL hW.le h00 9
   exact dL hCP2.le (pow_pos hW 9) h0o
  change (iv.2-iv.1)/U_hi-(C_P2/(U_lo-1)^9+4/exp U_lo) ≤ ∑ q∈(Ioc A B).filter Nat.Prime,(1:ℝ)/(q:ℝ);linarith
 calc L_tot/(2*U_hi)
     = L_tot/U_hi-L_tot/(2*U_hi):=by ring
   _≤(∑ iv∈I,(iv.2-iv.1))/U_hi -
         (I.card:ℝ)*(C_P2/(U_lo-1)^9+4/exp U_lo):=by
       have h1:L_tot/U_hi≤(∑ iv∈I,(iv.2-iv.1))/U_hi:=
         dR hI_len hK.le
       linarith
   _ = ∑ iv∈I,((iv.2-iv.1)/U_hi-(C_P2/(U_lo-1)^9+4/exp U_lo)):=by symm;rw[sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div]
   _≤∑ iv∈I,∑ q∈Q_iv iv,(1:ℝ)/(q:ℝ):=sum_le_sum hX
   _ = ∑ q∈I.biUnion Q_iv,(1:ℝ)/(q:ℝ):=(sum_biUnion h07).symm
   _≤∑ q∈Q,(1:ℝ)/(q:ℝ):=
       sum_le_sum_of_subset_of_nonneg h09 fun q _ _=>by positivity
lemma jp {a:ℕ→ ℝ} {ρ Δ : ℝ} (_hρ0:0≤ ρ) (hρ1 : ρ≤1) (hΔ : 0≤ Δ)
  (hstep:∀ j,j< J→ a (j+1)≤(1 - ρ)*a j + ρ * Δ)
  (ha0:0≤ a 0) :
  a J≤ exp (-ρ * (J:ℝ))*a 0 + Δ:=by
 have hH:∀ j:ℕ,j≤ J→ a j - Δ≤(1 - ρ)^j*(a 0 - Δ):=by
  intro j
  induction j with
  | zero=>intro _;simp
  | succ j ih =>
   intro hj;have h1:=hstep j (by omega);have h2:=ih (by omega);have hK:a (j+1) - Δ≤(1 - ρ)*(a j - Δ):=by linarith
   calc a (j+1) - Δ
       ≤ (1 - ρ)*(a j - Δ):=hK
     _≤(1 - ρ)*((1 - ρ)^j*(a 0 - Δ)):=mL h2 (by linarith)
     _=(1 - ρ)^(j+1)*(a 0 - Δ):=by rw[pow_succ',mul_assoc]
 have hJ:=hH J le_rfl;have hO:(1 - ρ)^J≤ exp (-ρ * (J:ℝ)):=by
  have h1:1 - ρ≤ exp (-ρ):=by linarith[aE (-ρ)]
  calc (1 - ρ)^J≤(exp (-ρ))^J:=pL (by linarith) h1 J
    _=exp ((J:ℝ)*(-ρ)):=(exp_nat_mul (-ρ) J).symm
    _=exp (-ρ * (J:ℝ)):=by ring_nf
 have ho:0≤(1 - ρ)^J:=pow_nonneg (by linarith) J;have hG:(1 - ρ)^J*(a 0 - Δ)≤(1 - ρ)^J*a 0:=
  mL (by linarith) ho
 nlinarith
noncomputable def q7 (y:ℝ) (n:ℕ):ℕ:=
 ∏ p∈n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< y),p^(n.factorization p)
lemma zx (S:Finset ℕ) (hS:∀ p∈S,p.Prime) (M:ℕ) :
  ∑ c∈(Icc 1 M).filter (fun c=>c.primeFactors⊆S),(1:ℝ)/(c:ℝ) ≤ ∏ p∈S,(1-(1:ℝ)/(p:ℝ))⁻¹:=by
 classical
 induction S using Finset.induction_on with
 | empty =>
  rw[prod_empty];have hK:(Icc 1 M).filter (fun c=>c.primeFactors⊆∅)⊆{1}:=by
   intro c hc;rcases mem_filter.mp hc with ⟨hcI,hpf⟩;have hc0:c≠0:=by have:=(mem_Icc.mp hcI).1;omega
   have h03:c.primeFactors = ∅:=subset_empty.mp hpf;rw[mem_singleton]
   by_contra hne1
   obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne1;have hY:p∈c.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpd,hc0⟩;rw[h03] at hY;exact notMem_empty p hY
  calc ∑ c∈(Icc 1 M).filter (fun c=>c.primeFactors⊆∅),(1:ℝ)/(c:ℝ)
      ≤ ∑ c∈({1} : Finset ℕ),(1:ℝ)/(c:ℝ):=
        sum_le_sum_of_subset_of_nonneg hK fun _ _ _=>by positivity
    _=1:=by simp
 | insert p s hp ih =>
  have hpp:p.Prime:=hS p (mem_insert_self p s);have hs:∀ q∈s,q.Prime:=fun q hq=>hS q (mem_insert_of_mem hq);have hih:=ih hs;let A:=(Icc 1 M).filter (fun c=>c.primeFactors⊆insert p s);let B:=(Icc 1 M).filter (fun c=>c.primeFactors⊆s);let φ : ℕ × ℕ→ ℕ:=fun x=>p^x.1*x.2;have hK:A⊆((range (M+1))×ˢB).image φ:=by
   intro c hc;rcases mem_filter.mp hc with ⟨hcI,hpf⟩;have hc1:1≤ c:=(mem_Icc.mp hcI).1;have hcM:c≤ M:=(mem_Icc.mp hcI).2;have hc0:c≠0:=by omega
   let e:=c.factorization p;let c':=c/p^e;have hO:p^e∣c:=Nat.ordProj_dvd c p;have hV:p^e*c'=c:=Nat.mul_div_cancel' hO;have h09:e≤ M:=(by have h1:e<2^e:=Nat.lt_two_pow_self;have h2:2^e≤ p^e:=Nat.pow_le_pow_left hpp.two_le e;have h3:p^e≤ c:=Nat.le_of_dvd (by omega) hO;omega);have hH:1≤ c':=Nat.div_pos (Nat.le_of_dvd (by omega) hO) (pow_pos hpp.pos e);have hW:c'≤ M:=(Nat.div_le_self c _).trans hcM;have hZ : ¬ p∣c':=by
    intro hd;have h04:p^(e+1)∣c:=by rw[← hV,pow_succ];exact mul_dvd_mul_left (p^e) hd
    have hle:=hpp.pow_dvd_iff_le_factorization hc0 |>.mp h04;omega
   have h05:c'.primeFactors⊆s:=by
    intro q hq;have h00:q∈c.primeFactors:=by have hd:c'∣c:=⟨p^e,by rw[mul_comm,hV]⟩;exact Nat.primeFactors_mono hd hc0 hq
    have hX:=hpf h00;rcases mem_insert.mp hX with rfl | hqs
    · exact absurd (Nat.dvd_of_mem_primeFactors hq) hZ
    · exact hqs
   exact mem_image.mpr ⟨(e,c'),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_Icc.mpr ⟨hH,hW⟩,h05⟩⟩,hV⟩
  have hG:∑ c∈A,(1:ℝ)/(c:ℝ) ≤ ∑ x∈(range (M+1))×ˢB,(1:ℝ)/((φ x:ℕ):ℝ):=by
   have h06:∑ c∈A,(1:ℝ)/(c:ℝ) ≤ ∑ c∈((range (M+1))×ˢB).image φ,(1:ℝ)/(c:ℝ):=
    sum_le_sum_of_subset_of_nonneg hK fun _ _ _=>by positivity
   exact h06.trans (sum_image_le_of_nonneg fun _ _=>by positivity)
  have ho:∑ x∈(range (M+1))×ˢB,(1:ℝ)/((φ x:ℕ):ℝ) =(∑ e∈range (M+1),((1:ℝ)/(p:ℝ))^e) *(∑ c'∈B,(1:ℝ)/(c':ℝ)):=by
   rw[sum_product,sum_mul];refine sum_congr rfl fun e _=>?_
   rw[mul_sum];refine sum_congr rfl fun c' _=>?_
   simp only[φ,Nat.cast_mul,Nat.cast_pow,one_div,mul_inv,inv_pow]
  have h02:∑ e∈range (M+1),((1:ℝ)/(p:ℝ))^e≤(1-(1:ℝ)/(p:ℝ))⁻¹:=by
   have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpp.two_le
   have h07:(1:ℝ)/(p:ℝ)<1:=by rw[div_lt_one (by linarith)];linarith
   rw[geom_sum_eq h07.ne];have h08:0<1-(1:ℝ)/(p:ℝ):=by linarith
   have hnn:0≤((1:ℝ)/(p:ℝ))^(M+1):=by positivity
   rw[show (((1:ℝ)/(p:ℝ))^(M+1)-1)/((1:ℝ)/(p:ℝ)-1) =(1-((1:ℝ)/(p:ℝ))^(M+1))/(1-(1:ℝ)/(p:ℝ)) by
      rw[show (1:ℝ)/(p:ℝ)-1=-(1-(1:ℝ)/(p:ℝ)) by ring,div_neg,neg_div',neg_sub],inv_eq_one_div]
   exact dR (by linarith) h08.le
  rw[prod_insert hp]
  calc ∑ c∈A,(1:ℝ)/(c:ℝ)
      ≤ (∑ e∈range (M+1),((1:ℝ)/(p:ℝ))^e) *(∑ c'∈B,(1:ℝ)/(c':ℝ)):=hG.trans_eq ho
    _≤(1-(1:ℝ)/(p:ℝ))⁻¹ * ∏ q∈s,(1-(1:ℝ)/(q:ℝ))⁻¹:=
        mul_le_mul h02 hih (sum_nonneg fun _ _=>by positivity) (by
          have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hpp.two_le
          have:(1:ℝ)/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
          exact inv_nonneg.mpr (by linarith))
lemma qW {m:ℕ} (hm:Squarefree m) (M:ℕ) :
  ∑ a∈(Icc 1 M).filter (fun a=>a.primeFactors=m.primeFactors),(1:ℝ)/(a:ℝ) ≤ (1:ℝ)/(Nat.totient m:ℝ):=by
 have hm0:m≠0:=hm.ne_zero;have hO:(0:ℝ)<(m:ℝ):=Nat.cast_pos.mpr (nP hm0);have ho:m = ∏ p∈m.primeFactors,p:=(by have h:=Nat.prod_primeFactorsList hm0;have hK:=(Nat.squarefree_iff_nodup_primeFactorsList hm0).mp hm;have h1:=List.prod_toFinset id hK;rw[List.map_id,h] at h1;exact h1.symm);let A:=(Icc 1 M).filter (fun a=>a.primeFactors=m.primeFactors);let B:=(Icc 1 M).filter (fun c=>c.primeFactors⊆m.primeFactors);have hV:A⊆B.image (fun c=>m*c):=by
  intro a ha;rcases mem_filter.mp ha with ⟨haI,hpf⟩;have ha1:1≤ a:=(mem_Icc.mp haI).1;have haM:a≤ M:=(mem_Icc.mp haI).2;have ha0:a≠0:=by omega
  have hma:m∣a:=by
   rw[ho];have hW:∀ p∈m.primeFactors,p∣a:=fun p hp =>Nat.dvd_of_mem_primeFactors (hpf ▸ hp);have hX:∀ S:Finset ℕ,(∀ p∈S,p.Prime)→(∀ p∈S,p∣a)→(∏ p∈S,p)∣a:=by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty=>intros;simp
    | insert p s hp ih =>
     intro hpr hd;rw[prod_insert hp];have hpp:=hpr p (mem_insert_self p s);have hY:Nat.Coprime p (∏ q∈s,q):=Nat.Coprime.prod_right fun q hq =>(Nat.coprime_primes hpp (hpr q (mem_insert_of_mem hq))).mpr (fun h=>hp (h ▸ hq));exact hY.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self p s))
      (ih (fun q hq=>hpr q (mem_insert_of_mem hq))
        (fun q hq=>hd q (mem_insert_of_mem hq)))
   exact hX m.primeFactors (fun p hp=>pM hp) hW
  let c:=a/m;have hmc:m*c=a:=Nat.mul_div_cancel' hma;have hc1:1≤ c:=Nat.div_pos (Nat.le_of_dvd (by omega) hma) (nP hm0);have hcM:c≤ M:=(Nat.div_le_self a m).trans haM;have hZ:c.primeFactors⊆m.primeFactors:=(by rw[← hpf];exact Nat.primeFactors_mono ⟨m,by rw[mul_comm,hmc]⟩ ha0);exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_Icc.mpr ⟨hc1,hcM⟩,hZ⟩,hmc⟩
 have hG:∑ a∈A,(1:ℝ)/(a:ℝ)≤(1/(m:ℝ)) * ∑ c∈B,(1:ℝ)/(c:ℝ):=by
  have h1:∑ a∈A,(1:ℝ)/(a:ℝ)≤∑ a∈B.image (fun c=>m*c),(1:ℝ)/(a:ℝ):=
   sum_le_sum_of_subset_of_nonneg hV fun _ _ _=>by positivity
  have h2:∑ a∈B.image (fun c=>m*c),(1:ℝ)/(a:ℝ) ≤ ∑ c∈B,(1:ℝ)/((m*c:ℕ):ℝ):=
   sum_image_le_of_nonneg fun _ _=>by positivity
  have h3:∑ c∈B,(1:ℝ)/((m*c:ℕ):ℝ)=(1/(m:ℝ)) * ∑ c∈B,(1:ℝ)/(c:ℝ):=by
   rw[mul_sum];refine sum_congr rfl fun c _=>by push_cast;ring
  linarith
 have hB:=zx m.primeFactors
  (fun p hp=>pM hp) M
 have hH:(Nat.totient m:ℝ)=(m:ℝ) * ∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ)):=by
  have hq:((Nat.totient m : ℚ):ℝ) =(((m : ℚ) * ∏ p∈m.primeFactors,(1-(p : ℚ)⁻¹) : ℚ):ℝ):=(by congr 1;exact Nat.totient_eq_mul_prod_factors m);simpa[one_div] using hq
 calc ∑ a∈A,(1:ℝ)/(a:ℝ)
     ≤ (1/(m:ℝ)) * ∑ c∈B,(1:ℝ)/(c:ℝ):=hG
   _≤(1/(m:ℝ)) * ∏ p∈m.primeFactors,(1-(1:ℝ)/(p:ℝ))⁻¹:=
       mL hB (by positivity)
   _=(1:ℝ)/(Nat.totient m:ℝ):=by rw[hH,prod_inv_distrib];ring
lemma zO {α : Type*} [DecidableEq α] (s:Finset α) (f : α→ ℕ)
  (hf:∀ x∈s,f x≠0) :
  (∏ x∈s,f x).primeFactors=s.biUnion (fun x=>(f x).primeFactors):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
  rw[prod_insert ha,biUnion_insert];have ha0:f a≠0:=hf a (mem_insert_self a s);have hs0:∏ x∈s,f x≠0:=
   prod_ne_zero_iff.mpr fun x hx=>hf x (mem_insert_of_mem hx)
  rw[Nat.primeFactors_mul ha0 hs0,ih fun x hx=>hf x (mem_insert_of_mem hx)]
lemma zz (y:ℝ) (n:ℕ):0< q7 y n:=by unfold q7;exact prod_pos fun p hp =>pow_pos (pM (mem_filter.mp hp).1).pos _
lemma z6 (y:ℝ) (n:ℕ):q7 y n∣n:=by
 by_cases hn:n=0
 · subst hn;exact dvd_zero _
 ·
  conv_rhs=>rw[← Nat.prod_factorization_pow_eq_self hn]
  unfold q7;rw[Finsupp.prod];have ho:n.factorization.support=n.primeFactors:=Nat.support_factorization n;rw[ho];exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
lemma j6 (y:ℝ) (n:ℕ) :
  (q7 y n).primeFactors=(q0 y n).primeFactors:=by
 rw[qj];unfold q7;rw[zO _ _ fun p hp =>pow_ne_zero _ (pM (mem_filter.mp hp).1).ne_zero];ext q;simp only[mem_biUnion,mem_filter];constructor
 ·
  rintro ⟨p,⟨hp,hpy⟩,hqp⟩
  have h1:n.factorization p≠0:=
   Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw[Nat.primeFactors_pow p h1,(pM hp).primeFactors,mem_singleton] at hqp;subst hqp;exact ⟨hp,hpy⟩
 ·
  rintro ⟨hq,hqy⟩
  have h1:n.factorization q≠0:=
   Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq)
  exact ⟨q,⟨hq,hqy⟩,by
   rw[Nat.primeFactors_pow q h1,(pM hq).primeFactors];simp⟩
lemma zE (y:ℝ) {n:ℕ} (hn:n≠0) {p:ℕ}
  (hp:p.Prime) (hpy:(p:ℝ)< y) : ¬ p∣n/q7 y n:=by
 intro hdvd;have ho:=z6 y n;have hK:=zz y n;have hH:q7 y n*(n/q7 y n)=n:=Nat.mul_div_cancel' ho;have hpn:p∣n:=dvd_trans hdvd ⟨q7 y n,by rw[mul_comm,hH]⟩;have hpf:p∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩;have hO:p∈n.primeFactors.filter (fun q:ℕ=>(q:ℝ)< y):=
  mem_filter.mpr ⟨hpf,hpy⟩
 have hG:p^n.factorization p∣q7 y n:=
  dvd_prod_of_mem _ hO
 have hV:p^(n.factorization p+1)∣n:=by
  conv_rhs=>rw[← hH]
  rw[pow_succ];exact mul_dvd_mul hG hdvd
 have hle:=(hp.pow_dvd_iff_le_factorization hn).mp hV;omega
lemma zh {y:ℝ} {a b:ℕ} (ha0:a≠0) (hb0:b≠0)
  (ha:∀ p∈a.primeFactors,(p:ℝ)< y) (hb:∀ p∈b.primeFactors,y≤(p:ℝ)) :
  q7 y (a*b)=a∧q0 y (a*b) = ∏ p∈a.primeFactors,p:=by
 have hK:Nat.Coprime a b:=by
  rw[Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne1;have hpa:p∈a.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpd.trans (Nat.gcd_dvd_left a b),ha0⟩;have hpb:p∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpd.trans (Nat.gcd_dvd_right a b),hb0⟩;linarith[ha p hpa,hb p hpb]
 have ho:(a*b).primeFactors.filter (fun p:ℕ=>(p:ℝ)< y)=a.primeFactors:=by
  rw[Nat.primeFactors_mul ha0 hb0];ext p;simp only[mem_filter,mem_union];constructor
  ·
   rintro ⟨h1 | h2,hlt⟩
   · exact h1
   · linarith[hb p h2]
  · intro hp;exact ⟨Or.inl hp,ha p hp⟩
 constructor
 ·
  unfold q7
  rw[ho];have hG:∀ p∈a.primeFactors,(a*b).factorization p=a.factorization p:=by
   intro p hp;rw[Nat.factorization_mul ha0 hb0,Finsupp.add_apply];have hnb:p∉b.primeFactors:=fun h=>by linarith[ha p hp,hb p h]
   have hH:b.factorization p=0:=by
    by_contra hne
    exact hnb (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
   rw[hH,add_zero]
  rw[prod_congr rfl fun p hp=>by rw[hG p hp]]
  have:=Nat.prod_factorization_pow_eq_self ha0
  rwa[Finsupp.prod,Nat.support_factorization] at this
 ·
  unfold q0
  rw[ho]
lemma j3
  (hMertens2Ioc:∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
    log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ))
  {U:ℝ} (hU:300≤ U) :
  let P_k:=(Ioc (Nat.floor (exp (2*U)))
   (Nat.floor (exp ((5/2:ℝ)*U)))).filter Nat.Prime
  (1/10:ℝ)≤∑ p∈P_k,(1:ℝ)/(p:ℝ):=by
 intro P_k;let A:ℕ:=Nat.floor (exp (2*U));let B:ℕ:=Nat.floor (exp ((5/2:ℝ)*U));have hAB:A≤ B:=Nat.floor_mono (exp_le_exp.mpr (by linarith));have hE1:(10:ℝ)≤ exp (2*U):=by have:=aE (2*U);linarith
 have hA2:2≤ A:=Nat.le_floor (by norm_num;linarith);have hG:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0< A)
 have h00:(0:ℝ)<(B:ℝ):=by exact_mod_cast (by omega:0< B)
 have hO:(A:ℝ)≤ exp (2*U):=Nat.floor_le (eP _).le;have h03:exp (2*U)-1<(A:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have h04:exp ((5/2:ℝ)*U)-1<(B:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have hV:log (A:ℝ)≤2*U:=(by have:=lL hG hO;rwa[log_exp] at this);have hW:2*U-1≤ log (A:ℝ):=by
  have h1:exp (2*U-1)≤(A:ℝ):=by
   rw[exp_sub];have he:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   have hX:exp (2*U)/exp 1≤ exp (2*U)/2:=
    dL (eP _).le (by norm_num) he
   linarith
  have:=lL (eP _) h1;rwa[log_exp] at this
 have hY:(5/2:ℝ)*U-1≤ log (B:ℝ):=by
  have h1:exp ((5/2:ℝ)*U-1)≤(B:ℝ):=by
   rw[exp_sub];have he:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   have hX:exp ((5/2:ℝ)*U)/exp 1≤ exp ((5/2:ℝ)*U)/2:=
    dL (eP _).le (by norm_num) he
   have hE2:(10:ℝ)≤ exp ((5/2:ℝ)*U):=(by have:=aE ((5/2:ℝ)*U);linarith);linarith
  have:=lL (eP _) h1;rwa[log_exp] at this
 have ho:0< log (A:ℝ):=by linarith
 have hK:0< log (B:ℝ):=by linarith
 have hH:(6/5:ℝ)≤ log (B:ℝ)/log (A:ℝ):=(by rw[le_div_iff₀ ho];nlinarith);have hZ:(1/6:ℝ)≤ log (log (B:ℝ)/log (A:ℝ)):=by
  have h1:(1/6:ℝ)≤ log (6/5:ℝ):=by
   have:=one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<6/5)
   norm_num at this;exact this
  exact h1.trans (lL (by norm_num) hH)
 have h05:20/log (A:ℝ)≤1/15:=(by rw[div_le_iff₀ ho];linarith);have hm:=(abs_le.mp (hMertens2Ioc hA2 hAB)).1;have h02:P_k=(nL B).filter (fun p=>A< p):=by
  ext p;simp only[P_k,mem_filter,mem_Ioc,Nat.mem_primesLE]
  tauto
 rw[h02];linarith
private lemma jL
  (hCloseInj:∀ {m p q n:ℕ} {η : ℝ},Squarefree m→ p.Prime→ q.Prime→ p< q→¬ p∣m→¬ q∣m→ m*p*q∣n→ n≠0 → q8 η m (log (q:ℝ)-log (p:ℝ)) ≤ ((q3 η n).card:ℝ))
  {N k l:ℕ} {w η T_thr:ℝ}
  (hU_pos:0< exp (k:ℝ)*w)
  (hZ_lt_rkl:exp (4*(exp (k:ℝ)*w))< exp (exp ((k+l:ℕ):ℝ)))
  (hrk_lt_exp2U:exp (exp (k:ℝ))< exp (2*(exp (k:ℝ)*w)))
  {E_k':Finset ℕ}
  (hE_sub:E_k'⊆(Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr))
  (I_of:ℕ→ Finset (ℝ × ℝ))
  (hm_spec:∀ m∈E_k'.image (q0 (exp (exp (k:ℝ)))),Squarefree m ∧(∀ p∈m.primeFactors,(p:ℝ)< exp (exp (k:ℝ))) ∧T_thr≤ η * (3:ℝ)^m.primeFactors.card/(4*(exp (k:ℝ)*w)) ∧(∀ iv∈I_of m,0≤ iv.1∧iv.1< iv.2∧iv.2≤ log (m:ℝ) + η) ∧(∀ iv∈I_of m,∀ z:ℝ,iv.1< z→ z≤ iv.2 → η * (3:ℝ)^m.primeFactors.card/(4*(exp (k:ℝ)*w))≤ q8 η m z)) :
  let r_k:=exp (exp (k:ℝ))
  let r_kl:=exp (exp ((k+l:ℕ):ℝ))
  let U:=exp (k:ℝ)*w
  let Z:=exp (4*U)
  let E_k:=(Icc 1 N).filter (fun n=>((q3 η (q0 r_k n)).card:ℝ)< T_thr)
  let E_kl:=(Icc 1 N).filter (fun n=>((q3 η (q0 r_kl n)).card:ℝ)< T_thr)
  let M_k:=E_k'.image (q0 r_k)
  let P_k:=(Ioc (Nat.floor (exp (2*U)))
   (Nat.floor (exp ((5/2:ℝ)*U)))).filter Nat.Prime
  let P_Z:=(Icc 1 (Nat.floor Z)).filter Nat.Prime
  let Q_of:=fun m p=>(Icc 1 (Nat.floor Z)).filter (fun q:ℕ =>q.Prime∧∃ iv∈I_of m,exp (log (p:ℝ)+iv.1)<(q:ℝ) ∧(q:ℝ)≤ exp (log (p:ℝ)+iv.2))
  let T5:=M_k.sigma fun m=>m.divisors.sigma fun t =>P_k.sigma fun p=>(Q_of m p).sigma fun q=>qy (N/(t*m*p*q)) P_Z
  (T5.card:ℝ)≤((E_k \ E_kl).card:ℝ):=by
 classical
 intro r_k r_kl U Z E_k E_kl M_k P_k P_Z Q_of T5;have h02:r_k≤ r_kl:=
  (hrk_lt_exp2U.trans (exp_lt_exp.mpr (by linarith))).trans hZ_lt_rkl |>.le
 let Φ : (Σ m:ℕ,Σ t:ℕ,Σ p:ℕ,Σ q:ℕ,ℕ)→ ℕ:=
  fun x=>x.2.1*x.1*x.2.2.1*x.2.2.2.1*x.2.2.2.2
 have h08:∀ x∈T5,Φ x∈E_k \ E_kl:=by
  intro ⟨m,t,p,q,b⟩ hx;simp only[T5,mem_sigma] at hx;obtain ⟨hm,ht,hp,hq,hb⟩:=hx;obtain ⟨hsq,hpf_m,hT_m,hI_bd,hI_cc⟩:=hm_spec m hm;obtain ⟨ht_dvd,hm0⟩:=Nat.mem_divisors.mp ht;have ht0:t≠0:=fun h=>hm0 (zero_dvd_iff.mp (h ▸ ht_dvd));obtain ⟨hp_ioc,hp_pr⟩:=mem_filter.mp hp;have hG:exp (2*U)<(p:ℝ):=(Nat.floor_lt (eP _).le).mp (mem_Ioc.mp hp_ioc).1;have h09:(p:ℝ)≤ exp ((5/2:ℝ)*U):=
   (Nat.le_floor_iff (eP _).le).mp (mem_Ioc.mp hp_ioc).2
  obtain ⟨hq_icc,hq_pr,iv,hiv,hq_gt,hq_le⟩:=mem_filter.mp hq;obtain ⟨hiv0,hiv_lt,hiv_hi⟩:=hI_bd iv hiv;have hpq:p< q:=by
   have ho:(0:ℝ)<(p:ℝ):=Nat.cast_pos.mpr hp_pr.pos;have h1:(p:ℝ)≤ exp (log (p:ℝ)+iv.1):=(by rw[exp_add,exp_log ho];exact le_mul_of_one_le_right ho.le (one_le_exp hiv0));exact_mod_cast lt_of_le_of_lt h1 hq_gt
  have hO:(q:ℝ)≤ Z:=(Nat.le_floor_iff (eP _).le).mp (mem_Icc.mp hq_icc).2;obtain ⟨hb_icc,hb_sift⟩:=mem_filter.mp hb;have hb1:1≤ b:=(mem_Icc.mp hb_icc).1;have h0u:b≤ N/(t*m*p*q):=(mem_Icc.mp hb_icc).2;have h0a:0< t*m*p*q:=by
   have:=nP ht0;have:=nP hm0
   have:=hp_pr.pos;have:=hq_pr.pos;positivity
  have hΦ_ge1:1≤ t*m*p*q*b:=Nat.one_le_iff_ne_zero.mpr (mul_ne_zero h0a.ne' (by omega));have hΦ_leN:t*m*p*q*b≤ N:=(by have:=(Nat.le_div_iff_mul_le h0a).mp h0u;linarith);have h03:∀ r∈(t*m).primeFactors,(r:ℝ)< r_k:=by
   intro r hr;rw[Nat.primeFactors_mul ht0 hm0,mem_union] at hr;rcases hr with hrt | hrm
   · exact hpf_m r (Nat.primeFactors_mono ht_dvd hm0 hrt)
   · exact hpf_m r hrm
  have hV:∀ r∈(p*q*b).primeFactors,r_k≤(r:ℝ):=by
   intro r hr;have h14:p*q≠0:=mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero;rw[Nat.primeFactors_mul h14 (by omega),Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero,mem_union,mem_union] at hr;rcases hr with (hrp | hrq) | hrb
   ·
    rw[hp_pr.primeFactors,mem_singleton] at hrp;subst hrp
    exact (hrk_lt_exp2U.trans hG).le
   ·
    rw[hq_pr.primeFactors,mem_singleton] at hrq;subst hrq
    exact (hrk_lt_exp2U.trans (hG.trans (by exact_mod_cast hpq))).le
   ·
    have h00:=pM hrb
    have h0r:=Nat.dvd_of_mem_primeFactors hrb;have h0f:Z<(r:ℝ):=by
     by_contra hle;push Not at hle
     have h0b:r∈P_Z:=mem_filter.mpr
      ⟨mem_Icc.mpr ⟨h00.one_le,(Nat.le_floor_iff (eP _).le).mpr hle⟩,h00⟩
     exact hb_sift r h0b h0r
    exact (hrk_lt_exp2U.trans ((exp_lt_exp.mpr (by linarith:2*U<4*U)).trans h0f)).le
  have hW:∏ r∈(t*m).primeFactors,r=m:=by
   have h04:(t*m).primeFactors=m.primeFactors:=(by rw[Nat.primeFactors_mul ht0 hm0];exact union_eq_right.mpr (Nat.primeFactors_mono ht_dvd hm0));rw[h04];have h:=Nat.prod_primeFactorsList hm0;have hH:=(Nat.squarefree_iff_nodup_primeFactorsList hm0).mp hsq;have h1:=List.prod_toFinset id hH;rw[List.map_id,h] at h1;exact h1
  have h0v:q0 r_k (t*m*p*q*b)=m:=by
   have hX:t*m*p*q*b=(t*m)*(p*q*b):=by ring
   rw[hX];have hY:=zh (mul_ne_zero ht0 hm0)
    (mul_ne_zero (mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero) (by omega)) h03 hV
   rw[hY.2,hW]
  have h0g:t*m*p*q*b∈E_k:=by
   rcases mem_image.mp hm with ⟨n₀,hn₀,hn₀m⟩
   have h0s:=hE_sub hn₀;have h17:=(mem_filter.mp h0s).2;rw[hn₀m] at h17;exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hΦ_ge1,hΦ_leN⟩,by rwa[h0v]⟩
  have h0c:t*m*p*q*b∉E_kl:=by
   intro hmem;have hlt:=(mem_filter.mp hmem).2;have hpm : ¬ p∣m:=fun hd=>by
    have:=hpf_m p (Nat.mem_primeFactors.mpr ⟨hp_pr,hd,hm0⟩)
    linarith[hrk_lt_exp2U,hG]
   have hqm : ¬ q∣m:=fun hd=>by
    have:=hpf_m q (Nat.mem_primeFactors.mpr ⟨hq_pr,hd,hm0⟩)
    have hqp:(p:ℝ)<(q:ℝ):=by exact_mod_cast hpq
    linarith[hrk_lt_exp2U,hG]
   have h0d:m*p*q∣q0 r_kl (t*m*p*q*b):=by
    have h06:Squarefree (m*p*q):=by
     have h0h:Nat.Coprime m p:=(hp_pr.coprime_iff_not_dvd.mpr hpm).symm;have h0i:Nat.Coprime m q:=(hq_pr.coprime_iff_not_dvd.mpr hqm).symm;have h0j:Nat.Coprime p q:=(Nat.coprime_primes hp_pr hq_pr).mpr hpq.ne;exact (Nat.squarefree_mul (h0i.mul_left h0j)).mpr
      ⟨(Nat.squarefree_mul h0h).mpr ⟨hsq,hp_pr.squarefree⟩,hq_pr.squarefree⟩
    have h07:m*p*q = ∏ r∈(m*p*q).primeFactors,r:=(by have hne:=h06.ne_zero;have h:=Nat.prod_primeFactorsList hne;have hH:=(Nat.squarefree_iff_nodup_primeFactorsList hne).mp h06;have h1:=List.prod_toFinset id hH;rw[List.map_id,h] at h1;exact h1.symm);rw[h07];unfold q0;refine prod_dvd_prod_of_subset _ _ _ fun r hr=>?_
    have h05:m*p*q∣t*m*p*q*b:=⟨t*b,by ring⟩;have h0w:=Nat.primeFactors_mono h05 (by omega) hr;refine mem_filter.mpr ⟨h0w,?_⟩;rw[Nat.primeFactors_mul (mul_ne_zero hm0 hp_pr.ne_zero) hq_pr.ne_zero,Nat.primeFactors_mul hm0 hp_pr.ne_zero,mem_union,mem_union] at hr;rcases hr with (hrm | hrp) | hrq
    · exact lt_of_lt_of_le (hpf_m r hrm) h02
    ·
     rw[hp_pr.primeFactors,mem_singleton] at hrp;subst hrp
     exact (h09.trans (exp_le_exp.mpr (by linarith))).trans_lt hZ_lt_rkl
    ·
     rw[hq_pr.primeFactors,mem_singleton] at hrq;subst hrq
     exact hO.trans_lt hZ_lt_rkl
   have ho:(0:ℝ)<(p:ℝ):=Nat.cast_pos.mpr hp_pr.pos;have h0t:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr hq_pr.pos;have hz1:iv.1< log (q:ℝ)-log (p:ℝ):=by
    have:=log_lt_log (eP _) hq_gt
    rw[log_exp] at this;linarith
   have hz2:log (q:ℝ)-log (p:ℝ)≤ iv.2:=by
    have:=lL h0t hq_le
    rw[log_exp] at this;linarith
   have h18:=hI_cc iv hiv _ hz1 hz2;have h0z:=hCloseInj (η:=η) hsq hp_pr hq_pr hpq hpm hqm h0d
    (qX r_kl _).ne'
   linarith
  exact mem_sdiff.mpr ⟨h0g,h0c⟩
 have h0k:Set.InjOn Φ T5:=by
  intro ⟨m₁,t₁,p₁,q₁,b₁⟩ hx₁ ⟨m₂,t₂,p₂,q₂,b₂⟩ hx₂ hΦ;simp only[T5,mem_coe,mem_sigma] at hx₁ hx₂;dsimp only[Φ] at hΦ;have h0x:∀ m t p q b,m∈M_k→ t∈m.divisors→ p∈P_k→ q∈Q_of m p → b∈qy (N/(t*m*p*q)) P_Z → q0 r_k (t*m*p*q*b)=m ∧q7 r_k (t*m*p*q*b)=t*m ∧(p*q*b).primeFactors.filter (fun r:ℕ=>(r:ℝ)≤ Z) = {p,q} ∧p< q∧0< t*m*p*q:=by
   intro m t p q b hm ht hp hq hb;obtain ⟨hsq,hpf_m,_,hI_bd,_⟩:=hm_spec m hm;obtain ⟨ht_dvd,hm0⟩:=Nat.mem_divisors.mp ht;have ht0:t≠0:=fun h=>hm0 (zero_dvd_iff.mp (h ▸ ht_dvd));obtain ⟨hp_ioc,hp_pr⟩:=mem_filter.mp hp;have hG:exp (2*U)<(p:ℝ):=(Nat.floor_lt (eP _).le).mp (mem_Ioc.mp hp_ioc).1;have h09:(p:ℝ)≤ exp ((5/2:ℝ)*U):=
    (Nat.le_floor_iff (eP _).le).mp (mem_Ioc.mp hp_ioc).2
   obtain ⟨hq_icc,hq_pr,iv,hiv,hq_gt,_⟩:=mem_filter.mp hq;obtain ⟨hiv0,_,_⟩:=hI_bd iv hiv;have hpq:p< q:=by
    have ho:(0:ℝ)<(p:ℝ):=Nat.cast_pos.mpr hp_pr.pos;have h1:(p:ℝ)≤ exp (log (p:ℝ)+iv.1):=(by rw[exp_add,exp_log ho];exact le_mul_of_one_le_right ho.le (one_le_exp hiv0));exact_mod_cast lt_of_le_of_lt h1 hq_gt
   have hO:(q:ℝ)≤ Z:=(Nat.le_floor_iff (eP _).le).mp (mem_Icc.mp hq_icc).2;obtain ⟨hb_icc,hb_sift⟩:=mem_filter.mp hb;have hb0:b≠0:=by have:=(mem_Icc.mp hb_icc).1;omega
   have h03:∀ r∈(t*m).primeFactors,(r:ℝ)< r_k:=by
    intro r hr;rw[Nat.primeFactors_mul ht0 hm0,mem_union] at hr;rcases hr with hrt | hrm
    · exact hpf_m r (Nat.primeFactors_mono ht_dvd hm0 hrt)
    · exact hpf_m r hrm
   have h0e:∀ r∈b.primeFactors,Z<(r:ℝ):=by
    intro r hr
    by_contra hle;push Not at hle
    have h00:=pM hr;have h0b:r∈P_Z:=mem_filter.mpr
     ⟨mem_Icc.mpr ⟨h00.one_le,(Nat.le_floor_iff (eP _).le).mpr hle⟩,h00⟩
    exact hb_sift r h0b (Nat.dvd_of_mem_primeFactors hr)
   have hV:∀ r∈(p*q*b).primeFactors,r_k≤(r:ℝ):=by
    intro r hr;rw[Nat.primeFactors_mul (mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero) hb0,Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero,mem_union,mem_union] at hr;rcases hr with (hrp | hrq) | hrb
    ·
     rw[hp_pr.primeFactors,mem_singleton] at hrp;subst hrp
     exact (hrk_lt_exp2U.trans hG).le
    ·
     rw[hq_pr.primeFactors,mem_singleton] at hrq;subst hrq
     exact (hrk_lt_exp2U.trans (hG.trans (by exact_mod_cast hpq))).le
    · exact (hrk_lt_exp2U.trans ((exp_lt_exp.mpr (by linarith:2*U<4*U)).trans (h0e r hrb))).le
   have hY:=zh (mul_ne_zero ht0 hm0)
    (mul_ne_zero (mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero) hb0) h03 hV
   have hW:∏ r∈(t*m).primeFactors,r=m:=by
    have h04:(t*m).primeFactors=m.primeFactors:=(by rw[Nat.primeFactors_mul ht0 hm0];exact union_eq_right.mpr (Nat.primeFactors_mono ht_dvd hm0));rw[h04];have h:=Nat.prod_primeFactorsList hm0;have hH:=(Nat.squarefree_iff_nodup_primeFactorsList hm0).mp hsq;have h1:=List.prod_toFinset id hH;rw[List.map_id,h] at h1;exact h1
   have h0l:(p*q*b).primeFactors.filter (fun r:ℕ=>(r:ℝ)≤ Z) = {p,q}:=by
    rw[Nat.primeFactors_mul (mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero) hb0,Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero,hp_pr.primeFactors,hq_pr.primeFactors];ext r;simp only[mem_filter,mem_union,mem_singleton,mem_insert];constructor
    ·
     rintro ⟨(rfl | rfl) | hrb,hle⟩
     · exact Or.inl rfl
     · exact Or.inr rfl
     · linarith[h0e r hrb]
    ·
     rintro (rfl | rfl)
     · exact ⟨Or.inl (Or.inl rfl),h09.trans (exp_le_exp.mpr (by linarith))⟩
     · exact ⟨Or.inl (Or.inr rfl),hO⟩
   have hX:t*m*p*q*b=(t*m)*(p*q*b):=by ring
   refine ⟨by rw[hX,hY.2,hW],by rw[hX,hY.1],h0l,hpq,?_⟩
   have:=nP ht0;have:=nP hm0
   have:=hp_pr.pos;have:=hq_pr.pos;positivity
  obtain ⟨hm1,htm1,hpq1,hlt1,hpos1⟩:=h0x m₁ t₁ p₁ q₁ b₁ hx₁.1 hx₁.2.1 hx₁.2.2.1 hx₁.2.2.2.1 hx₁.2.2.2.2;obtain ⟨hm2,htm2,hpq2,hlt2,_⟩:=h0x m₂ t₂ p₂ q₂ b₂ hx₂.1 hx₂.2.1 hx₂.2.2.1 hx₂.2.2.2.1 hx₂.2.2.2.2;have h1a:m₁=m₂:=by rw[← hm1,hΦ,hm2]
  subst h1a;have h0y:t₁*m₁=t₂*m₁:=by rw[← htm1,hΦ,htm2]
  have hZ:0< m₁:=nP (hm_spec m₁ hx₁.1).1.ne_zero;have h1b:t₁=t₂:=Nat.eq_of_mul_eq_mul_right hZ h0y;subst h1b;have h0m:p₁*q₁*b₁=p₂*q₂*b₂:=by
   have h1:(t₁*m₁)*(p₁*q₁*b₁)=(t₁*m₁)*(p₂*q₂*b₂):=by linarith
   have h0n:0< t₁:=(by have:=(Nat.mem_divisors.mp hx₁.2.1).1;exact Nat.pos_of_dvd_of_pos this hZ);exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h0n hZ) h1
  have hK:({p₁,q₁} : Finset ℕ) = {p₂,q₂}:=by rw[← hpq1,h0m,hpq2]
  have h0o:p₁∈({p₂,q₂} : Finset ℕ):=hK ▸ mem_insert_self p₁ {q₁};have h0p:q₁∈({p₂,q₂} : Finset ℕ):=hK ▸ mem_insert_of_mem (mem_singleton_self q₁);have h0q:p₂∈({p₁,q₁} : Finset ℕ):=hK.symm ▸ mem_insert_self p₂ {q₂};simp only[mem_insert,mem_singleton] at h0o h0p h0q;have h1c:p₁=p₂:=by omega
  have h1d:q₁=q₂:=by omega
  subst h1c;subst h1d;have h1e:b₁=b₂:=by have h1:(t₁*m₁*p₁*q₁)*b₁=(t₁*m₁*p₁*q₁)*b₂:=hΦ;exact Nat.eq_of_mul_eq_mul_left hpos1 h1
  subst h1e;rfl
 exact Nat.cast_le.mpr (card_le_card_of_injOn Φ (fun x hx=>h08 x hx) h0k)
private lemma ve
  (hMertens2Ioc:∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
    log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ))
  {C_P2:ℝ} (hCP2:0< C_P2)
  (hBonf:∀ (N:ℕ) (P:Finset ℕ),(∀ p∈P,p.Prime)→∀ (D:ℕ) {M:ℝ},0≤ M→∑ p∈P,(1:ℝ)/(p:ℝ)≤ M→6*M≤(2*D+1:ℝ) → (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))-(1/2:ℝ)^(2*D+1)) -
    ((P.card:ℝ)+1)^(2*D+1)≤((qy N P).card:ℝ) ∧((qy N P).card:ℝ) ≤ (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D)) +((P.card:ℝ)+1)^(2*D))
  (hDivSum:∀ {m:ℕ},Squarefree m → (1:ℝ)/(2*(Nat.totient m:ℝ))≤∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ)))
  (hQSum:∀ {p:ℕ} {U_lo U_hi L_tot:ℝ} {I:Finset (ℝ × ℝ)},4≤ U_lo→ U_lo≤ log (p:ℝ)→ U_lo≤ U_hi → (∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧log (p:ℝ)+iv.2≤ U_hi) → (∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) → L_tot≤∑ iv∈I,(iv.2-iv.1) → (I.card:ℝ)*(C_P2/(U_lo-1)^9+4/exp U_lo)≤ L_tot/(2*U_hi) → L_tot/(2*U_hi) ≤ ∑ q∈(Icc 1 (Nat.floor (exp U_hi))).filter (fun q:ℕ =>q.Prime∧∃ iv∈I,exp (log (p:ℝ)+iv.1)<(q:ℝ) ∧(q:ℝ)≤ exp (log (p:ℝ)+iv.2)),(1:ℝ)/(q:ℝ))
  {N k D:ℕ} {w η : ℝ}
  (hw:2≤ w) (hη1 : η≤1)
  (hU_ge:(400:ℝ)≤ exp (k:ℝ)*w)
  (hU_err:((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*(exp (k:ℝ)*w)-1)^9+4/exp (2*(exp (k:ℝ)*w))) ≤ 1/(768 * π*w^2))
  (hD_sieve:6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ))
  (hD_tail:(1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)))
  (hSieve_small:(exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))))
  (hN_big:2*exp (9*(exp (k:ℝ)*w))≤(N:ℝ))
  (hsum_PZ_le:∑ p∈(Icc 1 (Nat.floor (exp (4*(exp (k:ℝ)*w))))).filter Nat.Prime,(1:ℝ)/(p:ℝ)≤ log (4*(exp (k:ℝ)*w))+32)
  (hprod_PZ_ge:exp (-33)/(4*(exp (k:ℝ)*w)) ≤ ∏ p∈(Icc 1 (Nat.floor (exp (4*(exp (k:ℝ)*w))))).filter Nat.Prime,(1-(1:ℝ)/(p:ℝ)))
  (hPZ_card_le:(((Icc 1 (Nat.floor (exp (4*(exp (k:ℝ)*w))))).filter Nat.Prime).card:ℝ) ≤ exp (4*(exp (k:ℝ)*w)))
  (M_k:Finset ℕ) (I_of:ℕ→ Finset (ℝ × ℝ))
  (hm_spec:∀ m∈M_k,Squarefree m ∧(m:ℝ)< exp (exp (k:ℝ)*w) ∧m.primeFactors.card≤2*k ∧(I_of m).card≤2*3^m.primeFactors.card+2 ∧(∀ iv∈I_of m,0≤ iv.1∧iv.1< iv.2∧iv.2≤ log (m:ℝ) + η) ∧(∀ iv₁∈I_of m,∀ iv₂∈I_of m,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) ∧exp (k:ℝ)/(96 * π*w)≤∑ iv∈I_of m,(iv.2-iv.1)) :
  let U:=exp (k:ℝ)*w
  let Z:=exp (4*U)
  let P_k:=(Ioc (Nat.floor (exp (2*U)))
   (Nat.floor (exp ((5/2:ℝ)*U)))).filter Nat.Prime
  let P_Z:=(Icc 1 (Nat.floor Z)).filter Nat.Prime
  let Q_of:=fun m p=>(Icc 1 (Nat.floor Z)).filter (fun q:ℕ =>q.Prime∧∃ iv∈I_of m,exp (log (p:ℝ)+iv.1)<(q:ℝ) ∧(q:ℝ)≤ exp (log (p:ℝ)+iv.2))
  let T5:=M_k.sigma fun m=>m.divisors.sigma fun t =>P_k.sigma fun p=>(Q_of m p).sigma fun q=>qy (N/(t*m*p*q)) P_Z
  (exp (-33)/(491520 * π*w^3))*((N:ℝ)/exp (k:ℝ)) *∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ)≤(T5.card:ℝ):=by
 classical
 intro U Z P_k P_Z Q_of T5;have h0p:0< U:=by linarith
 have hV:(T5.card:ℝ) = ∑ m∈M_k,∑ t∈m.divisors,∑ p∈P_k,∑ q∈Q_of m p,((qy (N/(t*m*p*q)) P_Z).card:ℝ):=(by simp only[T5,card_sigma,Nat.cast_sum]);rw[hV];have h0a:∀ m∈M_k,∀ t∈m.divisors,∀ p∈P_k,∀ q∈Q_of m p,(N:ℝ)/((t:ℝ)*(m:ℝ)*(p:ℝ)*(q:ℝ))*(exp (-33)/(32*U)) ≤ ((qy (N/(t*m*p*q)) P_Z).card:ℝ):=by
  intro m hm t ht p hp q hq;obtain ⟨_,hm_lt,_,_,_,_,_⟩:=hm_spec m hm;obtain ⟨ht_dvd,hm0⟩:=Nat.mem_divisors.mp ht;have hZ:(t:ℝ)≤(m:ℝ):=Nat.cast_le.mpr (Nat.le_of_dvd (nP hm0) ht_dvd);obtain ⟨hp_ioc,hp_pr⟩:=mem_filter.mp hp;have hW:(p:ℝ)≤ exp ((5/2:ℝ)*U):=
   (Nat.le_floor_iff (eP _).le).mp (mem_Ioc.mp hp_ioc).2
  obtain ⟨hq_icc,hq_pr,_,_,_,_⟩:=mem_filter.mp hq;have h00:(q:ℝ)≤ Z:=(Nat.le_floor_iff (eP _).le).mp (mem_Icc.mp hq_icc).2;let d:ℕ:=t*m*p*q;have hH:0< d:=by
   have ht0:0< t:=Nat.pos_of_dvd_of_pos ht_dvd (nP hm0)
   have:=nP hm0;have:=hp_pr.pos;have:=hq_pr.pos;positivity
  have h0b:(d:ℝ)≤ exp ((17/2:ℝ)*U):=by
   have h0c:(d:ℝ)=(t:ℝ)*(m:ℝ)*(p:ℝ)*(q:ℝ):=by dsimp only[d];push_cast;ring
   rw[h0c];have h1:(t:ℝ)*(m:ℝ)≤ exp (2*U):=by
    have:exp U*exp U=exp (2*U):=by rw[← exp_add];congr 1;ring
    rw[← this];exact mul_le_mul (hZ.trans hm_lt.le) hm_lt.le (Nat.cast_nonneg _) (eP _).le
   have h2:(p:ℝ)*(q:ℝ)≤ exp ((13/2:ℝ)*U):=by
    have:exp ((5/2:ℝ)*U)*Z=exp ((13/2:ℝ)*U):=by dsimp only[Z];rw[← exp_add];congr 1;ring
    rw[← this];exact mul_le_mul hW h00 (Nat.cast_nonneg _) (eP _).le
   have h3:exp (2*U)*exp ((13/2:ℝ)*U)=exp ((17/2:ℝ)*U):=(by rw[← exp_add];congr 1;ring);rw[mul_assoc,← h3];exact mul_le_mul h1 h2 (by positivity) (eP _).le
  have h05:2*(d:ℝ)≤ exp (9*U):=by
   have h2e:(2:ℝ)≤ exp ((1/2:ℝ)*U):=(by have:=aE ((1/2:ℝ)*U);linarith)
   calc 2*(d:ℝ)≤ exp ((1/2:ℝ)*U)*exp ((17/2:ℝ)*U):=
         mul_le_mul h2e h0b (Nat.cast_nonneg _) (eP _).le
     _=exp (9*U):=by rw[← exp_add];congr 1;ring
  have h0n:2≤(N:ℝ)/(d:ℝ):=(by rw[le_div_iff₀ (Nat.cast_pos.mpr hH)];linarith);have ho:(1/2:ℝ)*((N:ℝ)/(d:ℝ))≤((N/d:ℕ):ℝ):=by
   have h0q:=Nat.lt_div_mul_add (a:=N) hH;have h1:(N:ℝ)<((N/d:ℕ):ℝ)*(d:ℝ)+(d:ℝ):=by exact_mod_cast h0q
   have h2:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=(by rw[sub_le_iff_le_add,div_le_iff₀ (Nat.cast_pos.mpr hH)];linarith);linarith
  have hK:(N:ℝ)/exp (9*U)≤((N/d:ℕ):ℝ):=by
   calc (N:ℝ)/exp (9*U)
       ≤ (N:ℝ)/(2*(d:ℝ)):=
         dL (Nat.cast_nonneg _) (by positivity) h05
     _=(1/2:ℝ)*((N:ℝ)/(d:ℝ)):=by ring
     _≤((N/d:ℕ):ℝ):=ho
  have h0d:0≤ log (4*U)+32:=(by have:=log_nonneg (by linarith:(1:ℝ)≤4*U);linarith);have hbl:=(hBonf (N/d) P_Z (fun r hr=>(mem_filter.mp hr).2) D h0d hsum_PZ_le hD_sieve).1;have h0e:(1/2:ℝ)^(2*D+1)≤ exp (-33)/(16*U):=by
   have h16:(1/2:ℝ)*(exp (-33)/(8*U))=exp (-33)/(16*U):=by ring
   rw[pow_succ];linarith
  have h0o:((P_Z.card:ℝ)+1)^(2*D+1) ≤ ((N/d:ℕ):ℝ)*(exp (-33)/(16*U)):=by
   have h1:((P_Z.card:ℝ)+1)^(2*D+1)≤(Z+1)^(2*D+1):=
    pL (by positivity) (by linarith) _
   have h2:(N:ℝ)/exp (9*U)*(exp (-33)/(16*U)) ≤ ((N/d:ℕ):ℝ)*(exp (-33)/(16*U)):=
    mR hK (by positivity)
   exact h1.trans (hSieve_small.trans h2)
  have h02:exp (-33)/(8*U) ≤ ∏ r∈P_Z,(1-(1:ℝ)/(r:ℝ))-(1/2:ℝ)^(2*D+1):=by
   have h8:exp (-33)/(4*U)-exp (-33)/(16*U) =3*(exp (-33)/(16*U)):=by ring
   have h8':exp (-33)/(8*U)=2*(exp (-33)/(16*U)):=by ring
   have h0r:0≤ exp (-33)/(16*U):=by positivity
   linarith
  have h0f:((N/d:ℕ):ℝ)*(exp (-33)/(16*U))≤((qy (N/d) P_Z).card:ℝ):=by
   have h1:((N/d:ℕ):ℝ)*(exp (-33)/(8*U)) ≤ ((N/d:ℕ):ℝ)*(∏ r∈P_Z,(1-(1:ℝ)/(r:ℝ))-(1/2:ℝ)^(2*D+1)):=
    mL h02 (Nat.cast_nonneg _)
   have h82:((N/d:ℕ):ℝ)*(exp (-33)/(8*U)) =2*(((N/d:ℕ):ℝ)*(exp (-33)/(16*U))):=by ring
   linarith
  have h03:(d:ℝ)=(t:ℝ)*(m:ℝ)*(p:ℝ)*(q:ℝ):=by dsimp only[d];push_cast;ring
  rw[← h03]
  calc (N:ℝ)/(d:ℝ)*(exp (-33)/(32*U))
      = ((1/2:ℝ)*((N:ℝ)/(d:ℝ)))*(exp (-33)/(16*U)):=by ring
    _≤((N/d:ℕ):ℝ)*(exp (-33)/(16*U)):=
        mR ho (by positivity)
    _≤((qy (N/d) P_Z).card:ℝ):=h0f
 have h0g:∀ m∈M_k,∀ p∈P_k,1/(768 * π*w^2)≤∑ q∈Q_of m p,(1:ℝ)/(q:ℝ):=by
  intro m hm p hp;obtain ⟨hsq,hm_lt,hom_m,hI_card,hI_bd0,hI_disj,hI_len⟩:=hm_spec m hm;obtain ⟨hp_ioc,hp_pr⟩:=mem_filter.mp hp;have h0h:exp (2*U)<(p:ℝ):=(Nat.floor_lt (eP _).le).mp (mem_Ioc.mp hp_ioc).1;have hW:(p:ℝ)≤ exp ((5/2:ℝ)*U):=
   (Nat.le_floor_iff (eP _).le).mp (mem_Ioc.mp hp_ioc).2
  have hX:2*U≤ log (p:ℝ):=(by have:=lL (eP _) h0h.le;rwa[log_exp] at this);have h0i:log (p:ℝ)≤(5/2:ℝ)*U:=(by have:=lL (Nat.cast_pos.mpr hp_pr.pos) hW;rwa[log_exp] at this);have h0j:log (m:ℝ)≤ U:=by
   have:=lL (Nat.cast_pos.mpr (nP hsq.ne_zero)) hm_lt.le
   rwa[log_exp] at this
  have h0k:∀ iv∈I_of m,0≤ iv.1∧iv.1< iv.2∧log (p:ℝ)+iv.2≤4*U:=(by intro iv hiv;obtain ⟨h1,h2,h3⟩:=hI_bd0 iv hiv;exact ⟨h1,h2,by linarith⟩);have hY:(exp (k:ℝ)/(96 * π*w))/(2*(4*U)) =1/(768 * π*w^2):=(by dsimp only[U];field_simp[pi_pos.ne',(eP (k:ℝ)).ne',(show (0:ℝ)< w by linarith).ne'];ring);have hO:((I_of m).card:ℝ)≤((2*3^(2*k)+2:ℕ):ℝ):=
   Nat.cast_le.mpr (hI_card.trans (by
    have:3^m.primeFactors.card≤3^(2*k):=Nat.pow_le_pow_right (by norm_num) hom_m
    omega))
  have h06:((I_of m).card:ℝ)*(C_P2/(2*U-1)^9+4/exp (2*U)) ≤ (exp (k:ℝ)/(96 * π*w))/(2*(4*U)):=by
   rw[hY];have h07:0≤ C_P2/(2*U-1)^9+4/exp (2*U):=by
    have:0<2*U-1:=by linarith
    positivity
   exact (mR hO h07).trans hU_err
  have h0l:=hQSum (p:=p) (U_lo:=2*U) (U_hi:=4*U)
   (L_tot:=exp (k:ℝ)/(96 * π*w)) (I:=I_of m)
   (by linarith) hX (by linarith) h0k hI_disj hI_len h06
  rwa[hY] at h0l
 have h0m:(1/10:ℝ)≤∑ p∈P_k,(1:ℝ)/(p:ℝ):=
  j3 hMertens2Ioc (by linarith)
 calc (exp (-33)/(491520 * π*w^3))*((N:ℝ)/exp (k:ℝ)) *∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ)
     = ∑ m∈M_k,((N:ℝ)*(exp (-33)/(32*U)))*(1/(768 * π*w^2)) *(1/10:ℝ)*(1/(2*(Nat.totient m:ℝ))):=by
       rw[mul_sum];refine sum_congr rfl fun m _=>?_
       dsimp only[U];field_simp[pi_pos.ne',(eP (k:ℝ)).ne',(show (0:ℝ)< w by linarith).ne'];ring
   _≤∑ m∈M_k,∑ t∈m.divisors,∑ p∈P_k,∑ q∈Q_of m p,((N:ℝ)/((t:ℝ)*(m:ℝ)*(p:ℝ)*(q:ℝ))*(exp (-33)/(32*U))):=by
       refine sum_le_sum fun m hm=>?_
       have h08:=hDivSum (hm_spec m hm).1;have h09:∑ t∈m.divisors,∑ p∈P_k,∑ q∈Q_of m p,((N:ℝ)/((t:ℝ)*(m:ℝ)*(p:ℝ)*(q:ℝ))*(exp (-33)/(32*U))) =((N:ℝ)*(exp (-33)/(32*U))) *(∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ))) *(∑ p∈P_k,(1:ℝ)/(p:ℝ)*(∑ q∈Q_of m p,(1:ℝ)/(q:ℝ))):=by
         rw[mul_sum (s:=m.divisors),sum_mul];refine sum_congr rfl fun t _=>?_
         rw[mul_sum];refine sum_congr rfl fun p _=>?_
         rw[mul_sum,mul_sum];refine sum_congr rfl fun q _=>by ring
       rw[h09];have h04:(1/10:ℝ)*(1/(768 * π*w^2)) ≤ ∑ p∈P_k,(1:ℝ)/(p:ℝ)*(∑ q∈Q_of m p,(1:ℝ)/(q:ℝ)):=by
         calc (1/10:ℝ)*(1/(768 * π*w^2))
             ≤ (∑ p∈P_k,(1:ℝ)/(p:ℝ))*(1/(768 * π*w^2)):=
               mR h0m (by positivity)
           _ = ∑ p∈P_k,(1:ℝ)/(p:ℝ)*(1/(768 * π*w^2)):=sum_mul _ _ _
           _≤∑ p∈P_k,(1:ℝ)/(p:ℝ)*(∑ q∈Q_of m p,(1:ℝ)/(q:ℝ)):=
               sum_le_sum fun p hp=>mL (h0g m hm p hp) (by positivity)
       have hG:0≤(N:ℝ)*(exp (-33)/(32*U)):=by positivity
       calc ((N:ℝ)*(exp (-33)/(32*U)))*(1/(768 * π*w^2)) *(1/10:ℝ)*(1/(2*(Nat.totient m:ℝ)))
           = ((N:ℝ)*(exp (-33)/(32*U)))*(1/(2*(Nat.totient m:ℝ))) *((1/10:ℝ)*(1/(768 * π*w^2))):=by ring
         _≤((N:ℝ)*(exp (-33)/(32*U))) *(∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ))) *(∑ p∈P_k,(1:ℝ)/(p:ℝ)*(∑ q∈Q_of m p,(1:ℝ)/(q:ℝ))):=by
             refine mul_le_mul (mL h08 hG) h04 (by positivity) ?_
             exact mul_nonneg hG (sum_nonneg fun _ _=>by positivity)
   _≤∑ m∈M_k,∑ t∈m.divisors,∑ p∈P_k,∑ q∈Q_of m p,((qy (N/(t*m*p*q)) P_Z).card:ℝ):=
       sum_le_sum fun m hm=>sum_le_sum fun t ht =>sum_le_sum fun p hp=>sum_le_sum fun q hq=>h0a m hm t ht p hp q hq
private lemma va
  (hMertens3:∀ M:ℕ,2≤ M → exp (-33)/log (M:ℝ)≤∏ p∈nL M,(1-(1:ℝ)/(p:ℝ)) ∧∏ p∈nL M,(1-(1:ℝ)/(p:ℝ))≤ exp 32/log (M:ℝ))
  (hBonf:∀ (N:ℕ) (P:Finset ℕ),(∀ p∈P,p.Prime)→∀ (D:ℕ) {M:ℝ},0≤ M→∑ p∈P,(1:ℝ)/(p:ℝ)≤ M→6*M≤(2*D+1:ℝ) → (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))-(1/2:ℝ)^(2*D+1)) -
    ((P.card:ℝ)+1)^(2*D+1)≤((qy N P).card:ℝ) ∧((qy N P).card:ℝ) ≤ (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D)) +((P.card:ℝ)+1)^(2*D))
  {N k D:ℕ} {w η T_thr:ℝ}
  (hw:2≤ w)
  (hek_ge:(200:ℝ)≤ exp (k:ℝ))
  (hU_ge:(400:ℝ)≤ exp (k:ℝ)*w)
  (hrk_lt_exp2U:exp (exp (k:ℝ))< exp (2*(exp (k:ℝ)*w)))
  (hD_sieve:6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ))
  (hD_tail:(1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)))
  (hSieve_small:(exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))))
  (hsum_PZ_le:∑ p∈(Icc 1 (Nat.floor (exp (4*(exp (k:ℝ)*w))))).filter Nat.Prime,(1:ℝ)/(p:ℝ)≤ log (4*(exp (k:ℝ)*w))+32)
  (hPZ_card_le:(((Icc 1 (Nat.floor (exp (4*(exp (k:ℝ)*w))))).filter Nat.Prime).card:ℝ) ≤ exp (4*(exp (k:ℝ)*w)))
  {E_k':Finset ℕ}
  (hE_sub:E_k'⊆(Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr))
  (hsp_lt:∀ n∈E_k',(q7 (exp (exp (k:ℝ))) n:ℝ)< exp (exp (k:ℝ)*w)) :
  let r_k:=exp (exp (k:ℝ))
  let M_k:=E_k'.image (q0 r_k)
  (E_k'.card:ℝ) ≤ 4*exp 32*((N:ℝ)/exp (k:ℝ)) *∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ):=by
 classical
 intro r_k M_k;set U:ℝ:=exp (k:ℝ)*w;set Z:ℝ:=exp (4*U);have h0h:0< U:=by linarith
 have h0i:(4:ℝ)≤ Z:=by have:=aE (4*U);linarith
 let P_Z:Finset ℕ:=(Icc 1 (Nat.floor Z)).filter Nat.Prime;let P_rk:Finset ℕ:=(Icc 1 (Nat.ceil r_k-1)).filter Nat.Prime;let M_a:ℕ:=Nat.floor (exp U);let S3:=M_k.sigma fun m =>((Icc 1 M_a).filter (fun a=>a.primeFactors=m.primeFactors)).sigma fun a =>qy (N/a) P_rk;let Ψ : ℕ→(Σ m:ℕ,Σ a:ℕ,ℕ):=
  fun n=>⟨q0 r_k n,q7 r_k n,n/q7 r_k n⟩
 have h09:(10:ℝ)≤ r_k:=(by have:=aE (exp (k:ℝ));linarith);have hZ:3≤ Nat.ceil r_k:=(by have h1:(3:ℝ)<(Nat.ceil r_k:ℝ):=lt_of_lt_of_le (by linarith) (Nat.le_ceil r_k);exact_mod_cast h1.le);have h00:P_rk=nL (Nat.ceil r_k-1):=(by ext p;simp only[P_rk,mem_filter,mem_Icc,Nat.mem_primesLE];exact ⟨fun ⟨⟨_,h2⟩,hp⟩=>⟨h2,hp⟩,fun ⟨h2,hp⟩=>⟨⟨hp.one_le,h2⟩,hp⟩⟩);have ho:P_rk⊆P_Z:=(by intro p hp;rcases mem_filter.mp hp with ⟨hpI,hpr⟩;have h05:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by have:=(mem_Icc.mp hpI).2;omega);have hpZ:(p:ℝ)≤ Z:=(h05.trans (hrk_lt_exp2U.trans (exp_lt_exp.mpr (by linarith)))).le;exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,(Nat.le_floor_iff (eP _).le).mpr hpZ⟩,hpr⟩);have hΨ_maps:∀ n∈E_k',Ψ n∈S3:=by
  intro n hn;have hnI:=(mem_filter.mp (hE_sub hn)).1;have hn1:1≤ n:=(mem_Icc.mp hnI).1;have hnN:n≤ N:=(mem_Icc.mp hnI).2;have hsp:=hsp_lt n hn;have hO:=zz r_k n;have h02:=z6 r_k n;simp only[Ψ,S3,mem_sigma];refine ⟨mem_image_of_mem _ hn,?_,?_⟩
  ·
   exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hO,(Nat.le_floor_iff (eP _).le).mpr hsp.le⟩,j6 r_k n⟩
  ·
   refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,Nat.div_le_div_right hnN⟩,?_⟩
   · exact Nat.div_pos (Nat.le_of_dvd (by omega) h02) hO
   ·
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI,hpr⟩
    have h05:(p:ℝ)< r_k:=Nat.lt_ceil.mp (by have:=(mem_Icc.mp hpI).2;omega);exact zE r_k (by omega) hpr h05
 have hΨ_inj:Set.InjOn Ψ E_k':=by
  intro n₁ hn₁ n₂ hn₂ heq;simp only[Ψ,Sigma.mk.inj_iff] at heq;have h2:(⟨q7 r_k n₁,n₁/q7 r_k n₁⟩ : Σ _:ℕ,ℕ) =⟨q7 r_k n₂,n₂/q7 r_k n₂⟩:=eq_of_heq heq.2;have h0a:q7 r_k n₁=q7 r_k n₂:=congr_arg Sigma.fst h2;have h0b:n₁/q7 r_k n₁=n₂/q7 r_k n₂:=eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  calc n₁=q7 r_k n₁*(n₁/q7 r_k n₁):=
        (Nat.mul_div_cancel' (z6 r_k n₁)).symm
    _=q7 r_k n₂*(n₂/q7 r_k n₂):=by rw[h0b,h0a]
    _=n₂:=Nat.mul_div_cancel' (z6 r_k n₂)
 have hV:(E_k'.card:ℝ)≤(S3.card:ℝ):=
  Nat.cast_le.mpr (card_le_card_of_injOn Ψ (fun n hn=>hΨ_maps n hn) hΨ_inj)
 have h06:(S3.card:ℝ) = ∑ m∈M_k,∑ a∈(Icc 1 M_a).filter (fun a=>a.primeFactors=m.primeFactors),((qy (N/a) P_rk).card:ℝ):=(by simp only[S3,card_sigma,Nat.cast_sum]);have hH:∑ p∈P_rk,(1:ℝ)/(p:ℝ)≤ log (4*U)+32:=
  (sum_le_sum_of_subset_of_nonneg ho fun _ _ _=>by positivity).trans hsum_PZ_le
 have h03:∏ p∈P_rk,(1-(1:ℝ)/(p:ℝ))≤2*exp 32/exp (k:ℝ):=by
  rw[h00];have h0j:2≤ Nat.ceil r_k-1:=by omega
  have hm3:=(hMertens3 (Nat.ceil r_k-1) h0j).2;have h04:(1/2:ℝ)*exp (k:ℝ)≤ log ((Nat.ceil r_k-1:ℕ):ℝ):=by
   have h1:exp ((1/2:ℝ)*exp (k:ℝ))≤((Nat.ceil r_k-1:ℕ):ℝ):=by
    have h0c:((Nat.ceil r_k-1:ℕ):ℝ)=(Nat.ceil r_k:ℝ)-1:=(by rw[Nat.cast_sub (by omega),Nat.cast_one]);rw[h0c];have h0o:r_k≤(Nat.ceil r_k:ℝ):=Nat.le_ceil r_k;have hsq:exp ((1/2:ℝ)*exp (k:ℝ))*exp ((1/2:ℝ)*exp (k:ℝ))=r_k:=by dsimp only[r_k];rw[← exp_add];congr 1;ring
    have h0p:(4:ℝ)≤ exp ((1/2:ℝ)*exp (k:ℝ)):=(by have:=aE ((1/2:ℝ)*exp (k:ℝ));linarith);nlinarith
   have:=lL (eP _) h1;rwa[log_exp] at this
  calc ∏ p∈nL (Nat.ceil r_k-1),(1-(1:ℝ)/(p:ℝ))
      ≤ exp 32/log ((Nat.ceil r_k-1:ℕ):ℝ):=hm3
    _≤ exp 32/((1/2:ℝ)*exp (k:ℝ)):=
        dL (eP _).le (by positivity) h04
    _=2*exp 32/exp (k:ℝ):=by ring
 have hW:∀ a∈Icc 1 M_a,((qy (N/a) P_rk).card:ℝ)≤4*exp 32*((N:ℝ)/(a:ℝ))/exp (k:ℝ):=by
  intro a ha;have ha1:1≤ a:=(mem_Icc.mp ha).1;have haM:a≤ M_a:=(mem_Icc.mp ha).2;have hK:(a:ℝ)≤ exp U:=(Nat.cast_le.mpr haM).trans (Nat.floor_le (eP _).le);have hX:(0:ℝ)<(a:ℝ):=by exact_mod_cast ha1
  have h07:((N/a:ℕ):ℝ)≤(N:ℝ)/(a:ℝ):=(by rw[le_div_iff₀ hX];exact_mod_cast Nat.div_mul_le_self N a);have h0d:0≤ log (4*U)+32:=(by have:=log_nonneg (by linarith:(1:ℝ)≤4*U);linarith);have hbu:=(hBonf (N/a) P_rk (fun r hr=>(mem_filter.mp hr).2) D h0d hH hD_sieve).2;have h0k:(1/2:ℝ)^(2*D)≤ exp 32/exp (k:ℝ):=by
   have h1:exp (-33)/(8*U)≤ exp 32/exp (k:ℝ):=by
    have h08:exp (-33)≤ exp 32:=exp_le_exp.mpr (by norm_num);have h8U:exp (k:ℝ)≤8*U:=by dsimp only[U];nlinarith
    exact div_le_div₀ (eP _).le h08 (eP _) h8U
   exact hD_tail.trans h1
  have h0e:((P_rk.card:ℝ)+1)^(2*D) ≤ (N:ℝ)/(a:ℝ)*(exp 32/exp (k:ℝ)):=by
   have hc1:(P_rk.card:ℝ)+1≤ Z+1:=by
    have:P_rk.card≤ P_Z.card:=card_le_card ho
    have:(P_rk.card:ℝ)≤(P_Z.card:ℝ):=Nat.cast_le.mpr this
    linarith
   have h0f:((P_rk.card:ℝ)+1)^(2*D)≤(Z+1)^(2*D+1):=by
    calc ((P_rk.card:ℝ)+1)^(2*D)≤(Z+1)^(2*D):=pL (by positivity) hc1 _
      _≤(Z+1)^(2*D+1):=pow_le_pow_right₀ (by linarith) (by omega)
   have hY:(N:ℝ)/exp (9*U)≤(N:ℝ)/(a:ℝ):=
    dL (Nat.cast_nonneg _) hX
     (hK.trans (exp_le_exp.mpr (by linarith)))
   have h0l:exp (-33)/(16*U)≤ exp 32/exp (k:ℝ):=by
    have h08:exp (-33)≤ exp 32:=exp_le_exp.mpr (by norm_num);have h0m:exp (k:ℝ)≤16*U:=by dsimp only[U];nlinarith
    exact div_le_div₀ (eP _).le h08 (eP _) h0m
   calc ((P_rk.card:ℝ)+1)^(2*D)
       ≤ (Z+1)^(2*D+1):=h0f
     _≤(N:ℝ)/exp (9*U)*(exp (-33)/(16*U)):=hSieve_small
     _≤(N:ℝ)/(a:ℝ)*(exp 32/exp (k:ℝ)):=
         mul_le_mul hY h0l (by positivity) (by positivity)
  have hG:∏ p∈P_rk,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D) ≤ 3*exp 32/exp (k:ℝ):=by
   have h3e:2*exp 32/exp (k:ℝ)+exp 32/exp (k:ℝ) =3*exp 32/exp (k:ℝ):=by ring
   linarith
  have h0n:((N/a:ℕ):ℝ)*(∏ p∈P_rk,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D)) ≤ ((N:ℝ)/(a:ℝ))*(3*exp 32/exp (k:ℝ)):=
   mul_le_mul h07 hG (by
    have h1:0≤∏ p∈P_rk,(1-(1:ℝ)/(p:ℝ)):=prod_nonneg fun p hp=>by
     have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (mem_filter.mp hp).2.two_le
     have:(1:ℝ)/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
     linarith
    positivity) (by positivity)
  have h0g:((N:ℝ)/(a:ℝ))*(3*exp 32/exp (k:ℝ)) +(N:ℝ)/(a:ℝ)*(exp 32/exp (k:ℝ)) =4*exp 32*((N:ℝ)/(a:ℝ))/exp (k:ℝ):=by ring
  linarith
 calc (E_k'.card:ℝ)
     ≤ (S3.card:ℝ):=hV
   _ = ∑ m∈M_k,∑ a∈(Icc 1 M_a).filter (fun a=>a.primeFactors=m.primeFactors),((qy (N/a) P_rk).card:ℝ):=h06
   _≤∑ m∈M_k,∑ a∈(Icc 1 M_a).filter (fun a=>a.primeFactors=m.primeFactors),(4*exp 32*((N:ℝ)/(a:ℝ))/exp (k:ℝ)):=
       sum_le_sum fun m _=>sum_le_sum fun a ha =>hW a (mem_filter.mp ha).1
   _ = ∑ m∈M_k,(4*exp 32*((N:ℝ)/exp (k:ℝ))) *∑ a∈(Icc 1 M_a).filter (fun a=>a.primeFactors=m.primeFactors),(1:ℝ)/(a:ℝ):=by
       refine sum_congr rfl fun m _=>?_
       rw[mul_sum];refine sum_congr rfl fun a _=>by ring
   _≤∑ m∈M_k,(4*exp 32*((N:ℝ)/exp (k:ℝ))) *((1:ℝ)/(Nat.totient m:ℝ)):=
       sum_le_sum fun m hm=>by
         rcases mem_image.mp hm with ⟨n,_,rfl⟩
         exact mL
           (qW (zb r_k n) M_a)
           (by positivity)
   _=4*exp 32*((N:ℝ)/exp (k:ℝ)) *∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ):=(mul_sum _ _ _).symm
lemma jT
  (hMertens2Ioc:∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(nL b).filter (fun p=>a< p),(1:ℝ)/(p:ℝ) -
    log (log (b:ℝ)/log (a:ℝ))|≤20/log (a:ℝ))
  (hMertens2:∀ M:ℕ,2≤ M →
   |∑ p∈nL M,(1:ℝ)/(p:ℝ)-log (log (M:ℝ))|≤32)
  (hMertens3:∀ M:ℕ,2≤ M → exp (-33)/log (M:ℝ)≤∏ p∈nL M,(1-(1:ℝ)/(p:ℝ)) ∧∏ p∈nL M,(1-(1:ℝ)/(p:ℝ))≤ exp 32/log (M:ℝ))
  {C_P2:ℝ} (hCP2:0< C_P2)
  (hGood:∀ {m:ℕ},Squarefree m→∀ {η E_bound V:ℝ},0< η→ η≤1→1≤ E_bound→ log (m:ℝ)≤ E_bound→0< V → ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ m)^2 ≤ 3*(3:ℝ)^(2*m.primeFactors.card)*V → ∃ I:Finset (ℝ × ℝ),I.card≤2*3^m.primeFactors.card+2 ∧(∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧iv.2≤ log (m:ℝ) + η) ∧(∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) ∧(∀ iv∈I,∀ z:ℝ,iv.1< z→ z≤ iv.2 → η * (3:ℝ)^m.primeFactors.card/(4*E_bound)≤ q8 η m z) ∧1/(96 * π*V)≤∑ iv∈I,(iv.2-iv.1))
  (hBonf:∀ (N:ℕ) (P:Finset ℕ),(∀ p∈P,p.Prime)→∀ (D:ℕ) {M:ℝ},0≤ M→∑ p∈P,(1:ℝ)/(p:ℝ)≤ M→6*M≤(2*D+1:ℝ) → (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))-(1/2:ℝ)^(2*D+1)) -
    ((P.card:ℝ)+1)^(2*D+1)≤((qy N P).card:ℝ) ∧((qy N P).card:ℝ) ≤ (N:ℝ)*(∏ p∈P,(1-(1:ℝ)/(p:ℝ))+(1/2:ℝ)^(2*D)) +((P.card:ℝ)+1)^(2*D))
  (hCloseInj:∀ {m p q n:ℕ} {η : ℝ},Squarefree m→ p.Prime→ q.Prime→ p< q→¬ p∣m→¬ q∣m→ m*p*q∣n→ n≠0 → q8 η m (log (q:ℝ)-log (p:ℝ)) ≤ ((q3 η n).card:ℝ))
  (hDivSum:∀ {m:ℕ},Squarefree m → (1:ℝ)/(2*(Nat.totient m:ℝ))≤∑ t∈m.divisors,(1:ℝ)/((t:ℝ)*(m:ℝ)))
  (hQSum:∀ {p:ℕ} {U_lo U_hi L_tot:ℝ} {I:Finset (ℝ × ℝ)},4≤ U_lo→ U_lo≤ log (p:ℝ)→ U_lo≤ U_hi → (∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧log (p:ℝ)+iv.2≤ U_hi) → (∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) → L_tot≤∑ iv∈I,(iv.2-iv.1) → (I.card:ℝ)*(C_P2/(U_lo-1)^9+4/exp U_lo)≤ L_tot/(2*U_hi) → L_tot/(2*U_hi) ≤ ∑ q∈(Icc 1 (Nat.floor (exp U_hi))).filter (fun q:ℕ =>q.Prime∧∃ iv∈I,exp (log (p:ℝ)+iv.1)<(q:ℝ) ∧(q:ℝ)≤ exp (log (p:ℝ)+iv.2)),(1:ℝ)/(q:ℝ))
  {N k l D:ℕ} {w η T_thr:ℝ}
  (hk:10≤ k) (hw:2≤ w) (hl:4*w< exp (l:ℝ))
  (hη0:0< η) (hη1 : η≤1)
  (hU_err:((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*(exp (k:ℝ)*w)-1)^9+4/exp (2*(exp (k:ℝ)*w))) ≤ 1/(768 * π*w^2))
  (hD_sieve:6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ))
  (hD_tail:(1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)))
  (hSieve_small:(exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))))
  (hN_big:2*exp (9*(exp (k:ℝ)*w))≤(N:ℝ))
  {E_k':Finset ℕ}
  (hE_sub:E_k'⊆(Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr))
  (hE_good:∀ n∈E_k',(q7 (exp (exp (k:ℝ))) n:ℝ)< exp (exp (k:ℝ)*w) ∧T_thr≤ η * (3:ℝ)^(q0 (exp (exp (k:ℝ))) n).primeFactors.card /(4*(exp (k:ℝ)*w)) ∧(q0 (exp (exp (k:ℝ))) n).primeFactors.card≤2*k ∧∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ 3*(3:ℝ)^(2*(q0 (exp (exp (k:ℝ))) n).primeFactors.card) *(exp (-(k:ℝ))*w)) :
  let r_k:=exp (exp (k:ℝ))
  let r_kl:=exp (exp ((k+l:ℕ):ℝ))
  let E_k:=(Icc 1 N).filter (fun n=>((q3 η (q0 r_k n)).card:ℝ)< T_thr)
  let E_kl:=(Icc 1 N).filter (fun n=>((q3 η (q0 r_kl n)).card:ℝ)< T_thr)
  (E_kl.card:ℝ)≤(E_k.card:ℝ) -
   (exp (-65)/(1966080 * π*w^3))*(E_k'.card:ℝ):=by
 classical
 intro r_k r_kl E_k E_kl;set U:ℝ:=exp (k:ℝ)*w;set Z:ℝ:=exp (4*U);have h0a:(200:ℝ)≤ exp (k:ℝ):=by
  have h0j:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
  have h10:(1024:ℝ)≤ exp (10:ℝ):=by
   have:exp (10:ℝ)=exp 1^10:=by rw[← exp_nat_mul];norm_num
   rw[this]
   calc (1024:ℝ)=2^10:=by norm_num
     _≤ exp 1^10:=pL (by norm_num) h2 10
  exact (by norm_num:(200:ℝ)≤1024).trans (h10.trans (exp_le_exp.mpr h0j))
 have h08:(400:ℝ)≤ U:=by dsimp only[U];nlinarith
 have h0b:0< U:=by linarith
 have hW:Z< r_kl:=by
  apply exp_lt_exp.mpr;have h1:exp ((k+l:ℕ):ℝ)=exp (k:ℝ)*exp (l:ℝ):=by push_cast;exact exp_add _ _
  rw[h1]
  have:4*U=exp (k:ℝ)*(4*w):=by dsimp only[U];ring
  rw[this];exact mul_lt_mul_of_pos_left hl (eP _)
 have ho:r_k< exp (2*U):=(by apply exp_lt_exp.mpr;dsimp only[U];nlinarith);have h02:r_k≤ r_kl:=
  (ho.trans (exp_lt_exp.mpr (by linarith))).trans hW |>.le
 have hX:E_kl⊆E_k:=by
  intro n hn;rcases mem_filter.mp hn with ⟨hnI,hlt⟩;refine mem_filter.mpr ⟨hnI,?_⟩;have h0f:=qF h02 n;have hne:q0 r_kl n≠0:=(qX r_kl n).ne';have h0k:q3 η (q0 r_k n) ⊆ q3 η (q0 r_kl n):=by intro p hp;simp only[q3,mem_filter,mem_product,Nat.mem_divisors] at hp ⊢;exact ⟨⟨⟨hp.1.1.1.trans h0f,hne⟩,⟨hp.1.2.1.trans h0f,hne⟩⟩,hp.2⟩
  have h0o:((q3 η (q0 r_k n)).card:ℝ) ≤ ((q3 η (q0 r_kl n)).card:ℝ):=
   Nat.cast_le.mpr (card_le_card h0k)
  linarith
 let M_k:Finset ℕ:=E_k'.image (q0 r_k);let P_Z:Finset ℕ:=(Icc 1 (Nat.floor Z)).filter Nat.Prime;have h0l:(4:ℝ)≤ Z:=by have:=aE (4*U);linarith
 have h03:P_Z=nL (Nat.floor Z):=(by ext p;simp only[P_Z,mem_filter,mem_Icc,Nat.mem_primesLE];exact ⟨fun ⟨⟨_,h2⟩,hp⟩=>⟨h2,hp⟩,fun ⟨h2,hp⟩=>⟨⟨hp.one_le,h2⟩,hp⟩⟩);have hG:2≤ Nat.floor Z:=Nat.le_floor (by norm_num;linarith);have hY:log ((Nat.floor Z:ℕ):ℝ)≤4*U:=by
  have h1:((Nat.floor Z:ℕ):ℝ)≤ Z:=Nat.floor_le (eP _).le
  have:=lL (by exact_mod_cast (by omega:0< Nat.floor Z)) h1
  rwa[log_exp] at this
 have hK:∑ p∈P_Z,(1:ℝ)/(p:ℝ)≤ log (4*U)+32:=by
  rw[h03];have hm2:=(abs_le.mp (hMertens2 (Nat.floor Z) hG)).2;have hll:log (log ((Nat.floor Z:ℕ):ℝ))≤ log (4*U):=
   lL (log_pos (by exact_mod_cast (by omega:1< Nat.floor Z))) hY
  linarith
 have hZ:exp (-33)/(4*U)≤∏ p∈P_Z,(1-(1:ℝ)/(p:ℝ)):=by
  rw[h03];have hm3:=(hMertens3 (Nat.floor Z) hG).1;have h04:0< log ((Nat.floor Z:ℕ):ℝ):=
   log_pos (by exact_mod_cast (by omega:1< Nat.floor Z))
  exact (dL (eP _).le h04 hY).trans hm3
 have hH:(P_Z.card:ℝ)≤ Z:=by
  have h1:P_Z.card≤ Nat.floor Z:=by
   calc P_Z.card≤(Icc 1 (Nat.floor Z)).card:=card_filter_le _ _
     _=Nat.floor Z:=by rw[Nat.card_Icc];exact Nat.add_sub_cancel _ 1
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (eP _).le)
 have hO:∀ m∈M_k,Squarefree m∧(∀ p∈m.primeFactors,(p:ℝ)< r_k) ∧(m:ℝ)< exp U ∧T_thr≤ η * (3:ℝ)^m.primeFactors.card/(4*U) ∧m.primeFactors.card≤2*k ∧∃ I:Finset (ℝ × ℝ),I.card≤2*3^m.primeFactors.card+2 ∧(∀ iv∈I,0≤ iv.1∧iv.1< iv.2∧iv.2≤ log (m:ℝ) + η) ∧(∀ iv₁∈I,∀ iv₂∈I,iv₁≠iv₂→ iv₁.2≤ iv₂.1∨iv₂.2≤ iv₁.1) ∧(∀ iv∈I,∀ z:ℝ,iv.1< z→ z≤ iv.2 → η * (3:ℝ)^m.primeFactors.card/(4*U)≤ q8 η m z) ∧exp (k:ℝ)/(96 * π*w)≤∑ iv∈I,(iv.2-iv.1):=by
  intro m hm;rcases mem_image.mp hm with ⟨n,hn,rfl⟩;obtain ⟨hsp,hT,hom,hL2⟩:=hE_good n hn;have hsq:Squarefree (q0 r_k n):=zb r_k n;have hpf:∀ p∈(q0 r_k n).primeFactors,(p:ℝ)< r_k:=by intro p hp;rw[qj] at hp;exact (mem_filter.mp hp).2
  have h05:q0 r_k n≤ q7 r_k n:=by
   refine Nat.le_of_dvd (zz r_k n) ?_
   unfold q0 q7;refine prod_dvd_prod_of_dvd _ _ fun p hp=>?_
   have h1:1≤ n.factorization p:=
    nP (Finsupp.mem_support_iff.mp
     (Nat.support_factorization n ▸ (mem_filter.mp hp).1))
   exact dvd_pow_self p (by omega)
  have h09:(q0 r_k n:ℝ)< exp U:=
   lt_of_le_of_lt (Nat.cast_le.mpr h05) hsp
  have h06:log (q0 r_k n:ℝ)≤ U:=by
   have:=lL (Nat.cast_pos.mpr (qX r_k n)) h09.le
   rwa[log_exp] at this
  have h0c:0< exp (-(k:ℝ))*w:=mul_pos (eP _) (by linarith);obtain ⟨I,hI1,hI2,hI3,hI4,hI5⟩:=hGood hsq hη0 hη1 (by linarith) h06 h0c hL2;have h0g:1/(96 * π*(exp (-(k:ℝ))*w))=exp (k:ℝ)/(96 * π*w):=(by rw[exp_neg];field_simp[pi_pos.ne',(eP (k:ℝ)).ne',(show (0:ℝ)< w by linarith).ne']);rw[h0g] at hI5;exact ⟨hsq,hpf,h09,hT,hom,I,hI1,hI2,hI3,hI4,hI5⟩
 let I_of:ℕ→ Finset (ℝ × ℝ):=fun m =>if h:m∈M_k then (hO m h).2.2.2.2.2.choose else ∅;have h00:=jL hCloseInj h0b hW ho hE_sub I_of
  (fun m hm=>by
   obtain ⟨h1,h2,_,h4,_,h6⟩:=hO m hm;have hV:=h6.choose_spec;have heq:I_of m=h6.choose:=dif_pos hm;rw[heq];exact ⟨h1,h2,h4,hV.2.1,hV.2.2.2.1⟩)
 have h0d:=ve hMertens2Ioc hCP2 hBonf hDivSum hQSum hw hη1 h08 hU_err
  hD_sieve hD_tail hSieve_small hN_big hK hZ hH M_k I_of
  (fun m hm=>by
   obtain ⟨h1,_,h3,_,h5,h6⟩:=hO m hm;have hV:=h6.choose_spec;have heq:I_of m=h6.choose:=dif_pos hm;rw[heq];exact ⟨h1,h3,h5,hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.2⟩)
 have h07:=va hMertens3 hBonf hw h0a h08 ho
  hD_sieve hD_tail hSieve_small hK hH hE_sub (fun n hn=>(hE_good n hn).1)
 have h0e:((E_k \ E_kl).card:ℝ)=(E_k.card:ℝ)-(E_kl.card:ℝ):=by
  have h1:=card_sdiff_add_card_eq_card hX;have h2:((E_k \ E_kl).card:ℝ)+(E_kl.card:ℝ)=(E_k.card:ℝ):=by exact_mod_cast h1
  linarith
 have h0m:(exp (-65)/(1966080 * π*w^3))*(E_k'.card:ℝ) ≤ ((E_k \ E_kl).card:ℝ):=by
  have h0h:(exp (-65)/(1966080 * π*w^3))*(4*exp 32) =exp (-33)/(491520 * π*w^3):=by
   have h0n:exp (-65)*exp 32=exp (-33):=(by rw[← exp_add];norm_num);have h1:(exp (-65)/(1966080 * π*w^3))*(4*exp 32) =(exp (-65)*exp 32)*4/(1966080 * π*w^3):=by ring
   rw[h1,h0n];have h0i:w≠0:=by linarith
   field_simp[pi_pos.ne',h0i];norm_num
  calc (exp (-65)/(1966080 * π*w^3))*(E_k'.card:ℝ)
      ≤ (exp (-65)/(1966080 * π*w^3)) *(4*exp 32*((N:ℝ)/exp (k:ℝ)) *∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ)):=
        mL h07 (by positivity)
    _=((exp (-65)/(1966080 * π*w^3))*(4*exp 32)) *((N:ℝ)/exp (k:ℝ)) * ∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ):=by ring
    _=(exp (-33)/(491520 * π*w^3)) *((N:ℝ)/exp (k:ℝ)) * ∑ m∈M_k,(1:ℝ)/(Nat.totient m:ℝ):=by rw[h0h]
    _≤ _:=h0d
    _≤((E_k \ E_kl).card:ℝ):=h00
 linarith
lemma jC {a t:ℝ} (ha:0< a) (ht:0< t) :
  log t≤ t^a/a:=by
 have h1:log (t^a)≤ t^a-1:=log_le_sub_one_of_pos (rpow_pos_of_pos ht a);rw[log_rpow ht] at h1;rw[le_div_iff₀ ha];linarith
lemma z8 :
  Tendsto (fun N:ℕ=>log (log (N:ℝ))) atTop atTop:=
 tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
lemma qT {η₁ η₂:ℝ} {m n:ℕ}
  (hη : η₁≤ η₂) (hmn:m∣n) (hn:n≠0) :
  q3 η₁ m⊆q3 η₂ n:=by
 intro p hp;simp only[q3,mem_filter,mem_product,Nat.mem_divisors] at hp ⊢;exact ⟨⟨⟨hp.1.1.1.trans hmn,hn⟩,⟨hp.1.2.1.trans hmn,hn⟩⟩,hp.2.1,hp.2.2.1,hp.2.2.2.trans hη⟩
private lemma qP
  {α δ : ℝ} (hα0:0< α) (hα_lt : α < (log 3-1)/2) (hδ0:0< δ) :
  let δ':=min δ ((log 3-1-2 * α)/2)
  let ε₁:=min (δ'/10) (min ((log 3-1-2 * α)/20) (1/100))
  ∀ᶠ N:ℕ in atTop,
   let X:=log (N:ℝ)
   let Y:=log X
   let w:=Y^((1:ℝ)/5)
   let s₀:=Nat.floor ((1/2:ℝ)*log w)
   let L:=Nat.floor ((1-2 * ε₁)*Y)
   let M:=Nat.floor ((1 - ε₁)*Y)
   let l:=1+Nat.floor (log (4*w))
   let η:=X^(-α)
   100≤ N∧1000≤ Y∧1000≤ w∧2≤ w∧w≤ Y∧1≤ s₀∧exp ((s₀:ℝ)+2)≤ w ∧10≤ L∧s₀≤ L∧L≤ M∧1≤ l∧4*w< exp (l:ℝ) ∧66≤ ε₁*(L:ℝ)∧0< η∧η≤1∧exp 1000≤ X ∧exp (exp (M:ℝ))≤(N:ℝ) ∧(25*Y+5)*(5*(exp (M:ℝ)*w))≤(1/10:ℝ)*X ∧exp (M:ℝ)*w≤(1/1000:ℝ)*X:=by
 intro δ' ε₁;have h0g:0< log 3-1-2 * α:=by linarith
 have hδ'_pos:0< δ':=lt_min hδ0 (by linarith);have hε₁_pos:0< ε₁:=lt_min (by linarith) (lt_min (by linarith) (by norm_num));have hε₁_le100 : ε₁≤1/100:=(min_le_right _ _).trans (min_le_right _ _);have hX:∀ C:ℝ,∀ᶠ N:ℕ in atTop,C≤ log (log (N:ℝ)):=
  fun C=>z8.eventually (eventually_ge_atTop C)
 filter_upwards
  [eventually_ge_atTop 100,hX 1000,hX (exp 50),hX (200 / ε₁),hX (log ((10000 / ε₁^2)^(4 / ε₁)+1)+10)]
  with N hN100 hY_1000 hY_e50 hY_eps hY_Xeps
 intro X Y w s₀ L M l η;have h00:0< Y:=by linarith
 have ho:0< X:=log_pos (by exact_mod_cast (by omega:1< N));have h0a:X=exp Y:=(exp_log ho).symm;have h0h:(N:ℝ)=exp X:=(exp_log (by positivity:(0:ℝ)<(N:ℝ))).symm;have hG:exp 10≤ w:=by
  have h1:exp 10=(exp 50)^((1:ℝ)/5):=(by rw[← exp_mul];congr 1;norm_num);rw[h1];exact rpow_le_rpow (eP _).le hY_e50 (by norm_num)
 have h04:(1000:ℝ)≤ exp 10:=by
  have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
  have h10:exp 10=exp 1^10:=by rw[← exp_nat_mul];norm_num
  rw[h10]
  calc (1000:ℝ)≤2^10:=by norm_num
    _≤ exp 1^10:=pL (by norm_num) h2 10
 have hZ:1000≤ w:=h04.trans hG;have h0b:2≤ w:=by linarith
 have hV:0< w:=by linarith
 have hY:w≤ Y:=by
  calc Y^((1:ℝ)/5)≤ Y^(1:ℝ):=rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _=Y:=rpow_one Y
 have h0c:10≤ log w:=by
  have:=lL (eP 10) hG
  rwa[log_exp] at this
 have h05:1≤ s₀:=Nat.le_floor (by linarith);have h0o:(s₀:ℝ)≤(1/2:ℝ)*log w:=Nat.floor_le (by linarith);have h06:exp ((s₀:ℝ)+2)≤ w:=by
  have:=exp_le_exp.mpr (by linarith:(s₀:ℝ)+2≤ log w)
  rwa[exp_log hV] at this
 have h0i:(1-2 * ε₁)*Y-1<(L:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have h0s:(M:ℝ)≤(1 - ε₁)*Y:=Nat.floor_le (by nlinarith only [hY_1000,hε₁_le100]);have h07:10≤ L:=Nat.le_floor (by push_cast;nlinarith only [hY_1000,hε₁_le100]);have h02:s₀≤ L:=(by have hlw:log w≤ Y:=(log_le_sub_one_of_pos hV).trans (by linarith);exact Nat.floor_mono (by nlinarith only [hlw,hY_1000,hε₁_le100]));have hLM:L≤ M:=Nat.floor_mono (by nlinarith only [h00,hε₁_pos]);have h0d:1≤ l:=by omega
 have h0e:4*w< exp (l:ℝ):=by
  have h1:log (4*w)<(l:ℝ):=by
   have:=Nat.lt_floor_add_one (log (4*w))
   simp only[l,Nat.cast_add,Nat.cast_one];linarith
  have:=exp_lt_exp.mpr h1
  rwa[exp_log (by positivity)] at this
 have hεY_ge200:200≤ ε₁*Y:=(by have:=(div_le_iff₀ hε₁_pos).mp hY_eps;linarith);have hεL:66≤ ε₁*(L:ℝ):=by nlinarith only [hεY_ge200,h0i,hε₁_pos,hε₁_le100]
 have hη_pos:0< η:=rpow_pos_of_pos ho _;have hO:exp 1000≤ X:=by rw[h0a];exact exp_le_exp.mpr hY_1000
 have h0f:1000≤ X:=by have:=aE (1000:ℝ);linarith
 have hη_le1 : η≤1:=rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith);have h08:10000 / ε₁^2≤ X^(ε₁/4):=by
  have h0p:(10000 / ε₁^2)^(4 / ε₁)≤ X:=(by rw[h0a];have h1:=exp_le_exp.mpr (by linarith:log ((10000 / ε₁^2)^(4 / ε₁)+1)≤ Y);rw[exp_log (by positivity)] at h1;linarith);have h0j:=rpow_le_rpow (by positivity) h0p (by positivity:(0:ℝ)≤ ε₁/4);rw[← rpow_mul (by positivity)] at h0j;have h0k:(4 / ε₁)*(ε₁/4)=1:=by field_simp[hε₁_pos.ne']
  rwa[h0k,rpow_one] at h0j
 have hH:(25*Y+5)*(5*(exp (M:ℝ)*w))≤(1/10:ℝ)*X:=by
  have heM:exp (M:ℝ)≤ X^(1 - ε₁):=(by rw[rpow_def_of_pos ho];exact exp_le_exp.mpr (by change (M:ℝ)≤ Y*(1 - ε₁);linarith));have hY2:Y≤(4 / ε₁)*X^(ε₁/4):=by
   calc Y≤ X^(ε₁/4)/(ε₁/4):=jC (by positivity) ho
     _=(4 / ε₁)*X^(ε₁/4):=by ring
  have h0l:Y^2≤(4 / ε₁)^2*X^(ε₁/2):=by
   have h2:=pL h00.le hY2 2;rw[mul_pow,← rpow_natCast (X^(ε₁/4)),← rpow_mul ho.le] at h2;have h3:(ε₁/4)*((2:ℕ):ℝ) = ε₁/2:=by push_cast;ring
   rwa[h3] at h2
  have h0m:(25*Y+5)*(5*(exp (M:ℝ)*w)) ≤ 130*(4 / ε₁)^2*X^(1 - ε₁/2):=by
   have h1:(25*Y+5)*(5*(exp (M:ℝ)*w))≤130*Y^2*X^(1 - ε₁):=by
    have hwa:exp (M:ℝ)*w≤ X^(1 - ε₁)*Y:=
     mul_le_mul heM hY hV.le (rpow_nonneg ho.le _)
    have h0t:(25*Y+5)*(5*(exp (M:ℝ)*w)) ≤ (26*Y)*(5*(X^(1 - ε₁)*Y)):=
     mul_le_mul (by linarith) (mL hwa (by norm_num)) (by positivity) (by positivity)
    have h0v:(26*Y)*(5*(X^(1 - ε₁)*Y))=130*Y^2*X^(1 - ε₁):=by ring
    linarith
   have h2:130*Y^2*X^(1 - ε₁)≤130*((4 / ε₁)^2*X^(ε₁/2))*X^(1 - ε₁):=
    mR (mL h0l (by norm_num)) (rpow_nonneg ho.le _)
   have h3:X^(ε₁/2)*X^(1 - ε₁)=X^(1 - ε₁/2):=(by rw[← rpow_add ho];congr 1;ring);have h4:130*((4 / ε₁)^2*X^(ε₁/2))*X^(1 - ε₁) =130*(4 / ε₁)^2*X^(1 - ε₁/2):=by rw[← h3];ring
   linarith
  have h03:X=X^(ε₁/2)*X^(1 - ε₁/2):=(by rw[← rpow_add ho];norm_num);have h09:1300*(4 / ε₁)^2≤ X^(ε₁/2):=by
   have h3:X^(ε₁/4)*X^(ε₁/4)=X^(ε₁/2):=(by rw[← rpow_add ho];congr 1;ring);have h0q:(10000 / ε₁^2)^2≤(X^(ε₁/4))^2:=pL (by positivity) h08 2;rw[sq (X^(ε₁/4)),h3] at h0q;have h0u:1300*(4 / ε₁)^2≤(10000 / ε₁^2)^2:=by
    have hε2 : ε₁^2≤1:=by nlinarith only [hε₁_pos,hε₁_le100]
    have h0r:20800 * ε₁^2≤10000^2:=by linarith
    have h4:1300*(4 / ε₁)^2=20800 / ε₁^2:=by ring
    rw[h4,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have:20800*(ε₁^2)^2=(20800 * ε₁^2) * ε₁^2:=by ring
    nlinarith only [this,h0r,hε2,sq_nonneg ε₁]
   linarith
  have hnn:0≤ X^(1 - ε₁/2):=rpow_nonneg ho.le _;have h0n:130*(4 / ε₁)^2*X^(1 - ε₁/2)≤(1/10:ℝ)*(X^(ε₁/2)*X^(1 - ε₁/2)):=(by have hm:=mR h09 hnn;linarith);rw[← h03] at h0n;exact h0m.trans h0n
 have hK:exp (M:ℝ)*w≤(1/1000:ℝ)*X:=by
  have hnn:0≤ exp (M:ℝ)*w:=by positivity
  nlinarith only [hH,hY_1000,hnn]
 have hW:exp (exp (M:ℝ))≤(N:ℝ):=by
  rw[h0h];apply exp_le_exp.mpr
  have:exp (M:ℝ)≤ exp (M:ℝ)*w:=le_mul_of_one_le_right (eP _).le (by linarith)
  linarith
 exact ⟨hN100,hY_1000,hZ,h0b,hY,h05,h06,h07,h02,hLM,h0d,h0e,hεL,hη_pos,hη_le1,hO,hW,hH,hK⟩
set_option maxHeartbeats 400000 in
private lemma jz
  {α δ C_P2:ℝ} (hα0:0< α) (hα_lt : α < (log 3-1)/2) (hδ0:0< δ)
  (hCP2:0< C_P2) :
  let δ':=min δ ((log 3-1-2 * α)/2)
  let ε₁:=min (δ'/10) (min ((log 3-1-2 * α)/20) (1/100))
  ∀ᶠ N:ℕ in atTop,
   let X:=log (N:ℝ)
   let Y:=log X
   let w:=Y^((1:ℝ)/5)
   let L:=Nat.floor ((1-2 * ε₁)*Y)
   let M:=Nat.floor ((1 - ε₁)*Y)
   let D:=Nat.ceil (12*Y)
   let η:=X^(-α)
   let T_thr:=X^(log 3-1 - α - δ')
   ∀ k∈Icc L M,exp (exp (k:ℝ))≤ exp (exp (k:ℝ)*w) ∧exp (exp (k:ℝ)*w)≤(N:ℝ) ∧((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*(exp (k:ℝ)*w)-1)^9+4/exp (2*(exp (k:ℝ)*w))) ≤ 1/(768 * π*w^2) ∧6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ) ∧(1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)) ∧(exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))) ∧2*exp (9*(exp (k:ℝ)*w))≤(N:ℝ) ∧(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)) ∧(∀ m_card:ℕ,(1 - ε₁)*(k:ℝ)≤(m_card:ℝ) → T_thr≤ η * (3:ℝ)^m_card/(4*(exp (k:ℝ)*w))):=by
 intro δ' ε₁;have hO:1< log 3:=by
  have:exp 1<3:=by linarith[exp_one_lt_d9]
  have:=log_lt_log (eP 1) this
  rwa[log_exp] at this
 have hV:log 3<2:=by
  have h4:(3:ℝ)< exp 2:=by
   have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   have hsq:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
   nlinarith only [h2,hsq]
  have:=log_lt_log (by norm_num) h4
  rwa[log_exp] at this
 have h1h:0< log 3-1-2 * α:=by linarith
 have hδ'_pos:0< δ':=lt_min hδ0 (by linarith);have hε₁_pos:0< ε₁:=lt_min (by linarith) (lt_min (by linarith) (by norm_num));have hε₁_le100 : ε₁≤1/100:=(min_le_right _ _).trans (min_le_right _ _);have hε₁_leδ : ε₁≤ δ'/10:=min_le_left _ _;have hε₁_legap : ε₁≤(log 3-1-2 * α)/20:=(min_le_right _ _).trans (min_le_left _ _);have h05:∀ C:ℝ,∀ᶠ N:ℕ in atTop,C≤ log (log (N:ℝ)):=
  fun C=>z8.eventually (eventually_ge_atTop C)
 filter_upwards
  [qP hα0 hα_lt hδ0,h05 (40/(log 3-1)),h05 (3*log (3000 * π*(C_P2+4)+1)+30),h05 (log ((12:ℝ)^(5/(2 * δ'))+1)+10)]
  with N hG hY_log3 hY_CP2 hY_Tthr
 intro X Y w L M D η T_thr;have h28:100≤ N:=hG.1;have hK:1000≤ Y:=hG.2.1;have h00:1000≤ w:=hG.2.2.1;have h06:2≤ w:=hG.2.2.2.1;have h0i:w≤ Y:=hG.2.2.2.2.1;have h0j:10≤ L:=hG.2.2.2.2.2.2.2.1;have hη_pos:0< η:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have hX:exp 1000≤ X:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have h02:(25*Y+5)*(5*(exp (M:ℝ)*w))≤(1/10:ℝ)*X:=
  hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
 have hW:exp (M:ℝ)*w≤(1/1000:ℝ)*X:=
  hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
 clear hG;have h07:0< Y:=by linarith
 have h08:0< w:=by linarith
 have ho:0< X:=log_pos (by exact_mod_cast (by omega:1< N));have h1i:X=exp Y:=(exp_log ho).symm;have h1f:1000≤ X:=by have:=aE (1000:ℝ);linarith
 have h09:(N:ℝ)=exp X:=(exp_log (by positivity:(0:ℝ)<(N:ℝ))).symm;have h0a:(1-2 * ε₁)*Y-1<(L:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have h0k:(1000:ℝ)≤ exp 10:=by
  have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
  have h10:exp 10=exp 1^10:=by rw[← exp_nat_mul];norm_num
  rw[h10]
  calc (1000:ℝ)≤2^10:=by norm_num
    _≤ exp 1^10:=pL (by norm_num) h2 10
 intro k hk;rcases mem_Icc.mp hk with ⟨hkL,hkM⟩;set U:ℝ:=exp (k:ℝ)*w;have h0b:U≤ exp (M:ℝ)*w:=
  mR (exp_le_exp.mpr (by exact_mod_cast hkM)) h08.le
 have h0s:U≤(1/1000:ℝ)*X:=h0b.trans hW;have h0l:10≤ k:=h0j.trans hkL;have hH:(1000:ℝ)≤ exp (k:ℝ):=
  h0k.trans (exp_le_exp.mpr (by exact_mod_cast h0l))
 have h1g:1000≤ U:=by dsimp only[U];nlinarith only [hH,h06]
 have h0u:exp (exp (k:ℝ))≤ exp U:=
  exp_le_exp.mpr (le_mul_of_one_le_right (eP _).le (by linarith))
 have h0v:exp U≤(N:ℝ):=(by rw[h09];exact exp_le_exp.mpr (by linarith));have h0w:((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*U-1)^9+4/exp (2*U))≤1/(768 * π*w^2):=by
  have h0c:((2*3^(2*k)+2:ℕ):ℝ)≤3*(9:ℝ)^k:=by
   push_cast;have h9:(3:ℝ)^(2*k)=(9:ℝ)^k:=by rw[pow_mul];norm_num
   rw[h9];have h1:(2:ℝ)≤(9:ℝ)^k:=by
    have:(9:ℝ)^1≤(9:ℝ)^k:=pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
   linarith
  have h0m:exp (k:ℝ)≤2*U-1:=by dsimp only[U];nlinarith only [hH,h06]
  have h03:(9:ℝ)≤ exp 8:=by
   have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   have h8:exp 8=exp 1^8:=by rw[← exp_nat_mul];norm_num
   rw[h8]
   calc (9:ℝ)≤2^8:=by norm_num
     _≤ exp 1^8:=pL (by norm_num) h2 8
  have h0d:(9:ℝ)^k/(exp (k:ℝ))^9≤1/exp (k:ℝ):=by
   have h1:(9:ℝ)^k≤(exp 8)^k:=pL (by norm_num) h03 k;have h2:(exp 8)^k=(exp (k:ℝ))^8:=(by rw[← exp_nat_mul,← exp_nat_mul];congr 1;ring);rw[div_le_div_iff₀ (pow_pos (eP _) 9) (eP _),one_mul];have h3:(exp (k:ℝ))^9=(exp (k:ℝ))^8*exp (k:ℝ):=by ring
   rw[h3];exact mR (h1.trans_eq h2) (eP _).le
  have h1v:C_P2/(2*U-1)^9≤ C_P2/(exp (k:ℝ))^9:=
   dL hCP2.le (pow_pos (eP _) 9)
    (pL (eP _).le h0m 9)
  have h1w:4/exp (2*U)≤4/(exp (k:ℝ))^9:=by
   have h0n:(exp (k:ℝ))^9≤ exp (2*U):=by
    have h1:(exp (k:ℝ))^9=exp (9*(k:ℝ)):=(exp_nat_mul (k:ℝ) 9).symm;rw[h1];apply exp_le_exp.mpr;have h0e:(k:ℝ)≤ exp (k:ℝ):=by linarith[aE (k:ℝ)]
    dsimp only[U];nlinarith only [h0e,h00,hH]
   exact dL (by norm_num) (pow_pos (eP _) 9) h0n
  have h0f:((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*U-1)^9+4/exp (2*U)) ≤ 3*(C_P2+4)/exp (k:ℝ):=by
   have h1j:0<2*U-1:=by linarith
   calc ((2*3^(2*k)+2:ℕ):ℝ)*(C_P2/(2*U-1)^9+4/exp (2*U))
       ≤ (3*(9:ℝ)^k)*(C_P2/(exp (k:ℝ))^9+4/(exp (k:ℝ))^9):=
         mul_le_mul h0c (by linarith) (by positivity) (by positivity)
     _=3*(C_P2+4)*((9:ℝ)^k/(exp (k:ℝ))^9):=by ring
     _≤3*(C_P2+4)*(1/exp (k:ℝ)):=
         mL h0d (by positivity)
     _=3*(C_P2+4)/exp (k:ℝ):=by ring
  have h1x:3*(C_P2+4)*(768 * π*w^2)≤ exp (k:ℝ):=by
   have h0o:Y^2≤ exp ((1/2:ℝ)*Y):=by
    have h1:Y≤ exp ((1/4:ℝ)*Y):=by
     have h2:=pow_div_factorial_le_exp ((1/4:ℝ)*Y) (by positivity) 2;have h3:((2:ℕ).factorial:ℝ)=2:=by norm_num
     rw[h3] at h2;nlinarith only [h2,hK]
    have h2:=pL h07.le h1 2;rw[← exp_nat_mul] at h2;rwa[show ((2:ℕ):ℝ)*((1/4:ℝ)*Y)=(1/2:ℝ)*Y by push_cast;ring] at h2
   have h0x:w^2≤ exp ((1/2:ℝ)*Y):=
    (pL h08.le h0i 2).trans h0o
   have h1k:3000 * π*(C_P2+4)≤ exp ((1/3:ℝ)*Y):=by
    have h1:log (3000 * π*(C_P2+4)+1)≤(1/3:ℝ)*Y:=by linarith
    have h2:=exp_le_exp.mpr h1;rw[exp_log (by positivity)] at h2;linarith
   have h04:exp ((1/3:ℝ)*Y)*exp ((1/2:ℝ)*Y)≤ exp (k:ℝ):=by
    rw[← exp_add];apply exp_le_exp.mpr;have hY:(L:ℝ)≤(k:ℝ):=by exact_mod_cast hkL
    nlinarith only [hY,h0a,hK,hε₁_le100]
   have h0y:=mul_le_mul h1k h0x (sq_nonneg w) (eP _).le;have hZ:3*(C_P2+4)*(768 * π*w^2)≤(3000 * π*(C_P2+4))*w^2:=by
    have:0≤π*(C_P2+4)*w^2:=by positivity
    nlinarith only [this]
   exact hZ.trans (h0y.trans h04)
  exact h0f.trans ((div_le_div_iff₀ (eP _) (by positivity)).mpr (by linarith))
 have h0z:6*(log (4*U)+32)≤(2*D+1:ℝ):=(by have h1z:log (4*U)≤ Y:=lL (by positivity) (by linarith);have h0t:12*Y≤(D:ℝ):=Nat.le_ceil _;linarith);have h14:(1/2:ℝ)^(2*D)≤ exp (-33)/(8*U):=by
  have h1l:(1/2:ℝ)≤ log 2:=by
   have hsq:exp (1/2:ℝ)*exp (1/2:ℝ)<4:=(by rw[← exp_add];norm_num;linarith[exp_one_lt_d9]);have he:exp (1/2:ℝ)<2:=by nlinarith only [hsq,eP (1/2:ℝ)]
   have:=log_lt_log (eP _) he
   rw[log_exp] at this;exact this.le
  have h0t:12*Y≤(D:ℝ):=Nat.le_ceil _;have h12:(1/2:ℝ)^(2*D)≤ exp (-12*Y):=by
   have heq:(1/2:ℝ)^(2*D)=exp (-((2*D:ℕ):ℝ)*log 2):=(by rw[← rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<1/2)];congr 1;rw[one_div,log_inv];ring);rw[heq];apply exp_le_exp.mpr;have h1m:((2*D:ℕ):ℝ)=2*(D:ℝ):=by push_cast;ring
   rw[h1m];nlinarith only [h1l,h0t,h07]
  have h17:exp (-12*Y)=X^(-12:ℝ):=(by rw[rpow_def_of_pos ho];congr 1;change -12*Y=Y*(-12);ring);have h29:8*exp 33≤ X^(11:ℝ):=by
   have h1:8*exp 33≤ exp 40:=by
    have h8:(8:ℝ)≤ exp 7:=by
     have h2:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
     have h7:exp 7=exp 1^7:=by rw[← exp_nat_mul];norm_num
     rw[h7]
     calc (8:ℝ)≤2^7:=by norm_num
       _≤ exp 1^7:=pL (by norm_num) h2 7
    calc 8*exp 33≤ exp 7*exp 33:=mR h8 (eP _).le
      _=exp 40:=by rw[← exp_add];norm_num
   have h2:exp 40≤ X:=(exp_le_exp.mpr (by norm_num:(40:ℝ)≤1000)).trans hX;have h3:X≤ X^(11:ℝ):=by
    conv_lhs=>rw[← rpow_one X]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
   exact h1.trans (h2.trans h3)
  have h23:X^(-12:ℝ)≤ exp (-33)/(8*X):=by
   rw[le_div_iff₀ (by positivity)];have h0y:X^(-12:ℝ)*(8*X)=8*X^(-11:ℝ):=by
    have:X^(-12:ℝ)*X=X^(-11:ℝ):=by
     conv_lhs=>rhs;rw[← rpow_one X]
     rw[← rpow_add ho];norm_num
    linarith
   rw[h0y,rpow_neg ho.le,exp_neg];rw[show (8:ℝ)*(X^(11:ℝ))⁻¹ = 8/X^(11:ℝ) by ring,div_le_iff₀ (rpow_pos_of_pos ho _),← mul_le_mul_iff_right₀ (eP 33)];rw[← mul_assoc,mul_inv_cancel₀ (eP 33).ne',one_mul];linarith
  have hUX:exp (-33)/(8*X)≤ exp (-33)/(8*U):=
   dL (eP _).le (by positivity) (by linarith)
  exact (h12.trans_eq h17).trans (h23.trans hUX)
 have h18:(exp (4*U)+1)^(2*D+1) ≤ (N:ℝ)/exp (9*U)*(exp (-33)/(16*U)):=by
  have hG:exp (4*U)+1≤ exp (5*U):=by
   have h1:(1:ℝ)≤ exp (4*U):=one_le_exp (by linarith);have h2:(2:ℝ)≤ exp U:=by linarith[aE U]
   calc exp (4*U)+1≤2*exp (4*U):=by linarith
     _≤ exp U*exp (4*U):=mR h2 (eP _).le
     _=exp (5*U):=by rw[← exp_add];congr 1;ring
  have h2c:(D:ℝ)<12*Y+1:=Nat.ceil_lt_add_one (by positivity);have h0p:((2*D+1:ℕ):ℝ)≤25*Y+5:=by push_cast;linarith
  have h24:(exp (4*U)+1)^(2*D+1)≤ exp ((1/10:ℝ)*X):=by
   calc (exp (4*U)+1)^(2*D+1)
       ≤ (exp (5*U))^(2*D+1):=pL (by positivity) hG _
     _=exp (((2*D+1:ℕ):ℝ)*(5*U)):=(exp_nat_mul _ _).symm
     _≤ exp ((25*Y+5)*(5*(exp (M:ℝ)*w))):=
         exp_le_exp.mpr (mul_le_mul h0p (by linarith) (by positivity) (by positivity))
     _≤ exp ((1/10:ℝ)*X):=exp_le_exp.mpr h02
  have h25:16*U≤ exp ((1/10:ℝ)*X):=(by have h1:=aE ((1/10:ℝ)*X);linarith);have h0g:exp (9*U)*(16*U)*exp 33≤ exp ((3/10:ℝ)*X):=by
   have h9:exp (9*U)≤ exp ((1/10:ℝ)*X):=exp_le_exp.mpr (by linarith);have h33:exp 33≤ exp ((1/10:ℝ)*X):=exp_le_exp.mpr (by linarith)
   calc exp (9*U)*(16*U)*exp 33
       ≤ exp ((1/10:ℝ)*X)*exp ((1/10:ℝ)*X)*exp ((1/10:ℝ)*X):=
         mul_le_mul (mul_le_mul h9 h25 (by positivity) (eP _).le) h33
           (eP _).le (by positivity)
     _=exp ((3/10:ℝ)*X):=by rw[← exp_add,← exp_add];congr 1;ring
  have h0q:exp ((1/10:ℝ)*X) ≤ (N:ℝ)/exp (9*U)*(exp (-33)/(16*U)):=by
   rw[h09,exp_neg];have heq:exp X/exp (9*U)*((exp 33)⁻¹ / (16*U)) =exp X/(exp (9*U)*(16*U)*exp 33):=by field_simp[(eP (9*U)).ne',(eP 33).ne',(show (0:ℝ)<16*U by positivity).ne']
   rw[heq,le_div_iff₀ (by positivity)]
   calc exp ((1/10:ℝ)*X)*(exp (9*U)*(16*U)*exp 33)
       ≤ exp ((1/10:ℝ)*X)*exp ((3/10:ℝ)*X):=
         mL h0g (eP _).le
     _=exp ((4/10:ℝ)*X):=(exp_add _ _).symm.trans (by congr 1;ring)
     _≤ exp X:=exp_le_exp.mpr (by linarith)
  exact h24.trans h0q
 have h1a:2*exp (9*U)≤(N:ℝ):=by
  rw[h09];have h2:(2:ℝ)≤ exp (1:ℝ):=by linarith[aE (1:ℝ)]
  calc 2*exp (9*U)≤ exp 1*exp (9*U):=
        mR h2 (eP _).le
    _=exp (1+9*U):=(exp_add _ _).symm
    _≤ exp X:=exp_le_exp.mpr (by linarith)
 have h1b:(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)):=by
  have h1:(3:ℝ)^(-((1 - ε₁)*(k:ℝ)))=exp (-((1 - ε₁)*log 3*(k:ℝ))):=(by rw[rpow_def_of_pos (by norm_num:(0:ℝ)<3)];congr 1;ring);have h2 : η ^ (-(6/5:ℝ))=exp ((6/5:ℝ) * α * Y):=(by dsimp only[η];rw[← rpow_mul ho.le,rpow_def_of_pos ho];congr 1;change Y*(-α * -(6/5))=_;ring);rw[h1,h2,← exp_add];apply exp_le_exp.mpr;have hY:(L:ℝ)≤(k:ℝ):=by exact_mod_cast hkL
  have hZ:(9/10:ℝ)*(log 3-1)≤(1 - ε₁)*log 3-1:=by
   have hε_le : ε₁≤(log 3-1)/20:=by linarith
   nlinarith only [hε_le,hO,hV]
  have h1n:(3/4:ℝ)*(log 3-1)*Y-2≤((1 - ε₁)*log 3-1)*(k:ℝ):=by
   have hkY:(49/50:ℝ)*Y-1≤(k:ℝ):=by nlinarith only [hY,h0a,hK,hε₁_le100]
   have h1o:(9/10:ℝ)*(log 3-1)*((49/50:ℝ)*Y-1) ≤ ((1 - ε₁)*log 3-1)*(k:ℝ):=
    mul_le_mul hZ hkY (by linarith) (by nlinarith only [hZ,hO])
   nlinarith only [h1o,hO,hV,hK]
  have h1p:40≤(log 3-1)*Y:=(by have:=(div_le_iff₀ (by linarith:0< log 3-1)).mp hY_log3;linarith);nlinarith only [h1n,h1p,hα_lt,hK]
 have h1c:∀ m_card:ℕ,(1 - ε₁)*(k:ℝ)≤(m_card:ℝ) → T_thr≤ η * (3:ℝ)^m_card/(4*U):=by
  intro m_card hm_ge;have hY:(L:ℝ)≤(k:ℝ):=by exact_mod_cast hkL
  have h0r:(1 - ε₁)*(1-2 * ε₁)*Y-1≤(m_card:ℝ):=(by nlinarith only [hm_ge,hY,h0a,hε₁_pos,hε₁_le100]);have h1d:(1/3:ℝ)*X^((1 - ε₁)*(1-2 * ε₁)*log 3)≤(3:ℝ)^m_card:=by
   have h1:(3:ℝ)^m_card=exp ((m_card:ℝ)*log 3):=(by rw[← rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<3)];congr 1;ring);have h2:(1/3:ℝ)*X^((1 - ε₁)*(1-2 * ε₁)*log 3) =exp (((1 - ε₁)*(1-2 * ε₁)*Y-1)*log 3):=by
    rw[rpow_def_of_pos ho,show (1/3:ℝ)=exp (-log 3) by
     rw[exp_neg,exp_log (by norm_num),one_div],← exp_add]
    congr 1;change -log 3+Y*_=_;ring
   rw[h1,h2];exact exp_le_exp.mpr (mR h0r (by linarith))
  have h1e:4*U≤4*X:=by linarith
  have h1q:12≤ X^((2/5:ℝ) * δ'):=by
   have h26:(12:ℝ)^(5/(2 * δ'))≤ X:=(by rw[h1i];have h1:=exp_le_exp.mpr (by linarith:log ((12:ℝ)^(5/(2 * δ'))+1)≤ Y);rw[exp_log (by positivity)] at h1;linarith);have h1t:=rpow_le_rpow (by positivity) h26 (by positivity:(0:ℝ)≤(2/5) * δ');rw[← rpow_mul (by norm_num:(0:ℝ)≤12)] at h1t;have h1u:(5/(2 * δ'))*((2/5:ℝ) * δ')=1:=by field_simp[hδ'_pos.ne']
   rwa[h1u,rpow_one] at h1t
  have h0h:log 3-1 - α - δ'+(2/5:ℝ) * δ' ≤ (1 - ε₁)*(1-2 * ε₁)*log 3-1 - α:=by
   have h1:1-3 * ε₁≤(1 - ε₁)*(1-2 * ε₁):=by nlinarith only [sq_nonneg ε₁]
   have h2:=mR h1 (by linarith:(0:ℝ)≤ log 3);nlinarith only [h2,hε₁_leδ,hV,hε₁_pos]
  calc T_thr=(1/12:ℝ)*(12*X^(log 3-1 - α - δ')):=by dsimp only[T_thr];ring
    _≤(1/12:ℝ)*(X^((2/5:ℝ) * δ')*X^(log 3-1 - α - δ')):=by gcongr
    _=(1/12:ℝ)*X^(log 3-1 - α - δ'+(2/5:ℝ) * δ'):=by rw[← rpow_add ho];congr 2;ring
    _≤(1/12:ℝ)*X^((1 - ε₁)*(1-2 * ε₁)*log 3-1 - α):=
        mL (rpow_le_rpow_of_exponent_le (by linarith) h0h) (by norm_num)
    _ = η * ((1/3:ℝ)*X^((1 - ε₁)*(1-2 * ε₁)*log 3))/(4*X):=by
        dsimp only[η];have h27:X^((1 - ε₁)*(1-2 * ε₁)*log 3-1 - α) =X^(-α)*X^((1 - ε₁)*(1-2 * ε₁)*log 3)/X:=by
          rw[← rpow_add ho]
          conv_rhs=>rhs;rw[← rpow_one X]
          rw[← rpow_sub ho];congr 1;ring
        rw[h27];ring
    _≤ η * (3:ℝ)^m_card/(4*X):=by exact dR (mL h1d hη_pos.le) (by positivity)
    _≤ η * (3:ℝ)^m_card/(4*U):=
        dL (by positivity) (by positivity) h1e
 exact ⟨h0u,h0v,h0w,h0z,h14,h18,h1a,h1b,h1c⟩
private lemma jv
  {α δ za zl C_L5_bad γ : ℝ}
  (hα0:0< α) (hα_lt : α < (log 3-1)/2) (hδ0:0< δ)
  (hCL2:0< za) (hCL4:0< zl) (hCL5:0< C_L5_bad) (hγ : 0< γ) :
  let δ':=min δ ((log 3-1-2 * α)/2)
  let ε₁:=min (δ'/10) (min ((log 3-1-2 * α)/20) (1/100))
  ∀ᶠ N:ℕ in atTop,
   let X:=log (N:ℝ)
   let Y:=log X
   let w:=Y^((1:ℝ)/5)
   let s₀:=Nat.floor ((1/2:ℝ)*log w)
   let L:=Nat.floor ((1-2 * ε₁)*Y)
   let M:=Nat.floor ((1 - ε₁)*Y)
   let l:=1+Nat.floor (log (4*w))
   (3:ℝ)/(N:ℝ)< γ / 3 ∧exp (-(exp (-65)/(1966080 * π*w^3))*(((M-L)/l:ℕ):ℝ))< γ / 3 ∧za*exp (-((1/2:ℝ)*w))+24/(ε₁^2*(L:ℝ)) +zl*exp (-(1/1000:ℝ)*(s₀:ℝ))+C_L5_bad/w< γ / 3:=by
 intro δ' ε₁;have h0e:0< log 3-1-2 * α:=by linarith
 have hδ'_pos:0< δ':=lt_min hδ0 (by linarith);have hε₁_pos:0< ε₁:=lt_min (by linarith) (lt_min (by linarith) (by norm_num));have hε₁_le100 : ε₁≤1/100:=(min_le_right _ _).trans (min_le_right _ _);let c_step:ℝ:=exp (-65)/(1966080 * π);have hH:0< c_step:=by dsimp only[c_step];positivity
 have hK:∀ C:ℝ,∀ᶠ N:ℕ in atTop,C≤ log (log (N:ℝ)):=
  fun C=>z8.eventually (eventually_ge_atTop C)
 filter_upwards
  [qP hα0 hα_lt hδ0,hK (200 / ε₁),hK ((9 / γ + 1)^5),hK ((2*log (12*za / γ + 2)+10)^5),hK (600/(ε₁^2 * γ)+10),hK ((12*C_L5_bad / γ + 1)^5),hK (exp (2*(1000*log (12*zl / γ + 2)+10))^5),hK ((10*(log (3 / γ + 2)+1)/(c_step * ε₁))^4)]
  with N hbase hY_eps hY_Ngamma hY_L2 hY_TK hY_L5 hY_L4 hY_step
 intro X Y w s₀ L M l;have h0x:100≤ N:=hbase.1;have hV:1000≤ Y:=hbase.2.1;have h0c:1000≤ w:=hbase.2.2.1;have h0n:w≤ Y:=hbase.2.2.2.2.1;have hLM:L≤ M:=hbase.2.2.2.2.2.2.2.2.2.1;have hW:1≤ l:=hbase.2.2.2.2.2.2.2.2.2.2.1;clear hbase;have ho:0< Y:=by linarith
 have hO:0< w:=by linarith
 have h06:0< X:=log_pos (by exact_mod_cast (by omega:1< N));have h0f:(N:ℝ)=exp X:=(exp_log (by positivity:(0:ℝ)<(N:ℝ))).symm;have h0g:(1-2 * ε₁)*Y-1<(L:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have h0y:(L:ℝ)≤(1-2 * ε₁)*Y:=Nat.floor_le (by nlinarith only [hV,hε₁_le100]);have h0z:(1 - ε₁)*Y-1<(M:ℝ):=sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _);have hεY_ge200:200≤ ε₁*Y:=(by have:=(div_le_iff₀ hε₁_pos).mp hY_eps;linarith);have hG:∀ c:ℝ,0≤ c→ c^5≤ Y→ c≤ w:=(by intro c hc hle;have h1:=rpow_le_rpow (by positivity) hle (by norm_num:(0:ℝ)≤1/5);rw[← rpow_natCast,← rpow_mul hc] at h1;norm_num at h1;exact h1);refine ⟨?_,?_,?_⟩
 ·
  have h0t:9 / γ + 1≤ w:=hG _ (by positivity) hY_Ngamma
  have h0o:w≤(N:ℝ):=by
   have h1:Y≤ X:=(by have:=aE Y;rw[exp_log h06] at this;linarith);have h2:X≤(N:ℝ):=by rw[h0f];linarith[aE X]
   linarith
  rw[div_lt_iff₀ (by positivity:(0:ℝ)<(N:ℝ))];have h9:9< γ * (N:ℝ):=by
   have h1:9 / γ < (N:ℝ):=by linarith
   have:=(div_lt_iff₀ hγ).mp h1;linarith
  linarith
 ·
  have h0h:(l:ℝ)≤3*w^((1:ℝ)/2):=by
   have h1:(l:ℝ)≤1+log (4*w):=(by simp only[l,Nat.cast_add,Nat.cast_one];linarith[Nat.floor_le (log_nonneg (by linarith:(1:ℝ)≤4*w))]);have h14:log 4≤2:=by
    have h2:(4:ℝ)≤ exp 2:=by
     have he1:(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
     have hsq:exp 2=exp 1*exp 1:=by rw[← exp_add];norm_num
     nlinarith only [he1,hsq]
    have:=lL (by norm_num) h2;rwa[log_exp] at this
   have h0i:log w≤2*w^((1:ℝ)/2):=(by have h:=jC (by norm_num:(0:ℝ)<1/2) hO;linarith);have h0p:3≤ w^((1:ℝ)/2):=by
    have h9:(9:ℝ)≤ w:=by linarith
    have:=rpow_le_rpow (by norm_num) h9 (by norm_num:(0:ℝ)≤1/2)
    have h3:(9:ℝ)^((1:ℝ)/2)=3:=(by rw[← sqrt_eq_rpow,show (9:ℝ)=3^2 by norm_num,sqrt_sq (by norm_num)]);linarith
   rw[log_mul (by norm_num) hO.ne'] at h1;linarith
  have h07:(1/2:ℝ) * ε₁*Y≤((M-L:ℕ):ℝ):=(by rw[Nat.cast_sub hLM];linarith);have h0j:(1/10:ℝ) * ε₁*Y/w^((1:ℝ)/2)≤(((M-L)/l:ℕ):ℝ):=by
   have hX:(0:ℝ)<(l:ℝ):=by exact_mod_cast hW
   have h0u:=Nat.lt_div_mul_add (a:=M-L) hW;have h1:((M-L:ℕ):ℝ)/(l:ℝ)-1≤(((M-L)/l:ℕ):ℝ):=by
    have h2:((M-L:ℕ):ℝ)<(((M-L)/l:ℕ):ℝ)*(l:ℝ)+(l:ℝ):=by exact_mod_cast h0u
    rw[sub_le_iff_le_add,div_le_iff₀ hX];linarith
   have h2:((1/2:ℝ) * ε₁*Y)/(3*w^((1:ℝ)/2))≤((M-L:ℕ):ℝ)/(l:ℝ):=
    div_le_div₀ (by positivity) h07 hX h0h
   have h3:(1/6:ℝ) * ε₁*Y/w^((1:ℝ)/2)=((1/2:ℝ) * ε₁*Y)/(3*w^((1:ℝ)/2)):=by ring
   have h18:1≤(1/15:ℝ) * ε₁*Y/w^((1:ℝ)/2):=by
    rw[le_div_iff₀ (rpow_pos_of_pos hO _),one_mul];have h08:w^((1:ℝ)/2)≤ Y^((1:ℝ)/10):=by dsimp only[w];rw[← rpow_mul ho.le];norm_num
    have h0q:Y^((1:ℝ)/10)≤ Y^((1:ℝ)/2):=
     rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hY:Y=Y^((1:ℝ)/2)*Y^((1:ℝ)/2):=(by rw[← rpow_add ho];norm_num);have hεY_half:15≤ ε₁*Y^((1:ℝ)/2):=by
     have hZ:0≤ log (3 / γ + 2):=
      log_nonneg (by linarith[div_pos (by norm_num:(0:ℝ)<3) hγ])
     have h09:10*(log (3 / γ + 2)+1)/(c_step * ε₁)≤ Y^((1:ℝ)/4):=(by have h1:=rpow_le_rpow (by positivity) hY_step (by norm_num:(0:ℝ)≤1/4);rw[← rpow_natCast,← rpow_mul (by positivity)] at h1;norm_num at h1;exact h1);have h0a:c_step<1:=(by dsimp only[c_step];rw[div_lt_one (by positivity)];have he1:exp (-65)≤1:=exp_le_one_iff.mpr (by norm_num);linarith[two_le_pi]);have h02:10 / ε₁≤ Y^((1:ℝ)/4):=by
      calc 10 / ε₁≤10*(log (3 / γ + 2)+1)/(c_step * ε₁):=by
            rw[div_le_div_iff₀ hε₁_pos (by positivity)];nlinarith only [h0a,hH,hZ,hε₁_pos]
        _≤ Y^((1:ℝ)/4):=h09
     have h00:(2:ℝ)≤ Y^((1:ℝ)/4):=by
      have:(16:ℝ)≤ Y:=by linarith
      have:=rpow_le_rpow (by norm_num) this (by norm_num:(0:ℝ)≤1/4)
      have h16:(16:ℝ)^((1:ℝ)/4)=2:=(by rw[show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,← rpow_natCast,← rpow_mul (by norm_num)];norm_num);linarith
     have h0r:2*(10 / ε₁)≤ Y^((1:ℝ)/2):=by
      have hm:Y^((1:ℝ)/4)*Y^((1:ℝ)/4)=Y^((1:ℝ)/2):=(by rw[← rpow_add ho];norm_num);nlinarith only [hm,h02,h00]
     have:=(div_le_iff₀ hε₁_pos).mp (show 15 / ε₁≤ Y^((1:ℝ)/2) by
      have:15 / ε₁≤2*(10 / ε₁):=by rw[div_le_iff₀ hε₁_pos];field_simp[hε₁_pos.ne'];norm_num
      linarith)
     linarith
    have h03:0≤ Y^((1:ℝ)/2):=rpow_nonneg ho.le _;have h0s:Y^((1:ℝ)/2)≤(1/15:ℝ) * ε₁*Y:=by
     conv_rhs=>rw[hY]
     have h15:1≤(1/15:ℝ)*(ε₁*Y^((1:ℝ)/2)):=by linarith
     have hm:=mR h15 h03;linarith
    linarith
   have h17:(1/6:ℝ) * ε₁*Y/w^((1:ℝ)/2)-(1/15:ℝ) * ε₁*Y/w^((1:ℝ)/2) =(1/10:ℝ) * ε₁*Y/w^((1:ℝ)/2):=by ring
   linarith
  have h0k:log (3 / γ + 2)+1 ≤ (exp (-65)/(1966080 * π*w^3))*(((M-L)/l:ℕ):ℝ):=by
   have h1:exp (-65)/(1966080 * π*w^3)=c_step/w^3:=(by dsimp only[c_step];ring);rw[h1];have h0b:Y/(w^3*w^((1:ℝ)/2))=Y^((3:ℝ)/10):=by
    have h3:w^3=Y^((3:ℝ)/5):=(by dsimp only[w];rw[← rpow_natCast,← rpow_mul ho.le];norm_num);have h12:w^((1:ℝ)/2)=Y^((1:ℝ)/10):=(by dsimp only[w];rw[← rpow_mul ho.le];norm_num);rw[h3,h12,← rpow_add ho]
    conv_lhs=>lhs;rw[← rpow_one Y]
    rw[← rpow_sub ho];norm_num
   have h0l:Y^((1:ℝ)/4)≤ Y^((3:ℝ)/10):=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
   have h0d:0≤ log (3 / γ + 2):=
    log_nonneg (by linarith[div_pos (by norm_num:(0:ℝ)<3) hγ])
   have h09:10*(log (3 / γ + 2)+1)/(c_step * ε₁)≤ Y^((1:ℝ)/4):=(by have h1:=rpow_le_rpow (by positivity) hY_step (by norm_num:(0:ℝ)≤1/4);rw[← rpow_natCast,← rpow_mul (by positivity)] at h1;norm_num at h1;exact h1)
   calc log (3 / γ + 2)+1
       = (c_step * ε₁/10)*(10*(log (3 / γ + 2)+1)/(c_step * ε₁)):=by field_simp[hH.ne',hε₁_pos.ne']
     _≤(c_step * ε₁/10)*Y^((3:ℝ)/10):=
         mL (h09.trans h0l) (by positivity)
     _=(c_step/w^3)*((1/10:ℝ) * ε₁*Y/w^((1:ℝ)/2)):=by rw[← h0b];ring
     _≤(c_step/w^3)*(((M-L)/l:ℕ):ℝ):=
         mL h0j (by positivity)
  have h04:exp (-(exp (-65)/(1966080 * π*w^3))*(((M-L)/l:ℕ):ℝ)) ≤ exp (-(log (3 / γ + 2)+1)):=(by apply exp_le_exp.mpr;linarith);have h0m:exp (-(log (3 / γ + 2)+1))< γ / 3:=by
   have h1:exp (-(log (3 / γ + 2)+1))≤ exp (-log (3 / γ + 2)):=
    exp_le_exp.mpr (by linarith)
   rw[exp_neg (log (3 / γ + 2)),exp_log (by positivity)] at h1;have h2:(3 / γ + 2)⁻¹ < γ / 3:=by rw[inv_lt_comm₀ (by positivity) (by positivity)];rw[inv_div];linarith
   exact h1.trans_lt h2
  exact h04.trans_lt h0m
 ·
  have ht1:za*exp (-((1/2:ℝ)*w))< γ / 12:=by
   have hw1:2*log (12*za / γ + 2)+10≤ w:=hG _ (by
    have:0≤ log (12*za / γ + 2):=
     log_nonneg (by linarith[div_pos (mul_pos (by norm_num:(0:ℝ)<12) hCL2) hγ])
    linarith) hY_L2
   have h1:exp (-((1/2:ℝ)*w))≤(12*za / γ + 2)⁻¹:=(by rw[← exp_log (by positivity:(0:ℝ)<12*za / γ + 2),← exp_neg];apply exp_le_exp.mpr;linarith)
   calc za*exp (-((1/2:ℝ)*w))
       ≤ za*(12*za / γ + 2)⁻¹:=mL h1 hCL2.le
     _< γ / 12:=by
         rw[mul_inv_lt_iff₀ (by positivity)]
         have:(γ / 12)*(12*za / γ + 2)=za + γ / 6:=by field_simp[hγ.ne'];ring
         linarith
  have ht2:24/(ε₁^2*(L:ℝ))< γ / 12:=by
   have h05:(1/2:ℝ)*Y≤(L:ℝ):=by nlinarith only [h0g,hV,hε₁_le100]
   have h0v:(0:ℝ)<(L:ℝ):=by linarith
   rw[div_lt_iff₀ (by positivity)];have h1:600< γ * (ε₁^2*Y):=by have hlt:=(div_lt_iff₀ (by positivity:0< ε₁^2 * γ)).mp (by linarith:600/(ε₁^2 * γ)< Y);nlinarith only [hlt]
   have hε2γ : 0< γ * ε₁^2:=by positivity
   nlinarith only [h1,h05,hε2γ]
  have ht3:zl*exp (-(1/1000:ℝ)*(s₀:ℝ))< γ / 12:=by
   have hw4:exp (2*(1000*log (12*zl / γ + 2)+10))≤ w:=
    hG _ (eP _).le hY_L4
   have h0i:2*(1000*log (12*zl / γ + 2)+10)≤ log w:=(by have:=lL (eP _) hw4;rwa[log_exp] at this);have h0w:(1/2:ℝ)*log w-1<(s₀:ℝ):=
    sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
   have h1:exp (-(1/1000:ℝ)*(s₀:ℝ))≤(12*zl / γ + 2)⁻¹:=(by rw[← exp_log (by positivity:(0:ℝ)<12*zl / γ + 2),← exp_neg];apply exp_le_exp.mpr;linarith)
   calc zl*exp (-(1/1000:ℝ)*(s₀:ℝ))
       ≤ zl*(12*zl / γ + 2)⁻¹:=mL h1 hCL4.le
     _< γ / 12:=by
         rw[mul_inv_lt_iff₀ (by positivity)]
         have:(γ / 12)*(12*zl / γ + 2)=zl + γ / 6:=by field_simp[hγ.ne'];ring
         linarith
  have ht4:C_L5_bad/w< γ / 12:=by
   have hw5:12*C_L5_bad / γ + 1≤ w:=hG _ (by positivity) hY_L5;rw[div_lt_iff₀ hO];have h1:12*C_L5_bad< γ * w:=(by have:=(div_lt_iff₀ hγ).mp (by linarith:12*C_L5_bad / γ < w);linarith);linarith
  linarith
private lemma jn
  {α δ C_P2 za zl C_L5_bad γ : ℝ}
  (hα0:0< α) (hα_lt : α < (log 3-1)/2) (hδ0:0< δ)
  (hCP2:0< C_P2) (hCL2:0< za) (hCL4:0< zl) (hCL5:0< C_L5_bad) (hγ : 0< γ) :
  let δ':=min δ ((log 3-1-2 * α)/2)
  let ε₁:=min (δ'/10) (min ((log 3-1-2 * α)/20) (1/100))
  ∀ᶠ N:ℕ in atTop,
   let X:=log (N:ℝ)
   let Y:=log X
   let w:=Y^((1:ℝ)/5)
   let s₀:=Nat.floor ((1/2:ℝ)*log w)
   let L:=Nat.floor ((1-2 * ε₁)*Y)
   let M:=Nat.floor ((1 - ε₁)*Y)
   let l:=1+Nat.floor (log (4*w))
   let D:=Nat.ceil (12*Y)
   let η:=X^(-α)
   let T_thr:=X^(log 3-1 - α - δ')
   3≤ N∧2≤ w∧1≤ s₀∧exp ((s₀:ℝ)+2)≤ w ∧10≤ L∧s₀≤ L∧L≤ M∧1≤ l∧4*w< exp (l:ℝ) ∧66≤ ε₁*(L:ℝ)∧0< η∧η≤1 ∧exp (exp (M:ℝ))≤(N:ℝ) ∧(∀ k∈Icc L M,exp (exp (k:ℝ))≤ exp (exp (k:ℝ)*w) ∧exp (exp (k:ℝ)*w)≤(N:ℝ) ∧((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*(exp (k:ℝ)*w)-1)^9+4/exp (2*(exp (k:ℝ)*w))) ≤ 1/(768 * π*w^2) ∧6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ) ∧(1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)) ∧(exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))) ∧2*exp (9*(exp (k:ℝ)*w))≤(N:ℝ) ∧(3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)) ∧(∀ m_card:ℕ,(1 - ε₁)*(k:ℝ)≤(m_card:ℝ) → T_thr≤ η * (3:ℝ)^m_card/(4*(exp (k:ℝ)*w)))) ∧(3:ℝ)/(N:ℝ)< γ / 3 ∧exp (-(exp (-65)/(1966080 * π*w^3))*(((M-L)/l:ℕ):ℝ))< γ / 3 ∧za*exp (-((1/2:ℝ)*w))+24/(ε₁^2*(L:ℝ)) +zl*exp (-(1/1000:ℝ)*(s₀:ℝ))+C_L5_bad/w< γ / 3:=by
 intro δ' ε₁
 filter_upwards
  [qP hα0 hα_lt hδ0,jz hα0 hα_lt hδ0 hCP2,jv hα0 hα_lt hδ0 hCL2 hCL4 hCL5 hγ]
  with N hbase hperK hgam
 obtain ⟨hN100,_,_,hw_ge2,_,hs0_ge1,hs0_exp,hL_ge10,hs0_le_L,hLM,hl_ge1,hl_exp,hεL,hη_pos,hη_le1,_,hExpM_le_N,_,_⟩:=hbase;obtain ⟨hg1,hg2,hg3⟩:=hgam;exact ⟨by omega,hw_ge2,hs0_ge1,hs0_exp,hL_ge10,hs0_le_L,hLM,hl_ge1,hl_exp,hεL,hη_pos,hη_le1,hExpM_le_N,hperK,hg1,hg2,hg3⟩
theorem je
  {C_P2 za zl C_L5_bad:ℝ}
  (hCP2:0< C_P2) (hCL2:0< za) (hCL4:0< zl) (hCL5:0< C_L5_bad)
  (hStep:∀ {N k l D:ℕ} {w η T_thr:ℝ},10≤ k→2≤ w→4*w< exp (l:ℝ)→0< η→ η≤1 → ((2*3^(2*k)+2:ℕ):ℝ) *(C_P2/(2*(exp (k:ℝ)*w)-1)^9+4/exp (2*(exp (k:ℝ)*w))) ≤ 1/(768 * π*w^2) → 6*(log (4*(exp (k:ℝ)*w))+32)≤(2*D+1:ℝ) → (1/2:ℝ)^(2*D)≤ exp (-33)/(8*(exp (k:ℝ)*w)) → (exp (4*(exp (k:ℝ)*w))+1)^(2*D+1) ≤ (N:ℝ)/exp (9*(exp (k:ℝ)*w)) *(exp (-33)/(16*(exp (k:ℝ)*w))) → 2*exp (9*(exp (k:ℝ)*w))≤(N:ℝ) → ∀ {E_k':Finset ℕ},E_k'⊆(Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr) → (∀ n∈E_k',(q7 (exp (exp (k:ℝ))) n:ℝ)< exp (exp (k:ℝ)*w) ∧T_thr≤ η * (3:ℝ)^(q0 (exp (exp (k:ℝ))) n).primeFactors.card /(4*(exp (k:ℝ)*w)) ∧(q0 (exp (exp (k:ℝ))) n).primeFactors.card≤2*k ∧∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2 ≤ 3*(3:ℝ)^(2*(q0 (exp (exp (k:ℝ))) n).primeFactors.card) *(exp (-(k:ℝ))*w)) → (((Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp ((k+l:ℕ):ℝ))) n)).card:ℝ)< T_thr)).card:ℝ) ≤ (((Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr)).card:ℝ) -
     (exp (-65)/(1966080 * π*w^3))*(E_k'.card:ℝ))
  (hGeom:∀ {J:ℕ} {a:ℕ→ ℝ} {ρ Δ : ℝ},0≤ ρ→ ρ≤1→0≤ Δ → (∀ j,j< J→ a (j+1)≤(1 - ρ)*a j + ρ * Δ)→0≤ a 0 → a J≤ exp (-ρ * (J:ℝ))*a 0 + Δ)
  (hL2:∀ {N:ℕ},2≤ N→∀ {u v:ℝ},2≤ u→ u≤ v→ v≤(N:ℝ) → (((Icc 1 N).filter (fun n:ℕ=>v≤(q7 u n:ℝ))).card:ℝ) ≤ za*(N:ℝ)*exp (-(1/2:ℝ)*(log v/log u)))
  (hTK:∀ {N k:ℕ},2≤ N→1≤ k→∀ {ε : ℝ},0< ε→ ε≤1→66≤ ε * (k:ℝ) → exp (exp (k:ℝ))≤(N:ℝ) → (((Icc 1 N).filter (fun n:ℕ =>(q2 (exp (exp (k:ℝ))) n:ℝ)<(1 - ε)*(k:ℝ) ∨2*(k:ℝ)<(q2 (exp (exp (k:ℝ))) n:ℝ))).card:ℝ) ≤ 24*(N:ℝ)/(ε ^ 2*(k:ℝ)))
  (hL4:∀ {N k s₀:ℕ},2≤ N→1≤ k→1≤ s₀→ s₀≤ k → exp (exp (k:ℝ))≤(N:ℝ) → (((Icc 1 N).filter (fun n:ℕ =>∃ s∈Icc s₀ k,(q2 (exp (exp (k:ℝ))) n:ℝ) -
      (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ))).card:ℝ) ≤ zl*(N:ℝ)*exp (-(1/1000:ℝ)*(s₀:ℝ)))
  (hL5:∀ {N k s₀:ℕ} {w η ε₁:ℝ} {B:Finset ℕ},2≤ N→1≤ k→1≤ s₀→ s₀≤ k → 2≤ w→ exp ((s₀:ℝ)+2)≤ w→0< η→ η≤1→0< ε₁→ ε₁≤1/4 → exp (exp (k:ℝ))≤(N:ℝ)→ B⊆Icc 1 N → (∀ n∈B,(1 - ε₁)*(k:ℝ)≤(q2 (exp (exp (k:ℝ))) n:ℝ) ∧∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 (exp (exp (k:ℝ))) n:ℝ) -
      (q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ)) → (3:ℝ)^(-((1 - ε₁)*(k:ℝ))) * η ^ (-(6/5:ℝ))≤ exp (-(k:ℝ)) → ((B.filter (fun n =>3*(3:ℝ)^(2*(q0 (exp (exp (k:ℝ))) n).primeFactors.card) *(exp (-(k:ℝ))*w) < ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 (exp (exp (k:ℝ))) n))^2)).card:ℝ) ≤ C_L5_bad*(N:ℝ)/w) :
  OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.H1:=by
 classical
 intro α hα0 hα_lt δ hδ0;set S:Set ℕ:={n:ℕ | log n^(log 3-1 - α - δ) ≤ (((n.divisors×ˢn.divisors).filter fun p =>p.1< p.2∧Nat.Coprime p.1 p.2 ∧log ((p.2:ℝ)/(p.1:ℝ))≤ log n^(-α)).card:ℝ)}
 rw[OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.hasDensity_one_iff_compl_zero];unfold Set.HasDensity;rw[Metric.tendsto_atTop];intro γ hγ;let δ':ℝ:=min δ ((log 3-1-2 * α)/2);let ε₁:ℝ:=min (δ'/10) (min ((log 3-1-2 * α)/20) (1/100));have hδ'_pos:0< δ':=lt_min hδ0 (by linarith);have hδ'_le_δ : δ'≤ δ:=min_le_left _ _;have hY:0< log 3-1 - α - δ':=by have h1 : δ'≤(log 3-1-2 * α)/2:=min_le_right _ _;linarith
 have hε₁_pos:0< ε₁:=lt_min (by linarith) (lt_min (by linarith) (by norm_num));have hε₁_le14 : ε₁≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num));have hev:=jn hα0 hα_lt hδ0 hCP2 hCL2 hCL4 hCL5 hγ;rw[Filter.eventually_atTop] at hev;obtain ⟨N₀,hN₀⟩:=hev;refine ⟨N₀,fun N hN=>?_⟩;have h08:=OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.pd_nonneg Sᶜ N;rw[dist_eq,sub_zero,abs_of_nonneg h08];obtain ⟨hN3,hw2,hs01,hs0_exp,hL10,hs0L,hLM,hl1,hl_exp,hεL,hη0,hη1,hExpM,hPerK,hT1,hT2,hT3⟩:=hN₀ N hN;set X:ℝ:=log (N:ℝ);set Y:ℝ:=log X;set w:ℝ:=Y^((1:ℝ)/5);set s₀:ℕ:=Nat.floor ((1/2:ℝ)*log w);set L:ℕ:=Nat.floor ((1-2 * ε₁)*Y);set M:ℕ:=Nat.floor ((1 - ε₁)*Y);set l:ℕ:=1+Nat.floor (log (4*w));set D:ℕ:=Nat.ceil (12*Y);set η : ℝ:=X^(-α);set T_thr:ℝ:=X^(log 3-1 - α - δ');let E:ℕ→ Finset ℕ:=fun k =>(Icc 1 N).filter (fun n =>((q3 η (q0 (exp (exp (k:ℝ))) n)).card:ℝ)< T_thr);let ρ : ℝ:=exp (-65)/(1966080 * π*w^3);let Δ : ℝ:=(N:ℝ)*(za*exp (-((1/2:ℝ)*w))+24/(ε₁^2*(L:ℝ)) +zl*exp (-(1/1000:ℝ)*(s₀:ℝ))+C_L5_bad/w);have hρ0:0≤ ρ:=by dsimp only[ρ];positivity
 have hρ1 : ρ≤1:=(by dsimp only[ρ];rw[div_le_one (by positivity)];have he:exp (-65)≤1:=exp_le_one_iff.mpr (by norm_num);have hw3:(1:ℝ)≤ w^3:=one_le_pow₀ (by linarith);nlinarith[two_le_pi]);have hΔ0:0≤ Δ:=by dsimp only[Δ];positivity
 have h09:∀ k∈Icc L M,((E (k+l)).card:ℝ)≤(1 - ρ)*((E k).card:ℝ) + ρ * Δ:=by
  intro k hk;obtain ⟨hkL,hkM⟩:=mem_Icc.mp hk;obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=hPerK k hk;set r_k:ℝ:=exp (exp (k:ℝ));have hk1:1≤ k:=by omega
  have h0p:10≤ k:=by omega
  have ho:r_k≤(N:ℝ):=
   (exp_le_exp.mpr (exp_le_exp.mpr (by exact_mod_cast hkM))).trans hExpM
  have h04:2≤ r_k:=by
   have h1':(1:ℝ)≤ exp (k:ℝ):=one_le_exp (Nat.cast_nonneg k);have h2':(2:ℝ)≤ exp 1:=by linarith[aE (1:ℝ)]
   exact h2'.trans (exp_le_exp.mpr h1')
  let Bad_L2:=(Icc 1 N).filter (fun n=>exp (exp (k:ℝ)*w)≤(q7 r_k n:ℝ));let Bad_TK:=(Icc 1 N).filter (fun n =>(q2 r_k n:ℝ)<(1 - ε₁)*(k:ℝ)∨2*(k:ℝ)<(q2 r_k n:ℝ));let Bad_L4:=(Icc 1 N).filter (fun n =>∃ s∈Icc s₀ k,(q2 r_k n:ℝ)-(q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ) < ((19:ℝ)/20)*(s:ℝ));let B_k:=(Icc 1 N).filter (fun n =>(1 - ε₁)*(k:ℝ)≤(q2 r_k n:ℝ) ∧∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 r_k n:ℝ)-(q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ));let Bad_L5:=B_k.filter (fun n =>3*(3:ℝ)^(2*(q0 r_k n).primeFactors.card)*(exp (-(k:ℝ))*w) < ∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 r_k n))^2);let E_k':=E k \ (Bad_L2∪Bad_TK∪Bad_L4∪Bad_L5);have h0l:(Bad_L2.card:ℝ)≤ za*(N:ℝ)*exp (-((1/2:ℝ)*w)):=by
   have hb:=hL2 (by omega) h04 h1 h2;have h0a:log (exp (exp (k:ℝ)*w))/log r_k=w:=(by dsimp only[r_k];rw[log_exp,log_exp];exact mul_div_cancel_left₀ w (eP _).ne');rw[h0a] at hb;simpa[show -(1/2:ℝ)*w=-((1/2:ℝ)*w) by ring] using hb
  have h0m:(Bad_TK.card:ℝ)≤24*(N:ℝ)/(ε₁^2*(L:ℝ)):=by
   have hεk:66≤ ε₁*(k:ℝ):=hεL.trans (mL (by exact_mod_cast hkL) hε₁_pos.le);have hb:=hTK (by omega) hk1 hε₁_pos (by linarith) hεk ho;exact hb.trans (dL (by positivity)
    (mul_pos (sq_pos_of_pos hε₁_pos) (by exact_mod_cast (by omega:0< L)))
    (mL (by exact_mod_cast hkL) (sq_nonneg _)))
  have h0n:(Bad_L4.card:ℝ)≤ zl*(N:ℝ)*exp (-(1/1000:ℝ)*(s₀:ℝ)):=
   hL4 (by omega) hk1 hs01 (hs0L.trans hkL) ho
  have h0o:(Bad_L5.card:ℝ)≤ C_L5_bad*(N:ℝ)/w:=
   hL5 (by omega) hk1 hs01 (hs0L.trans hkL) hw2 hs0_exp hη0 hη1 hε₁_pos hε₁_le14 ho
    (filter_subset _ _) (fun n hn=>(mem_filter.mp hn).2) h8
  have hV:((E k).card:ℝ) - Δ≤(E_k'.card:ℝ):=by
   have h0b:E k⊆E_k'∪(Bad_L2∪Bad_TK∪Bad_L4∪Bad_L5):=by
    intro n hn
    by_cases hbad:n∈Bad_L2∪Bad_TK∪Bad_L4∪Bad_L5
    · exact mem_union_right _ hbad
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hbad⟩)
   have hc:(E k).card≤ E_k'.card+Bad_L2.card+Bad_TK.card+Bad_L4.card+Bad_L5.card:=by
    calc (E k).card≤(E_k'∪(Bad_L2∪Bad_TK∪Bad_L4∪Bad_L5)).card:=card_le_card h0b
      _≤ E_k'.card+(Bad_L2∪Bad_TK∪Bad_L4∪Bad_L5).card:=card_union_le _ _
      _≤ E_k'.card+((Bad_L2∪Bad_TK∪Bad_L4).card+Bad_L5.card):=
          Nat.add_le_add_left (card_union_le _ _) _
      _≤ E_k'.card+(((Bad_L2∪Bad_TK).card+Bad_L4.card)+Bad_L5.card):=
          Nat.add_le_add_left (Nat.add_le_add_right (card_union_le _ _) _) _
      _≤ E_k'.card+(((Bad_L2.card+Bad_TK.card)+Bad_L4.card)+Bad_L5.card):=
          Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
      _=_:=by omega
   have hcr:((E k).card:ℝ)≤(E_k'.card:ℝ)+(Bad_L2.card:ℝ)+(Bad_TK.card:ℝ) +(Bad_L4.card:ℝ)+(Bad_L5.card:ℝ):=by exact_mod_cast hc
   have hΔ_eq : Δ = za*(N:ℝ)*exp (-((1/2:ℝ)*w)) +24*(N:ℝ)/(ε₁^2*(L:ℝ)) +zl*(N:ℝ)*exp (-(1/1000:ℝ)*(s₀:ℝ))+C_L5_bad*(N:ℝ)/w:=(by dsimp only[Δ];ring);linarith
  have hW:∀ n∈E_k',(q7 r_k n:ℝ)< exp (exp (k:ℝ)*w) ∧T_thr≤ η * (3:ℝ)^(q0 r_k n).primeFactors.card/(4*(exp (k:ℝ)*w)) ∧(q0 r_k n).primeFactors.card≤2*k ∧∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 r_k n))^2 ≤ 3*(3:ℝ)^(2*(q0 r_k n).primeFactors.card)*(exp (-(k:ℝ))*w):=by
   intro n hn;rcases mem_sdiff.mp hn with ⟨hnE,hnbad⟩;have hnI:n∈Icc 1 N:=(mem_filter.mp hnE).1;simp only[mem_union,not_or] at hnbad;obtain ⟨⟨⟨hnL2,hnTK⟩,hnL4⟩,hnL5⟩:=hnbad;have hsp:(q7 r_k n:ℝ)< exp (exp (k:ℝ)*w):=by
    by_contra hge;push Not at hge
    exact hnL2 (mem_filter.mpr ⟨hnI,hge⟩)
   have hG:(1 - ε₁)*(k:ℝ)≤(q2 r_k n:ℝ)∧(q2 r_k n:ℝ)≤2*(k:ℝ):=by
    by_contra hnot
    have h0g:(q2 r_k n:ℝ)<(1 - ε₁)*(k:ℝ)∨2*(k:ℝ)<(q2 r_k n:ℝ):=by
     by_cases h1':(q2 r_k n:ℝ)<(1 - ε₁)*(k:ℝ)
     · exact Or.inl h1'
     · right;push Not at h1';by_contra h2';push Not at h2';exact hnot ⟨h1',h2'⟩
    exact hnTK (mem_filter.mpr ⟨hnI,h0g⟩)
   have h0h:∀ s∈Icc s₀ k,((19:ℝ)/20)*(s:ℝ) ≤ (q2 r_k n:ℝ)-(q2 (exp (exp ((k-s:ℕ):ℝ))) n:ℝ):=(by intro s hs;by_contra hlt;push Not at hlt;exact hnL4 (mem_filter.mpr ⟨hnI,s,hs,hlt⟩));have hnB:n∈B_k:=mem_filter.mpr ⟨hnI,hG.1,h0h⟩;have h0c:∫ θ : ℝ in (-(1 / η))..(1 / η),(q1 θ (q0 r_k n))^2 ≤ 3*(3:ℝ)^(2*(q0 r_k n).primeFactors.card)*(exp (-(k:ℝ))*w):=by
    by_contra hgt;push Not at hgt
    exact hnL5 (mem_filter.mpr ⟨hnB,hgt⟩)
   have hH:=qH r_k n;refine ⟨hsp,h9 _ (by rw[hH];exact hG.1),?_,h0c⟩;rw[hH];exact_mod_cast hG.2
  have h0i:=hStep h0p hw2 hl_exp hη0 hη1 h3 h4 h5 h6 h7 sdiff_subset hW;have h0j : ρ * (((E k).card:ℝ) - Δ)≤ ρ * (E_k'.card:ℝ):=
   mL hV hρ0
  dsimp only[E,ρ] at h0i h0j ⊢;linarith
 let J:ℕ:=(M-L)/l;let a:ℕ→ ℝ:=fun j=>((E (L+j*l)).card:ℝ);have h05:∀ j,j< J→ a (j+1)≤(1 - ρ)*a j + ρ * Δ:=by
  intro j hj;have h0q:L+j*l∈Icc L M:=by refine mem_Icc.mpr ⟨by omega,?_⟩;have h1:(j+1)*l≤ J*l:=Nat.mul_le_mul_right l (by omega);have h2:J*l≤ M-L:=Nat.div_mul_le_self (M-L) l;have h3:j*l≤(j+1)*l:=Nat.mul_le_mul_right l (by omega);omega
  have heq:L+(j+1)*l=(L+j*l)+l:=by ring
  dsimp only[a];rw[heq];exact h09 (L+j*l) h0q
 have h0u:=hGeom hρ0 hρ1 hΔ0 h05 (Nat.cast_nonneg _);have h0r:((E M).card:ℝ)≤ a J:=by
  apply Nat.cast_le.mpr;apply card_le_card;intro n hn;rcases mem_filter.mp hn with ⟨hnI,hlt⟩;refine mem_filter.mpr ⟨hnI,?_⟩;have h0s:L+J*l≤ M:=by have:J*l≤ M-L:=Nat.div_mul_le_self (M-L) l;omega
  have h0t:exp (exp ((L+J*l:ℕ):ℝ))≤ exp (exp (M:ℝ)):=
   exp_le_exp.mpr (exp_le_exp.mpr (by exact_mod_cast h0s))
  have h0b:=qT (le_refl η) (qF h0t n)
   ((fun y n=>(qX y n).ne') _ n)
  have h0v:((q3 η (q0 (exp (exp ((L+J*l:ℕ):ℝ))) n)).card:ℝ) ≤ ((q3 η (q0 (exp (exp (M:ℝ))) n)).card:ℝ):=
   Nat.cast_le.mpr (card_le_card h0b)
  linarith
 have hZ:a 0≤(N:ℝ):=(by dsimp only[a];have h1:(E (L+0*l)).card≤(Icc 1 N).card:=card_filter_le _ _;rw[Nat.card_Icc,Nat.add_sub_cancel] at h1;exact_mod_cast h1);have h0f:((E M).card:ℝ)≤ exp (-ρ * (J:ℝ))*(N:ℝ) + Δ:=(by have h0j:=mL hZ (eP (-ρ * (J:ℝ))).le;linarith);have h06:(range N).filter (fun n=>n∈Sᶜ)⊆range 3∪E M:=by
  intro n hn;rcases mem_filter.mp hn with ⟨hnR,hnSc⟩;have h00:n< N:=mem_range.mp hnR
  by_cases hn3:n<3
  · exact mem_union_left _ (mem_range.mpr hn3)
  ·
   refine mem_union_right _ ?_
   have h0d:3≤ n:=by omega
   have hnI:n∈Icc 1 N:=mem_Icc.mpr ⟨by omega,h00.le⟩;refine mem_filter.mpr ⟨hnI,?_⟩
   by_contra hge;push Not at hge
   apply hnSc
   show log (n:ℝ)^(log 3-1 - α - δ) ≤ ((q3 (log (n:ℝ)^(-α)) n).card:ℝ)
   have h0e:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0< n)
   have hX:1≤ log (n:ℝ):=by
    have h1:exp 1≤(n:ℝ):=by
     have:exp 1<3:=by linarith[exp_one_lt_d9]
     have:(3:ℝ)≤(n:ℝ):=by exact_mod_cast h0d
     linarith
    have:=lL (eP 1) h1;rwa[log_exp] at this
   have hK:log (n:ℝ)≤ X:=lL h0e (by exact_mod_cast h00.le);have hη_le_n : η≤ log (n:ℝ)^(-α):=by
    dsimp only[η];rw[rpow_neg (by linarith),rpow_neg (by linarith)];exact inv_anti₀ (rpow_pos_of_pos (by linarith) α)
     (rpow_le_rpow (by linarith) hK hα0.le)
   have h02:=qT hη_le_n
    (vb (exp (exp (M:ℝ))) n) (by omega)
   have h03:T_thr≤((q3 (log (n:ℝ)^(-α)) n).card:ℝ):=
    hge.trans (Nat.cast_le.mpr (card_le_card h02))
   have h07:log (n:ℝ)^(log 3-1 - α - δ)≤ T_thr:=by
    calc log (n:ℝ)^(log 3-1 - α - δ)
        ≤ log (n:ℝ)^(log 3-1 - α - δ'):=
          rpow_le_rpow_of_exponent_le hX (by linarith)
      _≤ X^(log 3-1 - α - δ'):=
          rpow_le_rpow (by linarith) hK hY.le
   exact h07.trans h03
 have h0k:(((range N).filter (fun n=>n∈Sᶜ)).card:ℝ)≤3+((E M).card:ℝ):=by
  have h1:((range N).filter (fun n=>n∈Sᶜ)).card≤3+(E M).card:=by
   calc ((range N).filter (fun n=>n∈Sᶜ)).card
       ≤ (range 3∪E M).card:=card_le_card h06
     _≤(range 3).card+(E M).card:=card_union_le _ _
     _=3+(E M).card:=by rw[card_range]
  exact_mod_cast h1
 rw[OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.pd_eq];have hO:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 calc (((range N).filter (fun n=>n∈Sᶜ)).card:ℝ)/(N:ℝ)
     ≤ (3+(exp (-ρ * (J:ℝ))*(N:ℝ) + Δ))/(N:ℝ):=
       dR (by linarith) hO.le
   _=(3:ℝ)/(N:ℝ)+exp (-ρ * (J:ℝ)) + Δ / (N:ℝ):=by field_simp[hO.ne'];ring
   _=(3:ℝ)/(N:ℝ)+exp (-ρ * (J:ℝ)) +(za*exp (-((1/2:ℝ)*w))+24/(ε₁^2*(L:ℝ)) +zl*exp (-(1/1000:ℝ)*(s₀:ℝ))+C_L5_bad/w):=by dsimp only[Δ];rw[mul_div_cancel_left₀ _ hO.ne']
   _< γ:=by have hρJ : -ρ * (J:ℝ)=-(exp (-65)/(1966080 * π*w^3))*(((M-L)/l:ℕ):ℝ):=rfl;rw[hρJ];linarith
private lemma j7 (u:ℝ) (n:ℕ) :
  q7 u n≤ qa u n:=
 Nat.le_of_dvd (jS u n)
  (prod_dvd_prod_of_subset _ _ _ fun p hp=>by
   rcases mem_filter.mp hp with ⟨h1,h2⟩
   exact mem_filter.mpr ⟨h1,h2.le⟩)
private lemma jY {N:ℕ} (hN:2≤ N) {u v:ℝ} (hu:2≤ u) (huv:u≤ v)
  (hvx:v≤(N:ℝ)) :
  (((Icc 1 N).filter (fun n:ℕ=>v≤(q7 u n:ℝ))).card:ℝ) ≤ za*(N:ℝ)*exp (-(1/2:ℝ)*(log v/log u)):=by
 have ho:(Icc 1 N).filter (fun n:ℕ=>v≤(q7 u n:ℝ)) ⊆ (Icc 1 N).filter (fun n:ℕ=>v≤(qa u n:ℝ)):=(by intro n hn;rcases mem_filter.mp hn with ⟨hnI,hv⟩;exact mem_filter.mpr ⟨hnI,hv.trans (Nat.cast_le.mpr (j7 u n))⟩);exact (Nat.cast_le.mpr (card_le_card ho)).trans (vd hN hu huv hvx)
theorem erdos_1100_R1_H1 :
  OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.H1:=by
 obtain ⟨C_pnt,hCpnt,hpnt⟩:=zR zm;have hG:0<6*C_pnt:=by positivity
 have hP2:∀ {a b:ℕ},2≤ a→ a≤ b →
   |∑ p∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ) -
    log (log (b:ℝ)/log (a:ℝ))|≤(6*C_pnt)/(log (a:ℝ))^9:=
  fun {_ _} ha hab=>zN hCpnt hpnt ha hab
 have hH:∀ {θ : ℝ},θ≠0→∀ {a b:ℕ},2≤ a→ a≤ b→1≤|θ| * log (a:ℝ) →
   |∑ p∈(Ioc a b).filter Nat.Prime,cos (θ * log (p:ℝ))/(p:ℝ)| ≤
    3+(4*C_pnt*(|θ| + 3))/(log (a:ℝ))^10:=
  fun {_} hθ {_ _} ha hab h1=>zy hCpnt hpnt hθ ha hab h1
 have ho:∀ N:ℕ,2≤ N →
   |∑ p∈(Icc 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ) -
    log (log (N:ℝ))|≤32:=fun N hN=>by
  rw[qf];exact z5 N hN
 have hK:∀ (f:ℕ→ ℝ),f 1=1→(∀ n,0≤ f n) → (∀ a b,Nat.Coprime a b→ f (a*b)=f a*f b) → (∀ p k,p.Prime→1≤ k→ f (p^k)≤3) → ∀ (N:ℕ),2≤ N → ∑ n∈Icc 1 N,f n ≤ qg*(N:ℝ) *exp (∑ p∈(Icc 1 N).filter Nat.Prime,(f p-1)/(p:ℝ)):=
  fun f hf1 hpos hmul hbd N hN =>qQ (L₁:=3) (L₂:=1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf1 hpos hmul
    (fun p k hp hk=>by simpa using hbd p k hp hk) hN
 obtain ⟨C_L5_bad,hCL5,hL5⟩:=
  vh ho zq hK hCpnt hH
 exact je hG vD vE hCL5
  (fun {_ _ _ _} {_ _ _} hk hw hl hη0 hη1 hU_err hD_sieve hD_tail hSieve_small hN_big {_} hE_sub hE_good =>jT zf z5 vv hG
    jP jr
    qI
    (z1 j2)
    (zQ hG hP2)
    hk hw hl hη0 hη1 hU_err hD_sieve hD_tail hSieve_small hN_big hE_sub hE_good)
  jp
  jY
  zC
  vc
  hL5
end P5
end Erdos1100H1Proof
theorem OMA.solution:OMA.R_Erdos1100_erdos_1100_variants_normal_order_R1.H1:=
 Erdos1100H1Proof.erdos_1100_R1_H1
