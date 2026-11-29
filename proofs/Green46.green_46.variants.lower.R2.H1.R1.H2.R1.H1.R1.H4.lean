-- Port: FGKMT Selberg sieve evaluation, from proofs/Green46.green_46.variants.lower.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.lean (same statement)
import OMAReductions.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.B3G46H4
open Finset Filter Real
open scoped BigOperators Classical
def H1:Prop :=
 (∀ N:ℕ,∏ p∈Nat.primesLE N,(p:ℝ)≤4^N) ∧
 (∀ A B:ℕ,2≤ A→ A≤ B →
  ∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p ≤
   Real.log (Real.log B) - Real.log (Real.log A)+5) ∧
 (∀ (K D₀:ℕ) (α_s M:ℝ) (h:ℝ→ ℝ),
  2≤ D₀→0< α_s→0< M→(∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) →
  Measurable h→(∀ u,0≤ h u∧ h u≤1)→ AntitoneOn h (Set.Ici 0) →
  (∀ u,u<0 ∨ M≤ u→ h u=0) →
  let U:=(Icc 1 ⌊exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K)
  let E₀:=1+ ∑ p∈K.primeFactors,log p / ((p:ℝ) - 1)
  ((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u) - 2 ≤
   ∑ n∈U,h (log n / α_s) / n.totient ∧
  ∑ n∈U,h (log n / α_s) / n.totient ≤
   (1+2 / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u)+2*(E₀+2) ∧
  ∀ k:ℕ,1≤ k →
   ∑ n∈U,(log n / α_s)^k*h (log n / α_s) / n.totient ≤
    (1+2*((k+1:ℕ):ℝ) / D₀)*((K.totient:ℝ) / K)* α_s *
     (∫ u:ℝ,u^k*h u)+2*M^k*(E₀+2))
def H2:Prop :=
 ∀ (r K D₀ R:ℕ) (α_s:ℝ) (g:ℝ→ ℝ),
  16≤ r→6≤ D₀→4*r^2≤ D₀→1≤ R →
  (∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) →
  0< α_s→ R= ⌊exp ((r:ℝ)* α_s)⌋₊ →
  (∀ u,0≤ g u∧ g u≤1)→ AntitoneOn g (Set.Ici 0) →
  (∀ u,u<0 ∨ (r:ℝ)^(1 / 4:ℝ)≤ u→ g u=0) →
  let U:=(Icc 1 ⌊exp ((r:ℝ)^(1 / 4:ℝ)* α_s)⌋₊).filter
   (fun n=>Squarefree n∧ n.Coprime K)
  let S2:=∑ n∈U,(g (log n / α_s))^2 / n.totient
  let S1:=∑ n∈U,g (log n / α_s) / n.totient
  let μ:=(∑ n∈U,(log n / α_s)*(g (log n / α_s))^2 / n.totient) / S2
  let σ2:=(∑ n∈U,(log n / α_s)^2*(g (log n / α_s))^2 / n.totient) / S2
  0< S2→0< S1→ μ≤1 / 3→ σ2≤2*(r:ℝ)^(1 / 2:ℝ) →
  let D:=(Fintype.piFinset (fun _:Fin r=>Icc 1 R)).filter
   (fun d=>Squarefree (∏ i,d i)∧(∏ i,d i).Coprime K∧ ∏ i,d i≤ R)
  let y:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i,g (log (d i) / α_s)
  let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
   (ArithmeticFunction.moebius (∏ i,d i):ℝ)*(∏ i,d i:ℕ) *
    ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / (∏ i,w i).totient
  let cp (d e:Fin r→ ℕ):=∀ i j,i ≠ j→(d i).Coprime (e j)
  |(∑ d∈D,∑ e∈D,if cp d e then lam d*lam e / (∏ i,(d i).lcm (e i):ℕ) else 0) -
   S2^r| ≤ (20*(r:ℝ)^2 / D₀+20 / √(r:ℝ))*S2^r ∧
  ∀ i₀:Fin r,
   |(∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
     if cp d e then lam d*lam e / (∏ i,(d i).lcm (e i)).totient else 0) -
    S2^(r - 1)*S1^2| ≤
   (200*(r:ℝ)^2 / D₀+20 / √(r:ℝ))*(S2^(r - 1)*S1^2)
def H3:Prop :=
 ∀ (r K D₀ R W B x y:ℕ) (h:Fin r→ ℕ) (D:Finset (Fin r→ ℕ))
  (lam:(Fin r→ ℕ)→ ℝ) (Λ:ℝ) (M:ℕ→ ℝ),
  let M₃:=⌊(x:ℝ)^(1 / 3:ℝ)⌋₊
  let P:=(Ioc (x / 2) x).filter Nat.Prime
  Squarefree W→ W∣ K→ B∣ K→ W.Coprime B →
  (∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)→2*r^2≤ D₀→1≤ R→ R< x / 2→ D₀< x / 2 →
  (∀ s∈W.primeFactors,s≤ D₀)→2*r^2*x≤ y→ W*R^2≤ M₃ →
  Function.Injective h→(∀ i,h i≤2*r^2) →
  (∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧(∏ i,d i).Coprime K∧ ∏ i,d i≤ R) →
  0≤ Λ→(∀ d∈D,|lam d| ≤ Λ) →
  (∀ m∈Icc 1 M₃,m.Coprime B→ ∀ a:(ZMod m)ˣ,
   |(((Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=a)).card:ℝ) -
    (P.card:ℝ) / m.totient| ≤ M m) →
  let T:=Icc (-(y:ℤ)) (y:ℤ)
  let G_W:=∏ s∈W.primeFactors,(s - (univ.image (fun i=>(h i:ZMod s))).card)
  let cp (d e:Fin r→ ℕ):=∀ i j,i ≠ j→(d i).Coprime (e j)
  let Q1:=∑ d∈D,∑ e∈D,if cp d e then lam d*lam e / (∏ i,(d i).lcm (e i):ℕ) else 0
  let Q2 (i₀:Fin r):=∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
   if cp d e then lam d*lam e / (∏ i,(d i).lcm (e i)).totient else 0
  let E_BV:=∑ m∈(Icc 1 M₃).filter (fun m=>m.Coprime B),M m
  ∃ w:ℕ→ ℤ→ ℝ,
   (∀ p∈P,(∀ n,0≤ w p n)∧(∀ n,n ∉ T→ w p n=0)∧(∀ n,w p n≤((R:ℝ)* Λ)^2) ∧
    |(∑ n∈T,w p n) - ((G_W:ℝ) / W)*(2*(y:ℝ)+1)*Q1| ≤
     (W:ℝ)*(∑ d∈D,|lam d|)^2) ∧
   (∀ q∈(Ioc x y).filter Nat.Prime,
    |(∑ p∈P,∑ i,w p ((q:ℤ) - (h i:ℤ)*p)) -
     ((G_W:ℝ) / W.totient)*P.card* ∑ i₀,Q2 i₀| ≤
     (r:ℝ)*W* Λ^2* √((2*(x:ℝ) / W.totient) *
      exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / s)*E_BV))
section Helpers
private lemma exp_neg_two_mul_le_one_sub {t:ℝ} (ht0:0≤ t) (ht1:t≤1 / 2) :
    exp (-2*t)≤1 - t:=by
  have h1:1+2*t≤ exp (2*t):=by linarith [add_one_le_exp (2*t)]
  have h2:1≤(1 - t)*(1+2*t):=by nlinarith
  have h3:1≤(1 - t)*exp (2*t):=h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  calc exp (-2*t)=(exp (2*t))⁻¹:=by rw [← exp_neg]; congr 1; ring
    _≤1 - t:=by
        rw [inv_le_iff_one_le_mul₀' (exp_pos _)]
        linarith
private lemma prod_one_sub_inv_Icc (N:ℕ) (hN:1≤ N) :
  ∏ k∈Icc 2 N,(1 - (1:ℝ) / (k:ℝ))=1 / (N:ℝ):=by
 induction N with
 | zero=>omega
 | succ m ih =>
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · have hm1:1≤ m:=by omega
    have hmem:m+1 ∉ Icc 2 m:=by simp
    have hIcc:Icc 2 (m+1)=insert (m+1) (Icc 2 m):=by
     ext k; simp only [mem_Icc,mem_insert]; omega
    rw [hIcc,prod_insert hmem,ih hm1]
    have hm_pos:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
    have hm1_pos:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
    push_cast
    field_simp [hm_pos.ne',hm1_pos.ne']
    ring
private lemma prod_subset_le_of_one_le {S T:Finset ℕ} (hsub:S ⊆ T)
  (h1:∀ p∈T,1≤ p) :
  ∏ p∈S,(p:ℝ)≤ ∏ p∈T,(p:ℝ):=by
 have hdvd:(∏ p∈S,p)∣(∏ p∈T,p):=prod_dvd_prod_of_subset S T id hsub
 have hpos:0< ∏ p∈T,p:=prod_pos fun p hp=>Nat.lt_of_lt_of_le Nat.zero_lt_one (h1 p hp)
 have hnat:∏ p∈S,p≤ ∏ p∈T,p:=Nat.le_of_dvd hpos hdvd
 rw [← Nat.cast_prod,← Nat.cast_prod]
 exact_mod_cast hnat
private lemma totient_div_ge_inv_of_le {W D₀:ℕ} (hW:1≤ W) (hD:1≤ D₀)
    (hW_le:∀ s∈W.primeFactors,s≤ D₀) :
    1 / (D₀:ℝ)≤(W.totient:ℝ) / (W:ℝ):=by
  have hW_pos:(0:ℝ)<(W:ℝ):=by exact_mod_cast hW
  have htot_eq:(W.totient:ℝ) / (W:ℝ)= ∏ p∈W.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=by
    have hcast:((W.totient:ℕ):ℝ)=(W:ℝ)* ∏ p∈W.primeFactors,(1 - (p:ℝ)⁻¹):=by
      have hrat:=Nat.totient_eq_mul_prod_factors W
      have hq:=congrArg (fun q:ℚ=>(q:ℝ)) hrat
      push_cast at hq
      simpa [one_div] using hq
    rw [hcast,mul_div_cancel_left₀ _ hW_pos.ne']
    apply prod_congr rfl; intro p _; rw [one_div]
  rw [htot_eq,← prod_one_sub_inv_Icc D₀ hD]
  have hsub:W.primeFactors ⊆ Icc 2 D₀:=fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,hW_le p hp⟩
  have hsplit:=prod_sdiff hsub (f:=fun k:ℕ=>1 - (1:ℝ) / (k:ℝ))
  rw [← hsplit]
  have hle1:∏ x∈Icc 2 D₀ \ W.primeFactors,(1 - (1:ℝ) / (x:ℝ))≤1:=by
    apply prod_le_one
    · intro k hk
      have hk2:(2:ℝ)≤(k:ℝ):=by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hk).1).1
      have:(1:ℝ) / (k:ℝ)≤1:=by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro k hk
      have hk_pos:(0:ℝ)<(k:ℝ):=by exact_mod_cast (by have:=(mem_Icc.mp (mem_sdiff.mp hk).1).1; omega:0< k)
      have:(0:ℝ)≤(1:ℝ) / (k:ℝ):=by positivity
      linarith
  have hnn:0≤ ∏ p∈W.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=by
    apply prod_nonneg; intro p hp
    have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have:(1:ℝ) / (p:ℝ)≤1:=by rw [div_le_one (by linarith)]; linarith
    linarith
  calc (∏ x∈Icc 2 D₀ \ W.primeFactors,(1 - (1:ℝ) / (x:ℝ))) *
          ∏ p∈W.primeFactors,(1 - (1:ℝ) / (p:ℝ))
      ≤ 1* ∏ p∈W.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=mul_le_mul_of_nonneg_right hle1 hnn
    _= ∏ p∈W.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=one_mul _
private lemma prod_primes_squarefree_and_props {S:Finset ℕ} (hS:∀ p∈S,p.Prime) :
  Squarefree (∏ p∈S,p)∧(∏ p∈S,p).primeFactors=S:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert p s hps ih =>
  have hpp:=hS p (mem_insert_self p s)
  have hs:=ih (fun q hq=>hS q (mem_insert_of_mem hq))
  have hcop:p.Coprime (∏ q∈s,q):=by
   rw [Nat.coprime_prod_right_iff]
   intro q hqs
   exact (Nat.coprime_primes hpp (hS q (mem_insert_of_mem hqs))).mpr (fun heq=>hps (heq ▸ hqs))
  rw [prod_insert hps]
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop,hpp.squarefree,hs.1⟩,?_⟩
  rw [Nat.primeFactors_mul hpp.ne_zero hs.1.ne_zero,hpp.primeFactors,hs.2]
  simp
private lemma sum_log_div_pred_K_le {W B D₀:ℕ} {U:ℝ}
    (hH1_2:∀ A B:ℕ,2≤ A→ A≤ B →
      ∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p ≤
        log (log B) - log (log A)+5)
    (hD2:2≤ D₀) (hU10:10≤ U) (hlogD_le:log (D₀:ℝ)≤ U)
    (hW_sqf:Squarefree W) (hW_le:∀ s∈W.primeFactors,s≤ D₀)
    (hB:B=1 ∨ B.Prime) :
    1+ ∑ p∈(W*B).primeFactors,log (p:ℝ) / ((p:ℝ) - 1)≤4*U^2+2:=by
  have hB0:B ≠ 0:=by rcases hB with rfl | hBp; exact one_ne_zero; exact hBp.ne_zero
  have hpf_sub:(W*B).primeFactors ⊆ Nat.primesLE D₀ ∪ B.primeFactors:=by
    intro p hp
    rw [Nat.primeFactors_mul hW_sqf.ne_zero hB0,mem_union] at hp
    rw [mem_union]
    rcases hp with hW | hBp
    · left; exact Nat.mem_primesLE.mpr ⟨hW_le p hW,Nat.prime_of_mem_primeFactors hW⟩
    · right; exact hBp
  have hterm_nn:∀ p:ℕ,p.Prime→0≤ log (p:ℝ) / ((p:ℝ) - 1):=by
    intro p hp
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  have hsum_le:∑ p∈(W*B).primeFactors,log (p:ℝ) / ((p:ℝ) - 1) ≤
      (∑ p∈Nat.primesLE D₀,log (p:ℝ) / ((p:ℝ) - 1)) +
        ∑ p∈B.primeFactors,log (p:ℝ) / ((p:ℝ) - 1):=by
    have h1:∑ p∈(W*B).primeFactors,log (p:ℝ) / ((p:ℝ) - 1) ≤
        ∑ p∈Nat.primesLE D₀ ∪ B.primeFactors,log (p:ℝ) / ((p:ℝ) - 1) :=
      sum_le_sum_of_subset_of_nonneg hpf_sub fun p hp _=>by
        rw [mem_union] at hp
        rcases hp with h1 | h2
        · exact hterm_nn p (Nat.mem_primesLE.mp h1).2
        · exact hterm_nn p (Nat.prime_of_mem_primeFactors h2)
    have h2:=sum_union_inter (s₁:=Nat.primesLE D₀) (s₂:=B.primeFactors)
      (f:=fun p:ℕ=>log (p:ℝ) / ((p:ℝ) - 1))
    have h3:0≤ ∑ p∈Nat.primesLE D₀ ∩ B.primeFactors,log (p:ℝ) / ((p:ℝ) - 1) :=
      sum_nonneg fun p hp=>hterm_nn p (Nat.mem_primesLE.mp (mem_inter.mp hp).1).2
    linarith
  have hB_term:∑ p∈B.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)≤1:=by
    rcases hB with rfl | hBp
    · simp
    · rw [hBp.primeFactors,sum_singleton]
      have hB2:(2:ℝ)≤ B:=by exact_mod_cast hBp.two_le
      rw [div_le_one (by linarith)]
      exact log_le_sub_one_of_pos (by linarith)
  have hD_term:∑ p∈Nat.primesLE D₀,log (p:ℝ) / ((p:ℝ) - 1)≤2*U*(U+7):=by
    have hpt:∀ p∈Nat.primesLE D₀,log (p:ℝ) / ((p:ℝ) - 1)≤2*U*((1:ℝ) / (p:ℝ)):=by
      intro p hp
      have hpp:=(Nat.mem_primesLE.mp hp).2
      have hp_le:=(Nat.mem_primesLE.mp hp).1
      have hp2:(2:ℝ)≤ p:=by exact_mod_cast hpp.two_le
      have hlogp:log (p:ℝ)≤ U:=(log_le_log (by linarith) (by exact_mod_cast hp_le)).trans hlogD_le
      have h1:log (p:ℝ) / ((p:ℝ) - 1)≤ U / ((p:ℝ) - 1) :=
        div_le_div_of_nonneg_right hlogp (by linarith)
      have h2:U / ((p:ℝ) - 1)≤2*U*((1:ℝ) / (p:ℝ)):=by
        rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans h2
    have hprimes2:Nat.primesLE 2= {2}:=by
      ext p; simp only [Nat.mem_primesLE,mem_singleton]
      constructor
      · rintro ⟨hle,hpp⟩; have:=hpp.two_le; omega
      · rintro rfl; exact ⟨le_rfl,Nat.prime_two⟩
    have hsplit:∑ p∈Nat.primesLE D₀,(1:ℝ) / (p:ℝ) =
        (1:ℝ) / 2+ ∑ p∈Nat.primesLE D₀ \ Nat.primesLE 2,(1:ℝ) / (p:ℝ):=by
      have hsub:Nat.primesLE 2 ⊆ Nat.primesLE D₀:=fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hD2,(Nat.mem_primesLE.mp hp).2⟩
      rw [← sum_sdiff hsub,hprimes2,sum_singleton,add_comm]
      norm_num
    have hmert:=hH1_2 2 D₀ le_rfl hD2
    have hloglog2:-(1:ℝ)≤ log (log (2:ℝ)):=by
      have h1:(1 / 2:ℝ)≤ log 2:=by linarith [Real.log_two_gt_d9]
      have h2:exp (-1:ℝ)≤1 / 2:=by
        have h3:(2:ℝ)≤ exp 1:=by linarith [add_one_le_exp (1:ℝ)]
        rw [exp_neg,inv_le_comm₀ (exp_pos 1) (by norm_num)]
        norm_num; exact h3
      rw [← exp_le_exp,exp_log (by linarith)]
      linarith
    have hloglogD:log (log (D₀:ℝ))≤ U:=by
      have hlogD_pos:0< log (D₀:ℝ):=log_pos (by exact_mod_cast (by omega:1< D₀))
      calc log (log (D₀:ℝ))≤ log (D₀:ℝ) - 1:=log_le_sub_one_of_pos hlogD_pos
        _≤ U:=by linarith
    have hinv_le:∑ p∈Nat.primesLE D₀,(1:ℝ) / (p:ℝ)≤ U+7:=by
      rw [hsplit]; norm_num at hmert ⊢; linarith
    calc ∑ p∈Nat.primesLE D₀,log (p:ℝ) / ((p:ℝ) - 1)
        ≤ ∑ p∈Nat.primesLE D₀,2*U*((1:ℝ) / (p:ℝ)):=sum_le_sum hpt
      _=2*U* ∑ p∈Nat.primesLE D₀,(1:ℝ) / (p:ℝ):=(mul_sum _ _ _).symm
      _≤2*U*(U+7):=mul_le_mul_of_nonneg_left hinv_le (by linarith)
  nlinarith
private lemma G_W_div_W_ge {r W D₀:ℕ} {U:ℝ}
    (hH1_1:∀ N:ℕ,∏ p∈Nat.primesLE N,(p:ℝ)≤4^N)
    (hH1_2:∀ A B:ℕ,2≤ A→ A≤ B →
      ∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p ≤
        log (log B) - log (log A)+5)
    (hr16:16≤ r) (h2r2:2*r^2≤ D₀) (hlogD_le:log (D₀:ℝ)≤ U)
    (hW_sqf:Squarefree W) (hW_le:∀ s∈W.primeFactors,s≤ D₀)
    (h:Fin r→ ℕ) (hh:∀ i,(h i).Prime∧ r< h i∧ h i≤2*r^2) :
    let G_W:=∏ s∈W.primeFactors,(s - (univ.image (fun i=>(h i:ZMod s))).card)
    exp (-3*(r:ℝ)^2 - 2*(r:ℝ)*(U+5))≤(G_W:ℝ) / (W:ℝ):=by
  intro G_W
  have hW_eq:W= ∏ s∈W.primeFactors,s:=by
    have h1:=Nat.prod_factorization_pow_eq_self hW_sqf.ne_zero
    rw [Finsupp.prod,Nat.support_factorization] at h1
    conv_lhs=>rw [← h1]
    apply prod_congr rfl; intro s hs
    have hsp:=Nat.prime_of_mem_primeFactors hs
    have hle1:W.factorization s≤1:=by
      by_contra hgt
      have h2:s^2∣ W:=(hsp.pow_dvd_iff_le_factorization hW_sqf.ne_zero).mpr (by omega)
      exact hsp.not_isUnit (hW_sqf s (by rwa [sq] at h2))
    have hge1:1≤ W.factorization s:=(hsp.dvd_iff_one_le_factorization hW_sqf.ne_zero).mp (Nat.dvd_of_mem_primeFactors hs)
    rw [show W.factorization s=1 by omega,pow_one]
  have hfrac_eq:(G_W:ℝ) / (W:ℝ) =
      ∏ s∈W.primeFactors,((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
    dsimp only [G_W]
    conv_lhs=>arg 2; rw [hW_eq]
    rw [Nat.cast_prod,Nat.cast_prod,prod_div_distrib]
  rw [hfrac_eq]
  set S_small:=W.primeFactors.filter (fun s=>s≤2*r^2)
  set S_big:=W.primeFactors.filter (fun s=>¬ s≤2*r^2)
  rw [← prod_filter_mul_prod_filter_not W.primeFactors (fun s=>s≤2*r^2)]
  have hlt_s:∀ s∈W.primeFactors,(univ.image (fun i=>(h i:ZMod s))).card< s:=by
    intro s hs
    have hsp:=Nat.prime_of_mem_primeFactors hs
    have:NeZero s:=⟨hsp.ne_zero⟩
    by_cases hsr:s≤ r
    · have h0_not:(0:ZMod s) ∉ univ.image (fun i=>(h i:ZMod s)):=by
        rw [mem_image]; rintro ⟨i,_,hi0⟩
        have hsdvd:s∣ h i:=(ZMod.natCast_eq_zero_iff (h i) s).mp hi0
        have:=((hh i).1.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
        have:=(hh i).2.1
        omega
      have hsub:univ.image (fun i=>(h i:ZMod s)) ⊆ (univ:Finset (ZMod s)).erase 0 :=
        fun x hx=>mem_erase.mpr ⟨fun h0=>h0_not (h0 ▸ hx),mem_univ x⟩
      have hle:=card_le_card hsub
      rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card s] at hle
      have:=hsp.pos; omega
    · have hle:(univ.image (fun i=>(h i:ZMod s))).card≤ r:=by
        calc _≤(univ:Finset (Fin r)).card:=card_image_le
          _=r:=by simp
      omega
  have hsmall_ge:exp (-3*(r:ℝ)^2) ≤
      ∏ s∈S_small,((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
    have h1:∏ s∈S_small,(1:ℝ) / (s:ℝ) ≤
        ∏ s∈S_small,((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
      apply prod_le_prod (fun _ _=>by positivity)
      intro s hs
      have hge1:1≤ s - (univ.image (fun i=>(h i:ZMod s))).card:=by
        have:=hlt_s s (mem_filter.mp hs).1; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hge1) (Nat.cast_nonneg s)
    have hS_sub:S_small ⊆ Nat.primesLE (2*r^2):=fun s hs =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp hs).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1⟩
    have hprod_le:∏ s∈S_small,(s:ℝ)≤(4:ℝ)^(2*r^2):=by
      have hle1:∏ s∈S_small,(s:ℝ)≤ ∏ s∈Nat.primesLE (2*r^2),(s:ℝ) :=
        prod_subset_le_of_one_le hS_sub fun s hs=>(Nat.mem_primesLE.mp hs).2.one_lt.le
      exact hle1.trans (hH1_1 (2*r^2))
    have hprod_pos:0< ∏ s∈S_small,(s:ℝ):=prod_pos fun s hs=>by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1).pos
    have h4_le_exp:(4:ℝ)^(2*r^2)≤ exp (3*(r:ℝ)^2):=by
      have hlog4:log (4:ℝ)≤3 / 2:=by
        have h4:(4:ℝ)=2^(2:ℕ):=by norm_num
        rw [h4,log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      calc (4:ℝ)^(2*r^2)=exp (((2*r^2:ℕ):ℝ)*log 4):=by
            rw [← rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<4),mul_comm]
        _≤ exp (3*(r:ℝ)^2):=by
            apply exp_le_exp.mpr; push_cast; nlinarith [sq_nonneg (r:ℝ)]
    have hinv_ge:exp (-3*(r:ℝ)^2)≤ ∏ s∈S_small,(1:ℝ) / (s:ℝ):=by
      rw [prod_div_distrib,prod_const_one,show -3*(r:ℝ)^2= -(3*(r:ℝ)^2) by ring,exp_neg,
        one_div,inv_le_inv₀ (exp_pos _) hprod_pos]
      exact hprod_le.trans h4_le_exp
    exact hinv_ge.trans h1
  have hbig_ge:exp (-2*(r:ℝ)*(U+5)) ≤
      ∏ s∈S_big,((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
    have hpt:∀ s∈S_big,exp (-2*((r:ℝ) / (s:ℝ))) ≤
        ((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
      intro s hs
      have hsp:=Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
      have hs_gt:2*r^2< s:=by have:=(mem_filter.mp hs).2; omega
      have hs_pos:(0:ℝ)<(s:ℝ):=by exact_mod_cast hsp.pos
      have hω_le:(univ.image (fun i=>(h i:ZMod s))).card≤ r:=by
        calc _≤(univ:Finset (Fin r)).card:=card_image_le
          _=r:=by simp
      have hsub_ge:1 - (r:ℝ) / (s:ℝ) ≤
          ((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ):=by
        have hlt:=hlt_s s (mem_filter.mp hs).1
        rw [Nat.cast_sub hlt.le,sub_div,div_self hs_pos.ne']
        have:((univ.image (fun i=>(h i:ZMod s))).card:ℝ) / (s:ℝ)≤(r:ℝ) / (s:ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hω_le) hs_pos.le
        linarith
      have hle_half:(r:ℝ) / (s:ℝ)≤1 / 2:=by
        rw [div_le_iff₀ hs_pos]
        have hs_r:2*(r:ℝ)^2≤(s:ℝ):=by exact_mod_cast hs_gt.le
        have hr_r:(16:ℝ)≤(r:ℝ):=by exact_mod_cast hr16
        nlinarith
      exact (exp_neg_two_mul_le_one_sub (by positivity) hle_half).trans hsub_ge
    have hS_sub:S_big ⊆ Nat.primesLE D₀ \ Nat.primesLE (2*r^2):=by
      intro s hs
      have hsp:=Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
      have hs_le:=hW_le s (mem_filter.mp hs).1
      have hs_gt:2*r^2< s:=by have:=(mem_filter.mp hs).2; omega
      rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
      exact ⟨⟨hs_le,hsp⟩,fun h=>by omega⟩
    have hmert:=hH1_2 (2*r^2) D₀ (by nlinarith) h2r2
    have hloglog2r2:0≤ log (log ((2*r^2:ℕ):ℝ)):=by
      apply log_nonneg
      rw [le_log_iff_exp_le (by positivity)]
      have h1:exp 1≤3:=by linarith [Real.exp_one_lt_d9]
      have h2:(3:ℝ)≤((2*r^2:ℕ):ℝ):=by exact_mod_cast (by nlinarith:3≤2*r^2)
      linarith
    have hloglogD:log (log (D₀:ℝ))≤ U:=by
      have hD_gt1:1< D₀:=by nlinarith
      have hlogD_pos:0< log (D₀:ℝ):=log_pos (by exact_mod_cast hD_gt1)
      calc log (log (D₀:ℝ))≤ log (D₀:ℝ) - 1:=log_le_sub_one_of_pos hlogD_pos
        _≤ U:=by linarith
    have hsum_le:∑ s∈S_big,(1:ℝ) / (s:ℝ)≤ U+5:=by
      have h1:∑ s∈S_big,(1:ℝ) / (s:ℝ)≤ ∑ s∈Nat.primesLE D₀ \ Nat.primesLE (2*r^2),(1:ℝ) / (s:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _=>by positivity
      linarith
    have hexp_eq:∏ s∈S_big,exp (-2*((r:ℝ) / (s:ℝ))) =
        exp (-2*(r:ℝ)* ∑ s∈S_big,(1:ℝ) / (s:ℝ)):=by
      rw [← exp_sum,mul_sum]
      congr 1; apply sum_congr rfl; intro s _; ring
    calc exp (-2*(r:ℝ)*(U+5))
        ≤ exp (-2*(r:ℝ)* ∑ s∈S_big,(1:ℝ) / (s:ℝ)):=by
            apply exp_le_exp.mpr; nlinarith [Nat.cast_nonneg (α:=ℝ) r]
      _= ∏ s∈S_big,exp (-2*((r:ℝ) / (s:ℝ))):=hexp_eq.symm
      _≤ ∏ s∈S_big,((s - (univ.image (fun i=>(h i:ZMod s))).card:ℕ):ℝ) / (s:ℝ) :=
            prod_le_prod (fun _ _=>(exp_pos _).le) hpt
  calc exp (-3*(r:ℝ)^2 - 2*(r:ℝ)*(U+5))
      = exp (-3*(r:ℝ)^2)*exp (-2*(r:ℝ)*(U+5)):=by rw [← exp_add]; congr 1; ring
    _≤ _:=mul_le_mul hsmall_ge hbig_ge (exp_pos _).le
          (prod_nonneg fun _ _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
private lemma lam_and_D_bounds {r K D₀ R:ℕ} {α_s L U:ℝ} {g:ℝ→ ℝ}
    (hH1_2:∀ A B:ℕ,2≤ A→ A≤ B →
      ∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p ≤
        log (log B) - log (log A)+5)
    (hH1_3:∀ (K D₀:ℕ) (α_s M:ℝ) (h:ℝ→ ℝ),
      2≤ D₀→0< α_s→0< M→(∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) →
      Measurable h→(∀ u,0≤ h u∧ h u≤1)→ AntitoneOn h (Set.Ici 0) →
      (∀ u,u<0 ∨ M≤ u→ h u=0) →
      let U_s:=(Icc 1 ⌊exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K)
      let E₀:=1+ ∑ p∈K.primeFactors,log p / ((p:ℝ) - 1)
      ((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u) - 2 ≤
        ∑ n∈U_s,h (log n / α_s) / n.totient ∧
      ∑ n∈U_s,h (log n / α_s) / n.totient ≤
        (1+2 / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u)+2*(E₀+2) ∧
      ∀ k:ℕ,1≤ k →
        ∑ n∈U_s,(log n / α_s)^k*h (log n / α_s) / n.totient ≤
          (1+2*((k+1:ℕ):ℝ) / D₀)*((K.totient:ℝ) / K)* α_s *
            (∫ u:ℝ,u^k*h u)+2*M^k*(E₀+2))
    (hr16:16≤ r) (hD6:6≤ D₀) (hD_le_R:D₀≤ R)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (hα:0< α_s) (hR_eq:R= ⌊exp ((r:ℝ)* α_s)⌋₊)
    (hrα_eq:(r:ℝ)* α_s=L / 10)
    (hU10:10≤ U) (hL_eq:log L=U) (hL1000:1000≤ L)
    (hE0_le:1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)≤4*U^2+2)
    (hU2_le:8*U^2+8≤ L / 2)
    (hg01:∀ u,0≤ g u∧ g u≤1) :
    let D:=(Fintype.piFinset (fun _:Fin r=>Icc 1 R)).filter
      (fun d=>Squarefree (∏ i,d i)∧(∏ i,d i).Coprime K∧ ∏ i,d i≤ R)
    let y:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i,g (log (d i) / α_s)
    let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
      (ArithmeticFunction.moebius (∏ i,d i):ℝ)*(∏ i,d i:ℕ) *
        ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / (∏ i,w i).totient
    (∀ d∈D,|lam d| ≤ exp (2*(U+5)+(r:ℝ)*U)) ∧
    ∑ d∈D,|lam d| ≤ (R:ℝ)*exp (2*(U+5)+2*(r:ℝ)*U):=by
  intro D y lam
  set S_sqf:=(Icc 1 R).filter (fun n=>Squarefree n∧ n.Coprime K)
  have hS_sqf_le_L:∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ)≤ L:=by
    let M1:ℝ:=(r:ℝ)+1
    let h1:ℝ→ ℝ:=Set.indicator (Set.Ico (0:ℝ) M1) (fun _=>(1:ℝ))
    have hM1_pos:0< M1:=by positivity
    have hh1_meas:Measurable h1:=measurable_const.indicator measurableSet_Ico
    have hh1_01:∀ u,0≤ h1 u∧ h1 u≤1:=fun u=>by
      dsimp only [h1,Set.indicator]; split_ifs <;> norm_num
    have hh1_anti:AntitoneOn h1 (Set.Ici 0):=by
      intro a ha b hb hab
      dsimp only [h1,Set.indicator,Set.mem_Ico]
      by_cases hbM:b< M1
      · rw [if_pos ⟨hb,hbM⟩,if_pos ⟨ha,hab.trans_lt hbM⟩]
      · rw [if_neg (fun h=>hbM h.2)]; split_ifs <;> norm_num
    have hh1_supp:∀ u,u<0 ∨ M1≤ u→ h1 u=0:=fun u hu=>by
      dsimp only [h1,Set.indicator,Set.mem_Ico]
      rw [if_neg]; rintro ⟨h0,hM⟩; rcases hu with h | h <;> linarith
    have hint1:∫ u:ℝ,h1 u=M1:=by
      dsimp only [h1]
      rw [MeasureTheory.integral_indicator measurableSet_Ico,MeasureTheory.setIntegral_const,
        smul_eq_mul,mul_one,Real.volume_real_Ico_of_le hM1_pos.le,sub_zero]
    have hbd:=(hH1_3 K D₀ α_s M1 h1 (by omega) hα hM1_pos hK_primes hh1_meas hh1_01 hh1_anti hh1_supp).2.1
    rw [hint1] at hbd
    have hR_le_M1:R≤ ⌊exp (M1* α_s)⌋₊:=by
      rw [hR_eq]; apply Nat.floor_mono; apply exp_le_exp.mpr
      dsimp only [M1]; nlinarith
    have hsub:S_sqf ⊆ (Icc 1 ⌊exp (M1* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K):=by
      intro n hn
      rw [mem_filter,mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1,hn.1.2.trans hR_le_M1⟩,hn.2⟩
    have hsum_le:∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ) ≤
        ∑ n∈(Icc 1 ⌊exp (M1* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K),
          h1 (log n / α_s) / n.totient:=by
      have hterm:∀ n∈S_sqf,(1:ℝ) / (n.totient:ℝ)=h1 (log n / α_s) / n.totient:=by
        intro n hn
        have hnI:=mem_Icc.mp (mem_filter.mp hn).1
        have hnn:0≤ log (n:ℝ) / α_s:=div_nonneg (log_nonneg (by exact_mod_cast hnI.1)) hα.le
        have hlt:log (n:ℝ) / α_s< M1:=by
          have hn_le:(n:ℝ)≤ exp ((r:ℝ)* α_s):=by
            have h1:(n:ℝ)≤(R:ℝ):=by exact_mod_cast hnI.2
            rw [hR_eq] at h1
            exact h1.trans (Nat.floor_le (exp_nonneg _))
          have hlog_le:log (n:ℝ) / α_s≤(r:ℝ):=by
            rw [div_le_iff₀ hα]
            exact (log_le_iff_le_exp (by exact_mod_cast hnI.1)).mpr hn_le
          dsimp only [M1]; linarith
        dsimp only [h1,Set.indicator,Set.mem_Ico]
        rw [if_pos ⟨hnn,hlt⟩]
      rw [sum_congr rfl hterm]
      exact sum_le_sum_of_subset_of_nonneg hsub fun n _ _=>div_nonneg (hh1_01 _).1 (Nat.cast_nonneg _)
    have hKfrac_le1:(K.totient:ℝ) / (K:ℝ)≤1:=by
      by_cases hK0:K=0
      · simp [hK0]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hK0)]
        exact_mod_cast Nat.totient_le K
    have hD_le:1+2 / (D₀:ℝ)≤2:=by
      have:(2:ℝ) / (D₀:ℝ)≤1:=by
        rw [div_le_one (by exact_mod_cast (by omega:0< D₀))]
        exact_mod_cast (by omega:2≤ D₀)
      linarith
    have hM1α:α_s*M1≤ L / 5:=by
      have hr1:(1:ℝ)≤(r:ℝ):=by exact_mod_cast (by omega:1≤ r)
      have hα_le:α_s≤ L / 10:=by
        have h1:α_s≤(r:ℝ)* α_s:=le_mul_of_one_le_left hα.le hr1
        linarith
      dsimp only [M1]; nlinarith
    have hmain_le:(1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s*M1≤ L / 2:=by
      have h1:((K.totient:ℝ) / (K:ℝ))*(α_s*M1)≤1*(L / 5) :=
        mul_le_mul hKfrac_le1 hM1α (by positivity) (by positivity)
      rw [one_mul] at h1
      have h2:(1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*M1))≤2*(L / 5) :=
        mul_le_mul hD_le h1 (by positivity) (by positivity)
      linarith [show (1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s*M1 =
        (1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*M1)) by ring]
    linarith
  have hS_sqf_pow:(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r≤ exp ((r:ℝ)*U):=by
    have hL_eq_exp:L=exp U:=by rw [← hL_eq,exp_log (by linarith)]
    calc (∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r
        ≤ L^r:=pow_le_pow_left₀ (sum_nonneg fun _ _=>by positivity) hS_sqf_le_L r
      _=(exp U)^r:=by rw [hL_eq_exp]
      _=exp ((r:ℝ)*U):=(exp_nat_mul U r).symm
  have htot_prod:∀ {f:Fin r→ ℕ},(∀ i,1≤ f i)→ Squarefree (∏ i,f i) →
      (∏ i,f i).totient= ∏ i,(f i).totient:=by
    intro f _ hsq
    have hcop:∀ i j:Fin r,i ≠ j→(f i).Coprime (f j):=by
      intro i j hij
      have hdvd:f i*f j∣ ∏ k,f k:=by
        rw [← prod_pair hij]; exact prod_dvd_prod_of_subset _ _ f (subset_univ _)
      exact (Nat.squarefree_mul_iff.mp (hsq.squarefree_of_dvd hdvd)).1
    have haux:∀ s:Finset (Fin r),(∏ i∈s,f i).totient= ∏ i∈s,(f i).totient:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert i s hi ih =>
        rw [prod_insert hi,prod_insert hi,Nat.totient_mul
          (Nat.coprime_prod_right_iff.mpr fun j hj=>hcop i j (fun heq=>hi (heq ▸ hj))),ih]
    exact haux univ
  have hlam_bd:∀ d∈D,|lam d| ≤ exp (2*(U+5)+(r:ℝ)*U):=by
    intro d hd
    have hdf:=mem_filter.mp hd
    have hd_pos:∀ i,1≤ d i:=fun i=>(mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
    have hd_sqf:Squarefree (∏ i,d i):=hdf.2.1
    have hd_cop:(∏ i,d i).Coprime K:=hdf.2.2.1
    have hd_le:∏ i,d i≤ R:=hdf.2.2.2
    have hμ_le:|(ArithmeticFunction.moebius (∏ i,d i):ℝ)| ≤ 1:=by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
      push_cast
      rw [abs_pow,abs_neg,abs_one,one_pow]
    have hsum_nn:0≤ ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ) :=
      sum_nonneg fun w _=>div_nonneg (prod_nonneg fun _ _=>(hg01 _).1) (Nat.cast_nonneg _)
    have hratio:((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ)≤ exp (2*(U+5)):=by
      let m:=∏ i,d i
      have hm_pos:0< m:=prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)
      have hm_eq:(m:ℝ) / (m.totient:ℝ)= ∏ p∈m.primeFactors,((p:ℝ) / ((p:ℝ) - 1)):=by
        have hq:=congrArg (fun q:ℚ=>(q:ℝ)) (Nat.totient_eq_mul_prod_factors m)
        push_cast at hq
        have hprod_ne:∏ p∈m.primeFactors,(1 - (p:ℝ)⁻¹) ≠ 0 :=
          prod_ne_zero_iff.mpr fun p hp=>by
            have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have:(p:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith)
            linarith
        have htot_pos:(0:ℝ)<(m.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hm_pos
        have hm_rpos:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm_pos
        rw [hq,div_mul_eq_div_div,div_self hm_rpos.ne',one_div,← prod_inv_distrib]
        apply prod_congr rfl; intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        field_simp [show (p:ℝ) ≠ 0 by linarith,show (p:ℝ) - 1 ≠ 0 by linarith]
      rw [hm_eq]
      have hpf_sub:m.primeFactors ⊆ Nat.primesLE R \ Nat.primesLE D₀:=by
        intro p hp
        have hpp:=Nat.prime_of_mem_primeFactors hp
        have hpdvd:=Nat.dvd_of_mem_primeFactors hp
        have hp_le:p≤ R:=(Nat.le_of_dvd hm_pos hpdvd).trans hd_le
        have hp_gt:D₀< p:=by
          by_contra hle
          have:=Nat.dvd_gcd hpdvd (hK_primes p hpp (by omega))
          rw [hd_cop.gcd_eq_one] at this; exact hpp.not_dvd_one this
        rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
        exact ⟨⟨hp_le,hpp⟩,fun h=>by omega⟩
      have hpt_exp:∀ p∈m.primeFactors,(p:ℝ) / ((p:ℝ) - 1)≤ exp (2*((1:ℝ) / (p:ℝ))):=by
        intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have h1:(p:ℝ) / ((p:ℝ) - 1)≤1+2*((1:ℝ) / (p:ℝ)):=by
          rw [div_le_iff₀ (by linarith)]
          have h2:(1+2*((1:ℝ) / (p:ℝ)))*((p:ℝ) - 1)=(p:ℝ)+1 - 2 / (p:ℝ):=by
            field_simp [show (p:ℝ) ≠ 0 by linarith]; ring
          have h3:2 / (p:ℝ)≤1:=by rw [div_le_one (by linarith)]; linarith
          linarith
        exact h1.trans (by linarith [add_one_le_exp (2*((1:ℝ) / (p:ℝ)))])
      have hmert:=hH1_2 D₀ R (by omega) hD_le_R
      have hloglogR:log (log (R:ℝ))≤ U:=by
        have hR_le_exp:(R:ℝ)≤ exp (L / 10):=by
          rw [hR_eq,hrα_eq]; exact Nat.floor_le (exp_nonneg _)
        have hlogR_le:log (R:ℝ)≤ L:=by
          have hR_pos:(0:ℝ)<(R:ℝ):=by exact_mod_cast (by omega:0< R)
          calc log (R:ℝ)≤ L / 10:=(log_le_iff_le_exp hR_pos).mpr hR_le_exp
            _≤ L:=by linarith
        by_cases hlogR_pos:0< log (R:ℝ)
        · calc log (log (R:ℝ))≤ log L:=log_le_log hlogR_pos hlogR_le
            _=U:=hL_eq
        · have hlogR0:log (log (R:ℝ))≤0:=by
            have:log (R:ℝ)=0:=le_antisymm (not_lt.mp hlogR_pos) (log_nonneg (by exact_mod_cast (by omega:1≤ R)))
            rw [this,log_zero]
          linarith
      have hloglogD:0≤ log (log (D₀:ℝ)):=by
        apply log_nonneg
        rw [le_log_iff_exp_le (by exact_mod_cast (by omega:0< D₀))]
        have h1:exp 1≤3:=by linarith [Real.exp_one_lt_d9]
        have h2:(3:ℝ)≤(D₀:ℝ):=by exact_mod_cast (by omega:3≤ D₀)
        linarith
      have hsum_m:∑ p∈m.primeFactors,(1:ℝ) / (p:ℝ)≤ U+5:=by
        have h1:∑ p∈m.primeFactors,(1:ℝ) / (p:ℝ) ≤
            ∑ p∈Nat.primesLE R \ Nat.primesLE D₀,(1:ℝ) / (p:ℝ) :=
          sum_le_sum_of_subset_of_nonneg hpf_sub fun _ _ _=>by positivity
        linarith
      calc ∏ p∈m.primeFactors,(p:ℝ) / ((p:ℝ) - 1)
          ≤ ∏ p∈m.primeFactors,exp (2*((1:ℝ) / (p:ℝ))):=prod_le_prod (fun p hp=>by
              have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by linarith) (by linarith)) hpt_exp
        _=exp (2* ∑ p∈m.primeFactors,(1:ℝ) / (p:ℝ)):=by rw [← exp_sum,mul_sum]
        _≤ exp (2*(U+5)):=exp_le_exp.mpr (by linarith)
    have hsum_w_le:∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ) ≤
        ((1:ℝ) / ((∏ i,d i).totient:ℝ))*(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r:=by
      have hterm_le:∀ w∈D.filter (fun w=>∀ i,d i∣ w i),
          y w / ((∏ i,w i).totient:ℝ) ≤
            ((1:ℝ) / ((∏ i,d i).totient:ℝ))* ∏ i:Fin r,(1:ℝ) / ((w i / d i).totient:ℝ):=by
        intro w hw
        have hwD:=(mem_filter.mp hw).1
        have hdw:=(mem_filter.mp hw).2
        have hwf:=mem_filter.mp hwD
        have hw_pos:∀ i,1≤ w i:=fun i=>(mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)).1
        have hprod_eq:∏ i,w i=(∏ i,d i)*(∏ i,(w i / d i)):=by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun i _=>(Nat.mul_div_cancel' (hdw i)).symm
        have hsq_split:=Nat.squarefree_mul_iff.mp (hprod_eq ▸ hwf.2.1)
        have htot_w:(∏ i,w i).totient=(∏ i,d i).totient* ∏ i,(w i / d i).totient:=by
          rw [hprod_eq,Nat.totient_mul hsq_split.1,
            htot_prod (fun i=>Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw_pos i)) (hdw i))
              (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i))) hsq_split.2.2]
        have hy_le1:y w≤1:=prod_le_one (fun _ _=>(hg01 _).1) (fun _ _=>(hg01 _).2)
        rw [htot_w,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,prod_const_one,← mul_div_mul_comm,one_mul]
        exact div_le_div_of_nonneg_right hy_le1 (by positivity)
      have hinj:Set.InjOn (fun w:Fin r→ ℕ=>fun i=>w i / d i)
          ((D.filter (fun w=>∀ i,d i∣ w i):Finset (Fin r→ ℕ)):Set (Fin r→ ℕ)):=by
        intro w₁ hw₁ w₂ hw₂ heq
        rw [mem_coe,mem_filter] at hw₁ hw₂
        funext i
        have:=congrFun heq i
        dsimp only at this
        rw [← Nat.mul_div_cancel' (hw₁.2 i),← Nat.mul_div_cancel' (hw₂.2 i),this]
      have hmaps:∀ w∈D.filter (fun w=>∀ i,d i∣ w i),
          (fun i=>w i / d i)∈Fintype.piFinset (fun _:Fin r=>S_sqf):=by
        intro w hw
        have hwf:=mem_filter.mp (mem_filter.mp hw).1
        have hdw:=(mem_filter.mp hw).2
        refine Fintype.mem_piFinset.mpr fun i=>mem_filter.mpr ⟨mem_Icc.mpr ?_,?_,?_⟩
        · have hwI:=mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)
          exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hwI.1) (hdw i))
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)),(Nat.div_le_self _ _).trans hwI.2⟩
        · exact hwf.2.1.squarefree_of_dvd ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
        · exact hwf.2.2.1.coprime_dvd_left ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
      calc ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)
          ≤ ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),
              ((1:ℝ) / ((∏ i,d i).totient:ℝ))* ∏ i:Fin r,(1:ℝ) / ((w i / d i).totient:ℝ) :=
            sum_le_sum hterm_le
        _=((1:ℝ) / ((∏ i,d i).totient:ℝ)) *
              ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),∏ i:Fin r,(1:ℝ) / ((w i / d i).totient:ℝ) :=
            (mul_sum _ _ _).symm
        _=((1:ℝ) / ((∏ i,d i).totient:ℝ)) *
              ∑ t∈(D.filter (fun w=>∀ i,d i∣ w i)).image (fun w i=>w i / d i),
                ∏ i:Fin r,(1:ℝ) / ((t i).totient:ℝ):=by
            rw [sum_image (f:=fun t:Fin r→ ℕ=>∏ i:Fin r,(1:ℝ) / ((t i).totient:ℝ)) hinj]
        _≤((1:ℝ) / ((∏ i,d i).totient:ℝ)) *
              ∑ t∈Fintype.piFinset (fun _:Fin r=>S_sqf),∏ i:Fin r,(1:ℝ) / ((t i).totient:ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _=>prod_nonneg fun _ _=>by positivity)
              (by positivity)
        _=((1:ℝ) / ((∏ i,d i).totient:ℝ))*(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r:=by
            rw [← prod_univ_sum (t:=fun _:Fin r=>S_sqf) (f:=fun _ n=>(1:ℝ) / (n.totient:ℝ)),
              prod_const,card_univ,Fintype.card_fin]
    dsimp only [lam]
    rw [abs_mul,abs_mul,abs_of_nonneg (a:=((∏ i,d i:ℕ):ℝ)) (Nat.cast_nonneg _),abs_of_nonneg hsum_nn]
    have hstep1:|(ArithmeticFunction.moebius (∏ i,d i):ℝ)| * ((∏ i,d i:ℕ):ℝ) *
          (∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)) ≤
        ((∏ i,d i:ℕ):ℝ)*(((1:ℝ) / ((∏ i,d i).totient:ℝ)) *
          (∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r):=by
      have h1:|(ArithmeticFunction.moebius (∏ i,d i):ℝ)| * ((∏ i,d i:ℕ):ℝ)≤((∏ i,d i:ℕ):ℝ):=by
        simpa using mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg (∏ i,d i))
      exact mul_le_mul h1 hsum_w_le hsum_nn (Nat.cast_nonneg _)
    calc _≤(((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ))*(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r:=by
          linarith [show ((∏ i,d i:ℕ):ℝ)*(((1:ℝ) / ((∏ i,d i).totient:ℝ)) *
            (∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r) =
            (((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ))*(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r by ring]
      _≤ exp (2*(U+5))*exp ((r:ℝ)*U) :=
          mul_le_mul hratio hS_sqf_pow (pow_nonneg (sum_nonneg fun _ _=>by positivity) _) (exp_pos _).le
      _=exp (2*(U+5)+(r:ℝ)*U):=(exp_add _ _).symm
  have hD_card_le:(D.card:ℝ)≤(R:ℝ)*exp ((r:ℝ)*U):=by
    have h1:(D.card:ℝ)≤(R:ℝ)* ∑ d∈D,(1:ℝ) / ((∏ i,d i).totient:ℝ):=by
      rw [mul_sum]
      calc (D.card:ℝ)= ∑ _d∈D,(1:ℝ):=by simp
        _≤ ∑ d∈D,(R:ℝ)*((1:ℝ) / ((∏ i,d i).totient:ℝ)):=by
            apply sum_le_sum; intro d hd
            have hdf:=mem_filter.mp hd
            have hd_pos:0< ∏ i,d i:=prod_pos fun i _ =>
              Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
            have htot_pos:(0:ℝ)<((∏ i,d i).totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hd_pos
            have htot_le:((∏ i,d i).totient:ℝ)≤(R:ℝ):=by
              exact_mod_cast (Nat.totient_le _).trans hdf.2.2.2
            rw [mul_one_div,one_le_div htot_pos]; exact htot_le
    have hD_sub:D ⊆ Fintype.piFinset (fun _:Fin r=>S_sqf):=by
      intro d hd
      have hdf:=mem_filter.mp hd
      refine Fintype.mem_piFinset.mpr fun i=>mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hdf.1) i,
        hdf.2.1.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i)),
        hdf.2.2.1.coprime_dvd_left (dvd_prod_of_mem d (mem_univ i))⟩
    have hsum_D_le:∑ d∈D,(1:ℝ) / ((∏ i,d i).totient:ℝ)≤(∑ n∈S_sqf,(1:ℝ) / (n.totient:ℝ))^r:=by
      have hterm:∀ d∈D,(1:ℝ) / ((∏ i,d i).totient:ℝ)= ∏ i:Fin r,(1:ℝ) / ((d i).totient:ℝ):=by
        intro d hd
        have hdf:=mem_filter.mp hd
        rw [htot_prod (fun i=>(mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1) hdf.2.1,
          Nat.cast_prod,prod_div_distrib,prod_const_one]
      rw [sum_congr rfl hterm]
      refine (sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _=>prod_nonneg fun _ _=>by positivity).trans_eq ?_
      rw [← prod_univ_sum (t:=fun _:Fin r=>S_sqf) (f:=fun _ n=>(1:ℝ) / (n.totient:ℝ)),
        prod_const,card_univ,Fintype.card_fin]
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum_D_le.trans hS_sqf_pow) (Nat.cast_nonneg R))
  refine ⟨hlam_bd,?_⟩
  calc ∑ d∈D,|lam d| ≤ ∑ _d∈D,exp (2*(U+5)+(r:ℝ)*U):=sum_le_sum hlam_bd
    _=(D.card:ℝ)*exp (2*(U+5)+(r:ℝ)*U):=by rw [sum_const,nsmul_eq_mul]
    _≤((R:ℝ)*exp ((r:ℝ)*U))*exp (2*(U+5)+(r:ℝ)*U) :=
          mul_le_mul_of_nonneg_right hD_card_le (exp_pos _).le
    _=(R:ℝ)*exp (2*(U+5)+2*(r:ℝ)*U):=by
          rw [mul_assoc,← exp_add]; congr 2; ring
private lemma eventually_scale_s (c c₂ C d₁:ℝ) :
   ∀ᶠ x:ℕ in atTop,
    let X:ℝ:=x
    let L:=log X
    let U:=log L
    let s:=L^(1 / 100:ℝ)
    1000≤ L∧10≤ U∧1≤ log U∧ U≤ s ∧
    10^6≤ s∧100 / c≤ s∧1000 / c₂≤ s∧100*C≤ s∧10000 / d₁≤ s:=by
 let C₀:ℝ:=max (10^6) (max (100 / c) (max (1000 / c₂) (max (100*C) (10000 / d₁))))
 have hL:Tendsto (fun x:ℕ=>log (x:ℝ)) atTop atTop :=
   tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have h1:∀ᶠ x:ℕ in atTop,(1000:ℝ)≤ log (x:ℝ) :=
   hL.eventually (eventually_ge_atTop 1000)
 have h2:∀ᶠ x:ℕ in atTop,(10:ℝ)≤ log (log (x:ℝ)) :=
   (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 10)
 have h3:∀ᶠ x:ℕ in atTop,(1:ℝ)≤ log (log (log (x:ℝ))) :=
   (tendsto_log_atTop.comp (tendsto_log_atTop.comp hL)).eventually (eventually_ge_atTop 1)
 have h4:∀ᶠ x:ℕ in atTop,log (log (x:ℝ))≤(log (x:ℝ))^(1 / 100:ℝ):=by
   have ho:=(isLittleO_log_rpow_atTop (show (0:ℝ)<1 / 100 by norm_num)).bound (show (0:ℝ)<1 by norm_num)
   filter_upwards [hL.eventually ho,h1,h2] with x hbx hx1 hx2
   rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (by linarith),abs_of_nonneg (rpow_nonneg (by linarith) _)] at hbx
   exact hbx
 have h5:∀ᶠ x:ℕ in atTop,C₀≤(log (x:ℝ))^(1 / 100:ℝ) :=
   ((tendsto_rpow_atTop (show (0:ℝ)<1 / 100 by norm_num)).comp hL).eventually (eventually_ge_atTop C₀)
 filter_upwards [h1,h2,h3,h4,h5] with x hx1 hx2 hx3 hx4 hx5
 refine ⟨hx1,hx2,hx3,hx4,?_,?_,?_,?_,?_⟩
 · exact (le_max_left _ _).trans hx5
 · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hx5
 · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx5
 · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx5
 · exact ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx5
private lemma bv_rem_le_main {c₂ C d₁ X L U s A P_card r W:ℝ}
    (hL_eq:L=s^(100:ℕ)) (hU10:10≤ U) (hUs:U≤ s)
    (hs6:10^6≤ s) (hsc₂:1000 / c₂≤ s) (hsC:100*C≤ s) (hsd₁:10000 / d₁≤ s)
    (hc₂:0< c₂) (hd₁:0< d₁) (hX_pos:0< X)
    (hr0:0≤ r) (hr_le:r≤ s^(20:ℕ))
    (hP_ge:(1 / 10:ℝ)*X / L≤ P_card)
    (hA_ge:exp (-4*s^(40:ℕ))≤ A)
    (hBV_fac:(r:ℝ)*W*(exp (2*(U+5)+r*U))^2 *
      √(2*X*exp (18*r^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ)))) ≤
      X* √(2*C)*exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
        9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ))) :
    (r:ℝ)*W*(exp (2*(U+5)+r*U))^2 *
      √(2*X*exp (18*r^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ)))) ≤
    (1 / (4*U^4))*((1 / 2:ℝ)*P_card*(L / 10)*(d₁*(U / 10))*A):=by
  have hs_pos:0< s:=by linarith
  have hs1:1≤ s:=by linarith
  have hpow_mono:∀ {a b:ℕ},a≤ b→ s^a≤ s^b:=fun hab=>pow_le_pow_right₀ hs1 hab
  have hRHS_ge:X*(d₁ / (8000*s^(3:ℕ)))*exp (-4*s^(40:ℕ)) ≤
      (1 / (4*U^4))*((1 / 2:ℝ)*P_card*(L / 10)*(d₁*(U / 10))*A):=by
    have hL_pos:0< L:=by rw [hL_eq]; positivity
    have hP_nn:0≤ P_card:=le_trans (by positivity) hP_ge
    have hPL:X / 100≤ P_card*(L / 10):=by
      have h1:=mul_le_mul_of_nonneg_right hP_ge (show 0≤ L / 10 by positivity)
      have h2:(1 / 10:ℝ)*X / L*(L / 10)=X / 100:=by field_simp [hL_pos.ne']; ring
      linarith
    have hU3_le:U^(3:ℕ)≤ s^(3:ℕ):=pow_le_pow_left₀ (by linarith) hUs 3
    have hfrac_ge:d₁ / (8000*s^(3:ℕ))≤(1 / (4*U^4))*((1 / 2:ℝ)*(d₁*(U / 10))) / 100:=by
      have h1:(1 / (4*U^4))*((1 / 2:ℝ)*(d₁*(U / 10))) / 100=d₁ / (8000*U^(3:ℕ)):=by
        field_simp [show U ≠ 0 by linarith]; ring
      rw [h1]
      exact div_le_div_of_nonneg_left hd₁.le (by positivity) (by nlinarith)
    have h1:(1 / (4*U^4))*((1 / 2:ℝ)*(X / 100)*(d₁*(U / 10))*exp (-4*s^(40:ℕ))) ≤
        (1 / (4*U^4))*((1 / 2:ℝ)*(P_card*(L / 10))*(d₁*(U / 10))*A):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ hA_ge (exp_pos _).le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hPL (by positivity)
    have h2:(1 / (4*U^4))*((1 / 2:ℝ)*(X / 100)*(d₁*(U / 10))*exp (-4*s^(40:ℕ))) =
        X*((1 / (4*U^4))*((1 / 2:ℝ)*(d₁*(U / 10))) / 100)*exp (-4*s^(40:ℕ)):=by ring
    have h3:(1 / (4*U^4))*((1 / 2:ℝ)*(P_card*(L / 10))*(d₁*(U / 10))*A) =
        (1 / (4*U^4))*((1 / 2:ℝ)*P_card*(L / 10)*(d₁*(U / 10))*A):=by ring
    rw [← h3]
    calc X*(d₁ / (8000*s^(3:ℕ)))*exp (-4*s^(40:ℕ))
        ≤ X*((1 / (4*U^4))*((1 / 2:ℝ)*(d₁*(U / 10))) / 100)*exp (-4*s^(40:ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge hX_pos.le) (exp_pos _).le
      _= _:=h2.symm
      _≤ _:=h1
  have hpre:√(2*C)*(8000*s^(3:ℕ) / d₁)≤ exp (s^(45:ℕ)):=by
    have hsqrt2C:√(2*C)≤ s:=by
      rw [Real.sqrt_le_iff]; refine ⟨hs_pos.le,?_⟩; nlinarith
    have h1d:8000 / d₁≤ s:=(div_le_div_of_nonneg_right (by norm_num) hd₁.le).trans hsd₁
    have hprod:√(2*C)*(8000*s^(3:ℕ) / d₁)≤ s^(5:ℕ):=by
      have h1:8000*s^(3:ℕ) / d₁=(8000 / d₁)*s^(3:ℕ):=by ring
      rw [h1]
      have h2:(8000 / d₁)*s^(3:ℕ)≤ s*s^(3:ℕ):=mul_le_mul_of_nonneg_right h1d (by positivity)
      have h3:=mul_le_mul hsqrt2C h2 (by positivity) hs_pos.le
      linarith [show s*(s*s^(3:ℕ))=s^(5:ℕ) by ring]
    have h5_45:s^(5:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    linarith [add_one_le_exp (s^(45:ℕ))]
  have hexp_neg:s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
      9*r^2*(U+5)+4*s^(40:ℕ)+s^(45:ℕ)≤(c₂ / 2)*s^(50:ℕ):=by
    have h20:s^(20:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    have h40:s^(40:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    have hU5:U+5≤2*s:=by linarith
    have hrU:r*U≤ s^(21:ℕ):=by
      have h1:r*U≤ s^(20:ℕ)*s:=mul_le_mul hr_le hUs (by linarith) (by positivity)
      linarith [show s^(20:ℕ)*s=s^(21:ℕ) by ring]
    have h21:s^(21:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    have hr2U5:r^2*(U+5)≤2*s^(41:ℕ):=by
      have hr2:r^2≤ s^(40:ℕ):=by
        have h1:r^2≤(s^(20:ℕ))^2:=pow_le_pow_left₀ hr0 hr_le 2
        linarith [show (s^(20:ℕ))^2=s^(40:ℕ) by ring]
      have h1:r^2*(U+5)≤ s^(40:ℕ)*(2*s):=mul_le_mul hr2 hU5 (by linarith) (by positivity)
      linarith [show s^(40:ℕ)*(2*s)=2*s^(41:ℕ) by ring]
    have h41:s^(41:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    have h1_45:1≤ s^(45:ℕ):=by simpa using hpow_mono (show 0≤45 by norm_num)
    have hs_45:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
    have hc2_ge:1000≤ c₂*s:=by
      have:=(div_le_iff₀ hc₂).mp hsc₂; linarith
    have h50:500*s^(45:ℕ)≤(c₂ / 2)*s^(50:ℕ):=by
      have h5:s^(46:ℕ)≤ s^(50:ℕ):=hpow_mono (by norm_num)
      have h1:500*s^(45:ℕ)≤(c₂ / 2)*s*s^(45:ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2:(c₂ / 2)*s*s^(45:ℕ)=(c₂ / 2)*s^(46:ℕ):=by ring
      have h3:(c₂ / 2)*s^(46:ℕ)≤(c₂ / 2)*s^(50:ℕ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    linarith
  have hLHS_le:X* √(2*C)*exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
      9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ)) ≤
      X*(d₁ / (8000*s^(3:ℕ)))*exp (-4*s^(40:ℕ)):=by
    have h1:√(2*C)≤(d₁ / (8000*s^(3:ℕ)))*exp (s^(45:ℕ)):=by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have h2:=mul_le_mul_of_nonneg_left hpre hd₁.le
      have h3:d₁*(√(2*C)*(8000*s^(3:ℕ) / d₁))= √(2*C)*(8000*s^(3:ℕ)):=by
        field_simp [hd₁.ne']
      linarith
    calc _≤ X*((d₁ / (8000*s^(3:ℕ)))*exp (s^(45:ℕ))) *
            exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
              9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX_pos.le) (exp_pos _).le
      _=X*(d₁ / (8000*s^(3:ℕ))) *
            exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
              9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ)+s^(45:ℕ)):=by
          have hmul:X*(d₁ / (8000*s^(3:ℕ))*exp (s^(45:ℕ))) *
                exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
                  9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ)) =
              X*(d₁ / (8000*s^(3:ℕ))) *
                (exp (s^(45:ℕ))*exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*r*U +
                  9*r^2*(U+5) - (c₂ / 2)*s^(50:ℕ))):=by ring
          rw [hmul,← exp_add]; congr 2; ring
      _≤ X*(d₁ / (8000*s^(3:ℕ)))*exp (-4*s^(40:ℕ)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  exact (hBV_fac.trans hLHS_le).trans hRHS_ge
private lemma one_d_abel_eval {r K D₀:ℕ} {α_s s U γ α:ℝ} {g:ℝ→ ℝ}
    (hH1_3:∀ (K D₀:ℕ) (α_s M:ℝ) (h:ℝ→ ℝ),
      2≤ D₀→0< α_s→0< M→(∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) →
      Measurable h→(∀ u,0≤ h u∧ h u≤1)→ AntitoneOn h (Set.Ici 0) →
      (∀ u,u<0 ∨ M≤ u→ h u=0) →
      let U_s:=(Icc 1 ⌊exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K)
      let E₀:=1+ ∑ p∈K.primeFactors,log p / ((p:ℝ) - 1)
      ((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u) - 2 ≤
        ∑ n∈U_s,h (log n / α_s) / n.totient ∧
      ∑ n∈U_s,h (log n / α_s) / n.totient ≤
        (1+2 / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,h u)+2*(E₀+2) ∧
      ∀ k:ℕ,1≤ k →
        ∑ n∈U_s,(log n / α_s)^k*h (log n / α_s) / n.totient ≤
          (1+2*((k+1:ℕ):ℝ) / D₀)*((K.totient:ℝ) / K)* α_s *
            (∫ u:ℝ,u^k*h u)+2*M^k*(E₀+2))
    (hr16:16≤ r) (hD6:6≤ D₀) (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (hα_pos:0< α_s) (hU10:10≤ U) (hUs:U≤ s) (hs6:10^6≤ s)
    (hr_le:(r:ℝ)≤ s^(20:ℕ)) (hD_ge:(1 / 2:ℝ)*s^(45:ℕ)≤(D₀:ℝ))
    (hE0_le:1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)≤4*U^2+2)
    (hKα_ge:s^(35:ℕ) / 20≤((K.totient:ℝ) / K)* α_s)
    (hg_meas:Measurable g) (hg01:∀ u,0≤ g u∧ g u≤1)
    (hg_anti:AntitoneOn g (Set.Ici 0))
    (hg_supp:∀ u,u<0 ∨ (r:ℝ)^(1 / 4:ℝ)≤ u→ g u=0)
    (hγ_eq:γ= ∫ u:ℝ,(g u)^2) (hα_eq:α= ∫ u:ℝ,g u)
    (hγ_ge_s:1 / (32*s)≤ γ) (hα_ge_s:1 / s≤ α)
    (hmom1:∫ u:ℝ,u*(g u)^2≤(1 / 4:ℝ)* γ)
    (hmom2:∫ u:ℝ,u^2*(g u)^2≤(r:ℝ)^(1 / 2:ℝ)* γ) :
    let U_1d:=(Icc 1 ⌊exp ((r:ℝ)^(1 / 4:ℝ)* α_s)⌋₊).filter
      (fun n=>Squarefree n∧ n.Coprime K)
    let S2:=∑ n∈U_1d,(g (log n / α_s))^2 / n.totient
    let S1:=∑ n∈U_1d,g (log n / α_s) / n.totient
    let main2:=((K.totient:ℝ) / K)* α_s* γ
    let main1:=((K.totient:ℝ) / K)* α_s* α
    |S2 - main2| ≤ (1 / s^(20:ℕ))*main2 ∧
    |S1 - main1| ≤ (1 / s^(20:ℕ))*main1 ∧
    1≤ S2∧0< S1 ∧
    (∑ n∈U_1d,(log n / α_s)*(g (log n / α_s))^2 / n.totient) / S2≤1 / 3 ∧
    (∑ n∈U_1d,(log n / α_s)^2*(g (log n / α_s))^2 / n.totient) / S2 ≤
      2*(r:ℝ)^(1 / 2:ℝ):=by
  intro U_1d S2 S1 main2 main1
  have hs_pos:0< s:=by linarith
  have hs1:1≤ s:=by linarith
  have hpow_mono:∀ {a b:ℕ},a≤ b→ s^a≤ s^b:=fun hab=>pow_le_pow_right₀ hs1 hab
  have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast (by omega:0< r)
  have hD_pos:(0:ℝ)<(D₀:ℝ):=by exact_mod_cast (by omega:0< D₀)
  set M_g:ℝ:=(r:ℝ)^(1 / 4:ℝ)
  have hMg_pos:0< M_g:=rpow_pos_of_pos hr_pos _
  have hMg_le:M_g≤ s^(5:ℕ):=by
    dsimp only [M_g]
    calc (r:ℝ)^(1 / 4:ℝ)≤(s^(20:ℕ))^(1 / 4:ℝ):=rpow_le_rpow hr_pos.le hr_le (by norm_num)
      _=s^(5:ℕ):=by rw [← rpow_natCast,← rpow_mul hs_pos.le]; norm_num
  have hmain2_ge:s^(34:ℕ) / 640≤ main2:=by
    dsimp only [main2]
    have h1:=mul_le_mul hKα_ge hγ_ge_s (by positivity) (by positivity)
    linarith [show s^(35:ℕ) / 20*(1 / (32*s))=s^(34:ℕ) / 640 by field_simp [hs_pos.ne']; ring]
  have hmain1_ge:s^(34:ℕ) / 20≤ main1:=by
    dsimp only [main1]
    have h1:=mul_le_mul hKα_ge hα_ge_s (by positivity) (by positivity)
    linarith [show s^(35:ℕ) / 20*(1 / s)=s^(34:ℕ) / 20 by field_simp [hs_pos.ne']]
  have hmain2_pos:0< main2:=lt_of_lt_of_le (by positivity) hmain2_ge
  have hmain1_pos:0< main1:=lt_of_lt_of_le (by positivity) hmain1_ge
  have hAbel1:=hH1_3 K D₀ α_s M_g g (by omega) hα_pos hMg_pos hK_primes hg_meas hg01 hg_anti hg_supp
  have hAbel2:=hH1_3 K D₀ α_s M_g (fun u=>(g u)^2) (by omega) hα_pos hMg_pos hK_primes
    (hg_meas.pow_const 2) (fun u=>⟨sq_nonneg _,by nlinarith [hg01 u]⟩)
    (fun a ha b hb hab=>pow_le_pow_left₀ (hg01 _).1 (hg_anti ha hb hab) 2)
    (fun u hu=>by rw [hg_supp u hu]; norm_num)
  rw [← hα_eq] at hAbel1
  rw [← hγ_eq] at hAbel2
  have hE_s2:1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)+2≤5*s^(2:ℕ):=by
    have hU2:U^2≤ s^(2:ℕ):=pow_le_pow_left₀ (by linarith) hUs 2
    have hs2:4≤ s^(2:ℕ):=by nlinarith
    linarith
  have h2D:2 / (D₀:ℝ)≤1 / (2*s^(20:ℕ)):=by
    have h1:2 / (D₀:ℝ)≤4 / s^(45:ℕ):=by
      rw [div_le_div_iff₀ hD_pos (by positivity)]; linarith
    have h2:4 / s^(45:ℕ)≤1 / (2*s^(20:ℕ)):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h21:s^(21:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
      have h8:8*s^(20:ℕ)≤ s*s^(20:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s*s^(20:ℕ)=s^(21:ℕ) by ring]
    exact h1.trans h2
  have hE_rel2:10*s^(2:ℕ)≤(1 / (2*s^(20:ℕ)))*main2:=by
    have h1:10*s^(2:ℕ)≤(1 / (2*s^(20:ℕ)))*(s^(34:ℕ) / 640):=by
      rw [show (1 / (2*s^(20:ℕ)))*(s^(34:ℕ) / 640)=s^(14:ℕ) / 1280 by
        field_simp [hs_pos.ne']; ring]
      have h3:s^(3:ℕ)≤ s^(14:ℕ):=hpow_mono (by norm_num)
      have h128:12800*s^(2:ℕ)≤ s*s^(2:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s*s^(2:ℕ)=s^(3:ℕ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hmain2_ge (by positivity))
  have hE_rel1:10*s^(2:ℕ)≤(1 / (2*s^(20:ℕ)))*main1:=by
    have h1:10*s^(2:ℕ)≤(1 / (2*s^(20:ℕ)))*(s^(34:ℕ) / 20):=by
      rw [show (1 / (2*s^(20:ℕ)))*(s^(34:ℕ) / 20)=s^(14:ℕ) / 40 by
        field_simp [hs_pos.ne']; ring]
      have h3:s^(3:ℕ)≤ s^(14:ℕ):=hpow_mono (by norm_num)
      have h400:400*s^(2:ℕ)≤ s*s^(2:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s*s^(2:ℕ)=s^(3:ℕ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hmain1_ge (by positivity))
  have hE_nn:0≤1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)+2:=by
    have hsum_nn:0≤ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1) :=
      sum_nonneg fun p hp=>by
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (log_nonneg (by linarith only [hp2])) (by linarith only [hp2])
    linarith only [hsum_nn]
  have hS2_err:|S2 - main2| ≤ (1 / s^(20:ℕ))*main2:=by
    have h2_rel:(2:ℝ)≤(1 / s^(20:ℕ))*main2:=by
      have h10:(2:ℝ)≤10*s^(2:ℕ):=by nlinarith only [hs6]
      have hhalf:(1 / s^(20:ℕ))*main2=2*((1 / (2*s^(20:ℕ)))*main2):=by ring
      linarith only [h10,hE_rel2,hhalf]
    rw [abs_le]; constructor
    · linarith only [hAbel2.1,h2_rel]
    · have hmul:(2 / (D₀:ℝ))*main2≤(1 / (2*s^(20:ℕ)))*main2 :=
        mul_le_mul_of_nonneg_right h2D hmain2_pos.le
      linarith only [hAbel2.2.1,hE_s2,hE_rel2,hmul,
        show (1+2 / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s* γ=main2+(2 / (D₀:ℝ))*main2 by dsimp only [main2]; ring,
        show (1 / (2*s^(20:ℕ)))*main2+(1 / (2*s^(20:ℕ)))*main2=(1 / s^(20:ℕ))*main2 by ring]
  have hS1_err:|S1 - main1| ≤ (1 / s^(20:ℕ))*main1:=by
    have h2_rel:(2:ℝ)≤(1 / s^(20:ℕ))*main1:=by
      have h10:(2:ℝ)≤10*s^(2:ℕ):=by nlinarith only [hs6]
      have hhalf:(1 / s^(20:ℕ))*main1=2*((1 / (2*s^(20:ℕ)))*main1):=by ring
      linarith only [h10,hE_rel1,hhalf]
    rw [abs_le]; constructor
    · linarith only [hAbel1.1,h2_rel]
    · have hmul:(2 / (D₀:ℝ))*main1≤(1 / (2*s^(20:ℕ)))*main1 :=
        mul_le_mul_of_nonneg_right h2D hmain1_pos.le
      linarith only [hAbel1.2.1,hE_s2,hE_rel1,hmul,
        show (1+2 / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s* α=main1+(2 / (D₀:ℝ))*main1 by dsimp only [main1]; ring,
        show (1 / (2*s^(20:ℕ)))*main1+(1 / (2*s^(20:ℕ)))*main1=(1 / s^(20:ℕ))*main1 by ring]
  have hs20_inv:1 / s^(20:ℕ)≤1 / 10:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have:s≤ s^(20:ℕ):=by simpa using hpow_mono (show 1≤20 by norm_num)
    linarith only [this,hs6]
  have hS2_ge_910:(9 / 10:ℝ)*main2≤ S2:=by
    have h1:=(abs_le.mp hS2_err).1
    have h2:=mul_le_mul_of_nonneg_right hs20_inv hmain2_pos.le
    linarith only [h1,h2]
  have hS2_ge1:(1:ℝ)≤ S2:=by
    have h1:(10:ℝ)≤ main2:=by
      have:s≤ s^(34:ℕ):=by simpa using hpow_mono (show 1≤34 by norm_num)
      linarith only [this,hs6,hmain2_ge]
    linarith only [h1,hS2_ge_910]
  have hS2_pos:0< S2:=by linarith only [hS2_ge1]
  have hS1_pos:0< S1:=by
    have h1:=(abs_le.mp hS1_err).1
    have h2:=mul_le_mul_of_nonneg_right hs20_inv hmain1_pos.le
    linarith only [h1,h2,hmain1_pos]
  have hμ_le:(∑ n∈U_1d,(log n / α_s)*(g (log n / α_s))^2 / n.totient) / S2≤1 / 3:=by
    rw [div_le_iff₀ hS2_pos]
    have hm1:=hAbel2.2.2 1 le_rfl
    simp only [pow_one] at hm1
    have hE_bd:2*M_g*(1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)+2)≤10*s^(7:ℕ):=by
      have h2:=mul_le_mul hMg_le hE_s2 hE_nn (by positivity)
      linarith only [h2,show 2*(s^(5:ℕ)*(5*s^(2:ℕ)))=10*s^(7:ℕ) by ring]
    have h4D:1+2*((1+1:ℕ):ℝ) / (D₀:ℝ)≤11 / 10:=by
      have h1:4 / (D₀:ℝ)≤1 / 10:=by
        rw [div_le_div_iff₀ hD_pos (by norm_num)]
        have:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
        linarith only [this,hs6,hD_ge]
      push_cast; linarith only [h1]
    have hterm1:(1+2*((1+1:ℕ):ℝ) / (D₀:ℝ))*(((K.totient:ℝ) / K)* α_s)*(∫ u:ℝ,u*(g u)^2) ≤
        (11 / 40:ℝ)*main2:=by
      have h1:((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,u*(g u)^2)≤(1 / 4:ℝ)*main2:=by
        have:=mul_le_mul_of_nonneg_left hmom1 (show 0≤((K.totient:ℝ) / K)* α_s by positivity)
        linarith only [this,show ((K.totient:ℝ) / K)* α_s*((1 / 4:ℝ)* γ)=(1 / 4:ℝ)*main2 by dsimp only [main2]; ring]
      have hint_nn:0≤ ∫ u:ℝ,u*(g u)^2:=by
        apply MeasureTheory.integral_nonneg; intro u
        change 0≤ u*(g u)^2
        by_cases hu:u<0
        · rw [hg_supp u (Or.inl hu)]; norm_num
        · push Not at hu; positivity
      have h2:=mul_le_mul h4D h1 (mul_nonneg (by positivity) hint_nn) (by norm_num)
      linarith only [h2,show (11 / 10:ℝ)*((1 / 4:ℝ)*main2)=(11 / 40:ℝ)*main2 by ring]
    have hterm2:10*s^(7:ℕ)≤(1 / 100:ℝ)*main2:=by
      have h1:10*s^(7:ℕ)≤(1 / 100:ℝ)*(s^(34:ℕ) / 640):=by
        have h8:s^(8:ℕ)≤ s^(34:ℕ):=hpow_mono (by norm_num)
        have hm:640000*s^(7:ℕ)≤ s*s^(7:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
        linarith only [h8,hm,show s*s^(7:ℕ)=s^(8:ℕ) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hmain2_ge (by norm_num))
    have hmul_assoc:(1+2*((1+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,u*(g u)^2) =
        (1+2*((1+1:ℕ):ℝ) / (D₀:ℝ))*(((K.totient:ℝ) / K)* α_s)*(∫ u:ℝ,u*(g u)^2):=by ring
    linarith only [hm1,hE_bd,hterm1,hterm2,hmul_assoc,hS2_ge_910,hmain2_pos]
  have hσ2_le:(∑ n∈U_1d,(log n / α_s)^2*(g (log n / α_s))^2 / n.totient) / S2 ≤
      2*(r:ℝ)^(1 / 2:ℝ):=by
    rw [div_le_iff₀ hS2_pos]
    have hm2:=hAbel2.2.2 2 (by norm_num)
    have hE_bd:2*M_g^2*(1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)+2)≤10*s^(12:ℕ):=by
      have hM2:M_g^2≤ s^(10:ℕ):=by
        have:=pow_le_pow_left₀ hMg_pos.le hMg_le 2
        linarith only [this,show (s^(5:ℕ))^2=s^(10:ℕ) by ring]
      have h2:=mul_le_mul hM2 hE_s2 hE_nn (by positivity)
      linarith only [h2,show 2*(s^(10:ℕ)*(5*s^(2:ℕ)))=10*s^(12:ℕ) by ring]
    have h6D:1+2*((2+1:ℕ):ℝ) / (D₀:ℝ)≤3 / 2:=by
      have h1:6 / (D₀:ℝ)≤1 / 2:=by
        rw [div_le_div_iff₀ hD_pos (by norm_num)]
        have:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
        linarith only [this,hs6,hD_ge]
      push_cast; linarith only [h1]
    have hr12_ge1:(1:ℝ)≤(r:ℝ)^(1 / 2:ℝ):=one_le_rpow (by exact_mod_cast (by omega:1≤ r)) (by norm_num)
    have hterm1:(1+2*((2+1:ℕ):ℝ) / (D₀:ℝ))*(((K.totient:ℝ) / K)* α_s)*(∫ u:ℝ,u^2*(g u)^2) ≤
        (3 / 2:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2:=by
      have h1:((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,u^2*(g u)^2)≤(r:ℝ)^(1 / 2:ℝ)*main2:=by
        have:=mul_le_mul_of_nonneg_left hmom2 (show 0≤((K.totient:ℝ) / K)* α_s by positivity)
        linarith only [this,show ((K.totient:ℝ) / K)* α_s*((r:ℝ)^(1 / 2:ℝ)* γ)=(r:ℝ)^(1 / 2:ℝ)*main2 by dsimp only [main2]; ring]
      have h2:=mul_le_mul h6D h1 (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun u=>by positivity)) (by norm_num)
      linarith only [h2,show (3 / 2:ℝ)*((r:ℝ)^(1 / 2:ℝ)*main2)=(3 / 2:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2 by ring]
    have hterm2:10*s^(12:ℕ)≤(1 / 10:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2:=by
      have h1:10*s^(12:ℕ)≤(1 / 10:ℝ)*(s^(34:ℕ) / 640):=by
        have h13:s^(13:ℕ)≤ s^(34:ℕ):=hpow_mono (by norm_num)
        have hm:64000*s^(12:ℕ)≤ s*s^(12:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
        linarith only [h13,hm,show s*s^(12:ℕ)=s^(13:ℕ) by ring]
      have h2:(1 / 10:ℝ)*(s^(34:ℕ) / 640)≤(1 / 10:ℝ)*1*main2:=by linarith only [hmain2_ge]
      have h3:(1 / 10:ℝ)*1*main2≤(1 / 10:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12_ge1 (by norm_num)) hmain2_pos.le
      linarith only [h1,h2,h3]
    have hmul_assoc:(1+2*((2+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / K)* α_s*(∫ u:ℝ,u^2*(g u)^2) =
        (1+2*((2+1:ℕ):ℝ) / (D₀:ℝ))*(((K.totient:ℝ) / K)* α_s)*(∫ u:ℝ,u^2*(g u)^2):=by ring
    have h910_r:(18 / 10:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2≤2*(r:ℝ)^(1 / 2:ℝ)*S2:=by
      have h1:=mul_le_mul_of_nonneg_left hS2_ge_910 (show 0≤2*(r:ℝ)^(1 / 2:ℝ) by positivity)
      linarith only [h1,show 2*(r:ℝ)^(1 / 2:ℝ)*((9 / 10:ℝ)*main2)=(18 / 10:ℝ)*(r:ℝ)^(1 / 2:ℝ)*main2 by ring]
    have hrm_nn:0≤(r:ℝ)^(1 / 2:ℝ)*main2:=mul_nonneg (by positivity) hmain2_pos.le
    linarith only [hm2,hE_bd,hterm1,hterm2,hmul_assoc,h910_r,hrm_nn]
  exact ⟨hS2_err,hS1_err,hS2_ge1,hS1_pos,hμ_le,hσ2_le⟩
private lemma S1_and_pt_bound {r R W G_W:ℕ} {X L U y s S2 A Q1 S_sum sum_lam:ℝ}
    (hL_pos:0< L) (hX_pos:0< X) (hX_eq:X=exp L) (hL_s100:L=s^(100:ℕ))
    (hU10:10≤ U) (hUs:U≤ s) (hs6:10^6≤ s)
    (hr_le:(r:ℝ)≤ s^(20:ℕ)) (hR_le:(R:ℝ)≤ exp (L / 10))
    (hW_le:(W:ℝ)≤ exp (2*s^(45:ℕ)))
    (hy_ge_X:X≤ y)
    (hA_eq:A=((G_W:ℝ) / W)*S2^r) (hA_ge:exp (-4*s^(40:ℕ))≤ A)
    (hsum_lam_nn:0≤ sum_lam) (hsum_lam:sum_lam≤(R:ℝ)*exp (2*(U+5)+2*(r:ℝ)*U))
    (hQ1_err:|Q1 - S2^r| ≤ (1 / (8*U^4))*S2^r)
    (hS1_crt:|S_sum - ((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*Q1| ≤ (W:ℝ)*sum_lam^2) :
    ((R:ℝ)*exp (2*(U+5)+(r:ℝ)*U))^2≤ X^(1 / 4:ℝ) ∧
    |S_sum - 2*y*A| ≤ (1 / U^4)*(2*y*A):=by
  have hs_pos:0< s:=by linarith
  have hs1:1≤ s:=by linarith
  have hpow_mono:∀ {a b:ℕ},a≤ b→ s^a≤ s^b:=fun hab=>pow_le_pow_right₀ hs1 hab
  have hA_pos:0< A:=lt_of_lt_of_le (exp_pos _) hA_ge
  have hy_pos:0< y:=lt_of_lt_of_le hX_pos hy_ge_X
  have hrU:(r:ℝ)*U≤ s^(21:ℕ):=by
    have:=mul_le_mul hr_le hUs (by linarith) (by positivity)
    linarith [show s^(20:ℕ)*s=s^(21:ℕ) by ring]
  constructor
  · rw [hX_eq,← exp_mul]
    have hRΛ:(R:ℝ)*exp (2*(U+5)+(r:ℝ)*U)≤ exp (L / 10+2*(U+5)+(r:ℝ)*U):=by
      calc (R:ℝ)*exp (2*(U+5)+(r:ℝ)*U)
          ≤ exp (L / 10)*exp (2*(U+5)+(r:ℝ)*U) :=
            mul_le_mul_of_nonneg_right hR_le (exp_pos _).le
        _=exp (L / 10+2*(U+5)+(r:ℝ)*U):=by rw [← exp_add]; congr 1; ring
    calc ((R:ℝ)*exp (2*(U+5)+(r:ℝ)*U))^2
        ≤ (exp (L / 10+2*(U+5)+(r:ℝ)*U))^2 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg R) (exp_pos _).le) hRΛ 2
      _=exp (2*(L / 10+2*(U+5)+(r:ℝ)*U)):=(exp_nat_mul _ 2).symm
      _≤ exp (L*(1 / 4:ℝ)):=by
          apply exp_le_exp.mpr
          rw [hL_s100]
          have h21:s^(21:ℕ)≤ s^(99:ℕ):=hpow_mono (by norm_num)
          have h1_99:1≤ s^(99:ℕ):=by simpa using hpow_mono (show 0≤99 by norm_num)
          have hs_99:s≤ s^(99:ℕ):=by simpa using hpow_mono (show 1≤99 by norm_num)
          have hm:500*s^(99:ℕ)≤ s*s^(99:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [show s*s^(99:ℕ)=s^(100:ℕ) by ring]
  · have hS1_rem:(W:ℝ)*sum_lam^2≤(1 / (4*U^4))*(2*y*A):=by
      have hLHS_le:(W:ℝ)*sum_lam^2≤ exp (L / 4):=by
        have hsum_le:sum_lam≤ exp (L / 10+2*(U+5)+2*(r:ℝ)*U):=by
          calc sum_lam≤(R:ℝ)*exp (2*(U+5)+2*(r:ℝ)*U):=hsum_lam
            _≤ exp (L / 10)*exp (2*(U+5)+2*(r:ℝ)*U) :=
                mul_le_mul_of_nonneg_right hR_le (exp_pos _).le
            _=exp (L / 10+2*(U+5)+2*(r:ℝ)*U):=by rw [← exp_add]; congr 1; ring
        have hsq:sum_lam^2≤ exp (2*(L / 10+2*(U+5)+2*(r:ℝ)*U)):=by
          calc sum_lam^2≤(exp (L / 10+2*(U+5)+2*(r:ℝ)*U))^2 :=
                pow_le_pow_left₀ hsum_lam_nn hsum_le 2
            _= _:=(exp_nat_mul _ 2).symm
        calc (W:ℝ)*sum_lam^2
            ≤ exp (2*s^(45:ℕ))*exp (2*(L / 10+2*(U+5)+2*(r:ℝ)*U)) :=
              mul_le_mul hW_le hsq (sq_nonneg _) (exp_pos _).le
          _=exp (2*s^(45:ℕ)+2*(L / 10+2*(U+5)+2*(r:ℝ)*U)):=(exp_add _ _).symm
          _≤ exp (L / 4):=by
              apply exp_le_exp.mpr; rw [hL_s100]
              have h21:s^(21:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
              have h46:s^(46:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
              have hs45:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
              have h1_45:1≤ s^(45:ℕ):=by simpa using hpow_mono (show 0≤45 by norm_num)
              have hm:1000*s^(45:ℕ)≤ s*s^(45:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith [show s*s^(45:ℕ)=s^(46:ℕ) by ring]
      have hRHS_ge:exp (L / 4)≤(1 / (4*U^4))*(2*y*A):=by
        have h4U:4*U^(4:ℕ)≤ exp (s^(40:ℕ)):=by
          have hU4:U^(4:ℕ)≤ s^(4:ℕ):=pow_le_pow_left₀ (by linarith) hUs 4
          have h5:s^(5:ℕ)≤ s^(40:ℕ):=hpow_mono (by norm_num)
          have h1:4*s^(4:ℕ)≤ s*s^(4:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [add_one_le_exp (s^(40:ℕ)),show s*s^(4:ℕ)=s^(5:ℕ) by ring]
        have hinv:exp (-s^(40:ℕ))≤1 / (4*U^4):=by
          rw [exp_neg,one_div]; exact inv_anti₀ (by positivity) h4U
        have hyA:exp (L - 4*s^(40:ℕ))≤2*y*A:=by
          have h1:X*exp (-4*s^(40:ℕ))≤ y*A:=mul_le_mul hy_ge_X hA_ge (exp_pos _).le (by linarith)
          rw [hX_eq,← exp_add] at h1
          have h2:exp (L+ -4*s^(40:ℕ))=exp (L - 4*s^(40:ℕ)):=by congr 1; ring
          linarith [mul_pos (lt_of_lt_of_le hX_pos hy_ge_X) hA_pos]
        calc exp (L / 4)≤ exp (-s^(40:ℕ))*exp (L - 4*s^(40:ℕ)):=by
              rw [← exp_add]; apply exp_le_exp.mpr; rw [hL_s100]
              have h41:s^(41:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
              have hm:100*s^(40:ℕ)≤ s*s^(40:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith [show s*s^(40:ℕ)=s^(41:ℕ) by ring]
          _≤(1 / (4*U^4))*(2*y*A):=mul_le_mul hinv hyA (exp_pos _).le (by positivity)
      exact hLHS_le.trans hRHS_ge
    have hS1_main:|((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*Q1 - 2*y*A| ≤
        (3 / (4*U^4))*(2*y*A):=by
      have hy_floor_err:|(2*(⌊y⌋₊:ℝ)+1) - 2*y| ≤ 2:=by
        have h1:(⌊y⌋₊:ℝ)≤ y:=Nat.floor_le (by linarith)
        have h2:y<(⌊y⌋₊:ℝ)+1:=Nat.lt_floor_add_one y
        rw [abs_le]; constructor <;> linarith
      have h2_le_y:(2:ℝ)≤(1 / (8*U^4))*(2*y):=by
        have h1:8*U^(4:ℕ)≤ y:=by
          have hU4:U^(4:ℕ)≤ s^(4:ℕ):=pow_le_pow_left₀ (by linarith) hUs 4
          have h5':=hpow_mono (show 5≤100 by norm_num)
          have hm:8*s^(4:ℕ)≤ s*s^(4:ℕ):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hL_X:L≤ X:=by rw [hX_eq]; linarith [add_one_le_exp L]
          linarith [show s*s^(4:ℕ)=s^(5:ℕ) by ring]
        have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤1 / (8*U^4) by positivity)
        have h3:(1 / (8*U^4))*(8*U^(4:ℕ))=1:=by field_simp [show U ≠ 0 by linarith]
        linarith [show (1 / (8*U^4))*(2*y)=2*((1 / (8*U^4))*y) by ring]
      have h2y_le:2*(⌊y⌋₊:ℝ)+1≤2*(2*y):=by
        have h1:(⌊y⌋₊:ℝ)≤ y:=Nat.floor_le (by linarith)
        have h2:1≤ y:=by linarith [show 1≤ X by rw [hX_eq]; exact one_le_exp hL_pos.le]
        linarith
      have hsplit:((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*Q1 - 2*y*A =
          ((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*(Q1 - S2^r) +
            ((2*(⌊y⌋₊:ℝ)+1) - 2*y)*A:=by rw [hA_eq]; ring
      rw [hsplit]
      have hpart1:|((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*(Q1 - S2^r)| ≤ (1 / (4*U^4))*(2*y*A):=by
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
        calc ((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)* |Q1 - S2^r|
            ≤ ((G_W:ℝ) / W)*(2*(2*y))*((1 / (8*U^4))*S2^r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2y_le (by positivity)) hQ1_err (abs_nonneg _) (by positivity)
          _=(1 / (4*U^4))*(2*y*A):=by rw [hA_eq]; ring
      have hpart2:|((2*(⌊y⌋₊:ℝ)+1) - 2*y)*A| ≤ (1 / (8*U^4))*(2*y*A):=by
        rw [abs_mul,abs_of_nonneg hA_pos.le]
        calc _≤((1 / (8*U^4))*(2*y))*A:=mul_le_mul_of_nonneg_right (hy_floor_err.trans h2_le_y) hA_pos.le
          _=(1 / (8*U^4))*(2*y*A):=by ring
      have htri:=abs_add_le (((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*(Q1 - S2^r))
        (((2*(⌊y⌋₊:ℝ)+1) - 2*y)*A)
      have h38:(1 / (4*U^4):ℝ)*(2*y*A)+(1 / (8*U^4))*(2*y*A)≤(3 / (4*U^4))*(2*y*A):=by
        have hnn:0≤2*y*A:=by positivity
        have hc:(1 / (4*U^4):ℝ)+1 / (8*U^4)≤3 / (4*U^4):=by
          have hU4p:0< U^4:=by positivity
          field_simp [hU4p.ne']; norm_num
        nlinarith
      linarith
    have htri:=abs_add_le (S_sum - ((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*Q1)
      (((G_W:ℝ) / W)*(2*(⌊y⌋₊:ℝ)+1)*Q1 - 2*y*A)
    rw [sub_add_sub_cancel] at htri
    have h14_34:(1 / (4*U^4))*(2*y*A)+(3 / (4*U^4))*(2*y*A) =
        (1 / U^4)*(2*y*A):=by ring
    linarith [htri,hS1_crt,hS1_rem,hS1_main,h14_34]
private lemma S2_single_q_bound {r W B G_W:ℕ}
    {c₂ C d₁ X L U s α_s γ α S1 S2 main1 main2 A P_card sum_Q2 S2_val E_BV inv_sum:ℝ}
    (hr16:16≤ r) (hW_pos:1≤ W) (hB_ne:(B:ℝ) ≠ 0)
    (hK_eq:((W*B).totient:ℝ) / ((W*B:ℕ):ℝ)=((W.totient:ℝ) / W)*((B.totient:ℝ) / B))
    (hB_frac_ge:(1 / 2:ℝ)≤(B.totient:ℝ) / B)
    (hc₂:0< c₂) (hC:0< C) (hd₁:0< d₁)
    (hX_pos:0< X) (hL_s100:L=s^(100:ℕ)) (hU10:10≤ U) (hUs:U≤ s)
    (hs6:10^6≤ s) (hsc₂:1000 / c₂≤ s) (hsC:100*C≤ s) (hsd₁:10000 / d₁≤ s)
    (hr_le:(r:ℝ)≤ s^(20:ℕ)) (hW_le:(W:ℝ)≤ exp (2*s^(45:ℕ)))
    (hP_ge:(1 / 10:ℝ)*X / L≤ P_card)
    (hrα_eq:(r:ℝ)* α_s=L / 10)
    (hγ_pos:0< γ) (hα2_ge:d₁*(U / 10)* γ≤ α^2)
    (hmain1_eq:main1=((W*B).totient:ℝ) / ((W*B:ℕ):ℝ)* α_s* α)
    (hmain2_eq:main2=((W*B).totient:ℝ) / ((W*B:ℕ):ℝ)* α_s* γ)
    (hmain1_pos:0< main1) (hmain2_pos:0< main2)
    (hS1_pos:0< S1) (hS2_pos:0< S2)
    (hS1_err:|S1 - main1| ≤ (1 / s^(20:ℕ))*main1)
    (hS2_err:|S2 - main2| ≤ (1 / s^(20:ℕ))*main2)
    (hA_eq:A=((G_W:ℝ) / W)*S2^r) (hA_ge:exp (-4*s^(40:ℕ))≤ A)
    (hQ2_sum_err:|sum_Q2 - (r:ℝ)*(S2^(r - 1)*S1^2)| ≤
      (1 / (8*U^4))*((r:ℝ)*(S2^(r - 1)*S1^2)))
    (hinv_sum:inv_sum≤ U+5)
    (hEBV_nn:0≤ E_BV) (hEBV_le:E_BV≤ C*X*exp (-c₂*s^(50:ℕ)))
    (hq_crt:|S2_val - ((G_W:ℝ) / W.totient)*P_card*sum_Q2| ≤
      (r:ℝ)*W*(exp (2*(U+5)+(r:ℝ)*U))^2 *
        √((2*X / W.totient)*exp (18*(r:ℝ)^2*inv_sum)*E_BV)) :
    let M₂:=((B.totient:ℝ) / B)*P_card*(L / 10)*(α^2 / γ)*A
    |S2_val - M₂| ≤ (1 / U^4)*M₂:=by
  intro M₂
  have hs_pos:0< s:=by linarith
  have hs1:1≤ s:=by linarith
  have hpow_mono:∀ {a b:ℕ},a≤ b→ s^a≤ s^b:=fun hab=>pow_le_pow_right₀ hs1 hab
  have hL_pos:0< L:=by rw [hL_s100]; positivity
  have hA_pos:0< A:=lt_of_lt_of_le (exp_pos _) hA_ge
  have hP_pos:0< P_card:=lt_of_lt_of_le (by positivity) hP_ge
  have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast (by omega:0< r)
  have hW_ne:(W:ℝ) ≠ 0:=by exact_mod_cast (by omega:W ≠ 0)
  have hWt_ne:(W.totient:ℝ) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr hW_pos).ne'
  have hα_pos_sq:0< α^2:=lt_of_lt_of_le (by positivity) hα2_ge
  have hM2_pos:0< M₂:=by
    dsimp only [M₂]
    have hBf_pos:(0:ℝ)<(B.totient:ℝ) / B:=lt_of_lt_of_le (by norm_num) hB_frac_ge
    positivity
  let M₂_raw:ℝ:=((G_W:ℝ) / W.totient)*P_card*((r:ℝ)*(S2^(r - 1)*S1^2))
  let ρ₁:ℝ:=S1 / main1
  let ρ₂:ℝ:=S2 / main2
  have hM2_raw_eq:M₂_raw=M₂*(ρ₁^2 / ρ₂):=by
    have hS2_pow:S2^(r - 1)*S2=S2^r:=by
      have hr_eq:r - 1+1=r:=by omega
      rw [← pow_succ,hr_eq]
    have hS2_r1:S2^(r - 1)=S2^r / S2:=by
      rw [eq_div_iff hS2_pos.ne']; exact hS2_pow
    dsimp only [M₂_raw,M₂,ρ₁,ρ₂]
    rw [hA_eq,hmain1_eq,hmain2_eq,hK_eq,← hrα_eq,hS2_r1]
    have hm1_ne:((W.totient:ℝ) / W*((B.totient:ℝ) / B)* α_s* α) ≠ 0:=by
      rw [← hK_eq,← hmain1_eq]; exact hmain1_pos.ne'
    have hm2_ne:((W.totient:ℝ) / W*((B.totient:ℝ) / B)* α_s* γ) ≠ 0:=by
      rw [← hK_eq,← hmain2_eq]; exact hmain2_pos.ne'
    have hBt_ne:(B.totient:ℝ) ≠ 0:=fun h0=>hm1_ne (by simp [h0])
    have hαs_ne:α_s ≠ 0:=fun h0=>hm1_ne (by simp [h0])
    have hα_ne:α ≠ 0:=fun h0=>hm1_ne (by simp [h0])
    field_simp [hW_ne,hWt_ne,hB_ne,hBt_ne,hαs_ne,hα_ne,hS2_pos.ne',hγ_pos.ne',hm1_ne,hm2_ne]
  have hs20_inv:1 / s^(20:ℕ)≤1 / 10:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have:s≤ s^(20:ℕ):=by simpa using hpow_mono (show 1≤20 by norm_num)
    linarith only [this,hs6]
  have hρ1_err:|ρ₁ - 1| ≤ 1 / s^(20:ℕ):=by
    dsimp only [ρ₁]; rw [div_sub_one hmain1_pos.ne',abs_div,abs_of_pos hmain1_pos,div_le_iff₀ hmain1_pos]
    exact hS1_err
  have hρ2_err:|ρ₂ - 1| ≤ 1 / s^(20:ℕ):=by
    dsimp only [ρ₂]; rw [div_sub_one hmain2_pos.ne',abs_div,abs_of_pos hmain2_pos,div_le_iff₀ hmain2_pos]
    exact hS2_err
  have hρ_ratio:|ρ₁^2 / ρ₂ - 1| ≤ 1 / (4*U^4):=by
    have hρ2_ge:(1 / 2:ℝ)≤ ρ₂:=by have:=(abs_le.mp hρ2_err).1; linarith only [this,hs20_inv]
    have hρ1_le:ρ₁≤2:=by have:=(abs_le.mp hρ1_err).2; linarith only [this,hs20_inv]
    have hρ1_nn:0≤ ρ₁:=div_nonneg hS1_pos.le hmain1_pos.le
    have hnum:|ρ₁^2 - ρ₂| ≤ 4 / s^(20:ℕ):=by
      have h1:ρ₁^2 - ρ₂=(ρ₁ - 1)*(ρ₁+1) - (ρ₂ - 1):=by ring
      rw [h1]
      have h2:=abs_sub ((ρ₁ - 1)*(ρ₁+1)) (ρ₂ - 1)
      rw [abs_mul,abs_of_nonneg (a:=ρ₁+1) (by linarith only [hρ1_nn])] at h2
      have h3:|ρ₁ - 1| * (ρ₁+1)≤(1 / s^(20:ℕ))*3 :=
        mul_le_mul hρ1_err (by linarith only [hρ1_le]) (by linarith only [hρ1_nn]) (by positivity)
      linarith only [h2,h3,hρ2_err,show (1 / s^(20:ℕ))*3+1 / s^(20:ℕ)=4 / s^(20:ℕ) by ring]
    have hdiv:|ρ₁^2 / ρ₂ - 1| ≤ 8 / s^(20:ℕ):=by
      rw [div_sub_one (by linarith only [hρ2_ge]),abs_div,abs_of_pos (a:=ρ₂) (by linarith only [hρ2_ge])]
      calc |ρ₁^2 - ρ₂| / ρ₂≤(4 / s^(20:ℕ)) / (1 / 2:ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hρ2_ge
        _=8 / s^(20:ℕ):=by ring
    have h8_le:8 / s^(20:ℕ)≤1 / (4*U^4):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hU4:U^(4:ℕ)≤ s^(4:ℕ):=pow_le_pow_left₀ (by linarith only [hU10]) hUs 4
      have h5:s^(5:ℕ)≤ s^(20:ℕ):=hpow_mono (by norm_num)
      have hm:32*s^(4:ℕ)≤ s*s^(4:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [hU4,h5,hm,show s*s^(4:ℕ)=s^(5:ℕ) by ring]
    exact hdiv.trans h8_le
  have hM2_raw_err:|M₂_raw - M₂| ≤ (1 / (4*U^4))*M₂:=by
    rw [hM2_raw_eq,show M₂*(ρ₁^2 / ρ₂) - M₂=M₂*(ρ₁^2 / ρ₂ - 1) by ring,
      abs_mul,abs_of_pos hM2_pos,mul_comm]
    exact mul_le_mul_of_nonneg_right hρ_ratio hM2_pos.le
  have hM2_raw_le:M₂_raw≤2*M₂:=by
    have h1:=(abs_le.mp hM2_raw_err).2
    have h2:(1 / (4*U^4):ℝ)≤1:=by
      rw [div_le_one (by positivity)]
      have hU4:(1:ℝ)≤ U^4:=one_le_pow₀ (by linarith only [hU10])
      linarith only [hU4]
    have h3:=mul_le_mul_of_nonneg_right h2 hM2_pos.le
    linarith only [h1,h3]
  have hQ2_tot:|((G_W:ℝ) / W.totient)*P_card*sum_Q2 - M₂_raw| ≤ (1 / (4*U^4))*M₂:=by
    have hfac_eq:((G_W:ℝ) / W.totient)*P_card*sum_Q2 - M₂_raw =
        ((G_W:ℝ) / W.totient)*P_card*(sum_Q2 - (r:ℝ)*(S2^(r - 1)*S1^2)):=by
      dsimp only [M₂_raw]; ring
    rw [hfac_eq,abs_mul,abs_of_nonneg (by positivity)]
    calc _≤((G_W:ℝ) / W.totient)*P_card*((1 / (8*U^4))*((r:ℝ)*(S2^(r - 1)*S1^2))) :=
          mul_le_mul_of_nonneg_left hQ2_sum_err (by positivity)
      _=(1 / (8*U^4))*M₂_raw:=by dsimp only [M₂_raw]; ring
      _≤(1 / (8*U^4))*(2*M₂):=mul_le_mul_of_nonneg_left hM2_raw_le (by positivity)
      _=(1 / (4*U^4))*M₂:=by ring
  have hBV_rem_bd:(r:ℝ)*W*(exp (2*(U+5)+(r:ℝ)*U))^2 *
        √((2*X / W.totient)*exp (18*(r:ℝ)^2*inv_sum)*E_BV) ≤
      (1 / (4*U^4))*M₂:=by
    have hWt_ge1:(1:ℝ)≤(W.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hrad_le:(2*X / W.totient)*exp (18*(r:ℝ)^2*inv_sum)*E_BV ≤
        2*X*exp (18*(r:ℝ)^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ))):=by
      have h2X:2*X / (W.totient:ℝ)≤2*X:=div_le_self (by positivity) hWt_ge1
      have hexp1:exp (18*(r:ℝ)^2*inv_sum)≤ exp (18*(r:ℝ)^2*(U+5)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hinv_sum (by positivity))
      exact mul_le_mul (mul_le_mul h2X hexp1 (exp_pos _).le (by positivity)) hEBV_le hEBV_nn (by positivity)
    have hBV_fac:(r:ℝ)*W*(exp (2*(U+5)+(r:ℝ)*U))^2 *
          √(2*X*exp (18*(r:ℝ)^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ)))) ≤
        X* √(2*C)*exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*(r:ℝ)*U +
          9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ)):=by
      have hr_exp:(r:ℝ)≤ exp (s^(20:ℕ)):=hr_le.trans (by linarith [add_one_le_exp (s^(20:ℕ))])
      have hΛ2:(exp (2*(U+5)+(r:ℝ)*U))^2=exp (4*(U+5)+2*(r:ℝ)*U):=by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hsqrt_eq:√(2*X*exp (18*(r:ℝ)^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ)))) =
          X* √(2*C)*exp (9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ)):=by
        have hrew:2*X*exp (18*(r:ℝ)^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ))) =
            X^2*(2*C)*(exp (9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ)))^2:=by
          rw [← exp_nat_mul]; push_cast
          have h1:exp (18*(r:ℝ)^2*(U+5))*exp (-c₂*s^(50:ℕ)) =
              exp (2*(9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ))):=by
            rw [← exp_add]; congr 1; ring
          calc 2*X*exp (18*(r:ℝ)^2*(U+5))*(C*X*exp (-c₂*s^(50:ℕ)))
              = X^2*(2*C)*(exp (18*(r:ℝ)^2*(U+5))*exp (-c₂*s^(50:ℕ))):=by ring
            _= _:=by rw [h1]
        rw [hrew,Real.sqrt_mul (by positivity:0≤ X^2*(2*C)),Real.sqrt_mul (sq_nonneg X),
          Real.sqrt_sq hX_pos.le,Real.sqrt_sq (exp_pos _).le]
      rw [hΛ2,hsqrt_eq]
      have hrW:(r:ℝ)*W≤ exp (s^(20:ℕ)+2*s^(45:ℕ)):=by
        rw [exp_add]; exact mul_le_mul hr_exp hW_le (Nat.cast_nonneg W) (exp_pos _).le
      have h1:=mul_le_mul_of_nonneg_right hrW (by positivity:0≤ exp (4*(U+5)+2*(r:ℝ)*U) *
        (X* √(2*C)*exp (9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ))))
      have h2:exp (s^(20:ℕ)+2*s^(45:ℕ)) *
            (exp (4*(U+5)+2*(r:ℝ)*U) *
              (X* √(2*C)*exp (9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ)))) =
          X* √(2*C)*exp (s^(20:ℕ)+2*s^(45:ℕ)+4*(U+5)+2*(r:ℝ)*U +
            9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ)):=by
        calc _=X* √(2*C)*(exp (s^(20:ℕ)+2*s^(45:ℕ))*exp (4*(U+5)+2*(r:ℝ)*U) *
                exp (9*(r:ℝ)^2*(U+5) - (c₂ / 2)*s^(50:ℕ))):=by ring
          _= _:=by rw [← exp_add,← exp_add]; congr 2; ring
      linarith
    have hM2_ge:(1 / 2:ℝ)*P_card*(L / 10)*(d₁*(U / 10))*A≤ M₂:=by
      dsimp only [M₂]
      have hαγ:d₁*(U / 10)≤ α^2 / γ:=(le_div_iff₀ hγ_pos).mpr hα2_ge
      have h1:(1 / 2:ℝ)*P_card*(L / 10)≤((B.totient:ℝ) / B)*P_card*(L / 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_frac_ge hP_pos.le) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hαγ (by positivity) (by positivity)) hA_pos.le
    have hstep1:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le)
      (show 0≤(r:ℝ)*W*(exp (2*(U+5)+(r:ℝ)*U))^2 by positivity)
    have hstep2:=bv_rem_le_main hL_s100 hU10 hUs hs6 hsc₂ hsC hsd₁ hc₂ hd₁ hX_pos
      hr_pos.le hr_le hP_ge hA_ge hBV_fac
    exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hM2_ge (by positivity))
  have htri1:=abs_add_le
    (S2_val - ((G_W:ℝ) / W.totient)*P_card*sum_Q2)
    (((G_W:ℝ) / W.totient)*P_card*sum_Q2 - M₂)
  rw [sub_add_sub_cancel] at htri1
  have htri2:=abs_add_le (((G_W:ℝ) / W.totient)*P_card*sum_Q2 - M₂_raw) (M₂_raw - M₂)
  rw [sub_add_sub_cancel] at htri2
  have hsum34:(1 / (4*U^4))*M₂+(1 / (4*U^4))*M₂+(1 / (4*U^4))*M₂≤(1 / U^4)*M₂:=by
    have h1:(1 / (4*U^4))*M₂+(1 / (4*U^4))*M₂+(1 / (4*U^4))*M₂=(3 / (4*U^4))*M₂:=by ring
    have h2:(3 / (4*U^4):ℝ)≤1 / U^4:=by
      have hU4p:0< U^4:=by positivity
      field_simp [hU4p.ne']; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 hM2_pos.le
  linarith only [htri1,htri2,hq_crt,hBV_rem_bd,hQ2_tot,hM2_raw_err,hsum34]
private lemma sum_Q2_err_of_pointwise {r:ℕ} {Q2:Fin r→ ℝ} {T eps1 eps2:ℝ}
    (hT:0≤ T) (heps:eps1≤ eps2) (hpt:∀ i₀:Fin r,|Q2 i₀ - T| ≤ eps1*T) :
    |(∑ i₀:Fin r,Q2 i₀) - (r:ℝ)*T| ≤ eps2*((r:ℝ)*T):=by
  have hconst:(r:ℝ)*T= ∑ _i₀:Fin r,T:=by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hconst,← sum_sub_distrib]
  calc |(∑ i₀:Fin r,(Q2 i₀ - T))| ≤ ∑ i₀:Fin r,|Q2 i₀ - T|:=abs_sum_le_sum_abs _ _
    _≤ ∑ _i₀:Fin r,eps2*T:=sum_le_sum fun i₀ _=>(hpt i₀).trans (mul_le_mul_of_nonneg_right heps hT)
    _=eps2* ∑ _i₀:Fin r,T:=(mul_sum _ _ _).symm
end Helpers
theorem main:H1→ H2→ H3 →
    OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H4:=by
  rintro ⟨hH1_1,hH1_2,hH1_3⟩ hH2 hH3
  intro c c₁ c₂ C d₁ hc _hc₁ hc₂ hC hd₁
  filter_upwards [eventually_scale_s c c₂ C d₁] with x hx
  intro X L U y r P V T hP_card B M H g hB _hB_exp hBV_pt hBV_sum hH_card hH_props
    hg_meas hg01 hg_anti hg_supp γ α hγ_ge hmom1 hmom2 hα2_ge
  let s:ℝ:=L^(1 / 100:ℝ)
  obtain ⟨hL1000,hU10,hlogU1,hUs,hs6,hsc,hsc₂,hsC,hsd₁⟩:=hx
  have hL_pos:0< L:=by linarith only [hL1000]
  have hs_pos:0< s:=by linarith only [hs6]
  have hs1:1≤ s:=by linarith only [hs6]
  have hpow_mono:∀ {a b:ℕ},a≤ b→ s^a≤ s^b:=fun hab=>pow_le_pow_right₀ hs1 hab
  have hX_pos:0< X:=by
    by_contra hle; push Not at hle
    have hX0:X=0:=le_antisymm hle (Nat.cast_nonneg x)
    have:L=0:=by dsimp only [L]; rw [hX0,log_zero]
    linarith only [hL1000,this]
  have hX_eq_expL:X=exp L:=(exp_log hX_pos).symm
  have hs_pow:∀ (k:ℕ),L^((k:ℝ) / 100:ℝ)=s^k:=fun k=>by
    dsimp only [s]; rw [← rpow_natCast,← rpow_mul hL_pos.le]; congr 1; ring
  have hL_s100:L=s^(100:ℕ):=by
    have:=hs_pow 100; norm_num at this; exact this
  have hL15:L^(1 / 5:ℝ)=s^(20:ℕ):=by
    have:=hs_pow 20; norm_num at this; exact this
  have hL920:L^(9 / 20:ℝ)=s^(45:ℕ):=by
    have:=hs_pow 45; norm_num at this; exact this
  have hL12:√L=s^(50:ℕ):=by
    rw [Real.sqrt_eq_rpow]
    have:=hs_pow 50; norm_num at this; exact this
  let D₀:ℕ:=⌊L^(9 / 20:ℝ)⌋₊
  let S_W:Finset ℕ:=(Nat.primesLE D₀).filter (fun p=>¬ p∣ B)
  let W:ℕ:=∏ p∈S_W,p
  let K:ℕ:=W*B
  let α_s:ℝ:=(L / 10) / (r:ℝ)
  let R:ℕ:=⌊exp ((r:ℝ)* α_s)⌋₊
  have hr_eq_fl:(r:ℝ)=(⌊s^(20:ℕ)⌋₊:ℝ):=by dsimp only [r]; rw [hL15]
  have hr_le:(r:ℝ)≤ s^(20:ℕ):=by rw [hr_eq_fl]; exact Nat.floor_le (by positivity)
  have hr_ge:(1 / 2:ℝ)*s^(20:ℕ)≤(r:ℝ):=by
    have hlt:=Nat.lt_floor_add_one (s^(20:ℕ))
    have h1:s≤ s^(20:ℕ):=by simpa using hpow_mono (show 1≤20 by norm_num)
    linarith only [hr_eq_fl,hlt,h1,hs6]
  have hr16:16≤ r:=by
    have h1:s≤ s^(20:ℕ):=by simpa using hpow_mono (show 1≤20 by norm_num)
    have h2:(16:ℝ)≤(r:ℝ):=by linarith only [hr_ge,h1,hs6]
    exact_mod_cast h2
  have hr_pos:(0:ℝ)<(r:ℝ):=by exact_mod_cast (by omega:0< r)
  have hD_eq_fl:(D₀:ℝ)=(⌊s^(45:ℕ)⌋₊:ℝ):=by dsimp only [D₀]; rw [hL920]
  have hD_le:(D₀:ℝ)≤ s^(45:ℕ):=by rw [hD_eq_fl]; exact Nat.floor_le (by positivity)
  have hD_ge:(1 / 2:ℝ)*s^(45:ℕ)≤(D₀:ℝ):=by
    have hlt:=Nat.lt_floor_add_one (s^(45:ℕ))
    have h1:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
    linarith only [hD_eq_fl,hlt,h1,hs6]
  have hD6:6≤ D₀:=by
    have h1:s≤ s^(45:ℕ):=by simpa using hpow_mono (show 1≤45 by norm_num)
    have h2:(6:ℝ)≤(D₀:ℝ):=by linarith only [hD_ge,h1,hs6]
    exact_mod_cast h2
  have hD_pos:(0:ℝ)<(D₀:ℝ):=by exact_mod_cast (by omega:0< D₀)
  have hr2_le:(r:ℝ)^2≤ s^(40:ℕ):=by
    have h1:=pow_le_pow_left₀ hr_pos.le hr_le 2
    linarith only [h1,show (s^(20:ℕ))^2=s^(40:ℕ) by ring]
  have h4r2_le_D:4*r^2≤ D₀:=by
    have h5:s^(41:ℕ)≤ s^(45:ℕ):=hpow_mono (by norm_num)
    have hm:8*s^(40:ℕ)≤ s*s^(40:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1:(4*r^2:ℝ)≤(D₀:ℝ):=by
      linarith only [hr2_le,hD_ge,h5,hm,show s*s^(40:ℕ)=s^(41:ℕ) by ring]
    exact_mod_cast h1
  have hα_pos:0< α_s:=by dsimp only [α_s]; positivity
  have hrα_eq:(r:ℝ)* α_s=L / 10:=mul_div_cancel₀ (L / 10) hr_pos.ne'
  have hα_ge:(1 / 10:ℝ)*s^(80:ℕ)≤ α_s:=by
    dsimp only [α_s]
    rw [le_div_iff₀ hr_pos,hL_s100]
    have h1:=mul_le_mul_of_nonneg_left hr_le (show (0:ℝ)≤(1 / 10:ℝ)*s^(80:ℕ) by positivity)
    linarith only [h1,show (1 / 10:ℝ)*s^(80:ℕ)*s^(20:ℕ)=s^(100:ℕ) / 10 by ring]
  have hR_ge_D:D₀≤ R:=by
    apply Nat.le_floor
    rw [hrα_eq,hL_s100]
    have h46:s^(46:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
    have hm:10*s^(45:ℕ)≤ s*s^(45:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1:s^(45:ℕ)≤ s^(100:ℕ) / 10:=by
      linarith only [h46,hm,show s*s^(45:ℕ)=s^(46:ℕ) by ring]
    linarith only [hD_le,h1,add_one_le_exp (s^(100:ℕ) / 10)]
  have hR1:1≤ R:=(by omega:1≤ D₀).trans hR_ge_D
  have hR_le_exp:(R:ℝ)≤ exp (L / 10):=by
    dsimp only [R]; rw [hrα_eq]; exact Nat.floor_le (exp_nonneg _)
  have hRx:R< x / 2:=by
    have h9:(10:ℝ)≤ exp (9*L / 10):=by linarith only [hL1000,add_one_le_exp (9*L / 10)]
    have hmul:exp (L / 10)*exp (9*L / 10)=exp L:=by rw [← exp_add]; congr 1; ring
    have h10:10*exp (L / 10)≤ exp L:=by
      have:=mul_le_mul_of_nonneg_left h9 (exp_pos (L / 10)).le
      linarith only [this,hmul]
    have hge1:1≤ exp (L / 10):=one_le_exp (by linarith only [hL1000])
    have hR_lt:(R:ℝ)< X / 2 - 1:=by rw [hX_eq_expL]; linarith only [hR_le_exp,h10,hge1]
    have h2:(x:ℝ)≤2*((x / 2:ℕ):ℝ)+1:=by exact_mod_cast (by omega:x≤2*(x / 2)+1)
    have:(R:ℝ)<((x / 2:ℕ):ℝ):=by linarith only [hR_lt,h2]
    exact_mod_cast this
  have hDx:D₀< x / 2:=lt_of_le_of_lt hR_ge_D hRx
  have hSW_prime:∀ p∈S_W,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hW_props:=prod_primes_squarefree_and_props hSW_prime
  have hW_sqf:Squarefree W:=hW_props.1
  have hW_pf:W.primeFactors=S_W:=hW_props.2
  have hW_pos:1≤ W:=Nat.pos_of_ne_zero hW_sqf.ne_zero
  have hW_le_D0:∀ p∈W.primeFactors,p≤ D₀:=fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp (hW_pf ▸ hp)).1).1
  have hWB_cop:W.Coprime B:=by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp:=hSW_prime p hp
    have hndvd:¬ p∣ B:=(mem_filter.mp hp).2
    rcases hB with rfl | hBp
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hpp hBp).mpr fun heq=>hndvd (heq ▸ dvd_rfl)
  have hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K:=by
    intro p hpp hpD
    by_cases hpB:p∣ B
    · exact dvd_mul_of_dvd_right hpB W
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpD,hpp⟩,hpB⟩)) B
  have hW_le_4D:(W:ℝ)≤(4:ℝ)^D₀:=by
    dsimp only [W]
    rw [Nat.cast_prod]
    have h1:=prod_subset_le_of_one_le (filter_subset (fun p=>¬ p∣ B) (Nat.primesLE D₀)) fun p hp =>
      (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact h1.trans (hH1_1 D₀)
  have hW_le_exp:(W:ℝ)≤ exp (2*s^(45:ℕ)):=by
    have hlog4:log (4:ℝ)≤2:=by
      have h4:(4:ℝ)=2^(2:ℕ):=by norm_num
      rw [h4,log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hmul:(D₀:ℝ)*log 4≤2*s^(45:ℕ):=by
      have h1:=mul_le_mul hD_le hlog4 (log_nonneg (by norm_num:(1:ℝ)≤4)) (by positivity)
      linarith only [h1]
    calc (W:ℝ)≤(4:ℝ)^D₀:=hW_le_4D
      _=exp ((D₀:ℝ)*log 4):=by rw [← rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<4),mul_comm]
      _≤ exp (2*s^(45:ℕ)):=exp_le_exp.mpr hmul
  have hWR2:W*R^2≤ ⌊X^(1 / 3:ℝ)⌋₊:=by
    apply Nat.le_floor
    rw [hX_eq_expL,← exp_mul]
    have hR2:(R:ℝ)^2≤ exp (L / 5):=by
      calc (R:ℝ)^2≤(exp (L / 10))^2:=pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_exp 2
        _=exp (2*(L / 10)):=(exp_nat_mul _ 2).symm
        _=exp (L / 5):=by congr 1; ring
    have h1:((W*R^2:ℕ):ℝ)≤ exp (2*s^(45:ℕ)+L / 5):=by
      push_cast
      calc (W:ℝ)*(R:ℝ)^2≤ exp (2*s^(45:ℕ))*exp (L / 5) :=
            mul_le_mul hW_le_exp hR2 (sq_nonneg _) (exp_pos _).le
        _=exp (2*s^(45:ℕ)+L / 5):=(exp_add _ _).symm
    have h2:2*s^(45:ℕ)+L / 5≤ L*(1 / 3:ℝ):=by
      rw [hL_s100]
      have h46:s^(46:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
      have hm:20*s^(45:ℕ)≤ s*s^(45:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [h46,hm,show s*s^(45:ℕ)=s^(46:ℕ) by ring,show (0:ℝ)≤ s^(100:ℕ) by positivity]
    exact h1.trans (exp_le_exp.mpr h2)
  have hy_ge_2r2x:2*r^2*x≤ ⌊y⌋₊:=by
    apply Nat.le_floor
    have hy_ge:c*s^(99:ℕ)*X≤ y:=by
      dsimp only [y]
      rw [hL_s100]
      have hdiv:s^(99:ℕ)≤ s^(100:ℕ)*log U / U:=by
        rw [le_div_iff₀ (by linarith only [hU10])]
        have h1:s^(99:ℕ)*U≤ s^(99:ℕ)*s:=mul_le_mul_of_nonneg_left hUs (by positivity)
        have h2:s^(100:ℕ)≤ s^(100:ℕ)*log U:=le_mul_of_one_le_right (by positivity) hlogU1
        linarith only [h1,h2,show s^(99:ℕ)*s=s^(100:ℕ) by ring]
      have h1:=mul_le_mul_of_nonneg_left hdiv (show 0≤ c*X by positivity)
      linarith only [h1,show c*X*(s^(100:ℕ)*log U / U)=c*X*s^(100:ℕ)*log U / U by ring,
        show c*X*s^(99:ℕ)=c*s^(99:ℕ)*X by ring]
    have hcs:100≤ c*s:=by have:=(div_le_iff₀ hc).mp hsc; linarith only [this]
    have h40_98:2*s^(40:ℕ)≤100*s^(98:ℕ):=by
      have:=hpow_mono (show 40≤98 by norm_num); linarith only [this,show (0:ℝ)≤ s^(40:ℕ) by positivity]
    have h99:100*s^(98:ℕ)≤ c*s^(99:ℕ):=by
      have h1:=mul_le_mul_of_nonneg_right hcs (show 0≤ s^(98:ℕ) by positivity)
      linarith only [h1,show c*s*s^(98:ℕ)=c*s^(99:ℕ) by ring]
    push_cast
    exact (mul_le_mul_of_nonneg_right ((by linarith only [hr2_le]:(2:ℝ)*(r:ℝ)^2≤2*s^(40:ℕ)).trans (h40_98.trans h99)) hX_pos.le).trans hy_ge
  have hy_ge_X:X≤ y:=by
    have h1:((2*r^2*x:ℕ):ℝ)≤ y :=
      (by exact_mod_cast hy_ge_2r2x:((2*r^2*x:ℕ):ℝ)≤(⌊y⌋₊:ℝ)).trans (Nat.floor_le (by dsimp only [y]; positivity))
    push_cast at h1
    have h2r:(1:ℝ)≤2*(r:ℝ)^2:=by
      have:(1:ℝ)≤(r:ℝ):=by exact_mod_cast (by omega:1≤ r)
      have:(1:ℝ)≤(r:ℝ)^2:=by simpa using pow_le_pow_left₀ zero_le_one this 2
      linarith only [this]
    have:=mul_le_mul_of_nonneg_right h2r hX_pos.le
    linarith only [this,h1]
  let eH:Fin r ≃ ↥H:=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hH_card)).symm
  let h:Fin r→ ℕ:=fun i=>(eH i).1
  have hh_inj:Function.Injective h:=fun i j heq=>eH.injective (Subtype.ext heq)
  have hh_props:∀ i:Fin r,(h i).Prime∧ r< h i∧ h i≤2*r^2:=fun i=>hH_props (eH i).1 (eH i).2
  have hlogD_le:log (D₀:ℝ)≤ U:=log_le_log hD_pos (hD_le.trans (by rw [hL_s100]; exact hpow_mono (by norm_num)))
  have hlogr_le:log (r:ℝ)≤ U:=log_le_log hr_pos (hr_le.trans (by rw [hL_s100]; exact hpow_mono (by norm_num)))
  have hlogr_ge:U / 10≤ log (r:ℝ):=by
    have h10:L^(1 / 10:ℝ)=s^(10:ℕ):=by have:=hs_pow 10; norm_num at this; exact this
    have h11:s^(11:ℕ)≤ s^(20:ℕ):=hpow_mono (by norm_num)
    have hm:2*s^(10:ℕ)≤ s*s^(10:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1:L^(1 / 10:ℝ)≤(r:ℝ):=by
      rw [h10]; linarith only [hr_ge,h11,hm,show s*s^(10:ℕ)=s^(11:ℕ) by ring]
    have h2:log (L^(1 / 10:ℝ))≤ log (r:ℝ):=log_le_log (rpow_pos_of_pos hL_pos _) h1
    rw [log_rpow hL_pos] at h2
    linarith only [h2]
  have hE0_le:1+ ∑ p∈K.primeFactors,log (p:ℝ) / ((p:ℝ) - 1)≤4*U^2+2 :=
    sum_log_div_pred_K_le hH1_2 (by omega) hU10 hlogD_le hW_sqf hW_le_D0 hB
  have hB_ne:(B:ℝ) ≠ 0:=by rcases hB with rfl | hBp; norm_num; exact_mod_cast hBp.ne_zero
  have hB_frac_ge:(1 / 2:ℝ)≤(B.totient:ℝ) / (B:ℝ):=by
    rcases hB with rfl | hBp
    · norm_num
    · rw [Nat.totient_prime hBp,Nat.cast_sub hBp.one_lt.le,Nat.cast_one]
      have hB2:(2:ℝ)≤(B:ℝ):=by exact_mod_cast hBp.two_le
      rw [le_div_iff₀ (by linarith only [hB2])]; linarith only [hB2]
  have hK_eq:((W*B).totient:ℝ) / ((W*B:ℕ):ℝ)=((W.totient:ℝ) / W)*((B.totient:ℝ) / B):=by
    rw [Nat.totient_mul hWB_cop]; push_cast; ring
  have hK_frac_ge:1 / (2*s^(45:ℕ))≤(K.totient:ℝ) / (K:ℝ):=by
    have hW_frac:=totient_div_ge_inv_of_le hW_pos (by omega) hW_le_D0
    have hD_inv:1 / s^(45:ℕ)≤1 / (D₀:ℝ):=div_le_div_of_nonneg_left zero_le_one hD_pos hD_le
    dsimp only [K]; rw [hK_eq]
    have h1:=mul_le_mul (hD_inv.trans hW_frac) hB_frac_ge (by norm_num) (by positivity)
    linarith only [h1,show 1 / s^(45:ℕ)*(1 / 2:ℝ)=1 / (2*s^(45:ℕ)) by ring]
  have hKα_ge:s^(35:ℕ) / 20≤((K.totient:ℝ) / K)* α_s:=by
    have h1:=mul_le_mul hK_frac_ge hα_ge (by positivity) (by positivity)
    linarith only [h1,show 1 / (2*s^(45:ℕ))*((1 / 10:ℝ)*s^(80:ℕ))=s^(35:ℕ) / 20 by
      field_simp [hs_pos.ne']; ring]
  have hγ_ge_s:1 / (32*s)≤ γ:=by
    have hlogr_pos:0< log (r:ℝ):=by linarith only [hlogr_ge,hU10]
    have h1:(32*s)⁻¹≤(32*log (r:ℝ))⁻¹:=inv_anti₀ (by positivity) (by linarith only [hlogr_le,hUs])
    rw [one_div]; exact h1.trans hγ_ge
  have hγ_pos:0< γ:=lt_of_lt_of_le (by positivity) hγ_ge_s
  have hα_pos_val:0< α:=by
    have hα_nn:0≤ α:=MeasureTheory.integral_nonneg fun u=>(hg01 u).1
    have hlogr_pos:0< log (r:ℝ):=by linarith only [hlogr_ge,hU10]
    have hsq_pos:0< α^2:=lt_of_lt_of_le (by positivity) hα2_ge
    by_contra hle; push Not at hle
    have h0:α=0:=le_antisymm hle hα_nn
    rw [h0] at hsq_pos; norm_num at hsq_pos
  have hα_ge_s:1 / s≤ α:=by
    have hγU:1 / (32*U)≤ γ:=by
      have hlogr_pos:0< log (r:ℝ):=by linarith only [hlogr_ge,hU10]
      rw [one_div]; exact (inv_anti₀ (by linarith only [hlogr_pos]) (by linarith only [hlogr_le])).trans hγ_ge
    have h1:d₁*(U / 10)*(1 / (32*U))≤ α^2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hlogr_ge hd₁.le) hγU (by positivity) (by positivity)).trans hα2_ge
    have h2:d₁*(U / 10)*(1 / (32*U))=d₁ / 320:=by field_simp [show U ≠ 0 by linarith only [hU10]]; ring
    have hd1s:10000≤ d₁*s:=by have:=(div_le_iff₀ hd₁).mp hsd₁; linarith only [this]
    have h3:(1 / s)^2≤ d₁ / 320:=by
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm:=mul_le_mul_of_nonneg_right hd1s hs_pos.le
      have:320≤10000*s:=by linarith only [hs6]
      linarith only [hm,this,show d₁*s*s=d₁*s^2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num:2 ≠ 0) hα_pos_val.le (by linarith only [h1,h2,h3])
  have h1d:=one_d_abel_eval hH1_3 hr16 hD6 hK_primes hα_pos hU10 hUs hs6 hr_le hD_ge hE0_le hKα_ge
    hg_meas hg01 hg_anti hg_supp rfl rfl hγ_ge_s hα_ge_s hmom1 hmom2
  dsimp only at h1d
  obtain ⟨hS2_err,hS1_err,hS2_ge1,hS1_pos,hμ_le,hσ2_le⟩:=h1d
  set U_1d:=(Icc 1 ⌊exp ((r:ℝ)^(1 / 4:ℝ)* α_s)⌋₊).filter (fun n=>Squarefree n∧ n.Coprime K)
  set S2:=∑ n∈U_1d,(g (log n / α_s))^2 / n.totient
  set S1:=∑ n∈U_1d,g (log n / α_s) / n.totient
  set main2:=((K.totient:ℝ) / K)* α_s* γ
  set main1:=((K.totient:ℝ) / K)* α_s* α
  have hS2_pos:0< S2:=by linarith only [hS2_ge1]
  have hmain1_pos:0< main1:=lt_of_lt_of_le (by positivity) (mul_le_mul hKα_ge hα_ge_s (by positivity) (by positivity))
  have hmain2_pos:0< main2:=lt_of_lt_of_le (by positivity) (mul_le_mul hKα_ge hγ_ge_s (by positivity) (by positivity))
  have hQ12:=hH2 r K D₀ R α_s g hr16 hD6 h4r2_le_D hR1 hK_primes hα_pos rfl hg01 hg_anti hg_supp
    hS2_pos hS1_pos hμ_le hσ2_le
  dsimp only at hQ12
  set D:=(Fintype.piFinset (fun _:Fin r=>Icc 1 R)).filter
    (fun d=>Squarefree (∏ i,d i)∧(∏ i,d i).Coprime K∧ ∏ i,d i≤ R)
  let y_wt:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i,g (log (d i) / α_s)
  let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
    (ArithmeticFunction.moebius (∏ i,d i):ℝ)*(∏ i,d i:ℕ) *
      ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y_wt w / (∏ i,w i).totient
  have hU2_L2:8*U^2+8≤ L / 2:=by
    rw [hL_s100]
    have hU2:U^2≤ s^(2:ℕ):=pow_le_pow_left₀ (by linarith only [hU10]) hUs 2
    have h3:s^(3:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
    have hm:20*s^(2:ℕ)≤ s*s^(2:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have hs2:8≤ s^(2:ℕ):=by nlinarith only [hs6]
    linarith only [hU2,h3,hm,hs2,show s*s^(2:ℕ)=s^(3:ℕ) by ring]
  have hlam_bds:=lam_and_D_bounds (r:=r) (K:=K) (D₀:=D₀) (R:=R) (α_s:=α_s) (L:=L) (U:=U) (g:=g)
    hH1_2 hH1_3 hr16 hD6 hR_ge_D hK_primes hα_pos rfl hrα_eq hU10 rfl hL1000 hE0_le hU2_L2 hg01
  dsimp only at hlam_bds
  let Λ:ℝ:=exp (2*(U+5)+(r:ℝ)*U)
  have hD_props:∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧(∏ i,d i).Coprime K∧ ∏ i,d i≤ R:=by
    intro d hd; have hdf:=mem_filter.mp hd
    exact ⟨fun i=>(mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1,hdf.2⟩
  obtain ⟨w,hw1,hw2⟩:=hH3 r K D₀ R W B x ⌊y⌋₊ h D lam Λ M
    hW_sqf (dvd_mul_right W B) (dvd_mul_left B W) hWB_cop hK_primes (by omega) hR1 hRx hDx
    hW_le_D0 hy_ge_2r2x hWR2 hh_inj (fun i=>(hh_props i).2.2) hD_props (exp_pos _).le hlam_bds.1 hBV_pt
  set G_W:ℕ:=∏ p∈W.primeFactors,(p - (univ.image (fun i=>(h i:ZMod p))).card)
  let A:ℝ:=((G_W:ℝ) / W)*S2^r
  have hGW_ge:exp (-4*s^(40:ℕ))≤(G_W:ℝ) / (W:ℝ):=by
    have h1:=G_W_div_W_ge hH1_1 hH1_2 hr16 (by omega) hlogD_le hW_sqf hW_le_D0 h hh_props
    dsimp only at h1
    refine (exp_le_exp.mpr ?_).trans h1
    have hrU:(r:ℝ)*(U+5)≤2*s^(21:ℕ):=by
      have h2:=mul_le_mul hr_le (by linarith only [hUs,hs6]:U+5≤2*s) (by linarith only [hU10]) (by positivity)
      linarith only [h2,show s^(20:ℕ)*(2*s)=2*s^(21:ℕ) by ring]
    have h22:s^(22:ℕ)≤ s^(40:ℕ):=hpow_mono (by norm_num)
    have hm:4*s^(21:ℕ)≤ s*s^(21:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    linarith only [hr2_le,hrU,h22,hm,show s*s^(21:ℕ)=s^(22:ℕ) by ring]
  have hA_ge_exp:exp (-4*s^(40:ℕ))≤ A:=by
    dsimp only [A]
    calc exp (-4*s^(40:ℕ))=exp (-4*s^(40:ℕ))*1:=(mul_one _).symm
      _≤((G_W:ℝ) / W)*S2^r:=mul_le_mul hGW_ge (one_le_pow₀ hS2_ge1) zero_le_one (by positivity)
  have hA_ge_X:X^(-(1 / 20:ℝ))≤ A:=by
    rw [hX_eq_expL,← exp_mul]
    refine (exp_le_exp.mpr ?_).trans hA_ge_exp
    rw [hL_s100]
    have h41:s^(41:ℕ)≤ s^(100:ℕ):=hpow_mono (by norm_num)
    have hm:80*s^(40:ℕ)≤ s*s^(40:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    linarith only [h41,hm,show s*s^(40:ℕ)=s^(41:ℕ) by ring]
  have hsel_err:200*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ)≤1 / (8*U^4):=by
    have h1:200*(r:ℝ)^2 / (D₀:ℝ)≤400 / s^(5:ℕ):=by
      rw [div_le_div_iff₀ hD_pos (by positivity)]
      have hmul:=mul_le_mul_of_nonneg_right hr2_le (show 0≤ s^(5:ℕ) by positivity)
      linarith only [hmul,hD_ge,show s^(40:ℕ)*s^(5:ℕ)=s^(45:ℕ) by ring]
    have h2:20 / √(r:ℝ)≤40 / s^(10:ℕ):=by
      have hsqrt_ge:(1 / 2:ℝ)*s^(10:ℕ)≤ √(r:ℝ):=by
        rw [Real.le_sqrt (by positivity) hr_pos.le]
        linarith only [hr_ge,show ((1 / 2:ℝ)*s^(10:ℕ))^2=(1 / 4:ℝ)*s^(20:ℕ) by ring,
          show (0:ℝ)≤ s^(20:ℕ) by positivity]
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hr_pos) (by positivity)]
      linarith only [hsqrt_ge]
    have h40_5:40 / s^(10:ℕ)≤40 / s^(5:ℕ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hpow_mono (by norm_num))
    have h440:440 / s^(5:ℕ)≤1 / (8*U^4):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hU4:U^(4:ℕ)≤ s^(4:ℕ):=pow_le_pow_left₀ (by linarith only [hU10]) hUs 4
      have hm:3520*s^(4:ℕ)≤ s*s^(4:ℕ):=mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [hU4,hm,show s*s^(4:ℕ)=s^(5:ℕ) by ring]
    linarith only [h1,h2,h40_5,h440,show 400 / s^(5:ℕ)+40 / s^(5:ℕ)=440 / s^(5:ℕ) by ring]
  refine ⟨w,A,hA_ge_X,?_,?_⟩
  · intro p hp
    obtain ⟨hw_nn,hw_zero,hw_pt,hw_S1⟩:=hw1 p hp
    have hQ1_err:|(∑ d∈D,∑ e∈D,
          if (∀ i j:Fin r,i ≠ j→(d i).Coprime (e j)) then
            lam d*lam e / ((∏ i,(d i).lcm (e i):ℕ):ℝ) else 0) - S2^r| ≤
        (1 / (8*U^4))*S2^r:=by
      have h2:20*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ)≤1 / (8*U^4):=by
        have:0≤180*(r:ℝ)^2 / (D₀:ℝ):=by positivity
        linarith only [hsel_err,this,show 200*(r:ℝ)^2 / (D₀:ℝ)=20*(r:ℝ)^2 / (D₀:ℝ)+180*(r:ℝ)^2 / (D₀:ℝ) by ring]
      exact hQ12.1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hS2_pos.le r))
    have hS1p:=S1_and_pt_bound hL_pos hX_pos hX_eq_expL hL_s100 hU10 hUs hs6 hr_le hR_le_exp
      hW_le_exp hy_ge_X rfl hA_ge_exp (sum_nonneg fun _ _=>abs_nonneg _) hlam_bds.2 hQ1_err hw_S1
    exact ⟨hw_nn,hw_zero,fun n=>(hw_pt n).trans hS1p.1,hS1p.2⟩
  · intro q hq M₂
    have hsum_H_eq:(∑ p∈P,∑ m∈H,w p ((q:ℤ) - (m:ℤ)*(p:ℤ))) =
        ∑ p∈P,∑ i:Fin r,w p ((q:ℤ) - (h i:ℤ)*(p:ℤ)):=by
      apply sum_congr rfl; intro p _
      rw [← sum_coe_sort H (fun m:ℕ=>w p ((q:ℤ) - (m:ℤ)*(p:ℤ)))]
      exact (Equiv.sum_comp eH (fun m:↥H=>w p ((q:ℤ) - (m.1:ℤ)*(p:ℤ)))).symm
    rw [hsum_H_eq]
    have hQ2_sum_err:=sum_Q2_err_of_pointwise
      (mul_nonneg (pow_nonneg hS2_pos.le (r - 1)) (sq_nonneg S1)) hsel_err hQ12.2
    have hinv_sum:∑ p∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (p:ℝ)≤ U+5:=by
      have hD_le_R2:D₀≤ R^2:=hR_ge_D.trans (by nlinarith only [hR1])
      have hmert:=hH1_2 D₀ (R^2) (by omega) hD_le_R2
      have hR2_le:((R^2:ℕ):ℝ)≤ exp (L / 5):=by
        push_cast
        calc (R:ℝ)^2≤(exp (L / 10))^2:=pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_exp 2
          _=exp (2*(L / 10)):=(exp_nat_mul _ 2).symm
          _=exp (L / 5):=by congr 1; ring
      have hloglogR2:log (log ((R^2:ℕ):ℝ))≤ U:=by
        have hR2_pos:(0:ℝ)<((R^2:ℕ):ℝ):=by exact_mod_cast (by positivity:0< R^2)
        have hlogR2_le:log ((R^2:ℕ):ℝ)≤ L :=
          ((log_le_iff_le_exp hR2_pos).mpr hR2_le).trans (by linarith only [hL_pos])
        by_cases hpos:0< log ((R^2:ℕ):ℝ)
        · exact log_le_log hpos hlogR2_le
        · have h0:log ((R^2:ℕ):ℝ)=0 :=
            le_antisymm (not_lt.mp hpos) (log_nonneg (by exact_mod_cast (by nlinarith only [hR1]:1≤ R^2)))
          rw [h0,log_zero]; linarith only [hU10]
      have hloglogD:0≤ log (log (D₀:ℝ)):=by
        apply log_nonneg
        rw [le_log_iff_exp_le hD_pos]
        have h2:(3:ℝ)≤(D₀:ℝ):=by exact_mod_cast (by omega:3≤ D₀)
        linarith only [h2,Real.exp_one_lt_d9]
      linarith only [hmert,hloglogR2,hloglogD]
    have hEBV_nn:0≤ ∑ m∈(Icc 1 ⌊X^(1 / 3:ℝ)⌋₊).filter (fun m=>m.Coprime B),M m :=
      sum_nonneg fun m hm=>(abs_nonneg _).trans (hBV_pt m (mem_filter.mp hm).1 (mem_filter.mp hm).2 1)
    have hEBV_le:∑ m∈(Icc 1 ⌊X^(1 / 3:ℝ)⌋₊).filter (fun m=>m.Coprime B),M m ≤
        C*X*exp (-c₂*s^(50:ℕ)):=by rw [← hL12]; exact hBV_sum
    have hα2_U:d₁*(U / 10)* γ≤ α^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogr_ge hd₁.le) hγ_pos.le).trans hα2_ge
    exact S2_single_q_bound hr16 hW_pos hB_ne hK_eq hB_frac_ge hc₂ hC hd₁ hX_pos hL_s100
      hU10 hUs hs6 hsc₂ hsC hsd₁ hr_le hW_le_exp hP_card hrα_eq hγ_pos hα2_U rfl rfl
      hmain1_pos hmain2_pos hS1_pos hS2_pos hS1_err hS2_err rfl hA_ge_exp hQ2_sum_err
      hinv_sum hEBV_nn hEBV_le (hw2 q hq)
end OMA.B3G46H4

namespace B3G46Part1
open Finset Filter Real MeasureTheory
open scoped Classical
lemma primorial_le_four_pow (N:ℕ) :
  (∏ p∈Nat.primesLE N,(p:ℝ))≤(4:ℝ)^N:=by
 have hpos:0< ∏ p∈Nat.primesLE N,(p:ℝ) :=
  Finset.prod_pos fun p hp=>by
   exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
 have h4pos:(0:ℝ)<(4:ℝ)^N:=by positivity
 rw [← Real.log_le_log_iff hpos h4pos,Real.log_prod (fun p hp=>by
  exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero)]
 have hth:∑ p∈Nat.primesLE N,Real.log (p:ℝ)=Chebyshev.theta N :=
  (Chebyshev.theta_eq_sum_primesLE_log N).symm
 rw [hth,Real.log_pow]
 have hle:=Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N:(0:ℝ)≤ N)
 linarith
private lemma log_factorial_eq_sum (N:ℕ) :
   Real.log (N.factorial:ℝ) =
    ∑ p∈Nat.primesLE N,((N.factorial.factorization p:ℕ):ℝ)*Real.log p:=by
 rw [Real.log_nat_eq_sum_factorization]
 apply Finsupp.sum_of_support_subset
 · intro p hp
   rw [Nat.support_factorization,Nat.mem_primeFactors] at hp
   rw [Nat.mem_primesLE]
   exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1,hp.1⟩
 · intro p _; simp
private lemma div_le_factorization_factorial {p:ℕ} (hp:p.Prime) (N:ℕ) :
   N / p≤ N.factorial.factorization p:=by
 rcases lt_or_ge N p with h | h
 · simp [Nat.div_eq_of_lt h]
 rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
 have h1:1∈Ico 1 (Nat.log p N+1):=by
   simp only [mem_Ico,le_refl,true_and]
   have:=Nat.log_pos hp.one_lt h
   omega
 have:=Finset.single_le_sum (f:=fun i=>N / p^i) (fun _ _=>Nat.zero_le _) h1
 simpa using this
private lemma real_div_sub_one_le_nat_div (N p:ℕ) (hp:0< p) :
  (N:ℝ) / p - 1≤((N / p:ℕ):ℝ):=by
 have h:=Nat.lt_div_mul_add (a:=N) hp
 have hp':(0:ℝ)< p:=by exact_mod_cast hp
 have h2:(N:ℝ)<((N / p:ℕ):ℝ)*p+p:=by exact_mod_cast h
 rw [div_sub_one hp'.ne',div_le_iff₀ hp']
 linarith
private lemma log_factorial_le (N:ℕ):Real.log (N.factorial:ℝ)≤ N*Real.log N:=by
 rcases Nat.eq_zero_or_pos N with rfl | hN
 · simp
 rw [← Real.log_pow]
 apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
 exact_mod_cast Nat.factorial_le_pow N
lemma sum_log_div_le_nat (N:ℕ) :
    ∑ p∈Nat.primesLE N,Real.log p / p≤ Real.log N+Real.log 4:=by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero,Finset.sum_empty,Nat.cast_zero,Real.log_zero,zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr:(0:ℝ)< N:=by exact_mod_cast hN
  have key:∑ p∈Nat.primesLE N,Real.log p*((N:ℝ) / p - 1)≤ Real.log (N.factorial:ℝ):=by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp:=(Nat.mem_primesLE.mp hp).2
    have hl:0≤ Real.log p:=Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N:ℝ) / p - 1≤((N / p:ℕ):ℝ):=real_div_sub_one_le_nat_div N p hpp.pos
      _≤ _:=by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit:∑ p∈Nat.primesLE N,Real.log p*((N:ℝ) / p - 1) =
      N* ∑ p∈Nat.primesLE N,Real.log p / p - Chebyshev.theta N:=by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have hth:=Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N:(0:ℝ)≤ N)
  have hf:=log_factorial_le N
  rw [hsplit] at key
  have:(N:ℝ)* ∑ p∈Nat.primesLE N,Real.log p / p≤ N*(Real.log N+Real.log 4):=by
    nlinarith
  exact le_of_mul_le_mul_left this hNr
private lemma sum_primesLE_succ (N:ℕ) (f:ℕ→ ℝ) :
   ∑ p∈Nat.primesLE (N+1),f p =
    (∑ p∈Nat.primesLE N,f p)+if (N+1).Prime then f (N+1) else 0:=by
 rw [Nat.primesLE_succ]
 split_ifs with h
 · rw [Finset.sum_insert,add_comm]
   intro hm
   have:=(Nat.mem_primesLE.mp hm).1
   omega
 · simp
lemma sum_inv_primes_sdiff_le {A B:ℕ} (hA:2≤ A) (hAB:A≤ B) :
  ∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p ≤
   Real.log (Real.log B) - Real.log (Real.log A)+5:=by
 set S:ℕ→ ℝ:=fun n=>∑ p∈Nat.primesLE n,Real.log p / p
 set F:ℕ→ ℝ:=fun n=>∑ p∈Nat.primesLE n,(1:ℝ) / p
 have hsub:Nat.primesLE A ⊆ Nat.primesLE B:=fun p hp=>by
  rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hAB,hp.2⟩
 have hFdiff:∑ p∈Nat.primesLE B \ Nat.primesLE A,(1:ℝ) / p=F B - F A:=by
  have:=Finset.sum_sdiff hsub (f:=fun p:ℕ=>(1:ℝ) / p)
  linarith
 rw [hFdiff]
 have htele:∀ n,A≤ n →
   F n - F A - S n / Real.log n+S A / Real.log A ≤
    (Real.log (Real.log n) - Real.log (Real.log A)) +
      Real.log 4*(1 / Real.log A - 1 / Real.log n):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>simp
  | succ k hk ih =>
   have hk2:(2:ℝ)≤ k:=by exact_mod_cast (hA.trans hk)
   have hlogk:0< Real.log (k:ℝ):=Real.log_pos (by linarith)
   have hlogk1:Real.log (k:ℝ)≤ Real.log ((k+1:ℕ):ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
   have hlogk1_pos:0< Real.log ((k+1:ℕ):ℝ):=lt_of_lt_of_le hlogk hlogk1
   have hstepF:F (k+1) - F k=(S (k+1) - S k) / Real.log ((k+1:ℕ):ℝ):=by
    dsimp only [F,S]
    rw [sum_primesLE_succ,sum_primesLE_succ]
    split_ifs with hp
    · have hl:0< Real.log ((k+1:ℕ):ℝ):=hlogk1_pos
      field_simp; ring
    · simp
   have hident:(F (k+1) - F A - S (k+1) / Real.log ((k+1:ℕ):ℝ)+S A / Real.log A) -
      (F k - F A - S k / Real.log k+S A / Real.log A) =
      S k*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)):=by
    have h1:F (k+1) - F k=(S (k+1) - S k) / Real.log ((k+1:ℕ):ℝ):=hstepF
    have:(F (k+1) - F A - S (k+1) / Real.log ((k+1:ℕ):ℝ)+S A / Real.log A) -
       (F k - F A - S k / Real.log k+S A / Real.log A) =
       (F (k+1) - F k) - (S (k+1) - S k) / Real.log ((k+1:ℕ):ℝ) +
        S k*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)):=by ring
    rw [this,h1]; ring
   have hdiff_nn:0≤1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ):=by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hlogk hlogk1
   have hSk:S k≤ Real.log k+Real.log 4:=sum_log_div_le_nat k
   have hlog_step:Real.log k*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)) ≤
      Real.log (Real.log ((k+1:ℕ):ℝ)) - Real.log (Real.log k):=by
    have hq:0< Real.log ((k+1:ℕ):ℝ) / Real.log k:=div_pos hlogk1_pos hlogk
    have hlo:=Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div,Real.log_div hlogk1_pos.ne' hlogk.ne'] at hlo
    have heq:Real.log k*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)) =
       1 - Real.log k / Real.log ((k+1:ℕ):ℝ):=by
      field_simp [hlogk.ne',hlogk1_pos.ne']
    linarith
   have hstep:S k*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)) ≤
      (Real.log (Real.log ((k+1:ℕ):ℝ)) - Real.log (Real.log k)) +
       Real.log 4*(1 / Real.log k - 1 / Real.log ((k+1:ℕ):ℝ)):=by
    have hmul:=mul_le_mul_of_nonneg_right hSk hdiff_nn
    linarith
   linarith
 have hB:=htele B hAB
 have hA2:(2:ℝ)≤ A:=by exact_mod_cast hA
 have hB2:(2:ℝ)≤ B:=by exact_mod_cast (hA.trans hAB)
 have hlogA:0< Real.log (A:ℝ):=Real.log_pos (by linarith)
 have hlogB:0< Real.log (B:ℝ):=Real.log_pos (by linarith)
 have hSA_nn:0≤ S A:=Finset.sum_nonneg fun p hp =>
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
   (Nat.cast_nonneg p)
 have hSB:S B / Real.log B≤1+Real.log 4 / Real.log 2:=by
  have h1:=sum_log_div_le_nat B
  have h2:S B / Real.log B≤(Real.log B+Real.log 4) / Real.log B :=
   div_le_div_of_nonneg_right h1 hlogB.le
  have h3:(Real.log B+Real.log 4) / Real.log B=1+Real.log 4 / Real.log B:=by
   field_simp [hlogB.ne']
  have h4:Real.log 4 / Real.log B≤ Real.log 4 / Real.log 2 :=
   div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hB2)
  linarith
 have hlog4_div:Real.log 4 / Real.log 2=2:=by
  have:Real.log (4:ℝ)=Real.log ((2:ℝ)^(2:ℕ)):=by norm_num
  rw [this,Real.log_pow]
  have h2pos:(0:ℝ)< Real.log 2:=Real.log_pos (by norm_num)
  field_simp [h2pos.ne']
  norm_num
 have hlog4A:Real.log 4*(1 / Real.log A - 1 / Real.log B)≤2:=by
  have h1:1 / Real.log A - 1 / Real.log B≤1 / Real.log 2:=by
   have h0:0≤1 / Real.log B:=by positivity
   have hle:1 / Real.log A≤1 / Real.log 2 :=
    one_div_le_one_div_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hA2)
   linarith
  have h2:=mul_le_mul_of_nonneg_left h1 (Real.log_nonneg (by norm_num:(1:ℝ)≤4))
  have h3:Real.log 4*(1 / Real.log 2)=Real.log 4 / Real.log 2:=by ring
  linarith
 have hSA_div:0≤ S A / Real.log A:=div_nonneg hSA_nn hlogA.le
 linarith
noncomputable def H_harm (N:ℕ):ℝ:=∑ m∈Finset.Icc 1 N,(1:ℝ) / m
noncomputable def H_cop (K N:ℕ):ℝ :=
 ∑ m∈(Finset.Icc 1 N).filter (fun m=>Nat.Coprime m K),(1:ℝ) / m
noncomputable def M_sqf (K N:ℕ):ℝ :=
 ∑ n∈(Finset.Icc 1 N).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
  (1:ℝ) / (n.totient:ℝ)
lemma H_cop_mono (K:ℕ) {N₁ N₂:ℕ} (h:N₁≤ N₂):H_cop K N₁≤ H_cop K N₂:=by
 apply Finset.sum_le_sum_of_subset_of_nonneg
 · intro m hm; simp only [mem_filter,mem_Icc] at hm ⊢; exact ⟨⟨hm.1.1,hm.1.2.trans h⟩,hm.2⟩
 · intro m _ _; positivity
lemma log_succ_le_H_harm (N:ℕ):Real.log ((N+1:ℕ):ℝ)≤ H_harm N:=by
 induction N with
 | zero=>simp [H_harm]
 | succ k ih =>
  have hsplit:H_harm (k+1)=H_harm k+1 / ((k+1:ℕ):ℝ):=by
   dsimp only [H_harm]
   have:Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k):=by
    ext m; simp only [mem_Icc,mem_insert]; omega
   rw [this,Finset.sum_insert (by simp),add_comm]
  rw [hsplit]
  have hk1:(0:ℝ)<(k+1:ℕ):=by positivity
  have hk2:(0:ℝ)<(k+2:ℕ):=by positivity
  have hstep:Real.log ((k+2:ℕ):ℝ) - Real.log ((k+1:ℕ):ℝ) ≤
    1 / ((k+1:ℕ):ℝ):=by
   rw [← Real.log_div hk2.ne' hk1.ne']
   have hle:=Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
   have heq:((k+2:ℕ):ℝ) / ((k+1:ℕ):ℝ) - 1=1 / ((k+1:ℕ):ℝ):=by
    push_cast; field_simp [hk1.ne']; ring
   linarith
  linarith
lemma H_harm_le_log_add_one (N:ℕ) (hN:1≤ N):H_harm N≤ Real.log (N:ℝ)+1:=by
 induction N,hN using Nat.le_induction with
 | base=>simp [H_harm]
 | succ k hk ih =>
  have hsplit:H_harm (k+1)=H_harm k+1 / ((k+1:ℕ):ℝ):=by
   dsimp only [H_harm]
   have:Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k):=by
    ext m; simp only [mem_Icc,mem_insert]; omega
   rw [this,Finset.sum_insert (by simp),add_comm]
  rw [hsplit]
  have hkpos:(0:ℝ)< k:=by exact_mod_cast hk
  have hk1pos:(0:ℝ)<(k+1:ℕ):=by positivity
  have hstep:1 / ((k+1:ℕ):ℝ)≤ Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ):=by
   rw [← Real.log_div hk1pos.ne' hkpos.ne']
   have hlo:=Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
   rw [inv_div] at hlo
   have heq:1 - (k:ℝ) / ((k+1:ℕ):ℝ)=1 / ((k+1:ℕ):ℝ):=by
    push_cast; field_simp [hk1pos.ne']; ring
   linarith
  linarith
lemma H_harm_sub_le_log_add_one (N a:ℕ) (hN:1≤ N) (ha:1≤ a) :
   H_harm N - H_harm (N / a)≤ Real.log (a:ℝ)+1:=by
 by_cases hle:a≤ N
 · have hdiv_pos:1≤ N / a:=Nat.div_pos hle ha
   have h1:=H_harm_le_log_add_one N hN
   have h2:=log_succ_le_H_harm (N / a)
   have h3:(N:ℝ) / (a:ℝ)≤((N / a+1:ℕ):ℝ):=by
    have ha_pos:(0:ℝ)< a:=by exact_mod_cast ha
    have hlt:=Nat.lt_div_mul_add (a:=N) ha
    have hlt':(N:ℝ)<((N / a:ℕ):ℝ)*a+a:=by exact_mod_cast hlt
    rw [div_le_iff₀ ha_pos]; push_cast; linarith
   have hlog:Real.log (N:ℝ) - Real.log (a:ℝ)≤ Real.log ((N / a+1:ℕ):ℝ):=by
    rw [← Real.log_div (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h3
   linarith
 · have hdiv0:N / a=0:=Nat.div_eq_of_lt (by omega)
   rw [hdiv0]
   have h0:H_harm 0=0:=by simp [H_harm]
   rw [h0,sub_zero]
   have h1:=H_harm_le_log_add_one N hN
   have h2:Real.log (N:ℝ)≤ Real.log (a:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega:N≤ a))
   linarith
lemma H_cop_sub_le_log_add_one (K N a:ℕ) (hN:1≤ N) (ha:1≤ a) :
  H_cop K N - H_cop K (N / a)≤ Real.log (a:ℝ)+1:=by
 have hsub:(Finset.Icc 1 (N / a)).filter (fun m=>Nat.Coprime m K) ⊆
    (Finset.Icc 1 N).filter (fun m=>Nat.Coprime m K):=by
  intro m hm
  simp only [mem_filter,mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1,hm.1.2.trans (Nat.div_le_self N a)⟩,hm.2⟩
 have hsub2:Finset.Icc 1 (N / a) ⊆ Finset.Icc 1 N:=by
  intro m hm; simp only [mem_Icc] at hm ⊢; exact ⟨hm.1,hm.2.trans (Nat.div_le_self N a)⟩
 have hd1:H_cop K N - H_cop K (N / a) =
    ∑ m∈((Finset.Icc 1 N).filter (fun m=>Nat.Coprime m K)) \
     ((Finset.Icc 1 (N / a)).filter (fun m=>Nat.Coprime m K)),(1:ℝ) / m:=by
  dsimp only [H_cop]
  have:=Finset.sum_sdiff hsub (f:=fun m:ℕ=>(1:ℝ) / m)
  linarith
 have hd2:H_harm N - H_harm (N / a) =
    ∑ m∈(Finset.Icc 1 N) \ (Finset.Icc 1 (N / a)),(1:ℝ) / m:=by
  dsimp only [H_harm]
  have:=Finset.sum_sdiff hsub2 (f:=fun m:ℕ=>(1:ℝ) / m)
  linarith
 have hle:H_cop K N - H_cop K (N / a)≤ H_harm N - H_harm (N / a):=by
  rw [hd1,hd2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_filter] at hm
    rw [Finset.mem_sdiff]
    exact ⟨hm.1.1,fun h=>hm.2 ⟨h,hm.1.2⟩⟩
  · intro m _ _; positivity
 exact hle.trans (H_harm_sub_le_log_add_one N a hN ha)
private lemma geom_sum_inv_prime (p:ℕ) (hp:p.Prime) (k:ℕ) :
  ∑ j∈Finset.range (k+1),(1:ℝ) / ((p:ℝ)^j) =
   ((p:ℝ) / ((p:ℝ) - 1))*(1 - (1:ℝ) / ((p:ℝ)^(k+1))):=by
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have h1:(1:ℝ) / (p:ℝ) ≠ 1:=by
  rw [ne_eq,div_eq_one_iff_eq (by linarith)]; linarith
 have hgeom:=geom_sum_eq h1 (k+1)
 have hrew:(∑ j∈Finset.range (k+1),(1:ℝ) / ((p:ℝ)^j)) =
   ∑ j∈Finset.range (k+1),((1:ℝ) / (p:ℝ))^j:=by
  apply Finset.sum_congr rfl; intro j _; rw [one_div_pow]
 rw [hrew,hgeom,one_div_pow]
 have hp0:(p:ℝ) ≠ 0:=by linarith
 have hpm1:(p:ℝ) - 1 ≠ 0:=by linarith
 have h1mp:(1:ℝ) - (p:ℝ) ≠ 0:=by linarith
 have h1p1:(1:ℝ) / (p:ℝ) - 1=(1 - (p:ℝ)) / (p:ℝ):=by field_simp [hp0]
 rw [h1p1]
 field_simp [hp0,hpm1,h1mp]
 ring
private lemma geom_sum_mul_inv_prime_le (p:ℕ) (hp:p.Prime) (k:ℕ) :
  ∑ j∈Finset.range (k+1),(j:ℝ) / ((p:ℝ)^j) ≤
   ((p:ℝ) / ((p:ℝ) - 1))*(1 / ((p:ℝ) - 1)):=by
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have hp0:(0:ℝ)< p:=by linarith
 have hpm1:(0:ℝ)<(p:ℝ) - 1:=by linarith
 have hident:((p:ℝ) - 1) / (p:ℝ) *
   (∑ j∈Finset.range (k+1),(j:ℝ) / ((p:ℝ)^j)) =
   (1 / (p:ℝ))*(∑ j∈Finset.range k,(1:ℝ) / ((p:ℝ)^j)) -
    (k:ℝ) / ((p:ℝ)^(k+1)):=by
  induction k with
  | zero=>simp
  | succ m ih =>
   rw [Finset.sum_range_succ (f:=fun j=>(j:ℝ) / ((p:ℝ)^j)),mul_add,ih,
    Finset.sum_range_succ (f:=fun j=>(1:ℝ) / ((p:ℝ)^j)),mul_add]
   have hpow1:(p:ℝ)^(m+1)=(p:ℝ)^m*(p:ℝ):=pow_succ (p:ℝ) m
   have hpow2:(p:ℝ)^(m+2)=(p:ℝ)^m*(p:ℝ)^2:=by rw [pow_succ,pow_succ]; ring
   have hpm:(p:ℝ)^m ≠ 0:=pow_ne_zero m hp0.ne'
   push_cast
   rw [hpow1,hpow2]
   field_simp [hp0.ne',hpm]
   ring
 have hstep:((p:ℝ) - 1) / (p:ℝ) *
   (∑ j∈Finset.range (k+1),(j:ℝ) / ((p:ℝ)^j)) ≤
   (1 / (p:ℝ))*(∑ j∈Finset.range (k+1),(1:ℝ) / ((p:ℝ)^j)):=by
  rw [hident]
  have hsub:∑ j∈Finset.range k,(1:ℝ) / ((p:ℝ)^j) ≤
    ∑ j∈Finset.range (k+1),(1:ℝ) / ((p:ℝ)^j):=by
   rw [Finset.sum_range_succ]; linarith [show (0:ℝ)≤1 / ((p:ℝ)^k) by positivity]
  have h1:=mul_le_mul_of_nonneg_left hsub (by positivity:(0:ℝ)≤1 / (p:ℝ))
  have h2:(0:ℝ)≤(k:ℝ) / ((p:ℝ)^(k+1)):=by positivity
  linarith
 have hgeom:=geom_sum_inv_prime p hp k
 have hle:∑ j∈Finset.range (k+1),(1:ℝ) / ((p:ℝ)^j)≤(p:ℝ) / ((p:ℝ) - 1):=by
  rw [hgeom]
  have hsub:1 - (1:ℝ) / ((p:ℝ)^(k+1))≤1:=by
   have:(0:ℝ)≤1 / ((p:ℝ)^(k+1)):=by positivity
   linarith
  have:=mul_le_mul_of_nonneg_left hsub (div_nonneg hp0.le hpm1.le)
  linarith
 have hcomb:((p:ℝ) - 1) / (p:ℝ) *
   (∑ j∈Finset.range (k+1),(j:ℝ) / ((p:ℝ)^j)) ≤
   (1 / (p:ℝ))*((p:ℝ) / ((p:ℝ) - 1)) :=
  hstep.trans (mul_le_mul_of_nonneg_left hle (by positivity))
 have hpos:(0:ℝ)<((p:ℝ) - 1) / (p:ℝ):=div_pos hpm1 hp0
 have hfinal:=(le_div_iff₀' hpos).mpr hcomb
 refine hfinal.trans_eq ?_
 field_simp [hp0.ne',hpm1.ne']
private lemma totient_div_eq_prod (K:ℕ) (hK:1≤ K) :
  (K.totient:ℝ) / (K:ℝ)= ∏ p∈K.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=by
 have hK0:K ≠ 0:=by omega
 have htot:=Nat.totient_eq_mul_prod_factors K
 have hcast:(K.totient:ℚ)=(K:ℚ)* ∏ p∈K.primeFactors,(1 - (p:ℚ)⁻¹):=htot
 have hreal:(K.totient:ℝ)=(K:ℝ)* ∏ p∈K.primeFactors,(1 - (1:ℝ) / (p:ℝ)):=by
  have:=congrArg (Rat.cast (K:=ℝ)) hcast
  simpa [one_div] using this
 rw [hreal,mul_div_cancel_left₀ _ (by exact_mod_cast hK0)]
private lemma div_totient_eq_prod (K:ℕ) (hK:1≤ K) :
  (K:ℝ) / (K.totient:ℝ)= ∏ p∈K.primeFactors,((p:ℝ) / ((p:ℝ) - 1)):=by
 have hKpos:(0:ℝ)< K:=by exact_mod_cast hK
 have htotpos:(0:ℝ)< K.totient:=by exact_mod_cast Nat.totient_pos.mpr hK
 have h1:=totient_div_eq_prod K hK
 have hinv:(K:ℝ) / (K.totient:ℝ)=((K.totient:ℝ) / (K:ℝ))⁻¹:=by
  field_simp [hKpos.ne',htotpos.ne']
 rw [hinv,h1,← Finset.prod_inv_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
 field_simp [show (p:ℝ) ≠ 0 by linarith,show (p:ℝ) - 1 ≠ 0 by linarith]
private lemma factorization_prod_pow {S:Finset ℕ} (hS:∀ p∈S,p.Prime) (e:ℕ→ ℕ)
   {p:ℕ} (hp:p∈S) :
   (∏ q∈S,q^(e q)).factorization p=e p:=by
 have hne:∀ q∈S,q^(e q) ≠ 0:=fun q hq=>pow_ne_zero _ (hS q hq).ne_zero
 rw [Nat.factorization_prod hne]
 simp only [Finsupp.finsetSum_apply]
 rw [Finset.sum_eq_single p]
 · rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    (hS p hp).factorization_self,mul_one]
 · intro q hq hqp
   rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
   have hndvd:¬ p∣ q:=fun hd=>hqp ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hd).symm
   rw [Nat.factorization_eq_zero_of_not_dvd hndvd,mul_zero]
 · intro h; exact absurd hp h
private lemma factorization_prod_pow_of_not_mem {S:Finset ℕ} (hS:∀ p∈S,p.Prime)
   (e:ℕ→ ℕ) {p:ℕ} (hp:p ∉ S) :
   (∏ q∈S,q^(e q)).factorization p=0:=by
 have hne:∀ q∈S,q^(e q) ≠ 0:=fun q hq=>pow_ne_zero _ (hS q hq).ne_zero
 rw [Nat.factorization_prod hne]
 simp only [Finsupp.finsetSum_apply]
 apply Finset.sum_eq_zero
 intro q hq
 rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
 have hqp:q ≠ p:=fun h=>hp (h ▸ hq)
 by_cases hpp:p.Prime
 · have hndvd:¬ p∣ q:=fun hd=>hqp ((Nat.prime_dvd_prime_iff_eq hpp (hS q hq)).mp hd).symm
   rw [Nat.factorization_eq_zero_of_not_dvd hndvd,mul_zero]
 · rw [Nat.factorization_eq_zero_of_not_prime q hpp,mul_zero]
private lemma factorization_prod_pow_subtype {S:Finset ℕ} (hS:∀ p∈S,p.Prime)
  (e:↥S→ ℕ) {p:ℕ} (hp:p∈S) :
  (∏ q:↥S,(q:ℕ)^(e q)).factorization p=e ⟨p,hp⟩:=by
 have hrew:(∏ q:↥S,(q:ℕ)^(e q)) =
   ∏ q∈S,q^(if hq:q∈S then e ⟨q,hq⟩ else 0):=by
  rw [Finset.univ_eq_attach,← Finset.prod_attach S (fun q=>q^(if hq:q∈S then e ⟨q,hq⟩ else 0))]
  apply Finset.prod_congr rfl
  intro q _; simp [q.2]
 rw [hrew,factorization_prod_pow hS _ hp]
 simp [hp]
private lemma factorization_prod_pow_subtype_not_mem {S:Finset ℕ} (hS:∀ p∈S,p.Prime)
  (e:↥S→ ℕ) {p:ℕ} (hp:p ∉ S) :
  (∏ q:↥S,(q:ℕ)^(e q)).factorization p=0:=by
 have hrew:(∏ q:↥S,(q:ℕ)^(e q)) =
   ∏ q∈S,q^(if hq:q∈S then e ⟨q,hq⟩ else 0):=by
  rw [Finset.univ_eq_attach,← Finset.prod_attach S (fun q=>q^(if hq:q∈S then e ⟨q,hq⟩ else 0))]
  apply Finset.prod_congr rfl
  intro q _; simp [q.2]
 rw [hrew,factorization_prod_pow_of_not_mem hS _ hp]
private lemma H_harm_eq_sum_smooth (K N k:ℕ) (hK:1≤ K) (hk:N≤ k) :
   H_harm N =
    ∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1)),
      (1 / ((∏ p:↥(K.primeFactors),(p:ℕ)^(e p):ℕ):ℝ)) *
       H_cop K (N / (∏ p:↥(K.primeFactors),(p:ℕ)^(e p))):=by
 set E:=Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1))
 let a:(↥(K.primeFactors)→ ℕ)→ ℕ:=fun e=>∏ p:↥(K.primeFactors),(p:ℕ)^(e p)
 have ha_pos:∀ e,0< a e:=fun e =>
   Finset.prod_pos fun p _=>pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
 have hrhs:∑ e∈E,(1 / ((a e:ℕ):ℝ))*H_cop K (N / a e) =
    ∑ x∈E.sigma (fun e=>(Finset.Icc 1 (N / a e)).filter (fun b=>Nat.Coprime b K)),
      (1:ℝ) / ((a x.1*x.2:ℕ):ℝ):=by
   rw [Finset.sum_sigma]
   apply Finset.sum_congr rfl
   intro e _
   dsimp only [H_cop]
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro b _
   push_cast; ring
 rw [hrhs]
 dsimp only [H_harm]
 symm
 refine Finset.sum_nbij (fun x=>a x.1*x.2) ?_ ?_ ?_ ?_
 · intro x hx
   simp only [Finset.mem_sigma,mem_filter,mem_Icc] at hx
   have h1:1≤ a x.1*x.2:=Nat.mul_pos (ha_pos x.1) hx.2.1.1
   have h2:a x.1*x.2≤ N:=(Nat.mul_le_mul_left (a x.1) hx.2.1.2).trans (Nat.mul_div_le N (a x.1))
   exact Finset.mem_Icc.mpr ⟨h1,h2⟩
 · intro x hx y hy hxy
   simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc] at hx hy
   have h_eq_e:x.1=y.1:=by
    funext p
    have hfx:=congrArg (fun n=>n.factorization (p:ℕ)) hxy
    rw [Nat.factorization_mul (ha_pos x.1).ne' (by omega),
       Nat.factorization_mul (ha_pos y.1).ne' (by omega),
       Finsupp.add_apply,Finsupp.add_apply] at hfx
    have hbx:x.2.factorization (p:ℕ)=0:=by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hp_dvd_K:(p:ℕ)∣ K:=Nat.dvd_of_mem_primeFactors p.2
      have hp_dvd_gcd:(p:ℕ)∣ Nat.gcd x.2 K:=Nat.dvd_gcd hdvd hp_dvd_K
      rw [hx.2.2.gcd_eq_one] at hp_dvd_gcd
      exact (Nat.prime_of_mem_primeFactors p.2).not_dvd_one hp_dvd_gcd
    have hby:y.2.factorization (p:ℕ)=0:=by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hp_dvd_K:(p:ℕ)∣ K:=Nat.dvd_of_mem_primeFactors p.2
      have hp_dvd_gcd:(p:ℕ)∣ Nat.gcd y.2 K:=Nat.dvd_gcd hdvd hp_dvd_K
      rw [hy.2.2.gcd_eq_one] at hp_dvd_gcd
      exact (Nat.prime_of_mem_primeFactors p.2).not_dvd_one hp_dvd_gcd
    have hax:(a x.1).factorization (p:ℕ)=x.1 p :=
      factorization_prod_pow_subtype (fun q hq=>Nat.prime_of_mem_primeFactors hq) x.1 p.2
    have hay:(a y.1).factorization (p:ℕ)=y.1 p :=
      factorization_prod_pow_subtype (fun q hq=>Nat.prime_of_mem_primeFactors hq) y.1 p.2
    omega
   have h_eq_b:x.2=y.2:=by
    dsimp only at hxy
    have ha_eq:a x.1=a y.1:=congrArg a h_eq_e
    rw [ha_eq] at hxy
    exact Nat.eq_of_mul_eq_mul_left (ha_pos y.1) hxy
   exact Sigma.ext h_eq_e (heq_of_eq h_eq_b)
 · intro m hm
   simp only [Finset.mem_coe,Finset.mem_Icc] at hm
   let e:↥(K.primeFactors)→ ℕ:=fun p=>m.factorization (p:ℕ)
   have ha_dvd:a e∣ m:=by
    rw [← Nat.factorization_le_iff_dvd (ha_pos e).ne' (by omega)]
    intro q
    by_cases hq:q∈K.primeFactors
    · rw [factorization_prod_pow_subtype (fun r hr=>Nat.prime_of_mem_primeFactors hr) e hq]
    · rw [factorization_prod_pow_subtype_not_mem (fun r hr=>Nat.prime_of_mem_primeFactors hr) e hq]
      exact Nat.zero_le _
   let b:ℕ:=m / a e
   have hab:a e*b=m:=Nat.mul_div_cancel' ha_dvd
   have he_mem:e∈E:=by
    simp only [E,Fintype.mem_piFinset,mem_range]
    intro p
    have hp2:2≤(p:ℕ):=(Nat.prime_of_mem_primeFactors p.2).two_le
    have hpow_le:(p:ℕ)^(e p)≤ m :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m (p:ℕ))
    have h2pow:e p<2^(e p):=Nat.lt_two_pow_self
    have hpow_ge:2^(e p)≤(p:ℕ)^(e p):=Nat.pow_le_pow_left hp2 _
    omega
   have hb_pos:1≤ b:=by
    have:0< a e*b:=by omega
    exact Nat.pos_of_mul_pos_left this
   have hb_le:b≤ N / a e:=by
    rw [Nat.le_div_iff_mul_le (ha_pos e),mul_comm,hab]
    exact hm.2
   have hb_cop:Nat.Coprime b K:=by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p,hp,hpdvd⟩:=Nat.exists_prime_and_dvd hne
    have hpb:p∣ b:=hpdvd.trans (Nat.gcd_dvd_left b K)
    have hpK:p∣ K:=hpdvd.trans (Nat.gcd_dvd_right b K)
    have hp_mem:p∈K.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpK,by omega⟩
    have hfm:=congrArg (fun n=>n.factorization p) hab
    rw [Nat.factorization_mul (ha_pos e).ne' (by omega),Finsupp.add_apply] at hfm
    have hfa:(a e).factorization p=m.factorization p :=
      factorization_prod_pow_subtype (fun r hr=>Nat.prime_of_mem_primeFactors hr) e hp_mem
    have hfb_pos:0< b.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp (by omega) hpb
    omega
   refine ⟨⟨e,b⟩,?_,hab⟩
   simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter,Finset.mem_Icc]
   exact ⟨he_mem,⟨hb_pos,hb_le⟩,hb_cop⟩
 · intro x _; rfl
lemma H_cop_bounds (K N:ℕ) (hK:1≤ K) (hN:1≤ N) :
    ((K.totient:ℝ) / (K:ℝ))*H_harm N≤ H_cop K N ∧
      H_cop K N≤((K.totient:ℝ) / (K:ℝ))*H_harm N+1 +
        ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1):=by
  set αK:=(K.totient:ℝ) / (K:ℝ)
  have hKpos:(0:ℝ)< K:=by exact_mod_cast hK
  have htotpos:(0:ℝ)< K.totient:=by exact_mod_cast Nat.totient_pos.mpr hK
  have hαpos:0< αK:=div_pos htotpos hKpos
  have hinv_eq:(K:ℝ) / (K.totient:ℝ)= ∏ p∈K.primeFactors,((p:ℝ) / ((p:ℝ) - 1)) :=
    div_totient_eq_prod K hK
  have hsum_inv:∀ k:ℕ,
      ∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1)),
        (1 / ((∏ p:↥(K.primeFactors),(p:ℕ)^(e p):ℕ):ℝ)) =
      ((K:ℝ) / (K.totient:ℝ)) *
        ∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))):=by
    intro k
    have h1:∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1)),
        (1 / ((∏ p:↥(K.primeFactors),(p:ℕ)^(e p):ℕ):ℝ)) =
        ∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1)),
          ∏ p:↥(K.primeFactors),(1:ℝ) / (((p:ℕ):ℝ)^(e p)):=by
      apply Finset.sum_congr rfl; intro e _
      push_cast; rw [one_div,← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [one_div]
    rw [h1,← Finset.prod_univ_sum (t:=fun _:↥(K.primeFactors)=>Finset.range (k+1))
      (f:=fun p j=>(1:ℝ) / (((p:ℕ):ℝ)^j))]
    have h2:∏ p:↥(K.primeFactors),∑ j∈Finset.range (k+1),(1:ℝ) / (((p:ℕ):ℝ)^j) =
        ∏ p∈K.primeFactors,(((p:ℝ) / ((p:ℝ) - 1))*(1 - (1:ℝ) / ((p:ℝ)^(k+1)))):=by
      rw [Finset.univ_eq_attach,← Finset.prod_attach K.primeFactors]
      apply Finset.prod_congr rfl
      intro p _
      exact geom_sum_inv_prime (p:ℕ) (Nat.prime_of_mem_primeFactors p.2) k
    rw [h2,Finset.prod_mul_distrib,hinv_eq]
  have hcancel:αK*((K:ℝ) / (K.totient:ℝ))=1:=by
    dsimp only [αK]; field_simp [hKpos.ne',htotpos.ne']
  constructor
  ·
    have hEq:=H_harm_eq_sum_smooth K N N hK le_rfl
    have hle1:H_harm N ≤
        (∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (N+1)),
          (1 / ((∏ p:↥(K.primeFactors),(p:ℕ)^(e p):ℕ):ℝ)))*H_cop K N:=by
      rw [hEq,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (H_cop_mono K (Nat.div_le_self N _)) (by positivity)
    have hprod_le:∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(N+1)))≤1:=by
      apply Finset.prod_le_one
      · intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have:(1:ℝ) / ((p:ℝ)^(N+1))≤1:=by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        linarith
      · intro p _
        have:(0:ℝ)≤1 / ((p:ℝ)^(N+1)):=by positivity
        linarith
    have hsum_le:∑ e∈Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (N+1)),
        (1 / ((∏ p:↥(K.primeFactors),(p:ℕ)^(e p):ℕ):ℝ))≤(K:ℝ) / (K.totient:ℝ):=by
      rw [hsum_inv N]
      have:=mul_le_mul_of_nonneg_left hprod_le (div_nonneg hKpos.le htotpos.le)
      linarith
    have hHcop_nn:0≤ H_cop K N:=Finset.sum_nonneg fun _ _=>by positivity
    have hcomb:H_harm N≤((K:ℝ) / (K.totient:ℝ))*H_cop K N :=
      hle1.trans (mul_le_mul_of_nonneg_right hsum_le hHcop_nn)
    have hmul:=mul_le_mul_of_nonneg_left hcomb hαpos.le
    rw [← mul_assoc,hcancel,one_mul] at hmul
    exact hmul
  ·
    have hbound_k:∀ k:ℕ,N≤ k →
        ((K:ℝ) / (K.totient:ℝ)) *
            (∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))))*H_cop K N -
          H_harm N ≤
        ((K:ℝ) / (K.totient:ℝ)) *
          (1+ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1)):=by
      intro k hk
      set E:=Fintype.piFinset (fun _:↥(K.primeFactors)=>Finset.range (k+1))
      let a:(↥(K.primeFactors)→ ℕ)→ ℕ:=fun e=>∏ p:↥(K.primeFactors),(p:ℕ)^(e p)
      have ha_pos:∀ e,1≤ a e:=fun e =>
        Finset.prod_pos fun p _=>pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
      rw [← hsum_inv k,H_harm_eq_sum_smooth K N k hK hk,Finset.sum_mul,← Finset.sum_sub_distrib]
      have hstep:∑ e∈E,((1 / ((a e:ℕ):ℝ))*H_cop K N - (1 / ((a e:ℕ):ℝ))*H_cop K (N / a e)) ≤
          ∑ e∈E,(1 / ((a e:ℕ):ℝ))*(Real.log (a e:ℝ)+1):=by
        apply Finset.sum_le_sum
        intro e _
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (H_cop_sub_le_log_add_one K N (a e) hN (ha_pos e)) (by positivity)
      have hsplit:∑ e∈E,(1 / ((a e:ℕ):ℝ))*(Real.log (a e:ℝ)+1) =
          (∑ e∈E,(1 / ((a e:ℕ):ℝ))*Real.log (a e:ℝ)) +
            (∑ e∈E,1 / ((a e:ℕ):ℝ)):=by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
      have hprod_le:∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1)))≤1:=by
        apply Finset.prod_le_one
        · intro p hp
          have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have:(1:ℝ) / ((p:ℝ)^(k+1))≤1:=by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
          linarith
        · intro p _
          have:(0:ℝ)≤1 / ((p:ℝ)^(k+1)):=by positivity
          linarith
      have h1_le:∑ e∈E,1 / ((a e:ℕ):ℝ)≤(K:ℝ) / (K.totient:ℝ):=by
        rw [hsum_inv k]
        have:=mul_le_mul_of_nonneg_left hprod_le (div_nonneg hKpos.le htotpos.le)
        linarith
      have hlog_le:∑ e∈E,(1 / ((a e:ℕ):ℝ))*Real.log (a e:ℝ) ≤
          ((K:ℝ) / (K.totient:ℝ)) *
            ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1):=by
        have hlog_expand:∀ e:↥(K.primeFactors)→ ℕ,
            Real.log (a e:ℝ)= ∑ p:↥(K.primeFactors),((e p:ℝ)*Real.log (p:ℝ)):=by
          intro e
          dsimp only [a]
          push_cast
          rw [Real.log_prod (fun p _=>pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).ne_zero))]
          apply Finset.sum_congr rfl; intro p _; rw [Real.log_pow]
        have hswap:∑ e∈E,(1 / ((a e:ℕ):ℝ))*Real.log (a e:ℝ) =
            ∑ p:↥(K.primeFactors),Real.log (p:ℝ) *
              (∑ e∈E,((e p:ℝ) / ((a e:ℕ):ℝ))):=by
          trans ∑ e∈E,∑ p:↥(K.primeFactors),Real.log (p:ℝ)*((e p:ℝ) / ((a e:ℕ):ℝ))
          · apply Finset.sum_congr rfl; intro e _
            rw [hlog_expand e,Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
        rw [hswap,← Finset.sum_attach K.primeFactors,Finset.mul_sum,Finset.univ_eq_attach]
        apply Finset.sum_le_sum
        intro p _
        have hfact:∑ e∈E,((e p:ℝ) / ((a e:ℕ):ℝ)) =
            ∏ q:↥(K.primeFactors),
              ∑ j∈Finset.range (k+1),
                (if q=p then (j:ℝ) else 1) / (((q:ℕ):ℝ)^j):=by
          rw [Finset.prod_univ_sum]
          apply Finset.sum_congr rfl
          intro e _
          have hnum:(∏ q:↥(K.primeFactors),(if q=p then (e q:ℝ) else 1))=(e p:ℝ):=by
            rw [Finset.prod_eq_single p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro h; exact absurd (Finset.mem_univ p) h
          have hden:((a e:ℕ):ℝ)= ∏ q:↥(K.primeFactors),(((q:ℕ):ℝ)^(e q)):=by
            dsimp only [a]; push_cast; rfl
          rw [Finset.prod_div_distrib,hnum,hden]
        rw [hfact]
        have hterm_le:∏ q:↥(K.primeFactors),
              (∑ j∈Finset.range (k+1),(if q=p then (j:ℝ) else 1) / (((q:ℕ):ℝ)^j)) ≤
            ∏ q:↥(K.primeFactors),
              ((if q=p then (1:ℝ) / (((q:ℕ):ℝ) - 1) else 1) *
                (((q:ℕ):ℝ) / (((q:ℕ):ℝ) - 1))):=by
          apply Finset.prod_le_prod
          · intro q _; apply Finset.sum_nonneg; intro j _; split_ifs <;> positivity
          · intro q _
            have hqp:=Nat.prime_of_mem_primeFactors q.2
            by_cases h:q=p
            · subst h
              simpa [mul_comm] using geom_sum_mul_inv_prime_le (q:ℕ) hqp k
            · simp only [h,↓reduceIte,one_mul]
              rw [geom_sum_inv_prime (q:ℕ) hqp k]
              have hq2:(2:ℝ)≤(q:ℕ):=by exact_mod_cast hqp.two_le
              have hsub:1 - (1:ℝ) / (((q:ℕ):ℝ)^(k+1))≤1:=by
                have:(0:ℝ)≤1 / (((q:ℕ):ℝ)^(k+1)):=by positivity
                linarith
              have hqfrac:0≤((q:ℕ):ℝ) / (((q:ℕ):ℝ) - 1):=div_nonneg (by linarith) (by linarith)
              have:=mul_le_mul_of_nonneg_left hsub hqfrac
              linarith
        have hprod_eval:∏ q:↥(K.primeFactors),
              ((if q=p then (1:ℝ) / (((q:ℕ):ℝ) - 1) else 1) *
                (((q:ℕ):ℝ) / (((q:ℕ):ℝ) - 1))) =
            (1 / (((p:ℕ):ℝ) - 1))*((K:ℝ) / (K.totient:ℝ)):=by
          rw [Finset.prod_mul_distrib]
          have h1:(∏ q:↥(K.primeFactors),if q=p then (1:ℝ) / (((q:ℕ):ℝ) - 1) else 1) =
              1 / (((p:ℕ):ℝ) - 1):=by
            rw [Finset.prod_eq_single p]
            · simp
            · intro q _ hqp; simp [hqp]
            · intro h; exact absurd (Finset.mem_univ p) h
          have h2:(∏ q:↥(K.primeFactors),(((q:ℕ):ℝ) / (((q:ℕ):ℝ) - 1))) =
              (K:ℝ) / (K.totient:ℝ):=by
            rw [hinv_eq,Finset.univ_eq_attach,Finset.prod_attach K.primeFactors (fun q=>(q:ℝ) / ((q:ℝ) - 1))]
          rw [h1,h2]
        have hlogp_nn:0≤ Real.log ((p:ℕ):ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).one_lt.le)
        calc Real.log ((p:ℕ):ℝ)* _
            ≤ Real.log ((p:ℕ):ℝ)*((1 / (((p:ℕ):ℝ) - 1))*((K:ℝ) / (K.totient:ℝ))) :=
              mul_le_mul_of_nonneg_left (hterm_le.trans_eq hprod_eval) hlogp_nn
          _=((K:ℝ) / (K.totient:ℝ))*(Real.log ((p:ℕ):ℝ) / (((p:ℕ):ℝ) - 1)):=by ring
      linarith
    have htend:Tendsto (fun k:ℕ =>
        ((K:ℝ) / (K.totient:ℝ)) *
          (∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))))*H_cop K N - H_harm N)
        atTop (nhds (((K:ℝ) / (K.totient:ℝ))*1*H_cop K N - H_harm N)):=by
      have hprod_t:Tendsto (fun k:ℕ =>
          ∏ p∈K.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))))
          atTop (nhds (∏ _p∈K.primeFactors,(1:ℝ))):=by
        apply tendsto_finsetProd
        intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hinv_lt:|(1:ℝ) / (p:ℝ)| < 1:=by
          rw [abs_of_pos (by positivity),div_lt_one (by linarith)]; linarith
        have hpow:Tendsto (fun k:ℕ=>((1:ℝ) / (p:ℝ))^(k+1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt).comp (tendsto_add_atTop_nat 1)
        have hpow':Tendsto (fun k:ℕ=>(1:ℝ) / ((p:ℝ)^(k+1))) atTop (nhds 0) :=
          hpow.congr fun k=>by rw [one_div_pow]
        simpa using tendsto_const_nhds.sub hpow'
      simp only [Finset.prod_const_one] at hprod_t
      exact ((tendsto_const_nhds.mul hprod_t).mul tendsto_const_nhds).sub tendsto_const_nhds
    have hlim:((K:ℝ) / (K.totient:ℝ))*1*H_cop K N - H_harm N ≤
        ((K:ℝ) / (K.totient:ℝ)) *
          (1+ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1)) :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N,hbound_k⟩)
    have hmul:=mul_le_mul_of_nonneg_left hlim hαpos.le
    rw [mul_one,mul_sub,← mul_assoc,← mul_assoc,hcancel,one_mul,one_mul] at hmul
    linarith
private lemma sum_Ioc_inv_sq_le (D₀ N:ℕ) (hD:2≤ D₀) :
   ∑ p∈(Finset.Ioc D₀ N),(1:ℝ) / ((p:ℝ)^2)≤1 / (D₀:ℝ):=by
 by_cases hDN:D₀≤ N
 · have htele:∑ p∈Finset.Ioc D₀ N,(1:ℝ) / ((p:ℝ)*((p:ℝ) - 1)) =
     1 / (D₀:ℝ) - 1 / (N:ℝ):=by
    induction N,hDN using Nat.le_induction with
    | base=>simp
    | succ m hm ih =>
     have hsub:Finset.Ioc D₀ (m+1)=insert (m+1) (Finset.Ioc D₀ m):=by
      ext k; simp only [Finset.mem_Ioc,Finset.mem_insert]; omega
     rw [hsub,Finset.sum_insert (by simp),ih]
     have hm2:(2:ℝ)≤ m:=by exact_mod_cast (hD.trans hm)
     push_cast
     field_simp [show (m:ℝ) ≠ 0 by linarith,show (m:ℝ)+1 ≠ 0 by linarith]
     ring
   have hstep:∑ p∈Finset.Ioc D₀ N,(1:ℝ) / ((p:ℝ)^2) ≤
     ∑ p∈Finset.Ioc D₀ N,(1:ℝ) / ((p:ℝ)*((p:ℝ) - 1)):=by
    apply Finset.sum_le_sum
    intro p hp
    have hp_gt:D₀< p:=(Finset.mem_Ioc.mp hp).1
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (by omega:2≤ p)
    rw [one_div_le_one_div (by positivity) (by nlinarith)]
    nlinarith
   have hN0:(0:ℝ)≤1 / (N:ℝ):=by positivity
   linarith
 · have hemp:Finset.Ioc D₀ N= ∅:=Finset.Ioc_eq_empty (by omega)
   rw [hemp,Finset.sum_empty]
   positivity
lemma M_sqf_bounds (K D₀ N:ℕ) (_hK:1≤ K) (hD:2≤ D₀)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) :
    H_cop K N≤ M_sqf K N∧ M_sqf K N≤(1+2 / (D₀:ℝ))*H_cop K N:=by
  set S:=(Finset.Icc 1 N).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
  have hS_pos:∀ n∈S,1≤ n:=fun n hn=>(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  let B_set:ℕ→ ℕ→ Finset ℕ:=fun n k =>
    (Fintype.piFinset (fun _:↥(n.primeFactors)=>Finset.range (k+1))).image
      (fun e=>∏ p:↥(n.primeFactors),(p:ℕ)^(1+e p))
  have hB_inj:∀ (n k:ℕ),
      Set.InjOn (fun e:↥(n.primeFactors)→ ℕ=>∏ p:↥(n.primeFactors),(p:ℕ)^(1+e p))
        (Fintype.piFinset (fun _:↥(n.primeFactors)=>Finset.range (k+1)):Set _):=by
    intro n k e₁ _ e₂ _ heq
    funext p
    have h1:=congrArg (fun m=>m.factorization (p:ℕ)) heq
    rw [factorization_prod_pow_subtype (fun q hq=>Nat.prime_of_mem_primeFactors hq) (fun q=>1+e₁ q) p.2,
        factorization_prod_pow_subtype (fun q hq=>Nat.prime_of_mem_primeFactors hq) (fun q=>1+e₂ q) p.2] at h1
    simp only [Subtype.coe_eta] at h1
    omega
  have hB_sum:∀ n∈S,∀ k:ℕ,
      ∑ m∈B_set n k,(1:ℝ) / (m:ℝ) =
        (1 / (n.totient:ℝ)) *
          ∏ p∈n.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))):=by
    intro n hn k
    have hn1:1≤ n:=hS_pos n hn
    have hsqf:Squarefree n:=(Finset.mem_filter.mp hn).2.1
    dsimp only [B_set]
    rw [Finset.sum_image (hB_inj n k)]
    have h1:∑ e∈Fintype.piFinset (fun _:↥(n.primeFactors)=>Finset.range (k+1)),
        (1:ℝ) / ((∏ p:↥(n.primeFactors),(p:ℕ)^(1+e p):ℕ):ℝ) =
        (1 / (n:ℝ)) *
          ∑ e∈Fintype.piFinset (fun _:↥(n.primeFactors)=>Finset.range (k+1)),
            ∏ p:↥(n.primeFactors),(1:ℝ) / (((p:ℕ):ℝ)^(e p)):=by
      have hn_prod:(n:ℝ)= ∏ p:↥(n.primeFactors),((p:ℕ):ℝ):=by
        have hnat:n= ∏ p∈n.primeFactors,p :=
          (Nat.prod_primeFactors_of_squarefree hsqf).symm
        conv_lhs=>rw [hnat]
        push_cast
        rw [Finset.univ_eq_attach,Finset.prod_attach n.primeFactors (fun p=>(p:ℝ))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      push_cast
      rw [hn_prod,one_div,one_div,← Finset.prod_inv_distrib,← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [pow_add,pow_one,mul_inv,one_div]
    rw [h1,← Finset.prod_univ_sum (t:=fun _:↥(n.primeFactors)=>Finset.range (k+1))
      (f:=fun p j=>(1:ℝ) / (((p:ℕ):ℝ)^j))]
    have h2:∏ p:↥(n.primeFactors),∑ j∈Finset.range (k+1),(1:ℝ) / (((p:ℕ):ℝ)^j) =
        ∏ p∈n.primeFactors,(((p:ℝ) / ((p:ℝ) - 1))*(1 - (1:ℝ) / ((p:ℝ)^(k+1)))):=by
      rw [Finset.univ_eq_attach,← Finset.prod_attach n.primeFactors]
      apply Finset.prod_congr rfl
      intro p _
      exact geom_sum_inv_prime (p:ℕ) (Nat.prime_of_mem_primeFactors p.2) k
    rw [h2,Finset.prod_mul_distrib,← div_totient_eq_prod n hn1]
    have hn0:(n:ℝ) ≠ 0:=by exact_mod_cast (by omega:n ≠ 0)
    have htot0:(n.totient:ℝ) ≠ 0:=by exact_mod_cast (Nat.totient_pos.mpr hn1).ne'
    field_simp [hn0,htot0]
  have hB_rad:∀ n∈S,∀ k:ℕ,∀ m∈B_set n k,
      m.primeFactors=n.primeFactors∧1≤ m:=by
    intro n hn k m hm
    dsimp only [B_set] at hm
    obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hm
    have hm_pos:1≤ ∏ p:↥(n.primeFactors),(p:ℕ)^(1+e p) :=
      Finset.prod_pos fun p _=>pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
    refine ⟨?_,hm_pos⟩
    ext q
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq,hqdvd,_⟩
      by_contra hnot
      have hf0:=factorization_prod_pow_subtype_not_mem (S:=n.primeFactors)
        (fun r hr=>Nat.prime_of_mem_primeFactors hr) (fun r=>1+e r) hnot
      have hfpos:=Nat.Prime.factorization_pos_of_dvd hq (by omega) hqdvd
      omega
    · intro hq
      have hqp:=Nat.prime_of_mem_primeFactors hq
      have hf:=factorization_prod_pow_subtype (S:=n.primeFactors)
        (fun r hr=>Nat.prime_of_mem_primeFactors hr) (fun r=>1+e r) hq
      have hqdvd:q∣ ∏ p:↥(n.primeFactors),(p:ℕ)^(1+e p) :=
        (Nat.Prime.dvd_iff_one_le_factorization hqp (by omega)).mpr (by omega)
      exact ⟨hqp,hqdvd,by omega⟩
  have hB_disj:∀ k:ℕ,Set.PairwiseDisjoint (S:Set ℕ) (fun n=>B_set n k):=by
    intro k n₁ hn₁ n₂ hn₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have hr1:=(hB_rad n₁ hn₁ k m hm₁).1
    have hr2:=(hB_rad n₂ hn₂ k m hm₂).1
    have hsq1:Squarefree n₁:=(Finset.mem_filter.mp hn₁).2.1
    have hsq2:Squarefree n₂:=(Finset.mem_filter.mp hn₂).2.1
    have heq:n₁=n₂:=by
      rw [← Nat.prod_primeFactors_of_squarefree hsq1,← Nat.prod_primeFactors_of_squarefree hsq2,
        ← hr1,hr2]
    exact hne heq
  have hCop_sub:∀ k:ℕ,N≤ k →
      (Finset.Icc 1 N).filter (fun m=>Nat.Coprime m K) ⊆ S.biUnion (fun n=>B_set n k):=by
    intro k hk m hm
    simp only [Finset.mem_filter,Finset.mem_Icc] at hm
    let n:ℕ:=∏ p∈m.primeFactors,p
    have hn_dvd:n∣ m:=Nat.prod_primeFactors_dvd m
    have hn_pos:1≤ n:=Finset.prod_pos fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos
    have hn_le:n≤ N:=(Nat.le_of_dvd (by omega) hn_dvd).trans hm.1.2
    have hn_sqf:Squarefree n:=by
      have hnodup:m.primeFactors.val.Nodup:=m.primeFactors.nodup
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hp_dvd_m:p∣ m:=(dvd_trans (dvd_mul_left p p) hpp).trans hn_dvd
      have hf:n.factorization p≤1:=by
        by_cases hpm:p∈m.primeFactors
        · have:=factorization_prod_pow (S:=m.primeFactors)
            (fun q hq=>Nat.prime_of_mem_primeFactors hq) (fun _=>1) hpm
          simpa [n] using this.le
        · have:=factorization_prod_pow_of_not_mem (S:=m.primeFactors)
            (fun q hq=>Nat.prime_of_mem_primeFactors hq) (fun _=>1) hpm
          have h0:n.factorization p=0:=by simpa [n] using this
          omega
      have hf2:2≤ n.factorization p:=by
        have h1:p^2∣ n:=by simpa [sq] using hpp
        have h2:=(Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) (by omega)).mpr h1 p
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one] at h2
        exact h2
      omega
    have hn_cop:Nat.Coprime n K:=hm.2.coprime_dvd_left hn_dvd
    have hn_mem:n∈S:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos,hn_le⟩,hn_sqf,hn_cop⟩
    have hn_pf:n.primeFactors=m.primeFactors:=by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hpdvd,_⟩
        exact Nat.mem_primeFactors.mpr ⟨hp,hpdvd.trans hn_dvd,by omega⟩
      · intro hpm
        exact ⟨Nat.prime_of_mem_primeFactors hpm,Finset.dvd_prod_of_mem _ hpm,by omega⟩
    rw [Finset.mem_biUnion]
    refine ⟨n,hn_mem,?_⟩
    dsimp only [B_set]
    rw [Finset.mem_image]
    let e:↥(n.primeFactors)→ ℕ:=fun p=>m.factorization (p:ℕ) - 1
    refine ⟨e,?_,?_⟩
    · simp only [Fintype.mem_piFinset,Finset.mem_range]
      intro p
      have hpm:(p:ℕ)∈m.primeFactors:=hn_pf ▸ p.2
      have hpp:=Nat.prime_of_mem_primeFactors hpm
      have hpow_le:(p:ℕ)^(m.factorization (p:ℕ))≤ m :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m (p:ℕ))
      have h2pow:m.factorization (p:ℕ)<2^(m.factorization (p:ℕ)):=Nat.lt_two_pow_self
      have hge:2^(m.factorization (p:ℕ))≤(p:ℕ)^(m.factorization (p:ℕ)) :=
        Nat.pow_le_pow_left hpp.two_le _
      dsimp only [e]
      omega
    · apply Nat.eq_of_factorization_eq
        (Finset.prod_ne_zero_iff.mpr fun p _=>pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero)
        (by omega)
      intro q
      by_cases hqn:q∈n.primeFactors
      · rw [factorization_prod_pow_subtype (fun r hr=>Nat.prime_of_mem_primeFactors hr) (fun r=>1+e r) hqn]
        have hqm:q∈m.primeFactors:=hn_pf ▸ hqn
        have hpos:=Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqm)
          (by omega) (Nat.dvd_of_mem_primeFactors hqm)
        dsimp only [e]; omega
      · rw [factorization_prod_pow_subtype_not_mem (fun r hr=>Nat.prime_of_mem_primeFactors hr) (fun r=>1+e r) hqn]
        have hqm:q ∉ m.primeFactors:=fun h=>hqn (hn_pf.symm ▸ h)
        by_cases hqp:q.Prime
        · apply (Nat.factorization_eq_zero_of_not_dvd ?_).symm
          intro hqdvd
          exact hqm (Nat.mem_primeFactors.mpr ⟨hqp,hqdvd,by omega⟩)
        · exact (Nat.factorization_eq_zero_of_not_prime m hqp).symm
  have hU_sum:∀ k:ℕ,
      ∑ m∈S.biUnion (fun n=>B_set n k),(1:ℝ) / (m:ℝ) =
        ∑ n∈S,(1 / (n.totient:ℝ)) *
          ∏ p∈n.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))):=by
    intro k
    rw [Finset.sum_biUnion (hB_disj k)]
    exact Finset.sum_congr rfl fun n hn=>hB_sum n hn k
  have hU_le_M:∀ k:ℕ,
      ∑ m∈S.biUnion (fun n=>B_set n k),(1:ℝ) / (m:ℝ)≤ M_sqf K N:=by
    intro k
    rw [hU_sum k]
    dsimp only [M_sqf]
    apply Finset.sum_le_sum
    intro n hn
    have hprod_le:∏ p∈n.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1)))≤1:=by
      apply Finset.prod_le_one
      · intro p hp
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have:(1:ℝ) / ((p:ℝ)^(k+1))≤1:=by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
        linarith
      · intro p _
        have:(0:ℝ)≤1 / ((p:ℝ)^(k+1)):=by positivity
        linarith
    have:=mul_le_mul_of_nonneg_left hprod_le (by positivity:(0:ℝ)≤1 / (n.totient:ℝ))
    linarith
  constructor
  ·
    have h1:H_cop K N≤ ∑ m∈S.biUnion (fun n=>B_set n N),(1:ℝ) / (m:ℝ):=by
      dsimp only [H_cop]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hCop_sub N le_rfl) (fun _ _ _=>by positivity)
    exact h1.trans (hU_le_M N)
  ·
    have hbound_k:∀ k:ℕ,N≤ k →
        (∑ m∈S.biUnion (fun n=>B_set n k),(1:ℝ) / (m:ℝ)) - H_cop K N ≤
          (1 / (D₀:ℝ))*M_sqf K N:=by
      intro k hk
      set U_k:=S.biUnion (fun n=>B_set n k)
      set C_N:=(Finset.Icc 1 N).filter (fun m=>Nat.Coprime m K)
      have hdiff:(∑ m∈U_k,(1:ℝ) / (m:ℝ)) - H_cop K N =
          ∑ m∈U_k \ C_N,(1:ℝ) / (m:ℝ):=by
        dsimp only [H_cop]
        have:=Finset.sum_sdiff (hCop_sub k hk) (f:=fun m:ℕ=>(1:ℝ) / (m:ℝ))
        linarith
      rw [hdiff]
      have hcover:U_k \ C_N ⊆
          (Finset.Ioc D₀ N ×ˢ U_k).image (fun pm:ℕ × ℕ=>pm.1^2*pm.2):=by
        intro m hm
        rw [Finset.mem_sdiff] at hm
        obtain ⟨hmU,hmnotC⟩:=hm
        obtain ⟨n,hnS,hmB⟩:=Finset.mem_biUnion.mp hmU
        have hrad:=hB_rad n hnS k m hmB
        have hm_cop:Nat.Coprime m K:=by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p,hp,hpdvd⟩:=Nat.exists_prime_and_dvd hne
          have hpm:p∈m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp,hpdvd.trans (Nat.gcd_dvd_left m K),by omega⟩
          have hpn:p∈n.primeFactors:=hrad.1 ▸ hpm
          have hp_dvd_n:p∣ n:=Nat.dvd_of_mem_primeFactors hpn
          have hp_dvd_K:p∣ K:=hpdvd.trans (Nat.gcd_dvd_right m K)
          have hncop:Nat.Coprime n K:=(Finset.mem_filter.mp hnS).2.2
          have:=Nat.dvd_gcd hp_dvd_n hp_dvd_K
          rw [hncop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hm_gt:N< m:=by
          by_contra hle
          exact hmnotC (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad.2,by omega⟩,hm_cop⟩)
        have hex_p:∃ p∈n.primeFactors,2≤ m.factorization p:=by
          by_contra hall
          push Not at hall
          have hm_eq_n:m=n:=by
            have h1:m= ∏ p∈m.primeFactors,p^m.factorization p:=by
              rw [← Nat.support_factorization m]
              exact (Nat.prod_factorization_pow_eq_self (by omega:m ≠ 0)).symm
            have hsqf:Squarefree n:=(Finset.mem_filter.mp hnS).2.1
            have h2:=(Nat.prod_primeFactors_of_squarefree hsqf).symm
            rw [h1,h2,hrad.1]
            apply Finset.prod_congr rfl
            intro p hp
            have hpm:p∈m.primeFactors:=hrad.1.symm ▸ hp
            have hpos:=Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm)
              (by omega) (Nat.dvd_of_mem_primeFactors hpm)
            have hlt:=hall p hp
            have:m.factorization p=1:=by omega
            rw [this,pow_one]
          have hn_le:n≤ N:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
          omega
        obtain ⟨p,hpn,hp2⟩:=hex_p
        have hpp:p.Prime:=Nat.prime_of_mem_primeFactors hpn
        have hp_gt_D:D₀< p:=by
          by_contra hle
          have hpK:p∣ K:=hK_primes p hpp (by omega)
          have hpn_dvd:p∣ n:=Nat.dvd_of_mem_primeFactors hpn
          have hncop:Nat.Coprime n K:=(Finset.mem_filter.mp hnS).2.2
          have:=Nat.dvd_gcd hpn_dvd hpK
          rw [hncop.gcd_eq_one] at this
          exact hpp.not_dvd_one this
        have hp_le_N:p≤ N :=
          (Nat.le_of_dvd (hS_pos n hnS) (Nat.dvd_of_mem_primeFactors hpn)).trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
        have hp2_dvd:p^2∣ m:=by
          rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpp.ne_zero) (by omega)]
          intro q
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
          by_cases hqp:q=p
          · subst hqp; rw [hpp.factorization_self,mul_one]; exact hp2
          · by_cases hqp':q.Prime
            · have hndvd:¬ q∣ p:=fun hd=>hqp ((Nat.prime_dvd_prime_iff_eq hqp' hpp).mp hd)
              rw [Nat.factorization_eq_zero_of_not_dvd hndvd,mul_zero]; exact Nat.zero_le _
            · rw [Nat.factorization_eq_zero_of_not_prime p hqp',mul_zero]; exact Nat.zero_le _
        let m':ℕ:=m / p^2
        have hm'_eq:p^2*m'=m:=Nat.mul_div_cancel' hp2_dvd
        have hm'_pos:1≤ m':=by
          have:0< p^2*m':=by omega
          exact Nat.pos_of_mul_pos_left this
        have hm'_mem:m'∈U_k:=by
          let n':ℕ:=∏ q∈m'.primeFactors,q
          have hm'_pf_sub:m'.primeFactors ⊆ n.primeFactors:=by
            intro q hq
            rw [← hrad.1]
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
              (Nat.dvd_of_mem_primeFactors hq).trans ⟨p^2,by linarith [hm'_eq]⟩,by omega⟩
          have hn'_dvd_n:n'∣ n:=by
            have hsqf:Squarefree n:=(Finset.mem_filter.mp hnS).2.1
            rw [← Nat.prod_primeFactors_of_squarefree hsqf]
            exact Finset.prod_dvd_prod_of_subset _ _ _ hm'_pf_sub
          have hn'_pos:1≤ n':=Finset.prod_pos fun q hq=>(Nat.prime_of_mem_primeFactors hq).pos
          have hn'_le:n'≤ N :=
            (Nat.le_of_dvd (hS_pos n hnS) hn'_dvd_n).trans
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
          have hn'_sqf:Squarefree n' :=
            (Finset.mem_filter.mp hnS).2.1.squarefree_of_dvd hn'_dvd_n
          have hn'_cop:Nat.Coprime n' K :=
            (Finset.mem_filter.mp hnS).2.2.coprime_dvd_left hn'_dvd_n
          have hn'_mem:n'∈S :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn'_pos,hn'_le⟩,hn'_sqf,hn'_cop⟩
          have hn'_pf:n'.primeFactors=m'.primeFactors:=by
            ext q
            rw [Nat.mem_primeFactors]
            constructor
            · rintro ⟨hq,hqdvd,_⟩
              exact Nat.mem_primeFactors.mpr ⟨hq,hqdvd.trans (Nat.prod_primeFactors_dvd m'),by omega⟩
            · intro hqm'
              exact ⟨Nat.prime_of_mem_primeFactors hqm',Finset.dvd_prod_of_mem _ hqm',by omega⟩
          rw [Finset.mem_biUnion]
          refine ⟨n',hn'_mem,?_⟩
          dsimp only [B_set] at hmB ⊢
          obtain ⟨e,he,hm_prod⟩:=Finset.mem_image.mp hmB
          rw [Finset.mem_image]
          let e':↥(n'.primeFactors)→ ℕ:=fun q=>m'.factorization (q:ℕ) - 1
          refine ⟨e',?_,?_⟩
          · simp only [Fintype.mem_piFinset,Finset.mem_range] at he ⊢
            intro q
            have hqn:(q:ℕ)∈n.primeFactors:=hm'_pf_sub (hn'_pf ▸ q.2)
            have hfm_ge:m'.factorization (q:ℕ)≤ m.factorization (q:ℕ) :=
              (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr ⟨p^2,by linarith [hm'_eq]⟩ (q:ℕ)
            have hfm_eq:m.factorization (q:ℕ)=1+e ⟨q,hqn⟩:=by
              rw [← hm_prod]
              exact factorization_prod_pow_subtype (fun r hr=>Nat.prime_of_mem_primeFactors hr)
                (fun r=>1+e r) hqn
            have:=he ⟨q,hqn⟩
            dsimp only [e']; omega
          · apply Nat.eq_of_factorization_eq
              (Finset.prod_ne_zero_iff.mpr fun q _=>pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero)
              (by omega)
            intro q
            by_cases hqn':q∈n'.primeFactors
            · rw [factorization_prod_pow_subtype (fun r hr=>Nat.prime_of_mem_primeFactors hr)
                (fun r=>1+e' r) hqn']
              have hqm':q∈m'.primeFactors:=hn'_pf ▸ hqn'
              have hpos:=Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqm')
                (by omega) (Nat.dvd_of_mem_primeFactors hqm')
              dsimp only [e']; omega
            · rw [factorization_prod_pow_subtype_not_mem (fun r hr=>Nat.prime_of_mem_primeFactors hr)
                (fun r=>1+e' r) hqn']
              have hqm':q ∉ m'.primeFactors:=fun h=>hqn' (hn'_pf.symm ▸ h)
              by_cases hqp:q.Prime
              · apply (Nat.factorization_eq_zero_of_not_dvd ?_).symm
                intro hqdvd
                exact hqm' (Nat.mem_primeFactors.mpr ⟨hqp,hqdvd,by omega⟩)
              · exact (Nat.factorization_eq_zero_of_not_prime m' hqp).symm
        rw [Finset.mem_image]
        exact ⟨(p,m'),Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_D,hp_le_N⟩,hm'_mem⟩,hm'_eq⟩
      calc ∑ m∈U_k \ C_N,(1:ℝ) / (m:ℝ)
          ≤ ∑ m∈(Finset.Ioc D₀ N ×ˢ U_k).image (fun pm:ℕ × ℕ=>pm.1^2*pm.2),
              (1:ℝ) / (m:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _=>by positivity)
        _≤ ∑ pm∈Finset.Ioc D₀ N ×ˢ U_k,(1:ℝ) / ((pm.1^2*pm.2:ℕ):ℝ) :=
            Finset.sum_image_le_of_nonneg (f:=fun m:ℕ=>(1:ℝ) / (m:ℝ)) (fun _ _=>by positivity)
        _=(∑ p∈Finset.Ioc D₀ N,(1:ℝ) / ((p:ℝ)^2)) *
              (∑ m'∈U_k,(1:ℝ) / (m':ℝ)):=by
            rw [Finset.sum_product,Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m' _
            push_cast; ring
        _≤(1 / (D₀:ℝ))*M_sqf K N :=
            mul_le_mul (sum_Ioc_inv_sq_le D₀ N hD) (hU_le_M k)
              (Finset.sum_nonneg fun _ _=>by positivity) (by positivity)
    have htend:Tendsto (fun k:ℕ =>
        (∑ m∈S.biUnion (fun n=>B_set n k),(1:ℝ) / (m:ℝ)) - H_cop K N)
        atTop (nhds (M_sqf K N - H_cop K N)):=by
      have h1:Tendsto (fun k:ℕ =>
          ∑ n∈S,(1 / (n.totient:ℝ)) *
            ∏ p∈n.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))))
          atTop (nhds (∑ n∈S,(1 / (n.totient:ℝ))*1)):=by
        apply tendsto_finsetSum
        intro n _
        apply tendsto_const_nhds.mul
        have hprod_t:Tendsto (fun k:ℕ =>
            ∏ p∈n.primeFactors,(1 - (1:ℝ) / ((p:ℝ)^(k+1))))
            atTop (nhds (∏ _p∈n.primeFactors,(1:ℝ))):=by
          apply tendsto_finsetProd
          intro p hp
          have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hinv_lt:|(1:ℝ) / (p:ℝ)| < 1:=by
            rw [abs_of_pos (by positivity),div_lt_one (by linarith)]; linarith
          have hpow:Tendsto (fun k:ℕ=>((1:ℝ) / (p:ℝ))^(k+1)) atTop (nhds 0) :=
            (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt).comp (tendsto_add_atTop_nat 1)
          have hpow':Tendsto (fun k:ℕ=>(1:ℝ) / ((p:ℝ)^(k+1))) atTop (nhds 0) :=
            hpow.congr fun k=>by rw [one_div_pow]
          simpa using tendsto_const_nhds.sub hpow'
        simpa using hprod_t
      simp only [mul_one] at h1
      have h2:=h1.congr (fun k=>(hU_sum k).symm)
      exact h2.sub tendsto_const_nhds
    have hlim:M_sqf K N - H_cop K N≤(1 / (D₀:ℝ))*M_sqf K N :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N,hbound_k⟩)
    have hD2:(2:ℝ)≤ D₀:=by exact_mod_cast hD
    have hDpos:(0:ℝ)< D₀:=by linarith
    have h1m:(1 - 1 / (D₀:ℝ))*M_sqf K N≤ H_cop K N:=by linarith
    have hmult:1≤(1+2 / (D₀:ℝ))*(1 - 1 / (D₀:ℝ)):=by
      have hEq:(1+2 / (D₀:ℝ))*(1 - 1 / (D₀:ℝ))=1+((D₀:ℝ) - 2) / ((D₀:ℝ)^2):=by
        field_simp [hDpos.ne']; ring
      rw [hEq]
      have:0≤((D₀:ℝ) - 2) / ((D₀:ℝ)^2):=div_nonneg (by linarith) (by positivity)
      linarith
    have hM_nn:0≤ M_sqf K N:=Finset.sum_nonneg fun _ _=>by positivity
    calc M_sqf K N=1*M_sqf K N:=(one_mul _).symm
      _≤((1+2 / (D₀:ℝ))*(1 - 1 / (D₀:ℝ)))*M_sqf K N :=
          mul_le_mul_of_nonneg_right hmult hM_nn
      _=(1+2 / (D₀:ℝ))*((1 - 1 / (D₀:ℝ))*M_sqf K N):=by ring
      _≤(1+2 / (D₀:ℝ))*H_cop K N :=
          mul_le_mul_of_nonneg_left h1m (by positivity)
private lemma integral_Ioo_lt_indicator {y:ℝ} (hy0:0≤ y) (hy1:y≤1) :
  ∫ l in Set.Ioo (0:ℝ) 1,(if l< y then (1:ℝ) else 0)=y:=by
 have hrew:(fun l:ℝ=>if l< y then (1:ℝ) else 0)=Set.indicator (Set.Iio y) (fun _=>(1:ℝ)):=by
  ext l; simp [Set.indicator]
 rw [hrew,MeasureTheory.setIntegral_indicator measurableSet_Iio]
 have hinter:Set.Ioo (0:ℝ) 1 ∩ Set.Iio y=Set.Ioo 0 y:=by
  ext l; simp only [Set.mem_inter_iff,Set.mem_Ioo,Set.mem_Iio]
  constructor
  · rintro ⟨⟨h1,_⟩,h3⟩; exact ⟨h1,h3⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨h1,lt_of_lt_of_le h2 hy1⟩,h2⟩
 rw [hinter,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo_of_le hy0,sub_zero]
private lemma integral_Icc_pow_lt {M c:ℝ} (_hM:0≤ M) (hc0:0≤ c) (hcM:c≤ M) (k:ℕ) :
  ∫ u in Set.Icc (0:ℝ) M,(if u< c then u^k else 0)=c^(k+1) / (k+1:ℝ):=by
 have hrew:(fun u:ℝ=>if u< c then u^k else 0)=Set.indicator (Set.Iio c) (fun u=>u^k):=by
  ext u; simp [Set.indicator]
 rw [hrew,MeasureTheory.setIntegral_indicator measurableSet_Iio]
 have hinter:Set.Icc (0:ℝ) M ∩ Set.Iio c=Set.Ico 0 c:=by
  ext u; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iio,Set.mem_Ico]
  constructor
  · rintro ⟨⟨h1,_⟩,h3⟩; exact ⟨h1,h3⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨h1,h2.le.trans hcM⟩,h2⟩
 rw [hinter,MeasureTheory.integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hc0,
  integral_pow,zero_pow (Nat.succ_ne_zero k),sub_zero]
private lemma layer_cake_level_integral {h:ℝ→ ℝ} {M:ℝ} (hM:0< M)
   (hh_meas:Measurable h) (hh01:∀ u,0≤ h u∧ h u≤1)
   (hh_anti:AntitoneOn h (Set.Ici 0)) (hh_supp:∀ u,u<0 ∨ M≤ u→ h u=0) (k:ℕ) :
   let c:ℝ→ ℝ:=fun l=>sSup ({0} ∪ {u∈Set.Icc 0 M | l< h u})
   ∫ l in Set.Ioo (0:ℝ) 1,(c l)^(k+1) / (k+1:ℝ)= ∫ u:ℝ,u^k*h u:=by
 intro c
 have hc_bdd:∀ l:ℝ,BddAbove ({0} ∪ {u∈Set.Icc 0 M | l< h u}):=fun l =>
   ⟨M,fun u hu=>by
     rcases hu with rfl | ⟨⟨_,huM⟩,_⟩
     · exact hM.le
     · exact huM⟩
 have hc_ne:∀ l:ℝ,({0} ∪ {u∈Set.Icc 0 M | l< h u}).Nonempty:=fun _=>⟨0,Or.inl rfl⟩
 have hc_bounds:∀ l:ℝ,0≤ c l∧ c l≤ M:=fun l =>
   ⟨le_csSup (hc_bdd l) (Or.inl rfl),csSup_le (hc_ne l) fun u hu=>by
     rcases hu with rfl | ⟨⟨_,huM⟩,_⟩
     · exact hM.le
     · exact huM⟩
 have hiff:∀ l∈Set.Ioo (0:ℝ) 1,∀ u∈Set.Icc (0:ℝ) M,u ≠ c l →
     (l< h u ↔ u< c l):=by
   intro l hl u hu hne
   constructor
   · intro hlt
     have hle:u≤ c l:=le_csSup (hc_bdd l) (Or.inr ⟨hu,hlt⟩)
     exact lt_of_le_of_ne hle hne
   · intro hlt
     have h0lt:0< c l:=lt_of_le_of_lt hu.1 hlt
     obtain ⟨v,hv,huv⟩:=(lt_csSup_iff (hc_bdd l) (hc_ne l)).mp hlt
     rcases hv with rfl | ⟨hvI,hvl⟩
     · linarith [hu.1]
     · exact lt_of_lt_of_le hvl (hh_anti hu.1 hvI.1 huv.le)
 have hinner:∀ l∈Set.Ioo (0:ℝ) 1,
     (c l)^(k+1) / (k+1:ℝ) =
       ∫ u in Set.Icc (0:ℝ) M,(if l< h u then u^k else 0):=by
   intro l hl
   rw [← integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 k]
   apply MeasureTheory.setIntegral_congr_ae measurableSet_Icc
   have hae:∀ᵐ u ∂volume,u ≠ c l:=by
     rw [ae_iff]; simp
   filter_upwards [hae] with u hne hu
   by_cases hlt:u< c l
   · rw [if_pos hlt,if_pos ((hiff l hl u hu hne).mpr hlt)]
   · rw [if_neg hlt,if_neg (fun h=>hlt ((hiff l hl u hu hne).mp h))]
 have hstep1:∫ l in Set.Ioo (0:ℝ) 1,(c l)^(k+1) / (k+1:ℝ) =
     ∫ l in Set.Ioo (0:ℝ) 1,∫ u in Set.Icc (0:ℝ) M,(if l< h u then u^k else 0) :=
   MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner
 rw [hstep1]
 have hf_meas:Measurable (fun p:ℝ × ℝ=>if p.1< h p.2 then p.2^k else 0):=by
   refine Measurable.ite ?_ (measurable_snd.pow_const k) measurable_const
   exact measurableSet_lt measurable_fst (hh_meas.comp measurable_snd)
 have hf_int:Integrable (fun p:ℝ × ℝ=>if p.1< h p.2 then p.2^k else 0)
     ((volume.restrict (Set.Ioo (0:ℝ) 1)).prod (volume.restrict (Set.Icc (0:ℝ) M))):=by
   have:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
     ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
   have:IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) M)) :=
     ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
   refine Integrable.of_bound hf_meas.aestronglyMeasurable (M^k) ?_
   have hprod_ae:∀ᵐ p ∂((volume.restrict (Set.Ioo (0:ℝ) 1)).prod (volume.restrict (Set.Icc (0:ℝ) M))),
       p.2∈Set.Icc (0:ℝ) M:=by
     have h2:∀ᵐ u ∂(volume.restrict (Set.Icc (0:ℝ) M)),u∈Set.Icc (0:ℝ) M :=
       ae_restrict_mem measurableSet_Icc
     exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2
   filter_upwards [hprod_ae] with p hp
   rw [Real.norm_eq_abs]
   split_ifs
   · rw [abs_of_nonneg (pow_nonneg hp.1 k)]
     exact pow_le_pow_left₀ hp.1 hp.2 k
   · rw [abs_zero]; exact pow_nonneg hM.le k
 rw [MeasureTheory.integral_integral_swap hf_int]
 have hswap_eval:∫ u in Set.Icc (0:ℝ) M,∫ l in Set.Ioo (0:ℝ) 1,(if l< h u then u^k else 0) =
     ∫ u in Set.Icc (0:ℝ) M,u^k*h u:=by
   apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
   intro u _
   dsimp only
   have hpull:(fun l:ℝ=>if l< h u then u^k else 0) =
       fun l:ℝ=>u^k*(if l< h u then (1:ℝ) else 0):=by
     ext l; split_ifs <;> ring
   rw [hpull,MeasureTheory.integral_const_mul,
     integral_Ioo_lt_indicator (hh01 u).1 (hh01 u).2]
 rw [hswap_eval]
 rw [← MeasureTheory.integral_indicator measurableSet_Icc]
 apply MeasureTheory.integral_congr_ae
 filter_upwards with u
 by_cases hu:u∈Set.Icc (0:ℝ) M
 · simp [hu]
 · simp only [Set.indicator_of_notMem hu]
   have hzero:h u=0:=by
     simp only [Set.mem_Icc,not_and_or,not_le] at hu
     rcases hu with hlt | hgt
     · exact hh_supp u (Or.inl hlt)
     · exact hh_supp u (Or.inr hgt.le)
   rw [hzero,mul_zero]
lemma sum_1d_antitone_bounds {K D₀:ℕ} (hK:1≤ K) (hD:2≤ D₀)
   (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
   {h:ℝ→ ℝ} {M α_s:ℝ} (hM:0< M) (hα:0< α_s)
   (hh_meas:Measurable h) (hh01:∀ u,0≤ h u∧ h u≤1)
   (hh_anti:AntitoneOn h (Set.Ici 0)) (hh_supp:∀ u,u<0 ∨ M≤ u→ h u=0) :
   let N_max:=⌊Real.exp (M* α_s)⌋₊
   let U:=(Finset.Icc 1 N_max).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
   let E₀:=1+ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1)
   let S:=∑ n∈U,h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)
   ((K.totient:ℝ) / (K:ℝ))* α_s*(∫ u:ℝ,h u) - 2≤ S ∧
     S≤(1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*(∫ u:ℝ,h u)+1)+E₀):=by
 intro N_max U E₀ S
 set c:ℝ→ ℝ:=fun l=>sSup ({0} ∪ {u∈Set.Icc 0 M | l< h u})
 have hc_bdd:∀ l:ℝ,BddAbove ({0} ∪ {u∈Set.Icc 0 M | l< h u}):=fun l =>
   ⟨M,fun u hu=>by rcases hu with rfl | ⟨⟨_,huM⟩,_⟩; exact hM.le; exact huM⟩
 have hc_ne:∀ l:ℝ,({0} ∪ {u∈Set.Icc 0 M | l< h u}).Nonempty:=fun _=>⟨0,Or.inl rfl⟩
 have hc_bounds:∀ l:ℝ,0≤ c l∧ c l≤ M:=fun l =>
   ⟨le_csSup (hc_bdd l) (Or.inl rfl),csSup_le (hc_ne l) fun u hu=>by
     rcases hu with rfl | ⟨⟨_,huM⟩,_⟩; exact hM.le; exact huM⟩
 have hc_anti:Antitone c:=fun l₁ l₂ hl =>
   csSup_le_csSup (hc_bdd l₁) (hc_ne l₂) fun u hu=>by
     rcases hu with rfl | ⟨huI,hlt⟩
     · exact Or.inl rfl
     · exact Or.inr ⟨huI,lt_of_le_of_lt hl hlt⟩
 have hS_int:S= ∫ l in Set.Ioo (0:ℝ) 1,
     ∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0):=by
   rw [MeasureTheory.integral_finsetSum]
   · dsimp only [S]
     apply Finset.sum_congr rfl; intro n _
     have hrew:(fun l:ℝ=>if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0) =
         fun l=>(1 / (n.totient:ℝ))*(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) else 0):=by
       ext l; split_ifs <;> ring
     rw [hrew,MeasureTheory.integral_const_mul,
       integral_Ioo_lt_indicator (hh01 _).1 (hh01 _).2]
     ring
   · intro n _
     have:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
       ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
     refine Integrable.of_bound ?_ (1 / (n.totient:ℝ)) ?_
     · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
     · filter_upwards with l
       rw [Real.norm_eq_abs]; split_ifs
       · rw [abs_of_nonneg (by positivity)]
       · rw [abs_zero]; positivity
 have hpt:∀ l∈Set.Ioo (0:ℝ) 1,
     ((K.totient:ℝ) / (K:ℝ))* α_s*c l - 2 ≤
       (∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0)) ∧
     (∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0)) ≤
       (1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀):=by
   intro l hl
   set Nl:ℕ:=⌊Real.exp (c l* α_s)⌋₊
   have hNl_ge1:1≤ Nl:=Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (hc_bounds l).1 hα.le))
   have hNl_le:Nl≤ N_max:=Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc_bounds l).2 hα.le))
   have hM_bds:=M_sqf_bounds K D₀ Nl hK hD hK_primes
   have hH_bds:=H_cop_bounds K Nl hK hNl_ge1
   have hH_lo:=log_succ_le_H_harm Nl
   have hH_hi:=H_harm_le_log_add_one Nl hNl_ge1
   have hKfrac_nn:0≤(K.totient:ℝ) / (K:ℝ):=by positivity
   have hKfrac_le1:(K.totient:ℝ) / (K:ℝ)≤1:=by
     rw [div_le_one (by exact_mod_cast (by omega:0< K))]
     exact_mod_cast Nat.totient_le K
   constructor
   ·
     have hsub_ge:M_sqf K Nl - 1 ≤
         ∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0):=by
       set Sl:=(Finset.Icc 1 Nl).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
       have hSl_sub:Sl.erase Nl ⊆ U.filter (fun n=>l< h (Real.log (n:ℝ) / α_s)):=by
         intro n hn
         rw [Finset.mem_erase] at hn
         obtain ⟨hne,hnSl⟩:=hn
         simp only [Sl,Finset.mem_filter,Finset.mem_Icc] at hnSl
         have hn_lt_Nl:n< Nl:=lt_of_le_of_ne hnSl.1.2 hne
         have hn_lt_exp:(n:ℝ)< Real.exp (c l* α_s) :=
           lt_of_lt_of_le (by exact_mod_cast hn_lt_Nl) (Nat.floor_le (Real.exp_nonneg _))
         have hu_lt:Real.log (n:ℝ) / α_s< c l:=by
           rw [div_lt_iff₀ hα,Real.log_lt_iff_lt_exp (by exact_mod_cast (by omega:0< n))]
           exact hn_lt_exp
         have hu_nn:0≤ Real.log (n:ℝ) / α_s :=
           div_nonneg (Real.log_nonneg (by exact_mod_cast hnSl.1.1)) hα.le
         obtain ⟨v,hv,huv⟩:=(lt_csSup_iff (hc_bdd l) (hc_ne l)).mp hu_lt
         have hlt_h:l< h (Real.log (n:ℝ) / α_s):=by
           rcases hv with rfl | ⟨hvI,hvl⟩
           · linarith
           · exact lt_of_lt_of_le hvl (hh_anti hu_nn hvI.1 huv.le)
         exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
           ⟨Finset.mem_Icc.mpr ⟨hnSl.1.1,hnSl.1.2.trans hNl_le⟩,hnSl.2⟩,hlt_h⟩
       have hsum_erase:M_sqf K Nl - 1≤ ∑ n∈Sl.erase Nl,(1:ℝ) / (n.totient:ℝ):=by
         dsimp only [M_sqf]
         by_cases hmem:Nl∈Sl
         · have heq:=Finset.add_sum_erase Sl (fun n=>(1:ℝ) / (n.totient:ℝ)) hmem
           have h1le:(1:ℝ) / (Nl.totient:ℝ)≤1:=by
             rw [div_le_one (by exact_mod_cast Nat.totient_pos.mpr hNl_ge1)]
             exact_mod_cast Nat.totient_pos.mpr hNl_ge1
           linarith
         · rw [Finset.erase_eq_of_notMem hmem]; linarith
       have hsum_flt:∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0) =
           ∑ n∈U.filter (fun n:ℕ=>l< h (Real.log (n:ℝ) / α_s)),(1:ℝ) / (n.totient:ℝ) :=
         (Finset.sum_filter _ _).symm
       rw [hsum_flt]
       exact hsum_erase.trans (Finset.sum_le_sum_of_subset_of_nonneg hSl_sub (fun _ _ _=>by positivity))
     have hlog_ge:c l* α_s≤ Real.log ((Nl+1:ℕ):ℝ):=by
       rw [Real.le_log_iff_exp_le (by positivity)]
       have:=Nat.lt_floor_add_one (Real.exp (c l* α_s))
       push_cast; linarith
     have h1:((K.totient:ℝ) / (K:ℝ))*(c l* α_s)≤ M_sqf K Nl :=
       (mul_le_mul_of_nonneg_left (hlog_ge.trans hH_lo) hKfrac_nn).trans (hH_bds.1.trans hM_bds.1)
     linarith
   ·
     have hsub_le:∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0) ≤
         M_sqf K Nl:=by
       rw [← Finset.sum_filter]
       apply Finset.sum_le_sum_of_subset_of_nonneg
       · intro n hn
         simp only [U,Finset.mem_filter,Finset.mem_Icc] at hn ⊢
         have hu_nn:0≤ Real.log (n:ℝ) / α_s :=
           div_nonneg (Real.log_nonneg (by exact_mod_cast hn.1.1.1)) hα.le
         have hu_lt_M:Real.log (n:ℝ) / α_s≤ M:=by
           by_contra hgt; push Not at hgt
           have h0:=hh_supp (Real.log (n:ℝ) / α_s) (Or.inr hgt.le)
           linarith [hl.1,hn.2]
         have hu_le_c:Real.log (n:ℝ) / α_s≤ c l :=
           le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn,hu_lt_M⟩,hn.2⟩)
         have hn_le_exp:(n:ℝ)≤ Real.exp (c l* α_s):=by
           rw [← Real.log_le_iff_le_exp (by exact_mod_cast (by omega:0< n))]
           exact (div_le_iff₀ hα).mp hu_le_c
         exact ⟨⟨hn.1.1.1,Nat.le_floor hn_le_exp⟩,hn.1.2⟩
       · intro _ _ _; positivity
     have hlog_le:Real.log (Nl:ℝ)≤ c l* α_s:=by
       rw [Real.log_le_iff_le_exp (by exact_mod_cast hNl_ge1)]
       exact Nat.floor_le (Real.exp_nonneg _)
     have hH_le:H_cop K Nl≤((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀:=by
       have h1:H_harm Nl≤ α_s*c l+1:=by linarith
       have h2:=mul_le_mul_of_nonneg_left h1 hKfrac_nn
       dsimp only [E₀]; linarith [hH_bds.2]
     exact hsub_le.trans (hM_bds.2.trans (mul_le_mul_of_nonneg_left hH_le (by positivity)))
 have:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
   ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
 have hc_int:IntegrableOn c (Set.Ioo (0:ℝ) 1) :=
   Integrable.of_bound hc_anti.measurable.aestronglyMeasurable M
     (Filter.Eventually.of_forall fun l=>by
       rw [Real.norm_eq_abs,abs_of_nonneg (hc_bounds l).1]; exact (hc_bounds l).2)
 have hS_integrand_int:IntegrableOn
     (fun l=>∑ n∈U,(if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) / (n.totient:ℝ) else 0))
     (Set.Ioo (0:ℝ) 1):=by
   apply integrable_finsetSum
   intro n _
   refine Integrable.of_bound ?_ (1 / (n.totient:ℝ)) (Filter.Eventually.of_forall fun l=>by
     rw [Real.norm_eq_abs]; split_ifs; rw [abs_of_nonneg (by positivity)]; rw [abs_zero]; positivity)
   exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
 have hc_eval:∫ l in Set.Ioo (0:ℝ) 1,c l= ∫ u:ℝ,h u:=by
   have h0:=layer_cake_level_integral hM hh_meas hh01 hh_anti hh_supp 0
   simp only [pow_one,Nat.cast_zero,zero_add,div_one,pow_zero,one_mul] at h0
   exact h0
 have hvol1:(volume.real (Set.Ioo (0:ℝ) 1))=1:=by
   rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
 rw [hS_int]
 constructor
 · have hlo_int:IntegrableOn (fun l=>((K.totient:ℝ) / (K:ℝ))* α_s*c l - 2) (Set.Ioo (0:ℝ) 1) :=
     (hc_int.const_mul (((K.totient:ℝ) / (K:ℝ))* α_s)).sub (integrableOn_const (by simp))
   have hle:=MeasureTheory.setIntegral_mono_on hlo_int hS_integrand_int measurableSet_Ioo
     (fun l hl=>(hpt l hl).1)
   have hlo_eval:∫ l in Set.Ioo (0:ℝ) 1,(((K.totient:ℝ) / (K:ℝ))* α_s*c l - 2) =
       ((K.totient:ℝ) / (K:ℝ))* α_s*(∫ u:ℝ,h u) - 2:=by
     rw [MeasureTheory.integral_sub (hc_int.const_mul _) (integrableOn_const (by simp)),
       MeasureTheory.integral_const_mul,MeasureTheory.setIntegral_const,smul_eq_mul,
       hvol1,one_mul,hc_eval]
   linarith
 · have hlin_int:IntegrableOn (fun l=>α_s*c l+1) (Set.Ioo (0:ℝ) 1) :=
     (hc_int.const_mul α_s).add (integrableOn_const (by simp))
   have hmid_int:IntegrableOn (fun l=>((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)) (Set.Ioo (0:ℝ) 1) :=
     hlin_int.const_mul ((K.totient:ℝ) / (K:ℝ))
   have hhi_int:IntegrableOn
       (fun l=>(1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀))
       (Set.Ioo (0:ℝ) 1) :=
     (hmid_int.add (integrableOn_const (by simp))).const_mul (1+2 / (D₀:ℝ))
   have hle:=MeasureTheory.setIntegral_mono_on hS_integrand_int hhi_int measurableSet_Ioo
     (fun l hl=>(hpt l hl).2)
   have hhi_eval:∫ l in Set.Ioo (0:ℝ) 1,
         (1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀) =
       (1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*(∫ u:ℝ,h u)+1)+E₀):=by
     rw [MeasureTheory.integral_const_mul,
       MeasureTheory.integral_add hmid_int (integrableOn_const (by simp)),
       MeasureTheory.integral_const_mul,
       MeasureTheory.integral_add (hc_int.const_mul α_s) (integrableOn_const (by simp)),
       MeasureTheory.integral_const_mul,
       MeasureTheory.setIntegral_const,MeasureTheory.setIntegral_const,
       smul_eq_mul,smul_eq_mul,hvol1,one_mul,one_mul,hc_eval]
   linarith
lemma sum_1d_moment_le {K D₀:ℕ} (hK:1≤ K) (hD:2≤ D₀)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    {h:ℝ→ ℝ} {M α_s:ℝ} (hM:0< M) (hα:0< α_s)
    (hh_meas:Measurable h) (hh01:∀ u,0≤ h u∧ h u≤1)
    (hh_anti:AntitoneOn h (Set.Ici 0)) (hh_supp:∀ u,u<0 ∨ M≤ u→ h u=0)
    (k:ℕ) (hk:1≤ k) :
    let N_max:=⌊Real.exp (M* α_s)⌋₊
    let U:=(Finset.Icc 1 N_max).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    let E₀:=1+ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1)
    (∑ n∈U,(Real.log (n:ℝ) / α_s)^k*h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)) ≤
      (1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
        (∫ u:ℝ,u^k*h u)+2*M^k*(E₀+2):=by
  intro N_max U E₀
  set c:ℝ→ ℝ:=fun l=>sSup ({0} ∪ {u∈Set.Icc 0 M | l< h u})
  have hc_bdd:∀ l:ℝ,BddAbove ({0} ∪ {u∈Set.Icc 0 M | l< h u}):=fun l =>
    ⟨M,fun u hu=>by rcases hu with rfl | ⟨⟨_,huM⟩,_⟩; exact hM.le; exact huM⟩
  have hc_ne:∀ l:ℝ,({0} ∪ {u∈Set.Icc 0 M | l< h u}).Nonempty:=fun _=>⟨0,Or.inl rfl⟩
  have hc_bounds:∀ l:ℝ,0≤ c l∧ c l≤ M:=fun l =>
    ⟨le_csSup (hc_bdd l) (Or.inl rfl),csSup_le (hc_ne l) fun u hu=>by
      rcases hu with rfl | ⟨⟨_,huM⟩,_⟩; exact hM.le; exact huM⟩
  have hc_anti:Antitone c:=fun l₁ l₂ hl =>
    csSup_le_csSup (hc_bdd l₁) (hc_ne l₂) fun u hu=>by
      rcases hu with rfl | ⟨huI,hlt⟩; exact Or.inl rfl; exact Or.inr ⟨huI,lt_of_le_of_lt hl hlt⟩
  have hterm_int:∀ n∈U,
      (Real.log (n:ℝ) / α_s)^k*h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ) =
        ∫ l in Set.Ioo (0:ℝ) 1,
          (if l< h (Real.log (n:ℝ) / α_s) then
            ∫ t in Set.Ioo (0:ℝ) M,
              (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)
          else 0):=by
    intro n hn
    have hn1:1≤ n:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hnM:n≤ N_max:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hu_nn:0≤ Real.log (n:ℝ) / α_s :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hα.le
    have hu_leM:Real.log (n:ℝ) / α_s≤ M:=by
      rw [div_le_iff₀ hα,Real.log_le_iff_le_exp (by exact_mod_cast (by omega:0< n))]
      exact (show (n:ℝ)≤(N_max:ℝ) by exact_mod_cast hnM).trans (Nat.floor_le (Real.exp_nonneg _))
    have ht_eval:∫ t in Set.Ioo (0:ℝ) M,
        (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0) =
        (Real.log (n:ℝ) / α_s)^k / (n.totient:ℝ):=by
      have hrew:(fun t:ℝ=>if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0) =
          fun t=>((k:ℝ) / (n.totient:ℝ))*(if t< Real.log (n:ℝ) / α_s then t^(k - 1) else 0):=by
        ext t; split_ifs <;> ring
      rw [hrew,MeasureTheory.integral_const_mul]
      have hIoo_Icc:∫ t in Set.Ioo (0:ℝ) M,(if t< Real.log (n:ℝ) / α_s then t^(k - 1) else 0) =
          ∫ t in Set.Icc (0:ℝ) M,(if t< Real.log (n:ℝ) / α_s then t^(k - 1) else 0) :=
        MeasureTheory.integral_Ioc_eq_integral_Ioo.symm.trans MeasureTheory.integral_Icc_eq_integral_Ioc.symm
      rw [hIoo_Icc,integral_Icc_pow_lt hM.le hu_nn hu_leM (k - 1)]
      have hk1:k - 1+1=k:=by omega
      rw [hk1]
      have hkpos:(k:ℝ) ≠ 0:=by exact_mod_cast (by omega:k ≠ 0)
      have hcast:((k - 1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast hk1
      rw [hcast]
      field_simp [hkpos]
    have hrew2:(fun l:ℝ=>if l< h (Real.log (n:ℝ) / α_s) then
          ∫ t in Set.Ioo (0:ℝ) M,
            (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)
        else 0) =
        fun l=>((Real.log (n:ℝ) / α_s)^k / (n.totient:ℝ)) *
          (if l< h (Real.log (n:ℝ) / α_s) then (1:ℝ) else 0):=by
      ext l; rw [ht_eval]; split_ifs <;> ring
    rw [hrew2,MeasureTheory.integral_const_mul,
      integral_Ioo_lt_indicator (hh01 _).1 (hh01 _).2]
    ring
  have:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have:IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hInt_n_t:∀ (l:ℝ),∀ n∈U,
      IntegrableOn (fun t:ℝ=>if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
        then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0) (Set.Ioo (0:ℝ) M):=by
    intro l n _
    refine Integrable.of_bound ?_ ((k:ℝ)*M^(k - 1) / (n.totient:ℝ)) ?_
    · have hms:MeasurableSet {t:ℝ | l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s}:=by
        by_cases hP:l< h (Real.log (n:ℝ) / α_s)
        · have heq:{t:ℝ | l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s} =
              Set.Iio (Real.log (n:ℝ) / α_s):=by ext t; simp [hP]
          rw [heq]; exact measurableSet_Iio
        · have heq:{t:ℝ | l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s}= ∅:=by
            ext t; simp [hP]
          rw [heq]; exact MeasurableSet.empty
      exact (Measurable.ite hms
        ((measurable_const.mul (measurable_id.pow_const (k - 1))).div_const _)
        measurable_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le _)) (Nat.cast_nonneg _))]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (Nat.cast_nonneg k)) (Nat.cast_nonneg _)
      · rw [abs_zero]; positivity
  have hsum_int:(∑ n∈U,(Real.log (n:ℝ) / α_s)^k*h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)) =
      ∫ l in Set.Ioo (0:ℝ) 1,∫ t in Set.Ioo (0:ℝ) M,
        (k:ℝ)*t^(k - 1) *
          (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0):=by
    rw [Finset.sum_congr rfl hterm_int]
    rw [← MeasureTheory.integral_finsetSum]
    · apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro l _
      dsimp only
      have hrew_n:∀ n∈U,
          (if l< h (Real.log (n:ℝ) / α_s) then
            ∫ t in Set.Ioo (0:ℝ) M,
              (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)
          else 0) =
          ∫ t in Set.Ioo (0:ℝ) M,
            (if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
              then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0):=by
        intro n _; by_cases hlh:l< h (Real.log (n:ℝ) / α_s) <;> simp [hlh]
      rw [Finset.sum_congr rfl hrew_n,← MeasureTheory.integral_finsetSum U (hInt_n_t l)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro t _
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
    · intro n _
      refine Integrable.of_bound ?_ (|∫ t in Set.Ioo (0:ℝ) M,
          (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)|) ?_
      · exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards with l
        rw [Real.norm_eq_abs]; split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
  rw [hsum_int]
  have hE0_nn:0≤ E₀:=by
    dsimp only [E₀]
    have hsp:0≤ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1) :=
      Finset.sum_nonneg fun p hp=>by
        have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  have hpt_l:∀ l∈Set.Ioo (0:ℝ) 1,
      (∫ t in Set.Ioo (0:ℝ) M,
        (k:ℝ)*t^(k - 1) *
          (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0)) ≤
      (1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
        ((c l)^(k+1) / (k+1:ℝ))+2*M^k*(E₀+2):=by
    intro l hl
    set Nl:=⌊Real.exp (c l* α_s)⌋₊
    have hNl_ge1:1≤ Nl:=Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (hc_bounds l).1 hα.le))
    have hM_Nl:=M_sqf_bounds K D₀ Nl hK hD hK_primes
    have hH_Nl:=H_cop_bounds K Nl hK hNl_ge1
    have hKfrac_nn:0≤(K.totient:ℝ) / (K:ℝ):=by positivity
    have hKfrac_le1:(K.totient:ℝ) / (K:ℝ)≤1:=by
      rw [div_le_one (by exact_mod_cast (by omega:0< K))]; exact_mod_cast Nat.totient_le K
    have hD2:(2:ℝ)≤ D₀:=by exact_mod_cast hD
    have hpt_t:∀ t∈Set.Ioo (0:ℝ) M,
        (k:ℝ)*t^(k - 1) *
          (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0) ≤
        if t< c l then
          (k:ℝ)*t^(k - 1) *
            (((1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s*c l -
              ((K.totient:ℝ) / (K:ℝ))* α_s*t)+2*(E₀+2))
        else 0:=by
      intro t ht
      have hkt_nn:0≤(k:ℝ)*t^(k - 1):=mul_nonneg (by positivity) (pow_nonneg ht.1.le _)
      by_cases htc:t< c l
      · rw [if_pos htc]
        apply mul_le_mul_of_nonneg_left _ hkt_nn
        set Nt:=⌊Real.exp (t* α_s)⌋₊
        have hNt_ge1:1≤ Nt:=Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg ht.1.le hα.le))
        have hNt_le_Nl:Nt≤ Nl :=
          Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htc.le hα.le))
        have hdiff_le:(∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0)≤ M_sqf K Nl - M_sqf K Nt:=by
          set Sl:=(Finset.Icc 1 Nl).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
          set St:=(Finset.Icc 1 Nt).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
          have hSt_sub:St ⊆ Sl:=fun n hn=>by
            simp only [St,Sl,Finset.mem_filter,Finset.mem_Icc] at hn ⊢
            exact ⟨⟨hn.1.1,hn.1.2.trans hNt_le_Nl⟩,hn.2⟩
          have hM_diff:M_sqf K Nl - M_sqf K Nt= ∑ n∈Sl \ St,(1:ℝ) / (n.totient:ℝ):=by
            dsimp only [M_sqf]
            have:=Finset.sum_sdiff hSt_sub (f:=fun n:ℕ=>(1:ℝ) / (n.totient:ℝ))
            linarith
          rw [hM_diff,← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [U,Finset.mem_filter,Finset.mem_Icc] at hn
            have hu_nn:0≤ Real.log (n:ℝ) / α_s :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast hn.1.1.1)) hα.le
            have hu_le_M:Real.log (n:ℝ) / α_s≤ M:=by
              by_contra hgt; push Not at hgt
              have h0:=hh_supp _ (Or.inr hgt.le); linarith [hl.1,hn.2.1]
            have hu_le_c:Real.log (n:ℝ) / α_s≤ c l :=
              le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn,hu_le_M⟩,hn.2.1⟩)
            have hn_le_Nl:n≤ Nl:=Nat.le_floor <| by
              rw [← Real.log_le_iff_le_exp (by exact_mod_cast (by omega:0< n))]
              exact (div_le_iff₀ hα).mp hu_le_c
            have hn_gt_Nt:Nt< n:=by
              rw [Nat.floor_lt (Real.exp_nonneg _),
                ← Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega:0< n))]
              exact (lt_div_iff₀ hα).mp hn.2.2
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.1.1.1,hn_le_Nl⟩,hn.1.2⟩,?_⟩
            intro hmemSt
            have:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hmemSt).1).2
            omega
          · intro _ _ _; positivity
        have hM_Nt_ge:((K.totient:ℝ) / (K:ℝ))*(t* α_s)≤ M_sqf K Nt:=by
          have hlog_ge:t* α_s≤ Real.log ((Nt+1:ℕ):ℝ):=by
            rw [Real.le_log_iff_exp_le (by positivity)]
            have:=Nat.lt_floor_add_one (Real.exp (t* α_s))
            push_cast; linarith
          exact (mul_le_mul_of_nonneg_left (hlog_ge.trans (log_succ_le_H_harm Nt)) hKfrac_nn).trans
            ((H_cop_bounds K Nt hK hNt_ge1).1.trans (M_sqf_bounds K D₀ Nt hK hD hK_primes).1)
        have hM_Nl_le:M_sqf K Nl ≤
            (1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀):=by
          have hlog_le:Real.log (Nl:ℝ)≤ c l* α_s:=by
            rw [Real.log_le_iff_le_exp (by exact_mod_cast hNl_ge1)]
            exact Nat.floor_le (Real.exp_nonneg _)
          have hH_le:H_cop K Nl≤((K.totient:ℝ) / (K:ℝ))*(α_s*c l+1)+E₀:=by
            have h1:H_harm Nl≤ α_s*c l+1:=by linarith [H_harm_le_log_add_one Nl hNl_ge1]
            have h2:=mul_le_mul_of_nonneg_left h1 hKfrac_nn
            dsimp only [E₀]; linarith [hH_Nl.2]
          exact hM_Nl.2.trans (mul_le_mul_of_nonneg_left hH_le (by positivity))
        have h12D:1+2 / (D₀:ℝ)≤2:=by
          have:2 / (D₀:ℝ)≤1:=by rw [div_le_one (by linarith)]; exact hD2
          linarith
        nlinarith
      · rw [if_neg htc]
        have hzero:(∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0)=0:=by
          apply Finset.sum_eq_zero; intro n hn
          rw [if_neg]; rintro ⟨hlt_h,hlt_t⟩
          have hu_nn:0≤ Real.log (n:ℝ) / α_s :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le
          have hu_leM:Real.log (n:ℝ) / α_s≤ M:=by
            by_contra hgt; push Not at hgt
            have h0:=hh_supp _ (Or.inr hgt.le); linarith [hl.1,hlt_h]
          have hu_le_c:Real.log (n:ℝ) / α_s≤ c l :=
            le_csSup (hc_bdd l) (Or.inr ⟨⟨hu_nn,hu_leM⟩,hlt_h⟩)
          linarith
        rw [hzero,mul_zero]
    have hInt_lhs:IntegrableOn (fun t=>(k:ℝ)*t^(k - 1) *
        (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
          then (1:ℝ) / (n.totient:ℝ) else 0)) (Set.Ioo (0:ℝ) M):=by
      have hrew:(fun t=>(k:ℝ)*t^(k - 1) *
          (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0)) =
          fun t=>∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0:=by
        ext t; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
      rw [hrew]
      exact integrable_finsetSum U (hInt_n_t l)
    set A1:ℝ:=(1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s*c l+2*(E₀+2)
    set A2:ℝ:=((K.totient:ℝ) / (K:ℝ))* α_s
    have hInt_rhs:IntegrableOn (fun t:ℝ=>if t< c l then
        (k:ℝ)*t^(k - 1)*(A1 - A2*t) else 0) (Set.Ioo (0:ℝ) M):=by
      refine Integrable.of_bound ?_ ((k:ℝ)*M^(k - 1)*(|A1| + |A2| * M)) ?_
      · exact (Measurable.ite measurableSet_Iio
          ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
            (measurable_const.sub (measurable_const.mul measurable_id)))
          measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1.le _))]
          have h1:(k:ℝ)*t^(k - 1)≤(k:ℝ)*M^(k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (by positivity)
          have h2:|A1 - A2*t| ≤ |A1| + |A2| * M:=by
            calc |A1 - A2*t| ≤ |A1| + |A2*t|:=abs_sub _ _
              _= |A1| + |A2| * t:=by rw [abs_mul,abs_of_nonneg ht.1.le]
              _≤ |A1| + |A2| * M:=by nlinarith [abs_nonneg A2,ht.2]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        · rw [abs_zero]; positivity
    have hmono:=MeasureTheory.setIntegral_mono_on hInt_lhs hInt_rhs measurableSet_Ioo (fun t ht=>by
      have:=hpt_t t ht
      dsimp only [A1,A2] at this ⊢
      simpa [sub_add_eq_add_sub,add_sub_assoc] using this)
    have hEval:∫ t in Set.Ioo (0:ℝ) M,(if t< c l then (k:ℝ)*t^(k - 1)*(A1 - A2*t) else 0) =
        A1*(c l)^k - A2*((k:ℝ) / ((k+1:ℕ):ℝ))*(c l)^(k+1):=by
      have hrew:(fun t:ℝ=>if t< c l then (k:ℝ)*t^(k - 1)*(A1 - A2*t) else 0) =
          fun t=>(k:ℝ)*A1*(if t< c l then t^(k - 1) else 0) -
            (k:ℝ)*A2*(if t< c l then t^k else 0):=by
        ext t
        split_ifs
        · have hk1:k - 1+1=k:=by omega
          have hpow:t^(k - 1)*t=t^k:=by rw [← pow_succ,hk1]
          calc (k:ℝ)*t^(k - 1)*(A1 - A2*t)
              = (k:ℝ)*A1*t^(k - 1) - (k:ℝ)*A2*(t^(k - 1)*t):=by ring
            _=(k:ℝ)*A1*t^(k - 1) - (k:ℝ)*A2*t^k:=by rw [hpow]
        · ring
      rw [hrew]
      have hI1:IntegrableOn (fun t:ℝ=>(k:ℝ)*A1*(if t< c l then t^(k - 1) else 0)) (Set.Ioo (0:ℝ) M):=by
        refine Integrable.of_bound ?_ (|(k:ℝ)*A1| * M^(k - 1)) ?_
        · exact (measurable_const.mul (Measurable.ite measurableSet_Iio (measurable_id.pow_const _) measurable_const)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs,abs_mul]; split_ifs
          · rw [abs_of_nonneg (pow_nonneg ht.1.le _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (abs_nonneg _)
          · rw [abs_zero,mul_zero]; positivity
      have hI2:IntegrableOn (fun t:ℝ=>(k:ℝ)*A2*(if t< c l then t^k else 0)) (Set.Ioo (0:ℝ) M):=by
        refine Integrable.of_bound ?_ (|(k:ℝ)*A2| * M^k) ?_
        · exact (measurable_const.mul (Measurable.ite measurableSet_Iio (measurable_id.pow_const _) measurable_const)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs,abs_mul]; split_ifs
          · rw [abs_of_nonneg (pow_nonneg ht.1.le _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) (abs_nonneg _)
          · rw [abs_zero,mul_zero]; positivity
      rw [MeasureTheory.integral_sub hI1 hI2,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
      have h1:∫ t in Set.Ioo (0:ℝ) M,(if t< c l then t^(k - 1) else 0)=(c l)^k / (k:ℝ):=by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,← MeasureTheory.integral_Icc_eq_integral_Ioc,
          integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 (k - 1)]
        have hk1:k - 1+1=k:=by omega
        rw [hk1,show ((k - 1:ℕ):ℝ)+1=(k:ℝ) by exact_mod_cast hk1]
      have h2:∫ t in Set.Ioo (0:ℝ) M,(if t< c l then t^k else 0)=(c l)^(k+1) / ((k+1:ℕ):ℝ):=by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,← MeasureTheory.integral_Icc_eq_integral_Ioc,
          integral_Icc_pow_lt hM.le (hc_bounds l).1 (hc_bounds l).2 k]
        push_cast; rfl
      rw [h1,h2]
      have hk0:(k:ℝ) ≠ 0:=by exact_mod_cast (by omega:k ≠ 0)
      have hk10:((k+1:ℕ):ℝ) ≠ 0:=by positivity
      field_simp [hk0,hk10]
    rw [hEval] at hmono
    have hck_le:(c l)^k≤ M^k:=pow_le_pow_left₀ (hc_bounds l).1 (hc_bounds l).2 k
    have halg:A1*(c l)^k - A2*((k:ℝ) / ((k+1:ℕ):ℝ))*(c l)^(k+1) =
        (1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
          ((c l)^(k+1) / ((k+1:ℕ):ℝ))+2*(c l)^k*(E₀+2):=by
      dsimp only [A1,A2]
      have hpow:(c l)^(k+1)=(c l)^k*c l:=pow_succ (c l) k
      have hk10:((k+1:ℕ):ℝ) ≠ 0:=by positivity
      have hD0:(D₀:ℝ) ≠ 0:=by linarith
      rw [hpow]; push_cast; field_simp [hk10,hD0]; ring
    rw [halg] at hmono
    push_cast at hmono ⊢
    nlinarith [hck_le,hE0_nn]
  have hc_pow_int:IntegrableOn (fun l=>(c l)^(k+1) / (k+1:ℝ)) (Set.Ioo (0:ℝ) 1) :=
    Integrable.of_bound
      ((hc_anti.measurable.pow_const (k+1)).div_const _).aestronglyMeasurable
      (M^(k+1) / (k+1:ℝ))
      (Filter.Eventually.of_forall fun l=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg (hc_bounds l).1 _) (by positivity))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hc_bounds l).1 (hc_bounds l).2 _) (by positivity))
  have hlhs_int:IntegrableOn (fun l=>∫ t in Set.Ioo (0:ℝ) M,
      (k:ℝ)*t^(k - 1) *
        (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
          then (1:ℝ) / (n.totient:ℝ) else 0)) (Set.Ioo (0:ℝ) 1):=by
    have hrew:(fun l=>∫ t in Set.Ioo (0:ℝ) M,
        (k:ℝ)*t^(k - 1) *
          (∑ n∈U,if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
            then (1:ℝ) / (n.totient:ℝ) else 0)) =
        fun l=>∑ n∈U,if l< h (Real.log (n:ℝ) / α_s) then
          ∫ t in Set.Ioo (0:ℝ) M,
            (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)
        else 0:=by
      ext l
      have hrew_n:∀ n∈U,
          (if l< h (Real.log (n:ℝ) / α_s) then
            ∫ t in Set.Ioo (0:ℝ) M,
              (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)
          else 0) =
          ∫ t in Set.Ioo (0:ℝ) M,
            (if l< h (Real.log (n:ℝ) / α_s)∧ t< Real.log (n:ℝ) / α_s
              then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0):=by
        intro n _; by_cases hlh:l< h (Real.log (n:ℝ) / α_s) <;> simp [hlh]
      rw [Finset.sum_congr rfl hrew_n,← MeasureTheory.integral_finsetSum U (hInt_n_t l)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro t _; dsimp only; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; split_ifs <;> ring
    rw [hrew]
    apply integrable_finsetSum; intro n _
    refine Integrable.of_bound ?_ (|∫ t in Set.Ioo (0:ℝ) M,
        (if t< Real.log (n:ℝ) / α_s then (k:ℝ)*t^(k - 1) / (n.totient:ℝ) else 0)|)
      (Filter.Eventually.of_forall fun l=>by
        rw [Real.norm_eq_abs]; split_ifs; exact le_rfl; rw [abs_zero]; exact abs_nonneg _)
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  have hrhs_int:IntegrableOn
      (fun l=>(1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
        ((c l)^(k+1) / (k+1:ℝ))+2*M^k*(E₀+2)) (Set.Ioo (0:ℝ) 1) :=
    (hc_pow_int.const_mul ((1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s)).add
      (integrableOn_const (by simp))
  have hmono:=MeasureTheory.setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hpt_l
  have hvol1:volume.real (Set.Ioo (0:ℝ) 1)=1:=by
    rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  have hrhs_eval:∫ l in Set.Ioo (0:ℝ) 1,
        ((1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
          ((c l)^(k+1) / (k+1:ℝ))+2*M^k*(E₀+2)) =
      (1+2*((k+1:ℕ):ℝ) / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s *
        (∫ u:ℝ,u^k*h u)+2*M^k*(E₀+2):=by
    rw [MeasureTheory.integral_add (hc_pow_int.const_mul _) (integrableOn_const (by simp)),
      MeasureTheory.integral_const_mul,MeasureTheory.setIntegral_const,smul_eq_mul,hvol1,one_mul,
      layer_cake_level_integral hM hh_meas hh01 hh_anti hh_supp k]
  linarith
end B3G46Part1
theorem OMA.B3G46H4.sol1:OMA.B3G46H4.H1:=by
  refine ⟨B3G46Part1.primorial_le_four_pow,
    fun A B hA hAB=>B3G46Part1.sum_inv_primes_sdiff_le hA hAB,?_⟩
  intro K D₀ α_s M h hD hα hM hK_primes hh_meas hh01 hh_anti hh_supp U E₀
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hU_sub:U ⊆ {1}:=by
      intro n hn
      have hcop:Nat.Coprime n 0:=(Finset.mem_filter.mp hn).2.2
      rw [Finset.mem_singleton]
      exact (Nat.coprime_zero_right n).mp hcop
    have hE0_eq:E₀=1:=by simp [E₀]
    have hS_nn:0≤ ∑ n∈U,h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ) :=
      Finset.sum_nonneg fun n _=>div_nonneg (hh01 _).1 (Nat.cast_nonneg _)
    have hS_le1:∑ n∈U,h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)≤1:=by
      calc ∑ n∈U,h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)
          ≤ ∑ n∈({1}:Finset ℕ),h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun n _ _ =>
              div_nonneg (hh01 _).1 (Nat.cast_nonneg _)
        _=h 0:=by simp
        _≤1:=(hh01 0).2
    refine ⟨?_,?_,?_⟩
    · simp; linarith
    · simp only [Nat.totient_zero,Nat.cast_zero,div_zero,zero_mul,zero_add,mul_zero,hE0_eq]
      linarith
    · intro k hk
      have hsum0:∑ n∈U,(Real.log (n:ℝ) / α_s)^k*h (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)=0:=by
        apply Finset.sum_eq_zero; intro n hn
        have hn1:n=1:=Finset.mem_singleton.mp (hU_sub hn)
        rw [hn1,Nat.cast_one,Real.log_one,zero_div,zero_pow (by omega),zero_mul,zero_div]
      rw [hsum0]
      simp only [Nat.totient_zero,Nat.cast_zero,div_zero,zero_mul,zero_add,mul_zero,hE0_eq]
      positivity
  · have h12:=B3G46Part1.sum_1d_antitone_bounds hK hD hK_primes hM hα hh_meas hh01 hh_anti hh_supp
    refine ⟨h12.1,?_,fun k hk =>
      B3G46Part1.sum_1d_moment_le hK hD hK_primes hM hα hh_meas hh01 hh_anti hh_supp k hk⟩
    have hD2:(1+2 / (D₀:ℝ))≤2:=by
      have:(2:ℝ) / (D₀:ℝ)≤1:=by
        rw [div_le_one (by exact_mod_cast (by omega:0< D₀))]
        exact_mod_cast hD
      linarith
    have hK_le1:(K.totient:ℝ) / (K:ℝ)≤1:=by
      rw [div_le_one (by exact_mod_cast hK)]
      exact_mod_cast Nat.totient_le K
    have hE0_nn:0≤ E₀:=by
      dsimp only [E₀]
      have hsum_nn:0≤ ∑ p∈K.primeFactors,Real.log (p:ℝ) / ((p:ℝ) - 1) :=
        Finset.sum_nonneg fun p hp=>by
          have hp2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      linarith
    have hrem:(1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ)+E₀)≤2*(E₀+2):=by
      have h1:(K.totient:ℝ) / (K:ℝ)+E₀≤ E₀+2:=by linarith
      exact mul_le_mul hD2 h1 (add_nonneg (by positivity) hE0_nn) (by norm_num)
    have hexpand:(1+2 / (D₀:ℝ))*(((K.totient:ℝ) / (K:ℝ))*(α_s*(∫ u:ℝ,h u)+1)+E₀) =
        (1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ))* α_s*(∫ u:ℝ,h u) +
          (1+2 / (D₀:ℝ))*((K.totient:ℝ) / (K:ℝ)+E₀):=by ring
    linarith [h12.2,hexpand,hrem]

namespace B3G46Part2
open Finset Filter Real
open scoped Classical
lemma squarefree_prod_iff {ι:Type*} [DecidableEq ι] (s:Finset ι) (d:ι→ ℕ)
  (hpos:∀ i∈s,1≤ d i) :
  Squarefree (∏ i∈s,d i) ↔
    (∀ i∈s,Squarefree (d i))∧(∀ i∈s,∀ j∈s,i ≠ j→ Nat.Coprime (d i) (d j)):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Nat.squarefree_mul_iff]
  have hpos_s:∀ i∈s,1≤ d i:=fun i hi=>hpos i (Finset.mem_insert_of_mem hi)
  rw [ih hpos_s,Nat.coprime_prod_right_iff]
  constructor
  · rintro ⟨hcop,hsqa,hsqs,hpair⟩
    refine ⟨fun i hi=>?_,fun i hi j hj hij=>?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · exact hsqa
      · exact hsqs i his
    · rcases Finset.mem_insert.mp hi with rfl | his <;>
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact absurd rfl hij
      · exact hcop j hjs
      · exact (hcop i his).symm
      · exact hpair i his j hjs hij
  · rintro ⟨hsq,hpair⟩
    refine ⟨fun j hj=>hpair a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h=>ha (h ▸ hj)),
      hsq a (Finset.mem_insert_self a s),
      fun i hi=>hsq i (Finset.mem_insert_of_mem hi),
      fun i hi j hj hij=>hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij⟩
lemma totient_prod_of_squarefree {ι:Type*} [DecidableEq ι] (s:Finset ι) (d:ι→ ℕ)
  (hpos:∀ i∈s,1≤ d i) (hsq:Squarefree (∏ i∈s,d i)) :
  (∏ i∈s,d i).totient= ∏ i∈s,(d i).totient:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.prod_insert ha]
  rw [Finset.prod_insert ha,Nat.squarefree_mul_iff] at hsq
  rw [Nat.totient_mul hsq.1,ih (fun i hi=>hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]
lemma moebius_prod_of_squarefree {ι:Type*} [DecidableEq ι] (s:Finset ι) (d:ι→ ℕ)
  (hpos:∀ i∈s,1≤ d i) (hsq:Squarefree (∏ i∈s,d i)) :
  ArithmeticFunction.moebius (∏ i∈s,d i)= ∏ i∈s,ArithmeticFunction.moebius (d i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.prod_insert ha]
  rw [Finset.prod_insert ha,Nat.squarefree_mul_iff] at hsq
  rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
   ArithmeticFunction.isMultiplicative_moebius hsq.1,
   ih (fun i hi=>hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]
def phi2 (n:ℕ):ℕ:=∏ p∈n.primeFactors,(p - 2)
lemma phi2_one:phi2 1=1:=by simp [phi2]
lemma phi2_prime {p:ℕ} (hp:p.Prime):phi2 p=p - 2:=by
 simp [phi2,hp.primeFactors]
lemma phi2_mul_of_coprime {a b:ℕ} (ha:a ≠ 0) (hb:b ≠ 0) (hcop:Nat.Coprime a b) :
  phi2 (a*b)=phi2 a*phi2 b:=by
 dsimp only [phi2]
 rw [Nat.primeFactors_mul ha hb,Finset.prod_union hcop.disjoint_primeFactors]
lemma phi2_prod_of_squarefree {ι:Type*} [DecidableEq ι] (s:Finset ι) (d:ι→ ℕ)
  (hpos:∀ i∈s,1≤ d i) (hsq:Squarefree (∏ i∈s,d i)) :
  phi2 (∏ i∈s,d i)= ∏ i∈s,phi2 (d i):=by
 induction s using Finset.induction_on with
 | empty=>simp [phi2]
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.prod_insert ha]
  rw [Finset.prod_insert ha,Nat.squarefree_mul_iff] at hsq
  have ha0:d a ≠ 0:=by have:=hpos a (Finset.mem_insert_self a s); omega
  have hs0:(∏ i∈s,d i) ≠ 0 :=
   Finset.prod_ne_zero_iff.mpr fun i hi=>by have:=hpos i (Finset.mem_insert_of_mem hi); omega
  rw [phi2_mul_of_coprime ha0 hs0 hsq.1,
   ih (fun i hi=>hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]
lemma phi2_pos {n:ℕ} (hodd:∀ p∈n.primeFactors,3≤ p):1≤ phi2 n:=by
 dsimp only [phi2]
 exact Finset.prod_pos fun p hp=>Nat.sub_pos_of_lt (by have:=hodd p hp; omega)
lemma primeFactors_prod_primes {s:Finset ℕ} (hs:∀ p∈s,p.Prime) :
   (∏ p∈s,p).primeFactors=s:=by
 have hs_pos:(∏ p∈s,p) ≠ 0 :=
   Finset.prod_ne_zero_iff.mpr fun p hp=>(hs p hp).ne_zero
 ext q
 rw [Nat.mem_primeFactors]
 constructor
 · rintro ⟨hq,hqdvd,_⟩
   obtain ⟨p,hps,hqp⟩:=(hq.prime.dvd_finsetProd_iff id).mp hqdvd
   exact ((Nat.prime_dvd_prime_iff_eq hq (hs p hps)).mp hqp) ▸ hps
 · intro hqs
   exact ⟨hs q hqs,Finset.dvd_prod_of_mem _ hqs,hs_pos⟩
lemma prod_inj_on_powerset_primes {P:Finset ℕ} (hP:∀ p∈P,p.Prime) :
  Set.InjOn (fun s:Finset ℕ=>∏ p∈s,p) (P.powerset:Set (Finset ℕ)):=by
 intro s₁ hs₁ s₂ hs₂ heq
 dsimp only at heq
 rw [Finset.mem_coe,Finset.mem_powerset] at hs₁ hs₂
 rw [← primeFactors_prod_primes (fun p hp=>hP p (hs₁ hp)),
   ← primeFactors_prod_primes (fun p hp=>hP p (hs₂ hp)),heq]
lemma divisors_eq_powerset_image {n:ℕ} (hsq:Squarefree n) :
   n.divisors=n.primeFactors.powerset.image (fun s=>∏ p∈s,p):=by
 have hn0:n ≠ 0:=hsq.ne_zero
 ext d
 rw [Nat.mem_divisors,Finset.mem_image]
 constructor
 · rintro ⟨hdvd,_⟩
   refine ⟨d.primeFactors,Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0),
    Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)⟩
 · rintro ⟨s,hs,rfl⟩
   rw [Finset.mem_powerset] at hs
   refine ⟨?_,hn0⟩
   rw [← Nat.prod_primeFactors_of_squarefree hsq]
   exact Finset.prod_dvd_prod_of_subset _ _ _ hs
lemma totient_eq_prod_primeFactors_of_squarefree {n:ℕ} (hsq:Squarefree n) :
  n.totient= ∏ p∈n.primeFactors,(p - 1):=by
 conv_lhs=>rw [← Nat.prod_primeFactors_of_squarefree hsq]
 have hsqp:Squarefree (∏ p∈n.primeFactors,p):=by
  rwa [Nat.prod_primeFactors_of_squarefree hsq]
 rw [totient_prod_of_squarefree _ _ (fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos) hsqp]
 exact Finset.prod_congr rfl fun p hp=>Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)
lemma sum_divisors_phi2 {n:ℕ} (hsq:Squarefree n) (hodd:∀ p∈n.primeFactors,3≤ p) :
  ∑ u∈n.divisors,phi2 u=n.totient:=by
 rw [divisors_eq_powerset_image hsq,
  Finset.sum_image (prod_inj_on_powerset_primes fun p hp=>Nat.prime_of_mem_primeFactors hp)]
 have hrew:∀ s∈n.primeFactors.powerset,phi2 (∏ p∈s,p)= ∏ p∈s,(p - 2):=by
  intro s hs
  rw [Finset.mem_powerset] at hs
  dsimp only [phi2]
  rw [primeFactors_prod_primes fun p hp=>Nat.prime_of_mem_primeFactors (hs hp)]
 rw [Finset.sum_congr rfl hrew,← Finset.prod_one_add,totient_eq_prod_primeFactors_of_squarefree hsq]
 apply Finset.prod_congr rfl
 intro p hp; have:=hodd p hp; omega
lemma inv_phi2_eq_sum_inv_phi {n:ℕ} (hsq:Squarefree n) (hodd:∀ p∈n.primeFactors,3≤ p) :
  (1:ℝ) / (phi2 n:ℝ) =
   ∑ b∈n.divisors,(1:ℝ) / (((n / b).totient:ℝ)*(b.totient:ℝ)*(phi2 b:ℝ)):=by
 rw [divisors_eq_powerset_image hsq,
  Finset.sum_image (prod_inj_on_powerset_primes fun p hp=>Nat.prime_of_mem_primeFactors hp)]
 have hterm:∀ s∈n.primeFactors.powerset,
   (1:ℝ) / (((n / ∏ p∈s,p).totient:ℝ)*((∏ p∈s,p).totient:ℝ) *
     (phi2 (∏ p∈s,p):ℝ)) =
    (1 / (n.totient:ℝ))* ∏ p∈s,(1:ℝ) / ((p:ℝ) - 2):=by
  intro s hs
  rw [Finset.mem_powerset] at hs
  have hdvd:(∏ p∈s,p)∣ n:=by
   rw [← Nat.prod_primeFactors_of_squarefree hsq]
   exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  have hcop:Nat.Coprime (n / ∏ p∈s,p) (∏ p∈s,p):=by
   have hmul:(n / ∏ p∈s,p)*(∏ p∈s,p)=n:=Nat.div_mul_cancel hdvd
   rw [← hmul,Nat.squarefree_mul_iff] at hsq
   exact hsq.1
  have htot_mul:(n / ∏ p∈s,p).totient*(∏ p∈s,p).totient=n.totient:=by
   rw [← Nat.totient_mul hcop,Nat.div_mul_cancel hdvd]
  have hphi2_s:(phi2 (∏ p∈s,p):ℝ)= ∏ p∈s,((p:ℝ) - 2):=by
   dsimp only [phi2]
   rw [primeFactors_prod_primes fun p hp=>Nat.prime_of_mem_primeFactors (hs hp)]
   push_cast
   apply Finset.prod_congr rfl; intro p hp
   rw [Nat.cast_sub (by have:=hodd p (hs hp); omega)]; norm_num
  have htot_cast:((n / ∏ p∈s,p).totient:ℝ)*((∏ p∈s,p).totient:ℝ)=(n.totient:ℝ):=by
   exact_mod_cast htot_mul
  rw [htot_cast,hphi2_s]
  have hinv_prod:(1:ℝ) / (∏ p∈s,((p:ℝ) - 2))= ∏ p∈s,(1:ℝ) / ((p:ℝ) - 2):=by
   rw [one_div,← Finset.prod_inv_distrib]
   exact Finset.prod_congr rfl fun p _=>(one_div _).symm
  rw [← hinv_prod]; ring
 rw [Finset.sum_congr rfl hterm,← Finset.mul_sum,← Finset.prod_one_add]
 have htot_r:(n.totient:ℝ)= ∏ p∈n.primeFactors,((p:ℝ) - 1):=by
  rw [totient_eq_prod_primeFactors_of_squarefree hsq]; push_cast
  apply Finset.prod_congr rfl; intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
 have hphi2_r:(phi2 n:ℝ)= ∏ p∈n.primeFactors,((p:ℝ) - 2):=by
  dsimp only [phi2]; push_cast
  apply Finset.prod_congr rfl; intro p hp
  rw [Nat.cast_sub (by have:=hodd p hp; omega)]; norm_num
 rw [htot_r,hphi2_r,one_div,← Finset.prod_inv_distrib,one_div,← Finset.prod_inv_distrib,
  ← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hp3:(3:ℝ)≤ p:=by exact_mod_cast hodd p hp
 field_simp [show (p:ℝ) - 1 ≠ 0 by linarith,show (p:ℝ) - 2 ≠ 0 by linarith]
 ring
lemma sum_inv_pred_sq_primes_le (D₀ R:ℕ) (hD:4≤ D₀) :
   ∑ p∈(Nat.primesLE R).filter (fun p=>D₀< p),(1:ℝ) / (((p:ℝ) - 1)^2)≤2 / (D₀:ℝ):=by
 have hsub:(Nat.primesLE R).filter (fun p=>D₀< p) ⊆ Finset.Ioc D₀ R:=fun p hp=>by
   rw [Finset.mem_filter,Nat.mem_primesLE] at hp
   exact Finset.mem_Ioc.mpr ⟨hp.2,hp.1.1⟩
 have h1:∑ p∈(Nat.primesLE R).filter (fun p=>D₀< p),(1:ℝ) / (((p:ℝ) - 1)^2) ≤
    ∑ p∈Finset.Ioc D₀ R,(1:ℝ) / (((p:ℝ) - 1)^2) :=
   Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
 by_cases hDR:D₀≤ R
 · have htele:∑ p∈Finset.Ioc D₀ R,(1:ℝ) / (((p:ℝ) - 1)*((p:ℝ) - 2)) =
     1 / ((D₀:ℝ) - 1) - 1 / ((R:ℝ) - 1):=by
    clear h1 hsub
    have hD4:(4:ℝ)≤ D₀:=by exact_mod_cast hD
    induction R,hDR using Nat.le_induction with
    | base=>simp
    | succ m hm ih =>
     have hins:Finset.Ioc D₀ (m+1)=insert (m+1) (Finset.Ioc D₀ m):=by
      ext k; simp only [Finset.mem_Ioc,Finset.mem_insert]; omega
     rw [hins,Finset.sum_insert (by simp),ih]
     have hm4:(4:ℝ)≤ m:=by exact_mod_cast (hD.trans hm)
     rw [show ((m+1:ℕ):ℝ) - 1=(m:ℝ) by push_cast; ring,
       show ((m+1:ℕ):ℝ) - 2=(m:ℝ) - 1 by push_cast; ring]
     field_simp [show (D₀:ℝ) - 1 ≠ 0 by linarith,
      show (m:ℝ) - 1 ≠ 0 by linarith,show (m:ℝ) ≠ 0 by linarith]
     ring
   have hstep:∑ p∈Finset.Ioc D₀ R,(1:ℝ) / (((p:ℝ) - 1)^2) ≤
     ∑ p∈Finset.Ioc D₀ R,(1:ℝ) / (((p:ℝ) - 1)*((p:ℝ) - 2)):=by
    apply Finset.sum_le_sum; intro p hp
    have hp5:(5:ℝ)≤ p:=by exact_mod_cast (by have:=(Finset.mem_Ioc.mp hp).1; omega:5≤ p)
    rw [one_div_le_one_div (sq_pos_of_pos (by linarith)) (by nlinarith)]
    nlinarith
   have hD4:(4:ℝ)≤ D₀:=by exact_mod_cast hD
   have hR4:(4:ℝ)≤ R:=by exact_mod_cast (hD.trans hDR)
   have hbound:1 / ((D₀:ℝ) - 1)≤2 / (D₀:ℝ):=by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
   have hR0:(0:ℝ)≤1 / ((R:ℝ) - 1):=div_nonneg zero_le_one (by linarith)
   linarith
 · have hemp:Finset.Ioc D₀ R= ∅:=Finset.Ioc_eq_empty (by omega)
   rw [hemp,Finset.sum_empty] at h1
   linarith [show (0:ℝ)≤2 / (D₀:ℝ) by positivity]
lemma sum_inv_totient_sq_le {K D₀ R:ℕ} (hD:4≤ D₀)
  (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) :
  ∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
   (1:ℝ) / ((n.totient:ℝ)^2)≤ Real.exp (2 / (D₀:ℝ)):=by
 set P:=(Nat.primesLE R).filter (fun p=>D₀< p)
 set S:=(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
 have hP:∀ p∈P,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
 have hsub:S ⊆ P.powerset.image (fun s=>∏ p∈s,p):=by
  intro n hn
  simp only [S,Finset.mem_filter,Finset.mem_Icc] at hn
  rw [Finset.mem_image]
  refine ⟨n.primeFactors,Finset.mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hn.2.1⟩
  intro p hp
  have hpp:=Nat.prime_of_mem_primeFactors hp
  have hple:p≤ R:=(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn.1.2
  have hpgt:D₀< p:=by
   by_contra hle
   have:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
   rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple,hpp⟩,hpgt⟩
 have h1:∑ n∈S,(1:ℝ) / ((n.totient:ℝ)^2) ≤
   ∑ s∈P.powerset,(1:ℝ) / (((∏ p∈s,p).totient:ℝ)^2):=by
  rw [← Finset.sum_image (f:=fun n:ℕ=>(1:ℝ) / ((n.totient:ℝ)^2))
   (prod_inj_on_powerset_primes hP)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
 have hrew:∀ s∈P.powerset,
   (1:ℝ) / (((∏ p∈s,p).totient:ℝ)^2)= ∏ p∈s,(1:ℝ) / (((p:ℝ) - 1)^2):=by
  intro s hs
  rw [Finset.mem_powerset] at hs
  have hsq:Squarefree (∏ p∈s,p):=by
   rw [squarefree_prod_iff s (fun p=>p) (fun p hp=>(hP p (hs hp)).pos)]
   exact ⟨fun p hp=>(hP p (hs hp)).squarefree,
    fun p hp q hq hpq=>(Nat.coprime_primes (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
  rw [totient_prod_of_squarefree s (fun p=>p) (fun p hp=>(hP p (hs hp)).pos) hsq]
  have htot_p:∀ p∈s,(p.totient:ℝ)=(p:ℝ) - 1:=fun p hp=>by
   have hpp:=hP p (hs hp)
   rw [Nat.totient_prime hpp,Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
  push_cast
  rw [Finset.prod_congr rfl htot_p,← Finset.prod_pow,one_div,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _=>(one_div _).symm
 rw [Finset.sum_congr rfl hrew,← Finset.prod_one_add] at h1
 have h2:∏ p∈P,(1+(1:ℝ) / (((p:ℝ) - 1)^2)) ≤
   ∏ p∈P,Real.exp ((1:ℝ) / (((p:ℝ) - 1)^2)) :=
  Finset.prod_le_prod (fun _ _=>by positivity) (fun p _=>by linarith [Real.add_one_le_exp ((1:ℝ) / (((p:ℝ) - 1)^2))])
 rw [← Real.exp_sum] at h2
 exact (h1.trans h2).trans (Real.exp_le_exp.mpr (sum_inv_pred_sq_primes_le D₀ R hD))
lemma sum_inv_phi2_sq_le {K D₀ R:ℕ} (hD:6≤ D₀)
  (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) :
  ∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
   (1:ℝ) / ((phi2 n:ℝ)^2)≤ Real.exp (4 / (D₀:ℝ)):=by
 set P:=(Nat.primesLE R).filter (fun p=>D₀< p)
 set S:=(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
 have hP:∀ p∈P,p.Prime:=fun p hp=>(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
 have hsub:S ⊆ P.powerset.image (fun s=>∏ p∈s,p):=by
  intro n hn
  simp only [S,Finset.mem_filter,Finset.mem_Icc] at hn
  rw [Finset.mem_image]
  refine ⟨n.primeFactors,Finset.mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hn.2.1⟩
  intro p hp
  have hpp:=Nat.prime_of_mem_primeFactors hp
  have hple:p≤ R:=(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn.1.2
  have hpgt:D₀< p:=by
   by_contra hle
   have:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
   rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple,hpp⟩,hpgt⟩
 have h1:∑ n∈S,(1:ℝ) / ((phi2 n:ℝ)^2) ≤
   ∑ s∈P.powerset,(1:ℝ) / ((phi2 (∏ p∈s,p):ℝ)^2):=by
  rw [← Finset.sum_image (f:=fun n:ℕ=>(1:ℝ) / ((phi2 n:ℝ)^2))
   (prod_inj_on_powerset_primes hP)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
 have hrew:∀ s∈P.powerset,
   (1:ℝ) / ((phi2 (∏ p∈s,p):ℝ)^2)= ∏ p∈s,(1:ℝ) / (((p:ℝ) - 2)^2):=by
  intro s hs
  rw [Finset.mem_powerset] at hs
  have hsq:Squarefree (∏ p∈s,p):=by
   rw [squarefree_prod_iff s (fun p=>p) (fun p hp=>(hP p (hs hp)).pos)]
   exact ⟨fun p hp=>(hP p (hs hp)).squarefree,
    fun p hp q hq hpq=>(Nat.coprime_primes (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
  rw [phi2_prod_of_squarefree s (fun p=>p) (fun p hp=>(hP p (hs hp)).pos) hsq]
  have hphi2_p:∀ p∈s,(phi2 p:ℝ)=(p:ℝ) - 2:=fun p hp=>by
   have hpp:=hP p (hs hp)
   have hpgt:6< p:=lt_of_le_of_lt hD (Finset.mem_filter.mp (hs hp)).2
   rw [phi2_prime hpp,Nat.cast_sub (by omega)]; norm_num
  push_cast
  rw [Finset.prod_congr rfl hphi2_p,← Finset.prod_pow,one_div,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _=>(one_div _).symm
 rw [Finset.sum_congr rfl hrew,← Finset.prod_one_add] at h1
 have h2:∏ p∈P,(1+(1:ℝ) / (((p:ℝ) - 2)^2)) ≤
   ∏ p∈P,Real.exp ((1:ℝ) / (((p:ℝ) - 2)^2)) :=
  Finset.prod_le_prod (fun _ _=>by positivity) (fun p _=>by linarith [Real.add_one_le_exp ((1:ℝ) / (((p:ℝ) - 2)^2))])
 rw [← Real.exp_sum] at h2
 have hsum2:∑ p∈P,(1:ℝ) / (((p:ℝ) - 2)^2)≤2* ∑ p∈P,(1:ℝ) / (((p:ℝ) - 1)^2):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro p hp
  have hp7:(7:ℝ)≤ p:=by exact_mod_cast (by have:=(Finset.mem_filter.mp hp).2; omega:7≤ p)
  have hmul:((p:ℝ) - 1)^2≤2*((p:ℝ) - 2)^2:=by nlinarith
  rw [show 2*((1:ℝ) / ((p:ℝ) - 1)^2)=2 / ((p:ℝ) - 1)^2 by ring,
   div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
  linarith
 have h3:=sum_inv_pred_sq_primes_le D₀ R (by omega)
 have h4:∑ p∈P,(1:ℝ) / (((p:ℝ) - 2)^2)≤4 / (D₀:ℝ):=by
  have h3':∑ p∈P,(1:ℝ) / (((p:ℝ) - 1)^2)≤2 / (D₀:ℝ):=h3
  have h22:2*(2 / (D₀:ℝ))=4 / (D₀:ℝ):=by ring
  linarith
 exact (h1.trans h2).trans (Real.exp_le_exp.mpr h4)
private lemma one_sub_sum_le_prod_one_sub {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→ ℝ)
  (hf:∀ i∈s,0≤ f i∧ f i≤1) :
  1 - ∑ i∈s,f i≤ ∏ i∈s,(1 - f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.sum_insert ha,Finset.prod_insert ha]
  have hfa:=hf a (Finset.mem_insert_self a s)
  have hfs:∀ i∈s,0≤ f i∧ f i≤1:=fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have hih:=ih hfs
  have hsum_nn:0≤ ∑ i∈s,f i:=Finset.sum_nonneg fun i hi=>(hfs i hi).1
  nlinarith
lemma phi2_mul_div_totient_sq_bounds {K D₀ n:ℕ} (hD:4≤ D₀)
   (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
   (hsq:Squarefree n) (hcop:Nat.Coprime n K) :
   1 - 2 / (D₀:ℝ)≤(phi2 n:ℝ)*(n:ℝ) / ((n.totient:ℝ)^2) ∧
     (phi2 n:ℝ)*(n:ℝ) / ((n.totient:ℝ)^2)≤1:=by
 have hgt:∀ p∈n.primeFactors,D₀< p:=by
   intro p hp
   have hpp:=Nat.prime_of_mem_primeFactors hp
   by_contra hle
   have:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
   rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
 have hprod_eq:(phi2 n:ℝ)*(n:ℝ) / ((n.totient:ℝ)^2) =
     ∏ p∈n.primeFactors,(1 - (1:ℝ) / (((p:ℝ) - 1)^2)):=by
   have hn_r:(n:ℝ)= ∏ p∈n.primeFactors,(p:ℝ):=by
     have h1:n= ∏ p∈n.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree hsq).symm
     conv_lhs=>rw [h1]
     rw [Nat.cast_prod]
   have htot_r:(n.totient:ℝ)= ∏ p∈n.primeFactors,((p:ℝ) - 1):=by
     rw [totient_eq_prod_primeFactors_of_squarefree hsq,Nat.cast_prod]
     apply Finset.prod_congr rfl; intro p hp
     rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
   have hphi2_r:(phi2 n:ℝ)= ∏ p∈n.primeFactors,((p:ℝ) - 2):=by
     dsimp only [phi2]; rw [Nat.cast_prod]
     apply Finset.prod_congr rfl; intro p hp
     rw [Nat.cast_sub (by have:=hgt p hp; omega)]; norm_num
   rw [hn_r,htot_r,hphi2_r,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_div_distrib]
   apply Finset.prod_congr rfl; intro p hp
   have hp5:(5:ℝ)≤ p:=by exact_mod_cast (by have:=hgt p hp; omega:5≤ p)
   field_simp [show (p:ℝ) - 1 ≠ 0 by linarith]; ring
 rw [hprod_eq]
 constructor
 · have hweier:1 - ∑ p∈n.primeFactors,(1:ℝ) / (((p:ℝ) - 1)^2) ≤
      ∏ p∈n.primeFactors,(1 - (1:ℝ) / (((p:ℝ) - 1)^2)):=by
     apply one_sub_sum_le_prod_one_sub
     intro p hp
     have hp5:(5:ℝ)≤ p:=by exact_mod_cast (by have:=hgt p hp; omega:5≤ p)
     exact ⟨by positivity,by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith⟩
   have hsum_le:∑ p∈n.primeFactors,(1:ℝ) / (((p:ℝ) - 1)^2)≤2 / (D₀:ℝ):=by
     have hsub:n.primeFactors ⊆ (Nat.primesLE n).filter (fun p=>D₀< p):=fun p hp =>
      Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
       ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp),
        Nat.prime_of_mem_primeFactors hp⟩,hgt p hp⟩
     exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)).trans
      (sum_inv_pred_sq_primes_le D₀ n hD)
   linarith
 · apply Finset.prod_le_one
   · intro p hp
     have hp5:(5:ℝ)≤ p:=by exact_mod_cast (by have:=hgt p hp; omega:5≤ p)
     have:(1:ℝ) / (((p:ℝ) - 1)^2)≤1:=by
      rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
     linarith
   · intro p _
     have:(0:ℝ)≤1 / (((p:ℝ) - 1)^2):=by positivity
     linarith
lemma discrete_chebyshev {α:Type*} [DecidableEq α] (U:Finset α)
    (w Y:α→ ℝ) (hw:∀ a∈U,0≤ w a) (_hY:∀ a∈U,0≤ Y a)
    (m:ℕ) (T_cut:ℝ)
    (hS:0< ∑ a∈U,w a)
    (hcut:(m:ℝ)*((∑ a∈U,w a*Y a) / (∑ a∈U,w a))< T_cut) :
    let S:=∑ a∈U,w a
    let μ:=(∑ a∈U,w a*Y a) / S
    let σ2:=(∑ a∈U,w a*(Y a)^2) / S
    ∑ u∈(Fintype.piFinset (fun _:Fin m=>U)).filter (fun u=>T_cut< ∑ i:Fin m,Y (u i)),
      ∏ i:Fin m,w (u i)≤((m:ℝ)* σ2 / (T_cut - (m:ℝ)* μ)^2)*S^m:=by
  intro S μ σ2
  set Ω:=Fintype.piFinset (fun _:Fin m=>U)
  have hS_ne:S ≠ 0:=hS.ne'
  have hgap:0< T_cut - (m:ℝ)* μ:=by linarith
  have hstep1:(T_cut - (m:ℝ)* μ)^2 *
      (∑ u∈ Ω.filter (fun u=>T_cut< ∑ i:Fin m,Y (u i)),∏ i:Fin m,w (u i)) ≤
      ∑ u∈ Ω,((∑ i:Fin m,(Y (u i) - μ))^2)*(∏ i:Fin m,w (u i)):=by
    rw [Finset.mul_sum]
    calc ∑ u∈ Ω.filter (fun u=>T_cut< ∑ i:Fin m,Y (u i)),
            (T_cut - (m:ℝ)* μ)^2* ∏ i:Fin m,w (u i)
        ≤ ∑ u∈ Ω.filter (fun u=>T_cut< ∑ i:Fin m,Y (u i)),
            ((∑ i:Fin m,(Y (u i) - μ))^2)* ∏ i:Fin m,w (u i):=by
          apply Finset.sum_le_sum; intro u hu
          rw [Finset.mem_filter] at hu
          have hwnn:0≤ ∏ i:Fin m,w (u i) :=
            Finset.prod_nonneg fun i _=>hw (u i) ((Fintype.mem_piFinset.mp hu.1) i)
          have hsum_sub:∑ i:Fin m,(Y (u i) - μ)=(∑ i:Fin m,Y (u i)) - (m:ℝ)* μ:=by
            rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          rw [hsum_sub]
          have hsq:(T_cut - (m:ℝ)* μ)^2≤((∑ i:Fin m,Y (u i)) - (m:ℝ)* μ)^2:=by
            nlinarith [hu.2,hgap]
          exact mul_le_mul_of_nonneg_right hsq hwnn
      _≤ ∑ u∈ Ω,((∑ i:Fin m,(Y (u i) - μ))^2)* ∏ i:Fin m,w (u i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _ =>
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _=>hw (u i) ((Fintype.mem_piFinset.mp hu) i)))
  have hmean0:∑ a∈U,w a*(Y a - μ)=0:=by
    have h1:∑ a∈U,w a*(Y a - μ)=(∑ a∈U,w a*Y a) - μ*S:=by
      have hrew:∑ a∈U,w a*(Y a - μ)= ∑ a∈U,(w a*Y a - w a* μ) :=
        Finset.sum_congr rfl fun a _=>by ring
      rw [hrew,Finset.sum_sub_distrib,← Finset.sum_mul]; ring
    rw [h1]; dsimp only [μ]; field_simp [hS_ne]; ring
  have hvar_eq:∑ u∈ Ω,((∑ i:Fin m,(Y (u i) - μ))^2)*(∏ i:Fin m,w (u i)) =
      (m:ℝ)*(∑ a∈U,w a*(Y a - μ)^2)*S^(m - 1):=by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hexp:∀ u:Fin m→ α,((∑ i:Fin m,(Y (u i) - μ))^2)*(∏ i:Fin m,w (u i)) =
          ∑ i:Fin m,∑ j:Fin m,(Y (u i) - μ)*(Y (u j) - μ)*(∏ k:Fin m,w (u k)):=by
        intro u; rw [sq,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun u _=>hexp u),Finset.sum_comm]
      have hpair:∀ i:Fin m,
          ∑ u∈ Ω,∑ j:Fin m,(Y (u i) - μ)*(Y (u j) - μ)*(∏ k:Fin m,w (u k)) =
            (∑ a∈U,w a*(Y a - μ)^2)*S^(m - 1):=by
        intro i
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · have hfact:∑ u∈ Ω,(Y (u i) - μ)*(Y (u i) - μ)*(∏ k:Fin m,w (u k)) =
              ∏ k:Fin m,∑ a∈U,(if k=i then w a*(Y a - μ)^2 else w a):=by
            rw [Finset.prod_univ_sum]
            apply Finset.sum_congr rfl; intro u _
            have h1:(∏ k:Fin m,if k=i then w (u k)*(Y (u k) - μ)^2 else w (u k)) =
                (∏ k:Fin m,(if k=i then (Y (u k) - μ)^2 else 1))*(∏ k:Fin m,w (u k)):=by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro k _; split_ifs <;> ring
            rw [h1,Finset.prod_eq_single i (fun k _ hki=>if_neg hki) (fun h=>absurd (Finset.mem_univ i) h)]
            simp [sq]
          rw [hfact,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          have herase:∏ k∈Finset.univ.erase i,
              (∑ a∈U,if k=i then w a*(Y a - μ)^2 else w a) =
              ∏ _k∈Finset.univ.erase i,S:=by
            apply Finset.prod_congr rfl; intro k hk
            have hki:k ≠ i:=(Finset.mem_erase.mp hk).1
            simp [hki,S]
          rw [herase,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ,Fintype.card_fin]
        · intro j _ hji
          have hfact:∑ u∈ Ω,(Y (u i) - μ)*(Y (u j) - μ)*(∏ k:Fin m,w (u k)) =
              ∏ k:Fin m,∑ a∈U,(if k=i ∨ k=j then w a*(Y a - μ) else w a):=by
            rw [Finset.prod_univ_sum]
            apply Finset.sum_congr rfl; intro u _
            have h1:(∏ k:Fin m,if k=i ∨ k=j then w (u k)*(Y (u k) - μ) else w (u k)) =
                (∏ k:Fin m,(if k=i ∨ k=j then (Y (u k) - μ) else 1))*(∏ k:Fin m,w (u k)):=by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro k _; split_ifs <;> ring
            rw [h1]
            have hpair_prod:(∏ k:Fin m,if k=i ∨ k=j then (Y (u k) - μ) else 1) =
                (Y (u i) - μ)*(Y (u j) - μ):=by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [true_or,↓reduceIte]
              congr 1
              rw [Finset.prod_eq_single j]
              · simp
              · intro k hk hkj
                have hki:k ≠ i:=(Finset.mem_erase.mp hk).1
                simp [hki,hkj]
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩) h
            rw [hpair_prod]
          rw [hfact]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hmean0]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [Finset.sum_congr rfl (fun i _=>hpair i),Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
  have hvar_le:∑ a∈U,w a*(Y a - μ)^2≤ ∑ a∈U,w a*(Y a)^2:=by
    have hexp:∑ a∈U,w a*(Y a - μ)^2 =
        (∑ a∈U,w a*(Y a)^2) - 2* μ*(∑ a∈U,w a*Y a)+ μ^2*S:=by
      have h1:∀ a∈U,w a*(Y a - μ)^2=w a*(Y a)^2 - 2* μ*(w a*Y a)+ μ^2*w a:=by
        intro a _; ring
      rw [Finset.sum_congr rfl h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.mul_sum]
    have hμS:∑ a∈U,w a*Y a= μ*S:=by dsimp only [μ]; field_simp [hS_ne]
    rw [hexp,hμS]
    have hnn:0≤ μ^2*S:=mul_nonneg (sq_nonneg μ) hS.le
    linarith
  have hRHS_eq:(m:ℝ)*(∑ a∈U,w a*(Y a)^2)*S^(m - 1)=(m:ℝ)* σ2*S^m:=by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · dsimp only [σ2]
      have hpow:S^m=S*S^(m - 1):=by
        conv_lhs=>rw [← Nat.sub_add_cancel hm,pow_succ,mul_comm]
      rw [hpow]; field_simp [hS_ne]
  have hcomb:(T_cut - (m:ℝ)* μ)^2 *
      (∑ u∈ Ω.filter (fun u=>T_cut< ∑ i:Fin m,Y (u i)),∏ i:Fin m,w (u i)) ≤
      (m:ℝ)* σ2*S^m:=by
    calc _≤(m:ℝ)*(∑ a∈U,w a*(Y a - μ)^2)*S^(m - 1):=hstep1.trans_eq hvar_eq
      _≤(m:ℝ)*(∑ a∈U,w a*(Y a)^2)*S^(m - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le (Nat.cast_nonneg m)) (pow_nonneg hS.le _)
      _=(m:ℝ)* σ2*S^m:=hRHS_eq
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hgap)]
  linarith
lemma sum_moebius_divisors_eq {n:ℕ} (hn:1≤ n) :
  ∑ d∈n.divisors,(ArithmeticFunction.moebius d:ℝ)=if n=1 then 1 else 0:=by
 have h1:∑ d∈n.divisors,(ArithmeticFunction.moebius d:ℤ)=if n=1 then 1 else 0:=by
  have hmul:=ArithmeticFunction.moebius_mul_coe_zeta
  have happ:=congrArg (fun f:ArithmeticFunction ℤ=>f n) hmul
  rw [ArithmeticFunction.mul_apply,
   Nat.sum_divisorsAntidiagonal (f:=fun x y=>ArithmeticFunction.moebius x*(ArithmeticFunction.zeta:ArithmeticFunction ℤ) y)] at happ
  have hlhs:∑ d∈n.divisors,ArithmeticFunction.moebius d*(ArithmeticFunction.zeta:ArithmeticFunction ℤ) (n / d) =
    ∑ d∈n.divisors,ArithmeticFunction.moebius d:=by
   apply Finset.sum_congr rfl; intro d hd
   have hdvd:d∣ n:=Nat.dvd_of_mem_divisors hd
   have hdiv_pos:0< n / d:=Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_mem_divisors hd)
   simp [ArithmeticFunction.zeta_apply,hdiv_pos.ne']
  rw [hlhs,ArithmeticFunction.one_apply] at happ
  exact happ
 have hcast:=congrArg (Int.cast (R:=ℝ)) h1
 simpa using hcast
lemma moebius_sq_of_squarefree {n:ℕ} (hsq:Squarefree n) :
  (ArithmeticFunction.moebius n:ℝ)^2=1:=by
 rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
 push_cast
 rw [← pow_mul,mul_comm,pow_mul]
 norm_num
private lemma nat_prod_dvd_of_coprime {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→ ℕ) (n:ℕ)
  (hcop:∀ i∈s,∀ j∈s,i ≠ j→ Nat.Coprime (f i) (f j))
  (hdvd:∀ i∈s,f i∣ n):(∏ i∈s,f i)∣ n:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha]
  have hca:Nat.Coprime (f a) (∏ i∈s,f i) :=
   Nat.coprime_prod_right_iff.mpr fun i hi =>
    hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h=>ha (h ▸ hi))
  exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
   (ih (fun i hi j hj hij=>hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
     (fun i hi=>hdvd i (Finset.mem_insert_of_mem hi)))
lemma mult_prod_of_squarefree {ι:Type*} [DecidableEq ι] (s:Finset ι) (d:ι→ ℕ) (K:ℕ)
  (f:ℕ→ ℝ) (hf1:f 1=1)
  (hf_mul:∀ a b,Squarefree (a*b)→ Nat.Coprime (a*b) K→ f (a*b)=f a*f b)
  (hpos:∀ i∈s,1≤ d i) (hsq:Squarefree (∏ i∈s,d i)) (hcop:Nat.Coprime (∏ i∈s,d i) K) :
  f (∏ i∈s,d i)= ∏ i∈s,f (d i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using hf1
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.prod_insert ha]
  rw [Finset.prod_insert ha] at hsq hcop
  rw [hf_mul _ _ hsq hcop,ih (fun i hi=>hpos i (Finset.mem_insert_of_mem hi))
   ((Nat.squarefree_mul_iff.mp hsq).2.2) (Nat.coprime_mul_iff_left.mp hcop).2]
lemma selberg_diag_identity {ι:Type*} [Fintype ι] [DecidableEq ι]
    {K R:ℕ} (S_base:Finset (ι→ ℕ))
    (hS_pos:∀ d∈S_base,∀ i,1≤ d i)
    (hS_sqf:∀ d∈S_base,Squarefree (∏ i,d i))
    (hS_cop:∀ d∈S_base,Nat.Coprime (∏ i,d i) K)
    (hS_le:∀ d∈S_base,∏ i,d i≤ R)
    (hS_down:∀ v∈S_base,∀ d:ι→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈S_base)
    (f g_fn:ℕ→ ℝ) (hf1:f 1=1) (hg1:g_fn 1=1)
    (hf_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< f n)
    (hg_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< g_fn n)
    (hf_mul:∀ a b,Squarefree (a*b)→ Nat.Coprime (a*b) K→ f (a*b)=f a*f b)
    (hg_mul:∀ a b,Squarefree (a*b)→ Nat.Coprime (a*b) K→ g_fn (a*b)=g_fn a*g_fn b)
    (hfg:∀ n,Squarefree n→ Nat.Coprime n K→ f n= ∑ u∈n.divisors,g_fn u)
    (lam:(ι→ ℕ)→ ℝ) :
    let y:(ι→ ℕ)→ ℝ:=fun v =>
      (ArithmeticFunction.moebius (∏ i,v i):ℝ)*g_fn (∏ i,v i) *
        ∑ d∈S_base.filter (fun d=>∀ i,v i∣ d i),lam d / f (∏ i,d i)
    let T_mat:Finset (ι × ι→ ℕ) :=
      (Fintype.piFinset (fun _:ι × ι=>Finset.Icc 1 R)).filter
        (fun t=>Squarefree (∏ p,t p)∧ Nat.Coprime (∏ p,t p) K∧ ∏ p,t p≤ R)
    let rowP:(ι × ι→ ℕ)→(ι→ ℕ):=fun t i=>∏ j,t (i,j)
    let colP:(ι × ι→ ℕ)→(ι→ ℕ):=fun t j=>∏ i,t (i,j)
    (∑ d∈S_base,∑ e∈S_base,
      if (∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam d*lam e / f (∏ i,Nat.lcm (d i) (e i))
      else 0) =
    ∑ t∈T_mat.filter (fun t=>rowP t∈S_base∧ colP t∈S_base),
      (1 / (∏ i:ι,g_fn (t (i,i)))) *
        (∏ p∈Finset.univ.filter (fun p:ι × ι=>p.1 ≠ p.2),
          (ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
        y (rowP t)*y (colP t):=by
  intro y T_mat rowP colP
  set offDiag:Finset (ι × ι):=Finset.univ.filter (fun p:ι × ι=>p.1 ≠ p.2)
  have hpair_expand:∀ d∈S_base,∀ e∈S_base,
      (if (∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam d*lam e / f (∏ i,Nat.lcm (d i) (e i))
      else 0) =
      ∑ t∈T_mat.filter (fun t=>(∀ i,rowP t i∣ d i)∧(∀ j,colP t j∣ e j)),
        (∏ i:ι,g_fn (t (i,i))) *
          (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
          (lam d / f (∏ i,d i))*(lam e / f (∏ i,e i)):=by
    intro d hd e he
    have hfd_pos:0< f (∏ i,d i):=hf_pos _ (hS_sqf d hd) (hS_cop d hd)
    have hfe_pos:0< f (∏ i,e i):=hf_pos _ (hS_sqf e he) (hS_cop e he)
    let Mdiv:Finset (ι × ι→ ℕ) :=
      Fintype.piFinset (fun p:ι × ι=>(Nat.gcd (d p.1) (e p.2)).divisors)
    have hMdiv_eq:Mdiv=T_mat.filter (fun t=>(∀ i,rowP t i∣ d i)∧(∀ j,colP t j∣ e j)):=by
      ext t
      simp only [Mdiv,T_mat,Fintype.mem_piFinset,Finset.mem_filter,Finset.mem_Icc,
        Nat.mem_divisors,Nat.dvd_gcd_iff]
      constructor
      · intro ht
        have ht_pos:∀ p:ι × ι,1≤ t p:=fun p =>
          Nat.pos_of_dvd_of_pos (ht p).1.1 (hS_pos d hd p.1)
        have hrow_dvd:∀ i:ι,rowP t i∣ d i:=by
          intro i
          have hpair_e:=(squarefree_prod_iff Finset.univ e (fun j _=>hS_pos e he j)).mp (hS_sqf e he)
          have hcop_row:∀ j₁∈(Finset.univ:Finset ι),∀ j₂∈(Finset.univ:Finset ι),
              j₁ ≠ j₂→ Nat.Coprime (t (i,j₁)) (t (i,j₂)):=fun j₁ _ j₂ _ hne =>
            ((hpair_e.2 j₁ (Finset.mem_univ _) j₂ (Finset.mem_univ _) hne).coprime_dvd_left (ht (i,j₁)).1.2).coprime_dvd_right (ht (i,j₂)).1.2
          exact nat_prod_dvd_of_coprime Finset.univ (fun j=>t (i,j)) (d i) hcop_row fun j _=>(ht (i,j)).1.1
        have hcol_dvd:∀ j:ι,colP t j∣ e j:=by
          intro j
          have hpair_d:=(squarefree_prod_iff Finset.univ d (fun i _=>hS_pos d hd i)).mp (hS_sqf d hd)
          have hcop_col:∀ i₁∈(Finset.univ:Finset ι),∀ i₂∈(Finset.univ:Finset ι),
              i₁ ≠ i₂→ Nat.Coprime (t (i₁,j)) (t (i₂,j)):=fun i₁ _ i₂ _ hne =>
            ((hpair_d.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _) hne).coprime_dvd_left (ht (i₁,j)).1.1).coprime_dvd_right (ht (i₂,j)).1.1
          exact nat_prod_dvd_of_coprime Finset.univ (fun i=>t (i,j)) (e j) hcop_col fun i _=>(ht (i,j)).1.2
        have hprod_eq:∏ p:ι × ι,t p= ∏ i:ι,rowP t i:=by
          rw [Fintype.prod_prod_type]
        have hprod_dvd:(∏ p:ι × ι,t p)∣(∏ i:ι,d i):=by
          rw [hprod_eq]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hrow_dvd i
        have hdp_pos:0< ∏ i:ι,d i:=Finset.prod_pos fun i _=>hS_pos d hd i
        refine ⟨⟨fun p=>⟨ht_pos p,(Nat.le_of_dvd (hS_pos d hd p.1) (ht p).1.1).trans
          ((Nat.le_of_dvd hdp_pos (Finset.dvd_prod_of_mem d (Finset.mem_univ p.1))).trans (hS_le d hd))⟩,
          (hS_sqf d hd).squarefree_of_dvd hprod_dvd,
          (hS_cop d hd).coprime_dvd_left hprod_dvd,
          (Nat.le_of_dvd hdp_pos hprod_dvd).trans (hS_le d hd)⟩,hrow_dvd,hcol_dvd⟩
      · rintro ⟨⟨htI,_,_,_⟩,hrow,hcol⟩ p
        have hg_ne:Nat.gcd (d p.1) (e p.2) ≠ 0 :=
          (Nat.gcd_pos_of_pos_left _ (hS_pos d hd p.1)).ne'
        refine ⟨⟨(Finset.dvd_prod_of_mem (fun j=>t (p.1,j)) (Finset.mem_univ p.2)).trans (hrow p.1),
          (Finset.dvd_prod_of_mem (fun i=>t (i,p.2)) (Finset.mem_univ p.1)).trans (hcol p.2)⟩,hg_ne⟩
    have hMdiv_sum:∑ t∈Mdiv,
        (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) =
        (if ∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j) then ∏ i:ι,f (Nat.gcd (d i) (e i)) else 0):=by
      have hterm_prod:∀ t:ι × ι→ ℕ,
          (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) =
          ∏ p:ι × ι,(if p.1=p.2 then g_fn (t p) else (ArithmeticFunction.moebius (t p):ℝ)):=by
        intro t
        have hsplit:(Finset.univ:Finset (ι × ι)) =
            (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) ∪ offDiag:=by
          ext p; simp only [offDiag,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,true_iff]; exact em _
        have hdisj:Disjoint (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) offDiag:=by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [offDiag,Finset.mem_filter] at h1 h2; exact h2.2 h1.2
        rw [hsplit,Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_nbij (fun i=>(i,i)) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
          · intro p hp; simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hp
            exact ⟨p.1,Finset.mem_coe.mpr (Finset.mem_univ _),Prod.ext rfl hp⟩
          · intro i _; simp
        · apply Finset.prod_congr rfl; intro p hp
          have hne:p.1 ≠ p.2:=(Finset.mem_filter.mp hp).2
          simp [hne]
      rw [Finset.sum_congr rfl (fun t _=>hterm_prod t),
        ← Finset.prod_univ_sum (t:=fun p:ι × ι=>(Nat.gcd (d p.1) (e p.2)).divisors)
          (f:=fun p u=>if p.1=p.2 then g_fn u else (ArithmeticFunction.moebius u:ℝ))]
      have hsplit:(Finset.univ:Finset (ι × ι)) =
          (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) ∪ offDiag:=by
        ext p; simp only [offDiag,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,true_iff]; exact em _
      have hdisj:Disjoint (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) offDiag:=by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [offDiag,Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hsplit,Finset.prod_union hdisj]
      have hdiag:∏ p∈Finset.univ.filter (fun p:ι × ι=>p.1=p.2),
          (∑ u∈(Nat.gcd (d p.1) (e p.2)).divisors,if p.1=p.2 then g_fn u else (ArithmeticFunction.moebius u:ℝ)) =
          ∏ i:ι,f (Nat.gcd (d i) (e i)):=by
        symm
        refine Finset.prod_nbij (fun i=>(i,i)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp; simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hp
          exact ⟨p.1,Finset.mem_coe.mpr (Finset.mem_univ _),Prod.ext rfl hp⟩
        · intro i _
          simp only [↓reduceIte]
          have hd_dvd:Nat.gcd (d i) (e i)∣ ∏ k,d k :=
            (Nat.gcd_dvd_left (d i) (e i)).trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
          exact hfg _ ((hS_sqf d hd).squarefree_of_dvd hd_dvd) ((hS_cop d hd).coprime_dvd_left hd_dvd)
      have hoff:∏ p∈offDiag,
          (∑ u∈(Nat.gcd (d p.1) (e p.2)).divisors,if p.1=p.2 then g_fn u else (ArithmeticFunction.moebius u:ℝ)) =
          if ∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j) then 1 else 0:=by
        have hstep:∀ p∈offDiag,
            (∑ u∈(Nat.gcd (d p.1) (e p.2)).divisors,if p.1=p.2 then g_fn u else (ArithmeticFunction.moebius u:ℝ)) =
            if Nat.Coprime (d p.1) (e p.2) then 1 else 0:=by
          intro p hp
          have hne:p.1 ≠ p.2:=(Finset.mem_filter.mp hp).2
          simp only [hne,↓reduceIte]
          exact sum_moebius_divisors_eq (Nat.gcd_pos_of_pos_left _ (hS_pos d hd p.1))
        rw [Finset.prod_congr rfl hstep]
        by_cases hall:∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)
        · rw [if_pos hall]
          apply Finset.prod_eq_one; intro p hp
          rw [if_pos (hall p.1 p.2 (Finset.mem_filter.mp hp).2)]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨i,j,hij,hnc⟩:=hall
          apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),hij⟩)
          rw [if_neg hnc]
      rw [hdiag,hoff]
      split_ifs <;> ring
    rw [← hMdiv_eq]
    have hpull:(∑ t∈Mdiv,
        (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
          (lam d / f (∏ i,d i))*(lam e / f (∏ i,e i))) =
        (∑ t∈Mdiv,(∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ))) *
          ((lam d / f (∏ i,d i))*(lam e / f (∏ i,e i))):=by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hpull,hMdiv_sum]
    by_cases hall:∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)
    · rw [if_pos hall,if_pos hall]
      have hlcm_sqf:Squarefree (∏ i:ι,Nat.lcm (d i) (e i)):=by
        rw [squarefree_prod_iff Finset.univ (fun i=>Nat.lcm (d i) (e i))
          (fun i _=>Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i))]
        have hpd:=(squarefree_prod_iff Finset.univ d (fun i _=>hS_pos d hd i)).mp (hS_sqf d hd)
        have hpe:=(squarefree_prod_iff Finset.univ e (fun i _=>hS_pos e he i)).mp (hS_sqf e he)
        refine ⟨fun i _=>?_,fun i _ j _ hij=>?_⟩
        ·
          have h1:Squarefree (d i):=hpd.1 i (Finset.mem_univ _)
          have h2:Squarefree (e i):=hpe.1 i (Finset.mem_univ _)
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          have hdiv_lcm:p^2∣ Nat.lcm (d i) (e i):=by simpa [sq] using hp2
          have hf:=(Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero)
            (Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i)).ne').mpr hdiv_lcm p
          have hdi_ne:d i ≠ 0:=Nat.pos_iff_ne_zero.mp (hS_pos d hd i)
          have hei_ne:e i ≠ 0:=Nat.pos_iff_ne_zero.mp (hS_pos e he i)
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one,
            Nat.factorization_lcm hdi_ne hei_ne,Finsupp.sup_apply] at hf
          have hmax:2≤(d i).factorization p ∨ 2≤(e i).factorization p:=by
            rcases le_max_iff.mp hf with h | h <;> [exact Or.inl h; exact Or.inr h]
          rcases hmax with hd2 | he2
          · have:p*p∣ d i:=by
              rw [← sq,← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hdi_ne]
              intro q; rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
              by_cases hqp:q=p
              · subst hqp; rw [hp.factorization_self,mul_one]; exact hd2
              · by_cases hq':q.Prime
                · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd=>hqp ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hd)),mul_zero]; exact Nat.zero_le _
                · rw [Nat.factorization_eq_zero_of_not_prime p hq',mul_zero]; exact Nat.zero_le _
            exact hp.not_isUnit (h1 p this)
          · have:p*p∣ e i:=by
              rw [← sq,← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hei_ne]
              intro q; rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
              by_cases hqp:q=p
              · subst hqp; rw [hp.factorization_self,mul_one]; exact he2
              · by_cases hq':q.Prime
                · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd=>hqp ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hd)),mul_zero]; exact Nat.zero_le _
                · rw [Nat.factorization_eq_zero_of_not_prime p hq',mul_zero]; exact Nat.zero_le _
            exact hp.not_isUnit (h2 p this)
        · have hdi_dj:=hpd.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
          have hei_ej:=hpe.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
          have hdi_ej:=hall i j hij
          have hei_dj:=(hall j i hij.symm).symm
          exact ((hdi_dj.mul_right hdi_ej).mul_left (hei_dj.mul_right hei_ej)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
            |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      have hlcm_cop:Nat.Coprime (∏ i:ι,Nat.lcm (d i) (e i)) K:=by
        rw [Nat.coprime_prod_left_iff]; intro i _
        have hdiK:Nat.Coprime (d i) K :=
          (hS_cop d hd).coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have heiK:Nat.Coprime (e i) K :=
          (hS_cop e he).coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        exact (hdiK.mul_left heiK).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hflcm_pos:0< f (∏ i:ι,Nat.lcm (d i) (e i)):=hf_pos _ hlcm_sqf hlcm_cop
      have hflcm_eq:f (∏ i:ι,Nat.lcm (d i) (e i))*(∏ i:ι,f (Nat.gcd (d i) (e i))) =
          f (∏ i:ι,d i)*f (∏ i:ι,e i):=by
        rw [mult_prod_of_squarefree Finset.univ (fun i=>Nat.lcm (d i) (e i)) K f hf1 hf_mul
              (fun i _=>Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i)) hlcm_sqf hlcm_cop,
            mult_prod_of_squarefree Finset.univ d K f hf1 hf_mul (fun i _=>hS_pos d hd i) (hS_sqf d hd) (hS_cop d hd),
            mult_prod_of_squarefree Finset.univ e K f hf1 hf_mul (fun i _=>hS_pos e he i) (hS_sqf e he) (hS_cop e he),
            ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have hdi_sq:Squarefree (d i):=(hS_sqf d hd).squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hei_sq:Squarefree (e i):=(hS_sqf e he).squarefree_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        have hdi_K:Nat.Coprime (d i) K:=(hS_cop d hd).coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hei_K:Nat.Coprime (e i) K:=(hS_cop e he).coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        set g0:=Nat.gcd (d i) (e i)
        have hg_dvd_d:g0∣ d i:=Nat.gcd_dvd_left _ _
        have hg_dvd_e:g0∣ e i:=Nat.gcd_dvd_right _ _
        have hd_fac:g0*(d i / g0)=d i:=Nat.mul_div_cancel' hg_dvd_d
        have he_fac:g0*(e i / g0)=e i:=Nat.mul_div_cancel' hg_dvd_e
        have hlcm_fac:d i*(e i / g0)=Nat.lcm (d i) (e i):=by
          have hgpos:0< g0:=Nat.gcd_pos_of_pos_left _ (hS_pos d hd i)
          apply Nat.eq_of_mul_eq_mul_right hgpos
          calc d i*(e i / g0)*g0=d i*(g0*(e i / g0)):=by ring
            _=d i*e i:=by rw [he_fac]
            _=Nat.lcm (d i) (e i)*g0:=by rw [← Nat.gcd_mul_lcm (d i) (e i),mul_comm]
        have hcop_de:Nat.Coprime (d i) (e i / g0):=by
          have h1:=Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (e i) (hS_pos d hd i))
          have h2:Nat.Coprime g0 (e i / g0):=by
            rw [← he_fac,Nat.squarefree_mul_iff] at hei_sq; exact hei_sq.1
          rw [← hd_fac]; exact h2.mul_left h1
        have hsq_lcm:Squarefree (d i*(e i / g0)) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_de,hdi_sq,hei_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd_e)⟩
        have hcop_lcm:Nat.Coprime (d i*(e i / g0)) K :=
          hdi_K.mul_left (hei_K.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_e))
        rw [← hlcm_fac,hf_mul _ _ hsq_lcm hcop_lcm]
        have hsq_e:Squarefree (g0*(e i / g0)):=by rwa [he_fac]
        have hcop_e:Nat.Coprime (g0*(e i / g0)) K:=by rwa [he_fac]
        conv_rhs=>rw [← he_fac,hf_mul _ _ hsq_e hcop_e]
        ring
      have hfd_ne:f (∏ i,d i) ≠ 0:=hfd_pos.ne'
      have hfe_ne:f (∏ i,e i) ≠ 0:=hfe_pos.ne'
      have hfl_ne:f (∏ i,Nat.lcm (d i) (e i)) ≠ 0:=hflcm_pos.ne'
      rw [div_eq_iff hfl_ne]
      calc lam d*lam e
          = (lam d / f (∏ i,d i))*(lam e / f (∏ i,e i))*(f (∏ i,d i)*f (∏ i,e i)):=by
              field_simp [hfd_ne,hfe_ne]
        _=(lam d / f (∏ i,d i))*(lam e / f (∏ i,e i)) *
              (f (∏ i,Nat.lcm (d i) (e i))* ∏ i,f (Nat.gcd (d i) (e i))):=by rw [hflcm_eq]
        _=(∏ i,f (Nat.gcd (d i) (e i)))*(lam d / f (∏ i,d i)*(lam e / f (∏ i,e i))) *
              f (∏ i,Nat.lcm (d i) (e i)):=by ring
    · rw [if_neg hall,if_neg hall,zero_mul]
  calc (∑ d∈S_base,∑ e∈S_base,
        if (∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam d*lam e / f (∏ i,Nat.lcm (d i) (e i))
        else 0)
      = ∑ d∈S_base,∑ e∈S_base,
          ∑ t∈T_mat,
            if (∀ i,rowP t i∣ d i)∧(∀ j,colP t j∣ e j) then
              (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
                (lam d / f (∏ i,d i))*(lam e / f (∏ i,e i))
            else 0:=by
          apply Finset.sum_congr rfl; intro d hd
          apply Finset.sum_congr rfl; intro e he
          rw [hpair_expand d hd e he,Finset.sum_filter]
    _= ∑ t∈T_mat,
          (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
            (∑ d∈S_base.filter (fun d=>∀ i,rowP t i∣ d i),lam d / f (∏ i,d i)) *
            (∑ e∈S_base.filter (fun e=>∀ j,colP t j∣ e j),lam e / f (∏ j,e j)):=by
          rw [Finset.sum_comm]
          trans ∑ d∈S_base,∑ t∈T_mat,∑ e∈S_base,
            if (∀ i,rowP t i∣ d i)∧(∀ j,colP t j∣ e j) then
              (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
                (lam d / f (∏ i,d i))*(lam e / f (∏ i,e i))
            else 0
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro d _
            exact Finset.sum_comm
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            rw [Finset.sum_filter,Finset.sum_filter,mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            by_cases h1:∀ i,rowP t i∣ d i <;> by_cases h2:∀ j,colP t j∣ e j <;> simp [h1,h2]
            ring
    _= ∑ t∈T_mat.filter (fun t=>rowP t∈S_base∧ colP t∈S_base),
          (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) *
            (∑ d∈S_base.filter (fun d=>∀ i,rowP t i∣ d i),lam d / f (∏ i,d i)) *
            (∑ e∈S_base.filter (fun e=>∀ j,colP t j∣ e j),lam e / f (∏ j,e j)):=by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro t ht hnot
          rw [Finset.mem_filter] at hnot
          have ht_pos:∀ p:ι × ι,1≤ t p:=fun p =>
            (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1) p)).1
          have hrow_pos:∀ i,1≤ rowP t i:=fun i =>
            Nat.succ_le_of_lt (Finset.prod_pos fun j _=>ht_pos (i,j))
          have hcol_pos:∀ j,1≤ colP t j:=fun j =>
            Nat.succ_le_of_lt (Finset.prod_pos fun i _=>ht_pos (i,j))
          have hor:rowP t ∉ S_base ∨ colP t ∉ S_base:=by tauto
          rcases hor with hr | hc
          · have hemp:S_base.filter (fun d=>∀ i,rowP t i∣ d i)= ∅:=by
              rw [Finset.filter_eq_empty_iff]; intro d hd hdiv
              exact hr (hS_down d hd (rowP t) fun i=>⟨hrow_pos i,hdiv i⟩)
            rw [hemp,Finset.sum_empty,mul_zero,zero_mul]
          · have hemp:S_base.filter (fun e=>∀ j,colP t j∣ e j)= ∅:=by
              rw [Finset.filter_eq_empty_iff]; intro e he hdiv
              exact hc (hS_down e he (colP t) fun j=>⟨hcol_pos j,hdiv j⟩)
            rw [hemp,Finset.sum_empty,mul_zero]
    _= _:=by
          apply Finset.sum_congr rfl; intro t ht
          rw [Finset.mem_filter] at ht
          obtain ⟨htT,hrowS,hcolS⟩:=ht
          have ht_props:=(Finset.mem_filter.mp htT).2
          have ht_pos:∀ p:ι × ι,1≤ t p:=fun p =>
            (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
          have hprod_row:∏ i,rowP t i= ∏ p:ι × ι,t p:=(Fintype.prod_prod_type t).symm
          have hprod_col:∏ j,colP t j= ∏ p:ι × ι,t p:=by
            dsimp only [colP]; rw [Finset.prod_comm,← Fintype.prod_prod_type]
          have hg_pos_all:0< g_fn (∏ p:ι × ι,t p):=hg_pos _ ht_props.1 ht_props.2.1
          have hg_ne:g_fn (∏ p:ι × ι,t p) ≠ 0:=hg_pos_all.ne'
          have hμ_sq:(ArithmeticFunction.moebius (∏ p:ι × ι,t p):ℝ)^2=1 :=
            moebius_sq_of_squarefree ht_props.1
          have hsum_d:(∑ d∈S_base.filter (fun d=>∀ i,rowP t i∣ d i),lam d / f (∏ i,d i)) =
              (ArithmeticFunction.moebius (∏ p:ι × ι,t p):ℝ)*y (rowP t) / g_fn (∏ p:ι × ι,t p):=by
            dsimp only [y]; rw [hprod_row]
            have:(ArithmeticFunction.moebius (∏ p,t p):ℝ) *
                ((ArithmeticFunction.moebius (∏ p,t p):ℝ)*g_fn (∏ p,t p) *
                  ∑ d∈S_base.filter (fun d=>∀ i,rowP t i∣ d i),lam d / f (∏ i,d i)) / g_fn (∏ p,t p) =
                ((ArithmeticFunction.moebius (∏ p,t p):ℝ)^2) *
                  (∑ d∈S_base.filter (fun d=>∀ i,rowP t i∣ d i),lam d / f (∏ i,d i)):=by
              field_simp [hg_ne]
            rw [this,hμ_sq,one_mul]
          have hsum_e:(∑ e∈S_base.filter (fun e=>∀ j,colP t j∣ e j),lam e / f (∏ j,e j)) =
              (ArithmeticFunction.moebius (∏ p:ι × ι,t p):ℝ)*y (colP t) / g_fn (∏ p:ι × ι,t p):=by
            dsimp only [y]; rw [hprod_col]
            have:(ArithmeticFunction.moebius (∏ p,t p):ℝ) *
                ((ArithmeticFunction.moebius (∏ p,t p):ℝ)*g_fn (∏ p,t p) *
                  ∑ e∈S_base.filter (fun e=>∀ j,colP t j∣ e j),lam e / f (∏ j,e j)) / g_fn (∏ p,t p) =
                ((ArithmeticFunction.moebius (∏ p,t p):ℝ)^2) *
                  (∑ e∈S_base.filter (fun e=>∀ j,colP t j∣ e j),lam e / f (∏ j,e j)):=by
              field_simp [hg_ne]
            rw [this,hμ_sq,one_mul]
          have hg_fac:g_fn (∏ p:ι × ι,t p) =
              (∏ i:ι,g_fn (t (i,i)))*(∏ p∈offDiag,g_fn (t p)):=by
            rw [mult_prod_of_squarefree Finset.univ t K g_fn hg1 hg_mul (fun p _=>ht_pos p) ht_props.1 ht_props.2.1]
            have hsplit:(Finset.univ:Finset (ι × ι)) =
                (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) ∪ offDiag:=by
              ext p; simp only [offDiag,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,true_iff]; exact em _
            have hdisj:Disjoint (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) offDiag:=by
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [offDiag,Finset.mem_filter] at h1 h2; exact h2.2 h1.2
            rw [hsplit,Finset.prod_union hdisj]
            congr 1
            symm
            refine Finset.prod_nbij (fun i=>(i,i)) ?_ ?_ ?_ ?_
            · intro i _; simp
            · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
            · intro p hp; simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hp
              exact ⟨p.1,Finset.mem_coe.mpr (Finset.mem_univ _),Prod.ext rfl hp⟩
            · intro i _; rfl
          have hg_diag_ne:(∏ i:ι,g_fn (t (i,i))) ≠ 0:=by
            intro h0; rw [h0,zero_mul] at hg_fac; exact hg_ne hg_fac
          have hg_off_ne:(∏ p∈offDiag,g_fn (t p)) ≠ 0:=by
            intro h0; rw [h0,mul_zero] at hg_fac; exact hg_ne hg_fac
          rw [hsum_d,hsum_e]
          have hprod_div:∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2 =
              (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ)) / (∏ p∈offDiag,g_fn (t p))^2:=by
            rw [Finset.prod_div_distrib,Finset.prod_pow]
          rw [hprod_div,hg_fac]
          field_simp [hg_diag_ne,hg_off_ne]
          rw [hμ_sq,mul_one]
lemma selberg_diag_bound {ι:Type*} [Fintype ι] [DecidableEq ι]
    {K R:ℕ} (hR1:1≤ R) (S_base:Finset (ι→ ℕ))
    (hS_pos:∀ d∈S_base,∀ i,1≤ d i)
    (hS_sqf:∀ d∈S_base,Squarefree (∏ i,d i))
    (hS_cop:∀ d∈S_base,Nat.Coprime (∏ i,d i) K)
    (hS_le:∀ d∈S_base,∏ i,d i≤ R)
    (hS_down:∀ v∈S_base,∀ d:ι→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈S_base)
    (f g_fn:ℕ→ ℝ) (hf1:f 1=1) (hg1:g_fn 1=1)
    (hf_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< f n)
    (hg_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< g_fn n)
    (hf_mul:∀ a b,Squarefree (a*b)→ Nat.Coprime (a*b) K→ f (a*b)=f a*f b)
    (hg_mul:∀ a b,Squarefree (a*b)→ Nat.Coprime (a*b) K→ g_fn (a*b)=g_fn a*g_fn b)
    (hfg:∀ n,Squarefree n→ Nat.Coprime n K→ f n= ∑ u∈n.divisors,g_fn u)
    (lam:(ι→ ℕ)→ ℝ)
    (Y:(ι→ ℕ)→ ℝ) (C_y:ℝ) (hCy:0≤ C_y)
    (hY_nn:∀ u∈S_base,0≤ Y u)
    (hY_anti:∀ u∈S_base,∀ v∈S_base,(∀ i,u i∣ v i)→ Y v≤ Y u)
    (hy_le:∀ v∈S_base,
      |(ArithmeticFunction.moebius (∏ i,v i):ℝ)*g_fn (∏ i,v i) *
        ∑ d∈S_base.filter (fun d=>∀ i,v i∣ d i),lam d / f (∏ i,d i)| ≤ C_y*Y v) :
    let y:(ι→ ℕ)→ ℝ:=fun v =>
      (ArithmeticFunction.moebius (∏ i,v i):ℝ)*g_fn (∏ i,v i) *
        ∑ d∈S_base.filter (fun d=>∀ i,v i∣ d i),lam d / f (∏ i,d i)
    let S_sqf:=(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    |(∑ d∈S_base,∑ e∈S_base,
        if (∀ i j:ι,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam d*lam e / f (∏ i,Nat.lcm (d i) (e i))
        else 0) -
      ∑ u∈S_base,(y u)^2 / g_fn (∏ i,u i)| ≤
    C_y^2*((∑ n∈S_sqf,(1:ℝ) / (g_fn n)^2)^(Fintype.card ι*(Fintype.card ι - 1)) - 1) *
      ∑ u∈S_base,(Y u)^2 / g_fn (∏ i,u i):=by
  intro y S_sqf
  rw [selberg_diag_identity S_base hS_pos hS_sqf hS_cop hS_le hS_down
    f g_fn hf1 hg1 hf_pos hg_pos hf_mul hg_mul hfg lam]
  set T_mat:Finset (ι × ι→ ℕ) :=
    (Fintype.piFinset (fun _:ι × ι=>Finset.Icc 1 R)).filter
      (fun t=>Squarefree (∏ p,t p)∧ Nat.Coprime (∏ p,t p) K∧ ∏ p,t p≤ R)
  set rowP:(ι × ι→ ℕ)→(ι→ ℕ):=fun t i=>∏ j,t (i,j)
  set colP:(ι × ι→ ℕ)→(ι→ ℕ):=fun t j=>∏ i,t (i,j)
  set offDiag:Finset (ι × ι):=Finset.univ.filter (fun p:ι × ι=>p.1 ≠ p.2)
  set A_all:=T_mat.filter (fun t=>rowP t∈S_base∧ colP t∈S_base)
  set A_diag:=A_all.filter (fun t=>∀ p∈offDiag,t p=1)
  set A_off:=A_all.filter (fun t=>¬ ∀ p∈offDiag,t p=1)
  have hdiag_eq:∑ t∈A_diag,
      (1 / (∏ i:ι,g_fn (t (i,i)))) *
        (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
        y (rowP t)*y (colP t) =
      ∑ u∈S_base,(y u)^2 / g_fn (∏ i,u i):=by
    symm
    refine Finset.sum_nbij (fun u p=>if p.1=p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
    · intro u hu
      let t:ι × ι→ ℕ:=fun p=>if p.1=p.2 then u p.1 else 1
      have hprod_t:∏ p:ι × ι,t p= ∏ i:ι,u i:=by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro i _
        rw [Finset.prod_eq_single i]
        · simp [t]
        · intro j _ hji; simp [t,hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hrow_t:rowP t=u:=by
        funext i; dsimp only [rowP,t]
        rw [Finset.prod_eq_single i (fun j _ hji=>if_neg hji.symm) (fun h=>absurd (Finset.mem_univ i) h)]
        simp
      have hcol_t:colP t=u:=by
        funext j; dsimp only [colP,t]
        rw [Finset.prod_eq_single j (fun i _ hij=>if_neg hij) (fun h=>absurd (Finset.mem_univ j) h)]
        simp
      have ht_mem:t∈T_mat:=by
        rw [Finset.mem_filter]; refine ⟨Fintype.mem_piFinset.mpr fun p=>?_,?_,?_,?_⟩
        · dsimp only [t]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨hS_pos u hu p.1,
              (Nat.le_of_dvd (Finset.prod_pos fun i _=>hS_pos u hu i)
                (Finset.dvd_prod_of_mem u (Finset.mem_univ p.1))).trans (hS_le u hu)⟩
          · exact Finset.mem_Icc.mpr ⟨le_rfl,(Finset.prod_pos fun i _=>hS_pos u hu i).trans_le (hS_le u hu)⟩
        · rw [hprod_t]; exact hS_sqf u hu
        · rw [hprod_t]; exact hS_cop u hu
        · rw [hprod_t]; exact hS_le u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht_mem,
        by change rowP t∈S_base; rw [hrow_t]; exact hu,
        by change colP t∈S_base; rw [hcol_t]; exact hu⟩,
        fun p hp=>by dsimp only [t]; exact if_neg (Finset.mem_filter.mp hp).2⟩
    · intro u₁ _ u₂ _ heq
      funext i
      have h:=congrFun heq (i,i)
      simpa using h
    · intro t ht
      rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_filter] at ht
      obtain ⟨⟨_,hrowS,_⟩,hoff1⟩:=ht
      refine ⟨fun i=>t (i,i),?_,?_⟩
      · have hrow_eq:rowP t=fun i=>t (i,i):=by
          funext i; dsimp only [rowP]
          rw [Finset.prod_eq_single i]
          · intro j _ hji; exact hoff1 (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji.symm⟩)
          · intro h; exact absurd (Finset.mem_univ i) h
        exact Finset.mem_coe.mpr (hrow_eq ▸ hrowS)
      · funext p; by_cases h:p.1=p.2
        · cases p; dsimp only at h; subst h; simp
        · simp [h,hoff1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)]
    · intro u hu
      let t:ι × ι→ ℕ:=fun p=>if p.1=p.2 then u p.1 else 1
      have hrow_t:rowP t=u:=by
        funext i; dsimp only [rowP,t]
        rw [Finset.prod_eq_single i (fun j _ hji=>if_neg hji.symm) (fun h=>absurd (Finset.mem_univ i) h)]
        simp
      have hcol_t:colP t=u:=by
        funext j; dsimp only [colP,t]
        rw [Finset.prod_eq_single j (fun i _ hij=>if_neg hij) (fun h=>absurd (Finset.mem_univ j) h)]
        simp
      have hoff_prod:∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2=1:=by
        apply Finset.prod_eq_one; intro p hp
        have hne:p.1 ≠ p.2:=(Finset.mem_filter.mp hp).2
        simp [t,hne,hg1]
      have hdiag_prod:∏ i:ι,g_fn (t (i,i))=g_fn (∏ i:ι,u i):=by
        have:∀ i:ι,t (i,i)=u i:=fun i=>by simp [t]
        simp_rw [this]
        exact (mult_prod_of_squarefree Finset.univ u K g_fn hg1 hg_mul
          (fun i _=>hS_pos u hu i) (hS_sqf u hu) (hS_cop u hu)).symm
      rw [show (fun p:ι × ι=>if p.1=p.2 then u p.1 else 1)=t from rfl,
        hrow_t,hcol_t,hoff_prod,hdiag_prod]
      ring
  have hsplit_sum:∑ t∈A_all,
        (1 / (∏ i:ι,g_fn (t (i,i)))) *
          (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
          y (rowP t)*y (colP t) -
        ∑ u∈S_base,(y u)^2 / g_fn (∏ i,u i) =
      ∑ t∈A_off,
        (1 / (∏ i:ι,g_fn (t (i,i)))) *
          (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
          y (rowP t)*y (colP t):=by
    rw [← hdiag_eq]
    have hadd:=Finset.sum_filter_add_sum_filter_not A_all (fun t=>∀ p∈offDiag,t p=1)
      (fun t=>(1 / (∏ i:ι,g_fn (t (i,i)))) *
        (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
        y (rowP t)*y (colP t))
    linarith
  rw [hsplit_sum]
  let diagU:(ι × ι→ ℕ)→(ι→ ℕ):=fun t i=>t (i,i)
  let offS:(ι × ι→ ℕ)→(↥offDiag→ ℕ):=fun t p=>t p.1
  set OffDom:=(Fintype.piFinset (fun _:↥offDiag=>S_sqf)).filter (fun s=>¬ ∀ p:↥offDiag,s p=1)
  have hcard_off:offDiag.card=Fintype.card ι*(Fintype.card ι - 1):=by
    have hsplit:(Finset.univ:Finset (ι × ι)) =
        (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) ∪ offDiag:=by
      ext p; simp only [offDiag,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,true_iff]; exact em _
    have hdisj:Disjoint (Finset.univ.filter (fun p:ι × ι=>p.1=p.2)) offDiag:=by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [offDiag,Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hcard_all:(Finset.univ:Finset (ι × ι)).card=Fintype.card ι*Fintype.card ι:=by
      simp [Fintype.card_prod]
    have hcard_diag:(Finset.univ.filter (fun p:ι × ι=>p.1=p.2)).card=Fintype.card ι:=by
      rw [← Finset.card_univ (α:=ι)]
      symm
      refine Finset.card_nbij (fun i=>(i,i)) ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp; simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hp
        exact ⟨p.1,Finset.mem_coe.mpr (Finset.mem_univ _),Prod.ext rfl hp⟩
    have hsum:=congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj,hcard_all,hcard_diag] at hsum
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · rw [h0] at hsum ⊢; omega
    · have:Fintype.card ι*Fintype.card ι=Fintype.card ι+Fintype.card ι*(Fintype.card ι - 1):=by
        cases h:Fintype.card ι with
        | zero=>omega
        | succ k=>simp [Nat.mul_succ]; ring
      omega
  have h1:|∑ t∈A_off,(1 / (∏ i:ι,g_fn (t (i,i)))) *
        (∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2) *
        y (rowP t)*y (colP t)| ≤
      ∑ t∈A_off,(C_y^2*((Y (diagU t))^2 / g_fn (∏ i,diagU t i))) *
        (∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2):=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht=>?_)
    rw [Finset.mem_filter,Finset.mem_filter] at ht
    obtain ⟨⟨htT,hrowS,hcolS⟩,_⟩:=ht
    have ht_props:=(Finset.mem_filter.mp htT).2
    have ht_pos:∀ p:ι × ι,1≤ t p:=fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
    have hdiag_dvd_row:∀ i,diagU t i∣ rowP t i:=fun i =>
      Finset.dvd_prod_of_mem (fun j=>t (i,j)) (Finset.mem_univ i)
    have hdiag_dvd_col:∀ j,diagU t j∣ colP t j:=fun j =>
      Finset.dvd_prod_of_mem (fun i=>t (i,j)) (Finset.mem_univ j)
    have hdiagS:diagU t∈S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i=>⟨ht_pos (i,i),hdiag_dvd_row i⟩
    have hg_diag_pos:0< ∏ i:ι,g_fn (t (i,i)):=by
      rw [← mult_prod_of_squarefree Finset.univ (diagU t) K g_fn hg1 hg_mul
        (fun i _=>ht_pos (i,i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)]
      exact hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)
    have hg_diag_eq:∏ i:ι,g_fn (t (i,i))=g_fn (∏ i,diagU t i) :=
      (mult_prod_of_squarefree Finset.univ (diagU t) K g_fn hg1 hg_mul
        (fun i _=>ht_pos (i,i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).symm
    have hμ_abs:|∏ p∈offDiag,(ArithmeticFunction.moebius (t p):ℝ) / (g_fn (t p))^2| =
        ∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2:=by
      rw [Finset.abs_prod,Finset.univ_eq_attach,← Finset.prod_attach offDiag]
      apply Finset.prod_congr rfl; intro p _
      have hsqp:Squarefree (t p.1) :=
        ht_props.1.squarefree_of_dvd (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1))
      have hμ1:|(ArithmeticFunction.moebius (t p.1):ℝ)| = 1:=by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsqp]; push_cast; simp
      rw [abs_div,hμ1,abs_of_nonneg (sq_nonneg _)]
    have hy_row:|y (rowP t)| ≤ C_y*Y (diagU t) :=
      (hy_le (rowP t) hrowS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hrowS hdiag_dvd_row) hCy)
    have hy_col:|y (colP t)| ≤ C_y*Y (diagU t) :=
      (hy_le (colP t) hcolS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hcolS hdiag_dvd_col) hCy)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (one_div_pos.mpr hg_diag_pos),hμ_abs,hg_diag_eq]
    have hprod_nn:0≤ ∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2 :=
      Finset.prod_nonneg fun _ _=>by positivity
    have hprod_y:|y (rowP t)| * |y (colP t)| ≤ (C_y*Y (diagU t))^2:=by
      rw [sq]; exact mul_le_mul hy_row hy_col (abs_nonneg _) (mul_nonneg hCy (hY_nn _ hdiagS))
    calc (1 / g_fn (∏ i,diagU t i))*(∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2) *
          |y (rowP t)| * |y (colP t)|
        = (1 / g_fn (∏ i,diagU t i))*(∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2) *
          (|y (rowP t)| * |y (colP t)|):=by ring
      _≤(1 / g_fn (∏ i,diagU t i))*(∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2) *
          ((C_y*Y (diagU t))^2) :=
          mul_le_mul_of_nonneg_left hprod_y (mul_nonneg (one_div_nonneg.mpr
            (hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).le) hprod_nn)
      _=(C_y^2*((Y (diagU t))^2 / g_fn (∏ i,diagU t i))) *
          (∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2):=by ring
  have hinj:Set.InjOn (fun t:ι × ι→ ℕ=>(diagU t,offS t)) (A_off:Set _):=by
    intro t₁ _ t₂ _ heq
    have h1:=congrArg Prod.fst heq
    have h2:=congrArg Prod.snd heq
    funext p
    by_cases hp:p.1=p.2
    · cases p; dsimp only at hp; subst hp; exact congrFun h1 _
    · exact congrFun h2 ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have hmaps:∀ t∈A_off,(diagU t,offS t)∈S_base ×ˢ OffDom:=by
    intro t ht
    rw [Finset.mem_filter,Finset.mem_filter] at ht
    obtain ⟨⟨htT,hrowS,_⟩,hnot1⟩:=ht
    have ht_props:=(Finset.mem_filter.mp htT).2
    have ht_pos:∀ p:ι × ι,1≤ t p:=fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
    have ht_le:∀ p:ι × ι,t p≤ R:=fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).2
    have hdiagS:diagU t∈S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i=>⟨ht_pos (i,i),Finset.dvd_prod_of_mem (fun j=>t (i,j)) (Finset.mem_univ i)⟩
    refine Finset.mem_product.mpr ⟨hdiagS,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p=>?_,?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos p.1,ht_le p.1⟩,
        ht_props.1.squarefree_of_dvd (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1)),
        ht_props.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1))⟩
    · intro hall; exact hnot1 fun p hp=>hall ⟨p,hp⟩
  have h2:∑ t∈A_off,(C_y^2*((Y (diagU t))^2 / g_fn (∏ i,diagU t i))) *
        (∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2) ≤
      ∑ us∈S_base ×ˢ OffDom,(C_y^2*((Y us.1)^2 / g_fn (∏ i,us.1 i))) *
        (∏ p:↥offDiag,(1:ℝ) / (g_fn (us.2 p))^2):=by
    have himg:∑ t∈A_off,(C_y^2*((Y (diagU t))^2 / g_fn (∏ i,diagU t i))) *
          (∏ p:↥offDiag,(1:ℝ) / (g_fn (offS t p))^2) =
        ∑ us∈A_off.image (fun t=>(diagU t,offS t)),
          (C_y^2*((Y us.1)^2 / g_fn (∏ i,us.1 i))) *
            (∏ p:↥offDiag,(1:ℝ) / (g_fn (us.2 p))^2) :=
      (Finset.sum_image (f:=fun us:(ι→ ℕ) × (↥offDiag→ ℕ) =>
        (C_y^2*((Y us.1)^2 / g_fn (∏ i,us.1 i))) *
          (∏ p:↥offDiag,(1:ℝ) / (g_fn (us.2 p))^2)) hinj).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun us hus _=>?_
    have huS:=(Finset.mem_product.mp hus).1
    have hg_pos_u:0< g_fn (∏ i,us.1 i):=hg_pos _ (hS_sqf _ huS) (hS_cop _ huS)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hg_pos_u.le))
      (Finset.prod_nonneg fun _ _=>by positivity)
  have h1_mem_sqf:1∈S_sqf :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hR1⟩,squarefree_one,Nat.coprime_one_left K⟩
  have hoff_sum:∑ s∈OffDom,∏ p:↥offDiag,(1:ℝ) / (g_fn (s p))^2 =
      (∑ n∈S_sqf,(1:ℝ) / (g_fn n)^2)^(Fintype.card ι*(Fintype.card ι - 1)) - 1:=by
    set AllOff:=Fintype.piFinset (fun _:↥offDiag=>S_sqf)
    have hones:(fun _:↥offDiag=>(1:ℕ))∈AllOff:=Fintype.mem_piFinset.mpr fun _=>h1_mem_sqf
    have hOff_eq:OffDom=AllOff.erase (fun _=>1):=by
      ext s; simp only [OffDom,Finset.mem_filter,Finset.mem_erase,ne_eq,funext_iff]
      tauto
    rw [hOff_eq]
    have hadd:=Finset.add_sum_erase AllOff (fun s=>∏ p:↥offDiag,(1:ℝ) / (g_fn (s p))^2) hones
    have hone_val:∏ _p:↥offDiag,(1:ℝ) / (g_fn 1)^2=1:=by simp [hg1]
    have hall_val:∑ s∈AllOff,∏ p:↥offDiag,(1:ℝ) / (g_fn (s p))^2 =
        (∑ n∈S_sqf,(1:ℝ) / (g_fn n)^2)^(Fintype.card ι*(Fintype.card ι - 1)):=by
      rw [← Finset.prod_univ_sum (t:=fun _:↥offDiag=>S_sqf) (f:=fun _ n=>(1:ℝ) / (g_fn n)^2),
        Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard_off]
    linarith
  have hprod_sum:∑ us∈S_base ×ˢ OffDom,(C_y^2*((Y us.1)^2 / g_fn (∏ i,us.1 i))) *
        (∏ p:↥offDiag,(1:ℝ) / (g_fn (us.2 p))^2) =
      C_y^2*((∑ n∈S_sqf,(1:ℝ) / (g_fn n)^2)^(Fintype.card ι*(Fintype.card ι - 1)) - 1) *
        ∑ u∈S_base,(Y u)^2 / g_fn (∏ i,u i):=by
    rw [Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,hoff_sum,← Finset.mul_sum]
    ring
  exact (h1.trans h2).trans_eq hprod_sum
lemma mobius_inversion_tuple {ι:Type*} [Fintype ι] [DecidableEq ι]
  {K:ℕ} (S_base:Finset (ι→ ℕ))
  (hS_pos:∀ d∈S_base,∀ i,1≤ d i)
  (hS_sqf:∀ d∈S_base,Squarefree (∏ i,d i))
  (hS_cop:∀ d∈S_base,Nat.Coprime (∏ i,d i) K)
  (hS_down:∀ v∈S_base,∀ d:ι→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈S_base)
  (f g_fn:ℕ→ ℝ)
  (hf_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< f n)
  (hg_pos:∀ n,Squarefree n→ Nat.Coprime n K→0< g_fn n)
  (y:(ι→ ℕ)→ ℝ) :
  let lam:(ι→ ℕ)→ ℝ:=fun d =>
    (ArithmeticFunction.moebius (∏ i,d i):ℝ)*f (∏ i,d i) *
      ∑ w∈S_base.filter (fun w=>∀ i,d i∣ w i),y w / g_fn (∏ i,w i)
  ∀ v∈S_base,
    (ArithmeticFunction.moebius (∏ i,v i):ℝ)*g_fn (∏ i,v i) *
      ∑ d∈S_base.filter (fun d=>∀ i,v i∣ d i),lam d / f (∏ i,d i)=y v:=by
 intro lam v hv
 have h1:∑ d∈S_base.filter (fun d=>∀ i,v i∣ d i),lam d / f (∏ i,d i) =
    ∑ w∈S_base.filter (fun w=>∀ i,v i∣ w i),
      (y w / g_fn (∏ i,w i)) *
        ∑ d∈S_base.filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ w i)),
         (ArithmeticFunction.moebius (∏ i,d i):ℝ):=by
  have hstep:∀ d∈S_base.filter (fun d=>∀ i,v i∣ d i),
      lam d / f (∏ i,d i) =
        ∑ w∈S_base.filter (fun w=>∀ i,v i∣ w i),
         if (∀ i,d i∣ w i) then (y w / g_fn (∏ i,w i))*(ArithmeticFunction.moebius (∏ i,d i):ℝ) else 0:=by
    intro d hd
    have hdS:d∈S_base:=(Finset.mem_filter.mp hd).1
    have hvd:∀ i,v i∣ d i:=(Finset.mem_filter.mp hd).2
    have hfd_ne:f (∏ i,d i) ≠ 0:=(hf_pos _ (hS_sqf d hdS) (hS_cop d hdS)).ne'
    have hcancel:lam d / f (∏ i,d i) =
        (ArithmeticFunction.moebius (∏ i,d i):ℝ) *
         ∑ w∈S_base.filter (fun w=>∀ i,d i∣ w i),y w / g_fn (∏ i,w i):=by
      dsimp only [lam]; field_simp [hfd_ne]
    rw [hcancel,Finset.mul_sum,← Finset.sum_filter]
    have hflt:(S_base.filter (fun w=>∀ i,v i∣ w i)).filter (fun w=>∀ i,d i∣ w i) =
        S_base.filter (fun w=>∀ i,d i∣ w i):=by
      ext w; simp only [Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,fun i=>(hvd i).trans (h.2 i)⟩,h.2⟩⟩
    rw [hflt]
    apply Finset.sum_congr rfl; intro w _; ring
  rw [Finset.sum_congr rfl hstep,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.mul_sum,← Finset.sum_filter,Finset.filter_filter]
 have hinner:∀ w∈S_base.filter (fun w=>∀ i,v i∣ w i),
    ∑ d∈S_base.filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ w i)),
      (ArithmeticFunction.moebius (∏ i,d i):ℝ) =
    if w=v then (ArithmeticFunction.moebius (∏ i,v i):ℝ) else 0:=by
  intro w hw
  have hwS:w∈S_base:=(Finset.mem_filter.mp hw).1
  have hvw:∀ i,v i∣ w i:=(Finset.mem_filter.mp hw).2
  let Tdiv:Finset (ι→ ℕ):=Fintype.piFinset (fun i:ι=>(w i / v i).divisors)
  have hbij:∑ d∈S_base.filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ w i)),
        (ArithmeticFunction.moebius (∏ i,d i):ℝ) =
      ∑ t∈Tdiv,(ArithmeticFunction.moebius (∏ i,v i):ℝ) *
        ∏ i:ι,(ArithmeticFunction.moebius (t i):ℝ):=by
    symm
    refine Finset.sum_nbij (fun t i=>v i*t i) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      have ht_dvd:∀ i,t i∣ w i / v i:=fun i=>Nat.dvd_of_mem_divisors (ht i)
      have hvt_dvd:∀ i,v i*t i∣ w i:=fun i=>by
        rw [← Nat.mul_div_cancel' (hvw i)]; exact Nat.mul_dvd_mul_left (v i) (ht_dvd i)
      have hvt_pos:∀ i,1≤ v i*t i:=fun i =>
        Nat.mul_pos (hS_pos v hv i) (Nat.pos_of_mem_divisors (ht i))
      exact Finset.mem_filter.mpr ⟨hS_down w hwS _ fun i=>⟨hvt_pos i,hvt_dvd i⟩,
        fun i=>dvd_mul_right (v i) (t i),hvt_dvd⟩
    · intro t₁ _ t₂ _ heq
      funext i
      exact Nat.eq_of_mul_eq_mul_left (hS_pos v hv i) (congrFun heq i)
    · intro d hd
      rw [Finset.mem_coe,Finset.mem_filter] at hd
      refine ⟨fun i=>d i / v i,Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i=>?_),?_⟩
      · rw [Nat.mem_divisors]
        have hdiv_pos:w i / v i ≠ 0:=(Nat.div_pos (Nat.le_of_dvd (hS_pos w hwS i) (hvw i)) (hS_pos v hv i)).ne'
        refine ⟨?_,hdiv_pos⟩
        obtain ⟨k,hk⟩:=hd.2.2 i
        have h1:v i*(d i / v i)*k=v i*(w i / v i):=by
         rw [Nat.mul_div_cancel' (hd.2.1 i),← hk,Nat.mul_div_cancel' (hvw i)]
        exact ⟨k,Nat.eq_of_mul_eq_mul_left (hS_pos v hv i) (by linarith)⟩
      · funext i; exact Nat.mul_div_cancel' (hd.2.1 i)
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      have hvt_dvd:∀ i,v i*t i∣ w i:=fun i=>by
        rw [← Nat.mul_div_cancel' (hvw i)]; exact Nat.mul_dvd_mul_left (v i) (Nat.dvd_of_mem_divisors (ht i))
      have hsq_vt:Squarefree (∏ i,(v i*t i)) :=
        (hS_sqf w hwS).squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hvt_dvd i)
      rw [Finset.prod_mul_distrib] at hsq_vt ⊢
      have hcop_vt:=(Nat.squarefree_mul_iff.mp hsq_vt).1
      have hsq_t:=(Nat.squarefree_mul_iff.mp hsq_vt).2.2
      rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
         ArithmeticFunction.isMultiplicative_moebius hcop_vt,
        moebius_prod_of_squarefree Finset.univ t (fun i _=>Nat.pos_of_mem_divisors (ht i)) hsq_t]
      push_cast; rfl
  rw [hbij,← Finset.mul_sum,
    ← Finset.prod_univ_sum (t:=fun i:ι=>(w i / v i).divisors) (f:=fun _ d=>(ArithmeticFunction.moebius d:ℝ))]
  have hprod_eval:(∏ i:ι,∑ d∈(w i / v i).divisors,(ArithmeticFunction.moebius d:ℝ)) =
      if w=v then 1 else 0:=by
    have hstep:∀ i:ι,∑ d∈(w i / v i).divisors,(ArithmeticFunction.moebius d:ℝ) =
        if w i / v i=1 then 1 else 0:=fun i =>
      sum_moebius_divisors_eq (Nat.div_pos (Nat.le_of_dvd (hS_pos w hwS i) (hvw i)) (hS_pos v hv i))
    rw [Finset.prod_congr rfl (fun i _=>hstep i)]
    by_cases hwv:w=v
    · subst hwv; rw [if_pos rfl]
      apply Finset.prod_eq_one; intro i _
      rw [Nat.div_self (hS_pos w hwS i),if_pos rfl]
    · rw [if_neg hwv]
      have hex:∃ i,w i ≠ v i:=by
        by_contra hall; push Not at hall; exact hwv (funext hall)
      obtain ⟨i,hi⟩:=hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_neg]; intro h1
      have:w i=v i:=by rw [← Nat.mul_div_cancel' (hvw i),h1,mul_one]
      exact hi this
  rw [hprod_eval]; split_ifs <;> ring
 rw [h1,Finset.sum_congr rfl (fun w hw=>by rw [hinner w hw])]
 have hsum_v:(∑ w∈S_base.filter (fun w=>∀ i,v i∣ w i),
      (y w / g_fn (∏ i,w i))*if w=v then (ArithmeticFunction.moebius (∏ i,v i):ℝ) else 0) =
    (y v / g_fn (∏ i,v i))*(ArithmeticFunction.moebius (∏ i,v i):ℝ):=by
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hwv; simp [hwv]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨hv,fun _=>dvd_refl _⟩) h
 rw [hsum_v]
 have hgv_ne:g_fn (∏ i,v i) ≠ 0:=(hg_pos _ (hS_sqf v hv) (hS_cop v hv)).ne'
 have hμ_sq:(ArithmeticFunction.moebius (∏ i,v i):ℝ)^2=1 :=
  moebius_sq_of_squarefree (hS_sqf v hv)
 have halg:(ArithmeticFunction.moebius (∏ i,v i):ℝ)*g_fn (∏ i,v i) *
      ((y v / g_fn (∏ i,v i))*(ArithmeticFunction.moebius (∏ i,v i):ℝ)) =
    ((ArithmeticFunction.moebius (∏ i,v i):ℝ)^2)*y v:=by
  field_simp [hgv_ne]
 rw [halg,hμ_sq,one_mul]
def D_set (r K R:ℕ):Finset (Fin r→ ℕ) :=
 (Fintype.piFinset (fun _:Fin r=>Finset.Icc 1 R)).filter
  (fun d=>Squarefree (∏ i,d i)∧ Nat.Coprime (∏ i,d i) K∧ ∏ i,d i≤ R)
def D0_set {r:ℕ} (K R:ℕ) (i₀:Fin r):Finset ({i:Fin r // i ≠ i₀}→ ℕ) :=
 (Fintype.piFinset (fun _:{i:Fin r // i ≠ i₀}=>Finset.Icc 1 R)).filter
  (fun v=>Squarefree (∏ i,v i)∧ Nat.Coprime (∏ i,v i) K∧ ∏ i,v i≤ R)
def embedTuple {r:ℕ} (i₀:Fin r) (v:{i:Fin r // i ≠ i₀}→ ℕ) (w0:ℕ):Fin r→ ℕ :=
 fun i=>if h:i=i₀ then w0 else v ⟨i,h⟩
lemma prod_embedTuple {r:ℕ} (i₀:Fin r) (v:{i:Fin r // i ≠ i₀}→ ℕ) (w0:ℕ) :
   ∏ i:Fin r,embedTuple i₀ v w0 i=w0* ∏ i:{i:Fin r // i ≠ i₀},v i:=by
 rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
 simp only [embedTuple,↓reduceDIte]
 congr 1
 symm
 refine Finset.prod_nbij (fun i:{i:Fin r // i ≠ i₀}=>i.1) ?_ ?_ ?_ ?_
 · intro i _; exact Finset.mem_erase.mpr ⟨i.2,Finset.mem_univ i.1⟩
 · intro i₁ _ i₂ _ h; exact Subtype.ext h
 · intro i hi
   rw [Finset.mem_coe,Finset.mem_erase] at hi
   exact ⟨⟨i,hi.1⟩,Finset.mem_coe.mpr (Finset.mem_univ _),rfl⟩
 · intro i _; simp [i.2]
private lemma sum_div_totient_moebius {n:ℕ} (hsq:Squarefree n) :
  ∑ d∈n.divisors,(ArithmeticFunction.moebius d:ℝ)*((d:ℝ) / (d.totient:ℝ)) =
   (ArithmeticFunction.moebius n:ℝ) / (n.totient:ℝ):=by
 rw [divisors_eq_powerset_image hsq,
  Finset.sum_image (prod_inj_on_powerset_primes fun p hp=>Nat.prime_of_mem_primeFactors hp)]
 have hterm:∀ s∈n.primeFactors.powerset,
   (ArithmeticFunction.moebius (∏ p∈s,p):ℝ)*(((∏ p∈s,p:ℕ):ℝ) / ((∏ p∈s,p).totient:ℝ)) =
    ∏ p∈s,(-(p:ℝ) / ((p:ℝ) - 1)):=by
  intro s hs
  rw [Finset.mem_powerset] at hs
  have hP:∀ p∈s,p.Prime:=fun p hp=>Nat.prime_of_mem_primeFactors (hs hp)
  have hsq_s:Squarefree (∏ p∈s,p):=by
   rw [squarefree_prod_iff s (fun p=>p) (fun p hp=>(hP p hp).pos)]
   exact ⟨fun p hp=>(hP p hp).squarefree,fun p hp q hq hpq=>(Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq⟩
  rw [moebius_prod_of_squarefree s (fun p=>p) (fun p hp=>(hP p hp).pos) hsq_s,
   totient_prod_of_squarefree s (fun p=>p) (fun p hp=>(hP p hp).pos) hsq_s]
  push_cast
  rw [← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p hp
  have hpp:=hP p hp
  rw [ArithmeticFunction.moebius_apply_prime hpp,Nat.totient_prime hpp,
   Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
  push_cast; ring
 rw [Finset.sum_congr rfl hterm,← Finset.prod_one_add]
 have hμn:(ArithmeticFunction.moebius n:ℝ)= ∏ p∈n.primeFactors,(-1:ℝ):=by
  conv_lhs=>rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hsqp:Squarefree (∏ p∈n.primeFactors,p):=by rwa [Nat.prod_primeFactors_of_squarefree hsq]
  rw [moebius_prod_of_squarefree _ (fun p=>p) (fun p hp=>(Nat.prime_of_mem_primeFactors hp).pos) hsqp]
  push_cast
  apply Finset.prod_congr rfl; intro p hp
  rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]; push_cast; rfl
 have htotn:(n.totient:ℝ)= ∏ p∈n.primeFactors,((p:ℝ) - 1):=by
  rw [totient_eq_prod_primeFactors_of_squarefree hsq,Nat.cast_prod]
  apply Finset.prod_congr rfl; intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
 rw [hμn,htotn,← Finset.prod_div_distrib]
 apply Finset.prod_congr rfl; intro p hp
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
 field_simp [show (p:ℝ) - 1 ≠ 0 by linarith]
 ring
lemma z_wt_approx_Z_wt {r K D₀ R:ℕ} (hD:4≤ D₀) (hR1:1≤ R)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (i₀:Fin r) (y:(Fin r→ ℕ)→ ℝ)
    (hy_nn:∀ w∈D_set r K R,0≤ y w)
    (hy_anti:∀ u∈D_set r K R,∀ w∈D_set r K R,(∀ i,u i∣ w i)→ y w≤ y u) :
    let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
      (ArithmeticFunction.moebius (∏ i,d i):ℝ)*((∏ i,d i:ℕ):ℝ) *
        ∑ w∈(D_set r K R).filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)
    let z:({i:Fin r // i ≠ i₀}→ ℕ)→ ℝ:=fun v =>
      (ArithmeticFunction.moebius (∏ i,v i):ℝ)*(phi2 (∏ i,v i):ℝ) *
        ∑ d∈(D0_set K R i₀).filter (fun d=>∀ i,v i∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i,d i).totient:ℝ)
    let Z:({i:Fin r // i ≠ i₀}→ ℕ)→ ℝ:=fun v =>
      ∑ w0∈(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D_set r K R),
        y (embedTuple i₀ v w0) / (w0.totient:ℝ)
    ∀ v∈D0_set K R i₀,
      |z v - Z v| ≤ (2 / (D₀:ℝ)+(Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) - 1))*Z v:=by
  intro lam z Z v hv
  let ι₀:={i:Fin r // i ≠ i₀}
  have hv_props:=(Finset.mem_filter.mp hv).2
  have hv_pos:∀ i:ι₀,1≤ v i:=fun i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hcard_ι₀:Fintype.card ι₀=r - 1:=by
    have h1:Fintype.card {i:Fin r // i ≠ i₀}=(Finset.univ.erase i₀).card:=by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun:=fun x=>⟨x.1,Finset.mem_erase.mpr ⟨x.2,Finset.mem_univ _⟩⟩
        invFun:=fun x=>⟨x.1,(Finset.mem_erase.mp x.2).1⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
      }
    rw [h1,Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin]
  have hS_down0:∀ w∈D0_set K R i₀,∀ d:ι₀→ ℕ,(∀ i,1≤ d i∧ d i∣ w i)→ d∈D0_set K R i₀:=by
    intro w hw d hd
    have hw_p:=(Finset.mem_filter.mp hw).2
    have hwdvd:(∏ i,d i)∣(∏ i,w i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>(hd i).2
    have hw_pos:0< ∏ i,w i:=Finset.prod_pos fun i _ =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) i)).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1,(Nat.le_of_dvd (Finset.prod_pos fun j _=>(hd j).1)
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hw_pos hwdvd).trans hw_p.2.2)⟩,
      hw_p.1.squarefree_of_dvd hwdvd,hw_p.2.1.coprime_dvd_left hwdvd,(Nat.le_of_dvd hw_pos hwdvd).trans hw_p.2.2⟩
  have hzv_exact:z v =
      ((phi2 (∏ i,v i):ℝ)*((∏ i,v i:ℕ):ℝ) / (((∏ i,v i).totient:ℝ)^2)) *
        ∑ u∈(D0_set K R i₀).filter (fun u=>∀ i,v i∣ u i),
          ((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
            (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u:=by
    have hstep1:∑ d∈(D0_set K R i₀).filter (fun d=>∀ i,v i∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i,d i).totient:ℝ) =
        ∑ u∈(D0_set K R i₀).filter (fun u=>∀ i,v i∣ u i),
          (Z u / ((∏ i,u i).totient:ℝ)) *
            ∑ d∈(D0_set K R i₀).filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ u i)),
              (ArithmeticFunction.moebius (∏ i,d i):ℝ) *
                (((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ)):=by
      have hlam_d:∀ d∈(D0_set K R i₀).filter (fun d=>∀ i,v i∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i,d i).totient:ℝ) =
            ∑ u∈(D0_set K R i₀).filter (fun u=>∀ i,v i∣ u i),
              if (∀ i,d i∣ u i) then
                (Z u / ((∏ i,u i).totient:ℝ)) *
                  ((ArithmeticFunction.moebius (∏ i,d i):ℝ) *
                    (((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ)))
              else 0:=by
        intro d hd
        have hd0:=(Finset.mem_filter.mp hd).1
        have hvd:=(Finset.mem_filter.mp hd).2
        dsimp only [lam]
        rw [prod_embedTuple,one_mul]
        have hsum_w:∑ w∈(D_set r K R).filter (fun w=>∀ i,embedTuple i₀ d 1 i∣ w i),
              y w / ((∏ i,w i).totient:ℝ) =
            ∑ u∈(D0_set K R i₀).filter (fun u=>∀ i,d i∣ u i),
              Z u / ((∏ i,u i).totient:ℝ):=by
          have hsig:∑ u∈(D0_set K R i₀).filter (fun u=>∀ i,d i∣ u i),
                Z u / ((∏ i,u i).totient:ℝ) =
              ∑ uw∈((D0_set K R i₀).filter (fun u=>∀ i,d i∣ u i)).sigma
                (fun u=>(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ u w0∈D_set r K R)),
                y (embedTuple i₀ uw.1 uw.2) / ((∏ i,embedTuple i₀ uw.1 uw.2 i).totient:ℝ):=by
            rw [Finset.sum_sigma]
            apply Finset.sum_congr rfl; intro u hu
            dsimp only [Z]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro w0 hw0
            have hmemD:=(Finset.mem_filter.mp hw0).2
            have hsqD:=(Finset.mem_filter.mp hmemD).2.1
            rw [prod_embedTuple] at hsqD ⊢
            rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsqD).1]
            push_cast; ring
          rw [hsig]
          symm
          refine Finset.sum_nbij (fun uw=>embedTuple i₀ uw.1 uw.2) ?_ ?_ ?_ ?_
          · intro uw huw
            simp only [Finset.mem_sigma,Finset.mem_filter] at huw
            refine Finset.mem_filter.mpr ⟨huw.2.2,fun i=>?_⟩
            dsimp only [embedTuple]
            by_cases h:i=i₀
            · simp [h]
            · simp only [h,↓reduceDIte]; exact huw.1.2 ⟨i,h⟩
          · intro x _ y' _ heq
            have h1:x.1=y'.1:=by
              funext i; have h:=congrFun heq i.1; simpa [embedTuple,i.2] using h
            have h2:x.2=y'.2:=by
              have h:=congrFun heq i₀; simpa [embedTuple] using h
            exact Sigma.ext h1 (heq_of_eq h2)
          · intro w hw
            rw [Finset.mem_coe,Finset.mem_filter] at hw
            let u:ι₀→ ℕ:=fun i=>w i.1
            have huw:embedTuple i₀ u (w i₀)=w:=by
              funext i; dsimp only [embedTuple,u]; split_ifs with h; exact h ▸ rfl; rfl
            have hw_p:=(Finset.mem_filter.mp hw.1).2
            have hprod_w:w i₀* ∏ i:ι₀,u i= ∏ i:Fin r,w i:=by
              rw [← prod_embedTuple i₀ u (w i₀),huw]
            have hw0_pos:1≤ w i₀:=(Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i₀)).1
            have hw0_le:w i₀≤ R:=(Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i₀)).2
            have hu_mem:u∈D0_set K R i₀:=by
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i.1,?_,?_,?_⟩
              · exact hw_p.1.squarefree_of_dvd ⟨w i₀,by linarith [hprod_w]⟩
              · exact hw_p.2.1.coprime_dvd_left ⟨w i₀,by linarith [hprod_w]⟩
              · exact (Nat.le_mul_of_pos_left _ hw0_pos).trans (hprod_w.le.trans hw_p.2.2)
            refine ⟨⟨u,w i₀⟩,Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hu_mem,fun i=>?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw0_pos,hw0_le⟩,huw.symm ▸ hw.1⟩⟩),huw⟩
            have:=hw.2 i.1; simpa [embedTuple,i.2,u] using this
          · intro _ _; rfl
        rw [hsum_w,← Finset.sum_filter,Finset.filter_filter]
        have hflt:(D0_set K R i₀).filter (fun u=>(∀ i,v i∣ u i)∧(∀ i,d i∣ u i)) =
            (D0_set K R i₀).filter (fun u=>∀ i,d i∣ u i):=by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,fun i=>(hvd i).trans (h.2 i),h.2⟩⟩
        rw [hflt,mul_div_right_comm,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [Finset.sum_congr rfl hlam_d,Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum,← Finset.sum_filter,Finset.filter_filter]
    have hinner:∀ u∈(D0_set K R i₀).filter (fun u=>∀ i,v i∣ u i),
        ∑ d∈(D0_set K R i₀).filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ u i)),
          (ArithmeticFunction.moebius (∏ i,d i):ℝ) *
            (((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ)) =
        (ArithmeticFunction.moebius (∏ i,v i):ℝ) *
          (((∏ i,v i:ℕ):ℝ) / ((∏ i,v i).totient:ℝ)) *
          ((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
            ((∏ i,(u i / v i)).totient:ℝ)):=by
      intro u hu
      have hu0:=(Finset.mem_filter.mp hu).1
      have hvu:=(Finset.mem_filter.mp hu).2
      have hu_sq:=(Finset.mem_filter.mp hu0).2.1
      have hu_pos:∀ i:ι₀,1≤ u i:=fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      let q:ι₀→ ℕ:=fun i=>u i / v i
      have hq_mul:∀ i,v i*q i=u i:=fun i=>Nat.mul_div_cancel' (hvu i)
      have hprod_u:(∏ i,v i)*(∏ i,q i)= ∏ i,u i:=by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _=>hq_mul i
      have hsq_vq:Squarefree ((∏ i,v i)*(∏ i,q i)):=hprod_u.symm ▸ hu_sq
      have hcop_vq:=(Nat.squarefree_mul_iff.mp hsq_vq).1
      have hsq_q:=(Nat.squarefree_mul_iff.mp hsq_vq).2.2
      have hbij:∑ d∈(D0_set K R i₀).filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ u i)),
            (ArithmeticFunction.moebius (∏ i,d i):ℝ) *
              (((∏ i,d i:ℕ):ℝ) / ((∏ i,d i).totient:ℝ)) =
          ∑ t∈(∏ i,q i).divisors,
            ((ArithmeticFunction.moebius (∏ i,v i):ℝ) *
              (((∏ i,v i:ℕ):ℝ) / ((∏ i,v i).totient:ℝ))) *
            ((ArithmeticFunction.moebius t:ℝ)*((t:ℝ) / (t.totient:ℝ))):=by
        refine Finset.sum_nbij (fun d=>∏ i,(d i / v i)) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          refine Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _=>?_,hsq_q.ne_zero⟩
          obtain ⟨k,hk⟩:=hd.2.2 i
          exact ⟨k,Nat.eq_of_mul_eq_mul_left (hv_pos i) (by rw [← mul_assoc,Nat.mul_div_cancel' (hd.2.1 i),← hk,hq_mul i])⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_coe,Finset.mem_filter] at hd₁ hd₂
          dsimp only at heq
          have hpair_q:=(squarefree_prod_iff Finset.univ q (fun i _=>Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          funext i
          have hdvd1:∀ j,(d₁ j / v j)∣ q j:=fun j=>by
            obtain ⟨k,hk⟩:=hd₁.2.2 j
            exact ⟨k,Nat.eq_of_mul_eq_mul_left (hv_pos j) (by rw [← mul_assoc,Nat.mul_div_cancel' (hd₁.2.1 j),← hk,hq_mul j])⟩
          have hdvd2:∀ j,(d₂ j / v j)∣ q j:=fun j=>by
            obtain ⟨k,hk⟩:=hd₂.2.2 j
            exact ⟨k,Nat.eq_of_mul_eq_mul_left (hv_pos j) (by rw [← mul_assoc,Nat.mul_div_cancel' (hd₂.2.1 j),← hk,hq_mul j])⟩
          have hgcd1:Nat.gcd (∏ j,(d₁ j / v j)) (q i)=d₁ i / v i:=by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hcop_rest:Nat.Coprime (∏ j∈Finset.univ.erase i,(d₁ j / v j)) (q i) :=
              Nat.coprime_prod_left_iff.mpr fun j hj =>
                (hpair_q.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hdvd1 j)
            rw [mul_comm,hcop_rest.gcd_mul_left_cancel,Nat.gcd_eq_left (hdvd1 i)]
          have hgcd2:Nat.gcd (∏ j,(d₂ j / v j)) (q i)=d₂ i / v i:=by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hcop_rest:Nat.Coprime (∏ j∈Finset.univ.erase i,(d₂ j / v j)) (q i) :=
              Nat.coprime_prod_left_iff.mpr fun j hj =>
                (hpair_q.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hdvd2 j)
            rw [mul_comm,hcop_rest.gcd_mul_left_cancel,Nat.gcd_eq_left (hdvd2 i)]
          have hqeq:d₁ i / v i=d₂ i / v i:=by rw [← hgcd1,heq,hgcd2]
          rw [← Nat.mul_div_cancel' (hd₁.2.1 i),hqeq,Nat.mul_div_cancel' (hd₂.2.1 i)]
        · intro t ht
          rw [Finset.mem_coe,Nat.mem_divisors] at ht
          let d:ι₀→ ℕ:=fun i=>v i*Nat.gcd t (q i)
          have hgcd_pos:∀ i,1≤ Nat.gcd t (q i):=fun i =>
            Nat.gcd_pos_of_pos_right t (Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))
          have hd_dvd_u:∀ i,d i∣ u i:=fun i=>by
            dsimp only [d]; rw [← hq_mul i]; exact Nat.mul_dvd_mul_left (v i) (Nat.gcd_dvd_right t (q i))
          have hd_mem:d∈(D0_set K R i₀).filter (fun d=>(∀ i,v i∣ d i)∧(∀ i,d i∣ u i)) :=
            Finset.mem_filter.mpr ⟨hS_down0 u hu0 d fun i=>⟨Nat.mul_pos (hv_pos i) (hgcd_pos i),hd_dvd_u i⟩,
              fun i=>dvd_mul_right (v i) _,hd_dvd_u⟩
          refine ⟨d,Finset.mem_coe.mpr hd_mem,?_⟩
          have hdiv_eq:∀ i,d i / v i=Nat.gcd t (q i):=fun i =>
            Nat.mul_div_cancel_left _ (hv_pos i)
          simp_rw [hdiv_eq]
          have hpair_q:=(squarefree_prod_iff Finset.univ q (fun i _=>Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          have hprod_gcd:∀ s:Finset ι₀,∏ i∈s,Nat.gcd t (q i)=Nat.gcd t (∏ i∈s,q i):=by
            intro s
            induction s using Finset.induction_on with
            | empty=>simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha,Finset.prod_insert ha,ih]
              have hcop_as:Nat.Coprime (q a) (∏ i∈s,q i) :=
                Nat.coprime_prod_right_iff.mpr fun i hi =>
                  hpair_q.2 a (Finset.mem_univ _) i (Finset.mem_univ _) (fun h=>ha (h ▸ hi))
              exact (hcop_as.gcd_mul t).symm
          rw [hprod_gcd Finset.univ,Nat.gcd_eq_left ht.1]
        · intro d hd
          rw [Finset.mem_filter] at hd
          have hprod_d:∏ i,d i=(∏ i,v i)*(∏ i,(d i / v i)):=by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _=>(Nat.mul_div_cancel' (hd.2.1 i)).symm
          have hsq_d:Squarefree ((∏ i,v i)*(∏ i,(d i / v i))) :=
            hprod_d ▸ (Finset.mem_filter.mp hd.1).2.1
          have hcop_d:=(Nat.squarefree_mul_iff.mp hsq_d).1
          rw [hprod_d,
            ArithmeticFunction.IsMultiplicative.map_mul_of_coprime ArithmeticFunction.isMultiplicative_moebius hcop_d,
            Nat.totient_mul hcop_d]
          push_cast; ring
      rw [hbij,← Finset.mul_sum,sum_div_totient_moebius hsq_q]
    dsimp only [z]
    rw [hstep1,Finset.sum_congr rfl (fun u hu=>by rw [hinner u hu]),Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hu0:=(Finset.mem_filter.mp hu).1
    have hvu:=(Finset.mem_filter.mp hu).2
    have hprod_u:(∏ i,v i)*(∏ i,(u i / v i))= ∏ i,u i:=by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _=>Nat.mul_div_cancel' (hvu i)
    have hsq_u:=(Finset.mem_filter.mp hu0).2.1
    have hcop_vu:Nat.Coprime (∏ i,v i) (∏ i,(u i / v i)):=by
      rw [← hprod_u,Nat.squarefree_mul_iff] at hsq_u; exact hsq_u.1
    have htot_u:(∏ i,u i).totient=(∏ i,v i).totient*(∏ i,(u i / v i)).totient:=by
      rw [← hprod_u,Nat.totient_mul hcop_vu]
    have hμ_sq:(ArithmeticFunction.moebius (∏ i,v i):ℝ)^2=1 :=
      moebius_sq_of_squarefree hv_props.1
    rw [htot_u,Nat.cast_mul]
    have htotv_ne:((∏ i,v i).totient:ℝ) ≠ 0:=by
      exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun i _=>hv_pos i)).ne'
    have htotq_ne:((∏ i,(u i / v i)).totient:ℝ) ≠ 0:=by
      have hu_pos:∀ i:ι₀,1≤ u i:=fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun i _ =>
        Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).ne'
    calc (ArithmeticFunction.moebius (∏ i,v i):ℝ)*(phi2 (∏ i,v i):ℝ) *
          (Z u / (((∏ i,v i).totient:ℝ)*((∏ i,(u i / v i)).totient:ℝ)) *
            ((ArithmeticFunction.moebius (∏ i,v i):ℝ) *
              (((∏ i,v i:ℕ):ℝ) / ((∏ i,v i).totient:ℝ)) *
              ((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
                ((∏ i,(u i / v i)).totient:ℝ))))
        = ((ArithmeticFunction.moebius (∏ i,v i):ℝ)^2) *
            ((phi2 (∏ i,v i):ℝ)*((∏ i,v i:ℕ):ℝ) / (((∏ i,v i).totient:ℝ)^2) *
              ((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
                (((∏ i,(u i / v i)).totient:ℝ)^2)*Z u)):=by
            field_simp [htotv_ne,htotq_ne]
      _= _:=by rw [hμ_sq,one_mul]
  set c_v:ℝ:=(phi2 (∏ i,v i):ℝ)*((∏ i,v i:ℕ):ℝ) / (((∏ i,v i).totient:ℝ)^2)
  have hc_bds:=phi2_mul_div_totient_sq_bounds hD hK_primes hv_props.1 hv_props.2.1
  have hc_nn:0≤ c_v:=by
    have:2 / (D₀:ℝ)≤1:=by
      have hD4:(4:ℝ)≤ D₀:=by exact_mod_cast hD
      rw [div_le_one (by linarith)]; linarith
    linarith [hc_bds.1]
  have hZ_nn:∀ u∈D0_set K R i₀,0≤ Z u:=fun u _ =>
    Finset.sum_nonneg fun w0 hw0=>div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _)
  have hZ_anti:∀ u∈D0_set K R i₀,(∀ i,v i∣ u i)→ Z u≤ Z v:=by
    intro u hu hvu
    dsimp only [Z]
    have hsub:(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ u w0∈D_set r K R) ⊆
        (Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D_set r K R):=by
      intro w0 hw0
      rw [Finset.mem_filter] at hw0 ⊢
      refine ⟨hw0.1,?_⟩
      have hmemD:=hw0.2
      have hD_p:=(Finset.mem_filter.mp hmemD).2
      have hprod_dvd:(∏ i,embedTuple i₀ v w0 i)∣(∏ i,embedTuple i₀ u w0 i):=by
        rw [prod_embedTuple,prod_embedTuple]
        exact Nat.mul_dvd_mul_left w0 (Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hvu i)
      have hprod_u_pos:0< ∏ i,embedTuple i₀ u w0 i :=
        Finset.prod_pos fun i _=>(Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hmemD).1) i)).1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i=>?_,
        hD_p.1.squarefree_of_dvd hprod_dvd,hD_p.2.1.coprime_dvd_left hprod_dvd,
        (Nat.le_of_dvd hprod_u_pos hprod_dvd).trans hD_p.2.2⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact hw0.1
      · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) ⟨i,h⟩
    refine (Finset.sum_le_sum fun w0 hw0=>?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine hy_anti _ (Finset.mem_filter.mp (hsub hw0)).2 _ (Finset.mem_filter.mp hw0).2 fun i=>?_
    dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact hvu ⟨i,h⟩
  set U_flt:=(D0_set K R i₀).filter (fun u=>∀ i,v i∣ u i)
  have hv_in_U:v∈U_flt:=Finset.mem_filter.mpr ⟨hv,fun _=>dvd_refl _⟩
  have hsplit_v:∑ u∈U_flt,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
        (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u =
      Z v+ ∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
        (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u:=by
    have hadd:=Finset.add_sum_erase U_flt (fun u=>((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
      (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u) hv_in_U
    have hv_term:((ArithmeticFunction.moebius (∏ i,(v i / v i)):ℝ) /
        (((∏ i,(v i / v i)).totient:ℝ)^2))*Z v=Z v:=by
      have h1:∏ i:ι₀,(v i / v i)=1:=Finset.prod_eq_one fun i _=>Nat.div_self (hv_pos i)
      rw [h1]; simp
    linarith
  rw [hzv_exact,hsplit_v]
  have hdiff_eq:c_v*(Z v+ ∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
        (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u) - Z v =
      (c_v - 1)*Z v+c_v* ∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
        (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u:=by ring
  rw [hdiff_eq]
  have hterm1:|(c_v - 1)*Z v| ≤ (2 / (D₀:ℝ))*Z v:=by
    rw [abs_mul,abs_of_nonneg (hZ_nn v hv)]
    have h1:|c_v - 1| ≤ 2 / (D₀:ℝ):=abs_le.mpr ⟨by linarith [hc_bds.1],by linarith [hc_bds.2]⟩
    exact mul_le_mul_of_nonneg_right h1 (hZ_nn v hv)
  set S_sqf:=(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
  set Q_all:=Fintype.piFinset (fun _:ι₀=>S_sqf)
  have h1_sqf:1∈S_sqf :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hR1⟩,squarefree_one,Nat.coprime_one_left K⟩
  have htail:|∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
        (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u| ≤
      (Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) - 1)*Z v:=by
    have h1:|∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
          (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u| ≤
        ∑ u∈U_flt.erase v,(∏ i:ι₀,(1:ℝ) / (((u i / v i).totient:ℝ)^2))*Z v:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu=>?_)
      rw [Finset.mem_erase,Finset.mem_filter] at hu
      have hu0:=hu.2.1
      have hvu:=hu.2.2
      have hu_pos:∀ i:ι₀,1≤ u i:=fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      have hq_pos:∀ i:ι₀,1≤ u i / v i:=fun i =>
        Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i)
      have hprod_u:(∏ i,v i)*(∏ i,(u i / v i))= ∏ i,u i:=by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _=>Nat.mul_div_cancel' (hvu i)
      have hsq_q:Squarefree (∏ i,(u i / v i)) :=
        (Finset.mem_filter.mp hu0).2.1.squarefree_of_dvd ⟨∏ i,v i,by linarith [hprod_u]⟩
      have hμ1:|(ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ)| = 1:=by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_q]; push_cast; simp
      rw [abs_mul,abs_div,hμ1,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (hZ_nn u hu0),
        totient_prod_of_squarefree Finset.univ (fun i=>u i / v i) (fun i _=>hq_pos i) hsq_q]
      push_cast
      rw [← Finset.prod_pow,one_div,← Finset.prod_inv_distrib]
      have hrew:∏ i:ι₀,(((u i / v i).totient:ℝ)^2)⁻¹ =
          ∏ i:ι₀,(1:ℝ) / (((u i / v i).totient:ℝ)^2) :=
        Finset.prod_congr rfl fun i _=>(one_div _).symm
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hZ_anti u hu0 hvu) (Finset.prod_nonneg fun _ _=>by positivity)
    have hinj:Set.InjOn (fun u:ι₀→ ℕ=>fun i=>u i / v i) ((U_flt.erase v:Finset _):Set _):=by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rw [Finset.mem_coe,Finset.mem_erase,Finset.mem_filter] at hu₁ hu₂
      funext i
      rw [← Nat.mul_div_cancel' (hu₁.2.2 i),congrFun heq i,Nat.mul_div_cancel' (hu₂.2.2 i)]
    have hmaps:∀ u∈U_flt.erase v,(fun i=>u i / v i)∈Q_all.erase (fun _=>1):=by
      intro u hu
      rw [Finset.mem_erase,Finset.mem_filter] at hu
      have hu_p:=(Finset.mem_filter.mp hu.2.1).2
      have hu_pos:∀ i:ι₀,1≤ u i:=fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu.2.1).1) i)).1
      refine Finset.mem_erase.mpr ⟨?_,Fintype.mem_piFinset.mpr fun i=>?_⟩
      · intro h1; apply hu.1; funext i
        rw [← Nat.mul_div_cancel' (hu.2.2 i),congrFun h1 i,mul_one]
      · have hdvd:(u i / v i)∣ ∏ j,u j :=
          (Nat.div_dvd_of_dvd (hu.2.2 i)).trans (Finset.dvd_prod_of_mem u (Finset.mem_univ i))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hu.2.2 i)) (hv_pos i),
          (Nat.div_le_self (u i) (v i)).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu.2.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hdvd,hu_p.2.1.coprime_dvd_left hdvd⟩
    have h2:∑ u∈U_flt.erase v,(∏ i:ι₀,(1:ℝ) / (((u i / v i).totient:ℝ)^2)) ≤
        ∑ q∈Q_all.erase (fun _=>1),∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2:=by
      have himg:∑ u∈U_flt.erase v,(∏ i:ι₀,(1:ℝ) / (((u i / v i).totient:ℝ)^2)) =
          ∑ q∈(U_flt.erase v).image (fun u i=>u i / v i),∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2 :=
        (Finset.sum_image (f:=fun q:ι₀→ ℕ=>∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2) hinj).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _=>Finset.prod_nonneg fun _ _=>by positivity)
    have hQ_eval:∑ q∈Q_all.erase (fun _=>1),∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2 =
        (∑ n∈S_sqf,(1:ℝ) / ((n.totient:ℝ)^2))^(r - 1) - 1:=by
      have h1mem:(fun _:ι₀=>(1:ℕ))∈Q_all:=Fintype.mem_piFinset.mpr fun _=>h1_sqf
      have hadd:=Finset.add_sum_erase Q_all (fun q=>∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2) h1mem
      have h1val:∏ _i:ι₀,(1:ℝ) / (((1:ℕ).totient:ℝ)^2)=1:=by simp
      have hall:∑ q∈Q_all,∏ i:ι₀,(1:ℝ) / ((q i).totient:ℝ)^2 =
          (∑ n∈S_sqf,(1:ℝ) / ((n.totient:ℝ)^2))^(r - 1):=by
        rw [← Finset.prod_univ_sum (t:=fun _:ι₀=>S_sqf) (f:=fun _ n=>(1:ℝ) / ((n.totient:ℝ)^2)),
          Finset.prod_const,Finset.card_univ,hcard_ι₀]
      linarith
    have hexp_le:(∑ n∈S_sqf,(1:ℝ) / ((n.totient:ℝ)^2))^(r - 1) ≤
        Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)):=by
      calc (∑ n∈S_sqf,(1:ℝ) / ((n.totient:ℝ)^2))^(r - 1)
          ≤ (Real.exp (2 / (D₀:ℝ)))^(r - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>by positivity) (sum_inv_totient_sq_le hD hK_primes) _
        _=Real.exp (((r - 1:ℕ):ℝ)*(2 / (D₀:ℝ))):=(Real.exp_nat_mul _ _).symm
        _=Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)):=by congr 1; ring
    calc _≤(∑ u∈U_flt.erase v,∏ i:ι₀,(1:ℝ) / (((u i / v i).totient:ℝ)^2))*Z v:=by
            rw [Finset.sum_mul]; exact h1
      _≤(Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) - 1)*Z v :=
            mul_le_mul_of_nonneg_right (by linarith [h2,hQ_eval,hexp_le]) (hZ_nn v hv)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c_v,abs_of_nonneg hc_nn]
  have htail_nn:0≤ |∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
      (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u|:=abs_nonneg _
  have h2:=mul_le_mul hc_bds.2 htail htail_nn (by norm_num)
  change c_v* |∑ u∈U_flt.erase v,((ArithmeticFunction.moebius (∏ i,(u i / v i)):ℝ) /
      (((∏ i,(u i / v i)).totient:ℝ)^2))*Z u| ≤
    1*((Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) - 1)*Z v) at h2
  linarith [hterm1,h2]
lemma inv_phi2_sum_approx {r K D₀ R:ℕ} (hD:6≤ D₀) (_hR1:1≤ R)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (i₀:Fin r) (Z:({i:Fin r // i ≠ i₀}→ ℕ)→ ℝ)
    (hZ_nn:∀ u∈D0_set K R i₀,0≤ Z u)
    (hZ_anti:∀ u∈D0_set K R i₀,∀ v∈D0_set K R i₀,(∀ i,u i∣ v i)→ Z v≤ Z u) :
    let S_phi:=∑ u∈D0_set K R i₀,(Z u)^2 / ((∏ i,u i).totient:ℝ)
    let S_phi2:=∑ u∈D0_set K R i₀,(Z u)^2 / (phi2 (∏ i,u i):ℝ)
    S_phi≤ S_phi2∧ S_phi2≤ Real.exp (4*((r - 1:ℕ):ℝ) / (D₀:ℝ))*S_phi:=by
  intro S_phi S_phi2
  let ι₀:={i:Fin r // i ≠ i₀}
  have hcard_ι₀:Fintype.card ι₀=r - 1:=by
    have h1:Fintype.card {i:Fin r // i ≠ i₀}=(Finset.univ.erase i₀).card:=by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun:=fun x=>⟨x.1,Finset.mem_erase.mpr ⟨x.2,Finset.mem_univ _⟩⟩
        invFun:=fun x=>⟨x.1,(Finset.mem_erase.mp x.2).1⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
      }
    rw [h1,Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin]
  have hodd:∀ u∈D0_set K R i₀,∀ p∈(∏ i,u i).primeFactors,3≤ p:=by
    intro u hu p hp
    have hu_p:=(Finset.mem_filter.mp hu).2
    have hpp:=Nat.prime_of_mem_primeFactors hp
    by_contra hlt
    have:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
    rw [hu_p.2.1.gcd_eq_one] at this; exact hpp.not_dvd_one this
  constructor
  · apply Finset.sum_le_sum; intro u hu
    have hu_p:=(Finset.mem_filter.mp hu).2
    have hphi2_pos:(0:ℝ)< phi2 (∏ i,u i):=by exact_mod_cast phi2_pos (hodd u hu)
    have hle:(phi2 (∏ i,u i):ℝ)≤((∏ i,u i).totient:ℝ):=by
      rw [totient_eq_prod_primeFactors_of_squarefree hu_p.1]
      dsimp only [phi2]; push_cast
      exact Finset.prod_le_prod (fun _ _=>by positivity) fun p hp=>by
        exact_mod_cast (show p - 2≤ p - 1 by omega)
    exact div_le_div_of_nonneg_left (sq_nonneg _) hphi2_pos hle
  ·
    have hexpand:S_phi2= ∑ u∈D0_set K R i₀,
        ∑ b∈Fintype.piFinset (fun i:ι₀=>(u i).divisors),
          (Z u)^2 / (((∏ i,(u i / b i)).totient:ℝ)*((∏ i,b i).totient:ℝ)*(phi2 (∏ i,b i):ℝ)):=by
      dsimp only [S_phi2]
      apply Finset.sum_congr rfl; intro u hu
      have hu_p:=(Finset.mem_filter.mp hu).2
      have hu_pos:∀ i:ι₀,1≤ u i:=fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
      rw [div_eq_mul_one_div,inv_phi2_eq_sum_inv_phi hu_p.1 (hodd u hu),Finset.mul_sum]
      have hpair_u:=(squarefree_prod_iff Finset.univ u (fun i _=>hu_pos i)).mp hu_p.1
      symm
      refine Finset.sum_nbij (fun b=>∏ i,b i) ?_ ?_ ?_ ?_
      · intro b hb
        rw [Fintype.mem_piFinset] at hb
        exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _=>Nat.dvd_of_mem_divisors (hb i),hu_p.1.ne_zero⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe,Fintype.mem_piFinset] at hb₁ hb₂
        dsimp only at heq
        funext i
        have hgcd:∀ b:ι₀→ ℕ,(∀ j,b j∣ u j)→ Nat.gcd (∏ j,b j) (u i)=b i:=by
          intro b hbd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hcop_r:Nat.Coprime (∏ j∈Finset.univ.erase i,b j) (u i) :=
            Nat.coprime_prod_left_iff.mpr fun j hj =>
              (hpair_u.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hbd j)
          rw [mul_comm,hcop_r.gcd_mul_left_cancel,Nat.gcd_eq_left (hbd i)]
        rw [← hgcd b₁ (fun j=>Nat.dvd_of_mem_divisors (hb₁ j)),heq,
            hgcd b₂ (fun j=>Nat.dvd_of_mem_divisors (hb₂ j))]
      · intro B hB
        rw [Finset.mem_coe,Nat.mem_divisors] at hB
        refine ⟨fun i=>Nat.gcd B (u i),Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right B (u i),Nat.pos_iff_ne_zero.mp (hu_pos i)⟩),?_⟩
        have hpg:∀ s:Finset ι₀,∏ i∈s,Nat.gcd B (u i)=Nat.gcd B (∏ i∈s,u i):=by
          intro s; induction s using Finset.induction_on with
          | empty=>simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha,Finset.prod_insert ha,ih]
            have hcop_as:Nat.Coprime (u a) (∏ i∈s,u i) :=
              Nat.coprime_prod_right_iff.mpr fun i hi =>
                hpair_u.2 a (Finset.mem_univ _) i (Finset.mem_univ _) (fun h=>ha (h ▸ hi))
            exact (hcop_as.gcd_mul B).symm
        dsimp only
        rw [hpg Finset.univ,Nat.gcd_eq_left hB.1]
      · intro b hb
        rw [Fintype.mem_piFinset] at hb
        have hprod_div:(∏ i,u i) / (∏ i,b i)= ∏ i,(u i / b i):=by
          have hmul:(∏ i,b i)*(∏ i,(u i / b i))= ∏ i,u i:=by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _=>Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (hb i))
          exact Nat.div_eq_of_eq_mul_right (Finset.prod_pos fun i _=>Nat.pos_of_mem_divisors (hb i)) hmul.symm
        rw [hprod_div]; ring
    rw [hexpand]
    set S_sqf:=(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    set B_all:=Fintype.piFinset (fun _:ι₀=>S_sqf)
    have hstep:∑ u∈D0_set K R i₀,
          ∑ b∈Fintype.piFinset (fun i:ι₀=>(u i).divisors),
            (Z u)^2 / (((∏ i,(u i / b i)).totient:ℝ)*((∏ i,b i).totient:ℝ)*(phi2 (∏ i,b i):ℝ)) ≤
        ∑ ab∈D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1)^2 / ((∏ i,ab.1 i).totient:ℝ)) *
            ∏ i:ι₀,(1:ℝ) / ((phi2 (ab.2 i):ℝ)^2):=by
      rw [← Finset.sum_sigma (s:=D0_set K R i₀)
        (t:=fun u=>Fintype.piFinset (fun i:ι₀=>(u i).divisors))
        (f:=fun ub=>(Z ub.1)^2 / (((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)*((∏ i,ub.2 i).totient:ℝ)*(phi2 (∏ i,ub.2 i):ℝ)))]
      have hterm_le:∀ ub∈(D0_set K R i₀).sigma (fun u=>Fintype.piFinset (fun i:ι₀=>(u i).divisors)),
          (Z ub.1)^2 / (((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)*((∏ i,ub.2 i).totient:ℝ)*(phi2 (∏ i,ub.2 i):ℝ)) ≤
          ((Z (fun i=>ub.1 i / ub.2 i))^2 / ((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)) *
            ∏ i:ι₀,(1:ℝ) / ((phi2 (ub.2 i):ℝ)^2):=by
        intro ub hub
        rw [Finset.mem_sigma,Fintype.mem_piFinset] at hub
        have hu:=hub.1
        have hu_p:=(Finset.mem_filter.mp hu).2
        have hu_pos:∀ i:ι₀,1≤ ub.1 i:=fun i =>
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
        have hb_dvd:∀ i,ub.2 i∣ ub.1 i:=fun i=>Nat.dvd_of_mem_divisors (hub.2 i)
        have hb_pos:∀ i,1≤ ub.2 i:=fun i=>Nat.pos_of_mem_divisors (hub.2 i)
        have ha_pos:∀ i,1≤ ub.1 i / ub.2 i:=fun i=>Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hb_dvd i)) (hb_pos i)
        have ha_dvd:∀ i,ub.1 i / ub.2 i∣ ub.1 i:=fun i=>Nat.div_dvd_of_dvd (hb_dvd i)
        have ha_mem:(fun i=>ub.1 i / ub.2 i)∈D0_set K R i₀:=by
          have hpd:(∏ i,(ub.1 i / ub.2 i))∣(∏ i,ub.1 i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>ha_dvd i
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_Icc.mpr ⟨ha_pos i,(Nat.div_le_self _ _).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd hpd,hu_p.2.1.coprime_dvd_left hpd,
            (Nat.le_of_dvd (Finset.prod_pos fun i _=>hu_pos i) hpd).trans hu_p.2.2⟩
        have hsq_b:Squarefree (∏ i,ub.2 i) :=
          hu_p.1.squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hb_dvd i)
        have hodd_b:∀ p∈(∏ i,ub.2 i).primeFactors,3≤ p:=fun p hp =>
          hodd ub.1 hu p (Nat.primeFactors_mono (Finset.prod_dvd_prod_of_dvd _ _ fun i _=>hb_dvd i) hu_p.1.ne_zero hp)
        have hphi2_le_tot:(phi2 (∏ i,ub.2 i):ℝ)≤((∏ i,ub.2 i).totient:ℝ):=by
          rw [totient_eq_prod_primeFactors_of_squarefree hsq_b]; dsimp only [phi2]; push_cast
          exact Finset.prod_le_prod (fun _ _=>by positivity) fun p _=>by exact_mod_cast (show p - 2≤ p - 1 by omega)
        have hphi2_pos:(0:ℝ)< phi2 (∏ i,ub.2 i):=by exact_mod_cast phi2_pos hodd_b
        have htot_a_pos:(0:ℝ)<(∏ i,(ub.1 i / ub.2 i)).totient:=by
          exact_mod_cast Nat.totient_pos.mpr (Finset.prod_pos fun i _=>ha_pos i)
        have hZ_le:(Z ub.1)^2≤(Z (fun i=>ub.1 i / ub.2 i))^2 :=
          pow_le_pow_left₀ (hZ_nn _ hu) (hZ_anti _ ha_mem _ hu ha_dvd) 2
        have hphi2_prod:(phi2 (∏ i,ub.2 i):ℝ)^2= ∏ i:ι₀,(phi2 (ub.2 i):ℝ)^2:=by
          rw [phi2_prod_of_squarefree Finset.univ ub.2 (fun i _=>hb_pos i) hsq_b,Nat.cast_prod,Finset.prod_pow]
        have hinv_prod:(1:ℝ) / ((phi2 (∏ i,ub.2 i):ℝ)^2) =
            ∏ i:ι₀,(1:ℝ) / ((phi2 (ub.2 i):ℝ)^2):=by
          rw [hphi2_prod,one_div,← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun i _=>(one_div _).symm
        rw [← hinv_prod]
        calc (Z ub.1)^2 / (((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)*((∏ i,ub.2 i).totient:ℝ)*(phi2 (∏ i,ub.2 i):ℝ))
            ≤ (Z (fun i=>ub.1 i / ub.2 i))^2 / (((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)*((phi2 (∏ i,ub.2 i):ℝ)^2)):=by
              apply div_le_div₀ (sq_nonneg _) hZ_le (by positivity)
              have:((phi2 (∏ i,ub.2 i):ℝ)^2)≤((∏ i,ub.2 i).totient:ℝ)*(phi2 (∏ i,ub.2 i):ℝ):=by
                rw [sq]; exact mul_le_mul_of_nonneg_right hphi2_le_tot hphi2_pos.le
              nlinarith
          _=((Z (fun i=>ub.1 i / ub.2 i))^2 / ((∏ i,(ub.1 i / ub.2 i)).totient:ℝ)) *
                (1 / ((phi2 (∏ i,ub.2 i):ℝ)^2)):=by ring
      refine (Finset.sum_le_sum hterm_le).trans ?_
      have hinj:Set.InjOn (fun ub:(_:ι₀→ ℕ) × (ι₀→ ℕ)=>(fun i=>ub.1 i / ub.2 i,ub.2))
          (((D0_set K R i₀).sigma (fun u=>Fintype.piFinset (fun i:ι₀=>(u i).divisors)):Finset _):Set _):=by
        intro x hx y hy heq
        rw [Finset.mem_coe,Finset.mem_sigma,Fintype.mem_piFinset] at hx hy
        have h2:x.2=y.2:=congrArg Prod.snd heq
        have h1:x.1=y.1:=by
          funext i
          have hdiv:=congrFun (congrArg Prod.fst heq) i
          dsimp only at hdiv
          rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (hx.2 i)),hdiv,h2,
              Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (hy.2 i))]
        exact Sigma.ext h1 (heq_of_eq h2)
      have hmaps:∀ ub∈(D0_set K R i₀).sigma (fun u=>Fintype.piFinset (fun i:ι₀=>(u i).divisors)),
          (fun i=>ub.1 i / ub.2 i,ub.2)∈D0_set K R i₀ ×ˢ B_all:=by
        intro ub hub
        rw [Finset.mem_sigma,Fintype.mem_piFinset] at hub
        have hu_p:=(Finset.mem_filter.mp hub.1).2
        have hu_pos:∀ i:ι₀,1≤ ub.1 i:=fun i =>
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).1
        have hb_dvd:∀ i,ub.2 i∣ ub.1 i:=fun i=>Nat.dvd_of_mem_divisors (hub.2 i)
        have ha_dvd:∀ i,ub.1 i / ub.2 i∣ ub.1 i:=fun i=>Nat.div_dvd_of_dvd (hb_dvd i)
        have hpd:(∏ i,(ub.1 i / ub.2 i))∣(∏ i,ub.1 i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>ha_dvd i
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hb_dvd i)) (Nat.pos_of_mem_divisors (hub.2 i)),
            (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hpd,hu_p.2.1.coprime_dvd_left hpd,
          (Nat.le_of_dvd (Finset.prod_pos fun i _=>hu_pos i) hpd).trans hu_p.2.2⟩,
          Fintype.mem_piFinset.mpr fun i=>Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (hub.2 i),
            (Nat.le_of_dvd (hu_pos i) (hb_dvd i)).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd ((hb_dvd i).trans (Finset.dvd_prod_of_mem ub.1 (Finset.mem_univ i))),
            hu_p.2.1.coprime_dvd_left ((hb_dvd i).trans (Finset.dvd_prod_of_mem ub.1 (Finset.mem_univ i)))⟩⟩
      rw [← Finset.sum_image (f:=fun ab:(ι₀→ ℕ) × (ι₀→ ℕ) =>
        ((Z ab.1)^2 / ((∏ i,ab.1 i).totient:ℝ))* ∏ i:ι₀,(1:ℝ) / ((phi2 (ab.2 i):ℝ)^2)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _=>mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun _ _=>by positivity))
    have hprod_eval:∑ ab∈D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1)^2 / ((∏ i,ab.1 i).totient:ℝ))* ∏ i:ι₀,(1:ℝ) / ((phi2 (ab.2 i):ℝ)^2) =
        (∑ n∈S_sqf,(1:ℝ) / ((phi2 n:ℝ)^2))^(r - 1)*S_phi:=by
      rw [Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,
        ← Finset.prod_univ_sum (t:=fun _:ι₀=>S_sqf) (f:=fun _ n=>(1:ℝ) / ((phi2 n:ℝ)^2)),
        Finset.prod_const,Finset.card_univ,hcard_ι₀,mul_comm]
    have hexp_le:(∑ n∈S_sqf,(1:ℝ) / ((phi2 n:ℝ)^2))^(r - 1) ≤
        Real.exp (4*((r - 1:ℕ):ℝ) / (D₀:ℝ)):=by
      calc (∑ n∈S_sqf,(1:ℝ) / ((phi2 n:ℝ)^2))^(r - 1)
          ≤ (Real.exp (4 / (D₀:ℝ)))^(r - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>by positivity) (sum_inv_phi2_sq_le hD hK_primes) _
        _=Real.exp (((r - 1:ℕ):ℝ)*(4 / (D₀:ℝ))):=(Real.exp_nat_mul _ _).symm
        _=Real.exp (4*((r - 1:ℕ):ℝ) / (D₀:ℝ)):=by congr 1; ring
    have hS_nn:0≤ S_phi:=Finset.sum_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact (hstep.trans_eq hprod_eval).trans (mul_le_mul_of_nonneg_right hexp_le hS_nn)
private lemma sum_union_le_of_nonneg {α:Type*} [DecidableEq α]
  (s t:Finset α) (f:α→ ℝ) (hf:∀ x,0≤ f x) :
  ∑ x∈s ∪ t,f x≤ ∑ x∈s,f x+ ∑ x∈t,f x:=by
 have h1:=Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=f)
 have h2:0≤ ∑ x∈s ∩ t,f x:=Finset.sum_nonneg fun x _=>hf x
 linarith
private lemma sum_biUnion_le_of_nonneg {α β:Type*} [DecidableEq β]
  (s:Finset α) (t:α→ Finset β) (f:β→ ℝ) (hf:∀ x,0≤ f x) :
  ∑ x∈s.biUnion t,f x≤ ∑ a∈s,∑ x∈t a,f x:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw [Finset.biUnion_insert,Finset.sum_insert ha]
  exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)
private lemma cheb_frac_le_Q1 {r:ℕ} {μ σ2:ℝ} (hr16:16≤ r) (hμ:μ≤1 / 3)
  (hσ2:σ2≤2*(r:ℝ)^(1 / 2:ℝ)) :
  (r:ℝ)* σ2 / ((r:ℝ) - (r:ℝ)* μ)^2≤5 / √(r:ℝ):=by
 have hr_pos:(0:ℝ)< r:=by exact_mod_cast (by omega:0< r)
 have hnum:(r:ℝ)* σ2≤2*(r:ℝ)* √(r:ℝ):=by
  rw [← Real.sqrt_eq_rpow] at hσ2; nlinarith
 have hrmu:(2 / 3)*(r:ℝ)≤(r:ℝ) - (r:ℝ)* μ:=by nlinarith
 have hden:((2 / 3)*(r:ℝ))^2≤((r:ℝ) - (r:ℝ)* μ)^2 :=
  pow_le_pow_left₀ (by positivity) hrmu 2
 have hdiv:(r:ℝ)* σ2 / ((r:ℝ) - (r:ℝ)* μ)^2≤(2*(r:ℝ)* √(r:ℝ)) / ((2 / 3)*(r:ℝ))^2 :=
  div_le_div₀ (by positivity) hnum (by positivity) hden
 have hsimp:(2*(r:ℝ)* √(r:ℝ)) / ((2 / 3)*(r:ℝ))^2=(9 / 2) / √(r:ℝ):=by
  have hsq:√(r:ℝ)* √(r:ℝ)=(r:ℝ):=Real.mul_self_sqrt hr_pos.le
  have hsqrt_ne:√(r:ℝ) ≠ 0:=(Real.sqrt_pos.mpr hr_pos).ne'
  field_simp [hr_pos.ne',hsqrt_ne]; nlinarith [hsq]
 have h92:(9 / 2:ℝ) / √(r:ℝ)≤5 / √(r:ℝ) :=
  div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
 linarith
private lemma cheb_frac_le_Q2 {r:ℕ} {M μ σ2:ℝ} (hr16:16≤ r) (hM:M≤(r:ℝ) / 4)
  (_hμ0:0≤ μ) (hμ:μ≤1 / 3) (hσ0:0≤ σ2) (hσ2:σ2≤2*(r:ℝ)^(1 / 2:ℝ)) :
  ((r - 1:ℕ):ℝ)* σ2 / ((r:ℝ) - M - ((r - 1:ℕ):ℝ)* μ)^2≤18 / √(r:ℝ):=by
 have hr_pos:(0:ℝ)< r:=by exact_mod_cast (by omega:0< r)
 have hr1_le:((r - 1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
 have hnum:((r - 1:ℕ):ℝ)* σ2≤2*(r:ℝ)* √(r:ℝ):=by
  rw [← Real.sqrt_eq_rpow] at hσ2; nlinarith
 have hrmu:(r:ℝ) / 3≤(r:ℝ) - M - ((r - 1:ℕ):ℝ)* μ:=by nlinarith
 have hden:((r:ℝ) / 3)^2≤((r:ℝ) - M - ((r - 1:ℕ):ℝ)* μ)^2 :=
  pow_le_pow_left₀ (by positivity) hrmu 2
 have hdiv:=div_le_div₀ (by positivity) hnum (by positivity) hden
 have hsimp:(2*(r:ℝ)* √(r:ℝ)) / ((r:ℝ) / 3)^2=18 / √(r:ℝ):=by
  have hsq:√(r:ℝ)* √(r:ℝ)=(r:ℝ):=Real.mul_self_sqrt hr_pos.le
  have hsqrt_ne:√(r:ℝ) ≠ 0:=(Real.sqrt_pos.mpr hr_pos).ne'
  field_simp [hr_pos.ne',hsqrt_ne]; nlinarith [hsq]
 linarith
private lemma exp_sub_one_le_two_mul {t:ℝ} (ht0:0≤ t) (ht1:t≤1) :
  Real.exp t - 1≤2*t:=by
 have h1:=Real.exp_bound (x:=t) (n:=2) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,
  div_one,zero_add,pow_one,Nat.factorial_one,Nat.factorial_two,Nat.cast_ofNat] at h1
 rw [abs_of_nonneg ht0,abs_le] at h1
 norm_num at h1
 have htsq:t^2≤ t:=by nlinarith
 linarith [h1.2]
private lemma shared_prime_sum_le {K D₀ N:ℕ} (hD:4≤ D₀)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (f₁ f₂:ℕ→ ℝ) (hf₁_nn:∀ n,0≤ f₁ n) (hf₂_nn:∀ n,0≤ f₂ n)
    (hf₁_anti:∀ a b,1≤ a→ a≤ b→ f₁ b≤ f₁ a)
    (hf₂_anti:∀ a b,1≤ a→ a≤ b→ f₂ b≤ f₂ a) :
    let U:=(Finset.Icc 1 N).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    ∑ ab∈(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2),
      (f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)) ≤
    (2 / (D₀:ℝ))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)):=by
  intro U
  set P:=(Nat.primesLE N).filter (fun p=>D₀< p)
  have hcover:(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2) ⊆
      P.biUnion (fun p=>(U ×ˢ U).image (fun uv=>(p*uv.1,p*uv.2))):=by
    intro ab hab
    rw [Finset.mem_filter,Finset.mem_product] at hab
    obtain ⟨⟨haU,hbU⟩,hnc⟩:=hab
    have hne1:Nat.gcd ab.1 ab.2 ≠ 1:=hnc
    obtain ⟨p,hpp,hpgcd⟩:=Nat.exists_prime_and_dvd hne1
    have hpa:p∣ ab.1:=hpgcd.trans (Nat.gcd_dvd_left _ _)
    have hpb:p∣ ab.2:=hpgcd.trans (Nat.gcd_dvd_right _ _)
    have ha_p:=Finset.mem_filter.mp haU
    have hb_p:=Finset.mem_filter.mp hbU
    have ha_I:=Finset.mem_Icc.mp ha_p.1
    have hb_I:=Finset.mem_Icc.mp hb_p.1
    have hp_gt:D₀< p:=by
      by_contra hle
      have:=Nat.dvd_gcd hpa (hK_primes p hpp (by omega))
      rw [ha_p.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    have hp_le:p≤ N:=(Nat.le_of_dvd ha_I.1 hpa).trans ha_I.2
    have hp_mem:p∈P:=Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le,hpp⟩,hp_gt⟩
    have hua:ab.1 / p∈U:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd ha_I.1 hpa) hpp.pos,(Nat.div_le_self _ _).trans ha_I.2⟩,
      ha_p.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpa),
      ha_p.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)⟩
    have hub:ab.2 / p∈U:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hb_I.1 hpb) hpp.pos,(Nat.div_le_self _ _).trans hb_I.2⟩,
      hb_p.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpb),
      hb_p.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hpb)⟩
    rw [Finset.mem_biUnion]
    refine ⟨p,hp_mem,Finset.mem_image.mpr ⟨(ab.1 / p,ab.2 / p),Finset.mem_product.mpr ⟨hua,hub⟩,?_⟩⟩
    ext
    · exact Nat.mul_div_cancel' hpa
    · exact Nat.mul_div_cancel' hpb
  have h1:∑ ab∈(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2),
        (f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)) ≤
      ∑ p∈P,∑ ab∈((U ×ˢ U).image (fun uv=>(p*uv.1,p*uv.2))).filter (fun ab=>Squarefree ab.1∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)):=by
    have hcover2:(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2) ⊆
        P.biUnion (fun p=>((U ×ˢ U).image (fun uv=>(p*uv.1,p*uv.2))).filter (fun ab=>Squarefree ab.1∧ Squarefree ab.2)):=by
      intro ab hab
      have hmem:=hcover hab
      rw [Finset.mem_biUnion] at hmem ⊢
      obtain ⟨p,hp,himg⟩:=hmem
      have habU:=(Finset.mem_filter.mp hab).1
      rw [Finset.mem_product] at habU
      exact ⟨p,hp,Finset.mem_filter.mpr ⟨himg,(Finset.mem_filter.mp habU.1).2.1,(Finset.mem_filter.mp habU.2).2.1⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover2 fun _ _ _ =>
      mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))).trans
      (sum_biUnion_le_of_nonneg P _ _ fun _ =>
        mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)))
  have h2:∀ p∈P,
      ∑ ab∈((U ×ˢ U).image (fun uv=>(p*uv.1,p*uv.2))).filter (fun ab=>Squarefree ab.1∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)) ≤
      (1 / (((p:ℝ) - 1)^2))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)):=by
    intro p hp
    have hpp:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hsub_img:((U ×ˢ U).image (fun uv=>(p*uv.1,p*uv.2))).filter (fun ab=>Squarefree ab.1∧ Squarefree ab.2) ⊆
        ((U ×ˢ U).filter (fun uv=>¬ p∣ uv.1∧ ¬ p∣ uv.2)).image (fun uv=>(p*uv.1,p*uv.2)):=by
      intro ab hab
      rw [Finset.mem_filter,Finset.mem_image] at hab
      obtain ⟨⟨uv,huv,rfl⟩,hsq1,hsq2⟩:=hab
      rw [Finset.mem_image]
      refine ⟨uv,Finset.mem_filter.mpr ⟨huv,?_,?_⟩,rfl⟩
      · intro hdv; exact hpp.not_isUnit (hsq1 p (Nat.mul_dvd_mul_left p hdv))
      · intro hdv; exact hpp.not_isUnit (hsq2 p (Nat.mul_dvd_mul_left p hdv))
    calc _≤ ∑ ab∈((U ×ˢ U).filter (fun uv=>¬ p∣ uv.1∧ ¬ p∣ uv.2)).image (fun uv=>(p*uv.1,p*uv.2)),
              (f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
              mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))
      _≤ ∑ uv∈(U ×ˢ U).filter (fun uv=>¬ p∣ uv.1∧ ¬ p∣ uv.2),
            (f₁ (p*uv.1) / ((p*uv.1).totient:ℝ))*(f₂ (p*uv.2) / ((p*uv.2).totient:ℝ)) :=
            Finset.sum_image_le_of_nonneg (f:=fun ab:ℕ × ℕ=>(f₁ ab.1 / (ab.1.totient:ℝ))*(f₂ ab.2 / (ab.2.totient:ℝ)))
              fun _ _=>mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))
      _≤ ∑ uv∈(U ×ˢ U).filter (fun uv=>¬ p∣ uv.1∧ ¬ p∣ uv.2),
            (1 / (((p:ℝ) - 1)^2))*((f₁ uv.1 / (uv.1.totient:ℝ))*(f₂ uv.2 / (uv.2.totient:ℝ))):=by
            apply Finset.sum_le_sum; intro uv huv
            rw [Finset.mem_filter,Finset.mem_product] at huv
            have hu1:1≤ uv.1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp huv.1.1).1).1
            have hu2:1≤ uv.2:=(Finset.mem_Icc.mp (Finset.mem_filter.mp huv.1.2).1).1
            have hcop1:Nat.Coprime p uv.1:=(hpp.coprime_iff_not_dvd).mpr huv.2.1
            have hcop2:Nat.Coprime p uv.2:=(hpp.coprime_iff_not_dvd).mpr huv.2.2
            rw [Nat.totient_mul hcop1,Nat.totient_mul hcop2,Nat.totient_prime hpp]
            push_cast
            rw [Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
            have hle1:f₁ (p*uv.1)≤ f₁ uv.1:=hf₁_anti uv.1 (p*uv.1) hu1 (Nat.le_mul_of_pos_left _ hpp.pos)
            have hle2:f₂ (p*uv.2)≤ f₂ uv.2:=hf₂_anti uv.2 (p*uv.2) hu2 (Nat.le_mul_of_pos_left _ hpp.pos)
            have hp1_pos:(0:ℝ)<(p:ℝ) - 1:=by
              have hp2:(2:ℝ)≤ p:=by exact_mod_cast hpp.two_le
              linarith
            have htot1_pos:(0:ℝ)< uv.1.totient:=by exact_mod_cast Nat.totient_pos.mpr hu1
            have htot2_pos:(0:ℝ)< uv.2.totient:=by exact_mod_cast Nat.totient_pos.mpr hu2
            have hm1:f₁ (p*uv.1) / (((p:ℝ) - 1)*(uv.1.totient:ℝ)) ≤
                f₁ uv.1 / (((p:ℝ) - 1)*(uv.1.totient:ℝ)) :=
              div_le_div_of_nonneg_right hle1 (by positivity)
            have hm2:f₂ (p*uv.2) / (((p:ℝ) - 1)*(uv.2.totient:ℝ)) ≤
                f₂ uv.2 / (((p:ℝ) - 1)*(uv.2.totient:ℝ)) :=
              div_le_div_of_nonneg_right hle2 (by positivity)
            calc _≤(f₁ uv.1 / (((p:ℝ) - 1)*(uv.1.totient:ℝ))) *
                    (f₂ uv.2 / (((p:ℝ) - 1)*(uv.2.totient:ℝ))) :=
                  mul_le_mul hm1 hm2 (div_nonneg (hf₂_nn _) (by positivity)) (div_nonneg (hf₁_nn _) (by positivity))
              _=(1 / (((p:ℝ) - 1)^2))*((f₁ uv.1 / (uv.1.totient:ℝ))*(f₂ uv.2 / (uv.2.totient:ℝ))):=by
                  field_simp [hp1_pos.ne',htot1_pos.ne',htot2_pos.ne']
      _≤ ∑ uv∈U ×ˢ U,(1 / (((p:ℝ) - 1)^2))*((f₁ uv.1 / (uv.1.totient:ℝ))*(f₂ uv.2 / (uv.2.totient:ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _))
                (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)))
      _=(1 / (((p:ℝ) - 1)^2))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)):=by
            rw [← Finset.mul_sum,Finset.sum_product]
            dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
  calc _≤ ∑ p∈P,(1 / (((p:ℝ) - 1)^2))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)) :=
        h1.trans (Finset.sum_le_sum h2)
    _=(∑ p∈P,(1:ℝ) / (((p:ℝ) - 1)^2))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)):=by
        rw [Finset.sum_mul,Finset.sum_mul]
    _≤(2 / (D₀:ℝ))*(∑ a∈U,f₁ a / (a.totient:ℝ))*(∑ b∈U,f₂ b / (b.totient:ℝ)):=by
        have hS1:0≤ ∑ a∈U,f₁ a / (a.totient:ℝ):=Finset.sum_nonneg fun _ _=>div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)
        have hS2:0≤ ∑ b∈U,f₂ b / (b.totient:ℝ):=Finset.sum_nonneg fun _ _=>div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_inv_pred_sq_primes_le D₀ N hD) hS1) hS2
private lemma cop_fail_sum_le {K D₀ N m:ℕ} (hD:4≤ D₀)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    (w_fn:ℕ→ ℝ) (hw_nn:∀ n,0≤ w_fn n)
    (hw_anti:∀ a b,1≤ a→ a≤ b→ w_fn b≤ w_fn a) :
    let U:=(Finset.Icc 1 N).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    ∑ u∈(Fintype.piFinset (fun _:Fin m=>U)).filter (fun u=>¬ Squarefree (∏ i:Fin m,u i)),
      ∏ i:Fin m,(w_fn (u i) / ((u i).totient:ℝ)) ≤
    ((m:ℝ)^2*(2 / (D₀:ℝ)))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m:=by
  intro U
  set Ω:=Fintype.piFinset (fun _:Fin m=>U)
  set pairs:=(Finset.univ:Finset (Fin m × Fin m)).filter (fun ij=>ij.1 ≠ ij.2)
  have hcover:Ω.filter (fun u=>¬ Squarefree (∏ i:Fin m,u i)) ⊆
      pairs.biUnion (fun ij=>Ω.filter (fun u=>¬ Nat.Coprime (u ij.1) (u ij.2))):=by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_pos:∀ i:Fin m,1≤ u i:=fun i =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
    have hu_sq:∀ i:Fin m,Squarefree (u i):=fun i =>
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).2.1
    rw [squarefree_prod_iff Finset.univ u (fun i _=>hu_pos i)] at hu
    have hnot_pair:¬ ∀ i j:Fin m,i ≠ j→ Nat.Coprime (u i) (u j):=fun hall =>
      hu.2 ⟨fun i _=>hu_sq i,fun i _ j _ hij=>hall i j hij⟩
    push Not at hnot_pair
    obtain ⟨i,j,hij,hnc⟩:=hnot_pair
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
      Finset.mem_filter.mpr ⟨hu.1,hnc⟩⟩
  have h1:∑ u∈ Ω.filter (fun u=>¬ Squarefree (∏ i:Fin m,u i)),
        ∏ i:Fin m,(w_fn (u i) / ((u i).totient:ℝ)) ≤
      ∑ ij∈pairs,∑ u∈ Ω.filter (fun u=>¬ Nat.Coprime (u ij.1) (u ij.2)),
        ∏ i:Fin m,(w_fn (u i) / ((u i).totient:ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ =>
      Finset.prod_nonneg fun _ _=>div_nonneg (hw_nn _) (Nat.cast_nonneg _)).trans
      (sum_biUnion_le_of_nonneg pairs _ _ fun _ =>
        Finset.prod_nonneg fun _ _=>div_nonneg (hw_nn _) (Nat.cast_nonneg _))
  have hpair_le:∀ ij∈pairs,
      ∑ u∈ Ω.filter (fun u=>¬ Nat.Coprime (u ij.1) (u ij.2)),
        ∏ i:Fin m,(w_fn (u i) / ((u i).totient:ℝ)) ≤
      (2 / (D₀:ℝ))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m:=by
    intro ij hij
    have hne:ij.1 ≠ ij.2:=(Finset.mem_filter.mp hij).2
    let rest:Finset (Fin m):=(Finset.univ.erase ij.1).erase ij.2
    have hcard_rest:rest.card=m - 2:=by
      have h2:ij.2∈Finset.univ.erase ij.1:=Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h2,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
      omega
    have hm2:2≤ m:=by
      have hlt1:=ij.1.2; have hlt2:=ij.2.2
      by_contra hlt; have hm1:m≤1:=by omega
      exact hne (Fin.ext (by omega))
    set Bad2:=(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2)
    set RestDom:=Fintype.piFinset (fun _:↥rest=>U)
    have hbij:∑ u∈ Ω.filter (fun u=>¬ Nat.Coprime (u ij.1) (u ij.2)),
          ∏ i:Fin m,(w_fn (u i) / ((u i).totient:ℝ)) =
        ∑ x∈Bad2 ×ˢ RestDom,
          ((w_fn x.1.1 / (x.1.1.totient:ℝ))*(w_fn x.1.2 / (x.1.2.totient:ℝ))) *
            ∏ k:↥rest,(w_fn (x.2 k) / ((x.2 k).totient:ℝ)):=by
      refine Finset.sum_nbij (fun u=>((u ij.1,u ij.2),fun k:↥rest=>u k.1)) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        have huU:=Fintype.mem_piFinset.mp hu.1
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU ij.1,huU ij.2⟩,hu.2⟩,
          Fintype.mem_piFinset.mpr fun k=>huU k.1⟩
      · intro u₁ _ u₂ _ heq
        have hfst:=congrArg Prod.fst heq
        have hsnd:=congrArg Prod.snd heq
        funext i
        by_cases hi1:i=ij.1
        · subst hi1; exact congrArg Prod.fst hfst
        · by_cases hi2:i=ij.2
          · subst hi2; exact congrArg Prod.snd hfst
          · exact congrFun hsnd ⟨i,Finset.mem_erase.mpr ⟨hi2,Finset.mem_erase.mpr ⟨hi1,Finset.mem_univ _⟩⟩⟩
      · intro x hx
        rw [Finset.mem_coe,Finset.mem_product,Finset.mem_filter,Finset.mem_product,Fintype.mem_piFinset] at hx
        let u:Fin m→ ℕ:=fun i =>
          if hi1:i=ij.1 then x.1.1 else if hi2:i=ij.2 then x.1.2
          else x.2 ⟨i,Finset.mem_erase.mpr ⟨hi2,Finset.mem_erase.mpr ⟨hi1,Finset.mem_univ _⟩⟩⟩
        refine ⟨u,Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i=>?_,?_⟩),?_⟩
        · dsimp only [u]; split_ifs; exact hx.1.1.1; exact hx.1.1.2; exact hx.2 _
        · dsimp only [u]; simp only [↓reduceDIte,hne.symm]; exact hx.1.2
        · refine Prod.ext (Prod.ext ?_ ?_) (funext fun k=>?_)
          · dsimp only [u]; simp
          · dsimp only [u]; simp [hne.symm]
          · dsimp only [u]
            have hk2:k.1 ≠ ij.2:=(Finset.mem_erase.mp k.2).1
            have hk1:k.1 ≠ ij.1:=(Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
            simp [hk1,hk2]
      · intro u _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ij.1),
          ← Finset.mul_prod_erase (Finset.univ.erase ij.1) _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
          ← mul_assoc]
        congr 1
        rw [Finset.univ_eq_attach,Finset.prod_attach rest (fun k=>w_fn (u k) / ((u k).totient:ℝ))]
    rw [hbij,Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hrest_val:∑ r'∈RestDom,∏ k:↥rest,(w_fn (r' k) / ((r' k).totient:ℝ)) =
        (∑ n∈U,w_fn n / (n.totient:ℝ))^(m - 2):=by
      rw [← Finset.prod_univ_sum (t:=fun _:↥rest=>U) (f:=fun _ n=>w_fn n / (n.totient:ℝ)),
        Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard_rest]
    rw [hrest_val]
    have hbad2:=shared_prime_sum_le (K:=K) (D₀:=D₀) (N:=N) hD hK_primes w_fn w_fn hw_nn hw_nn hw_anti hw_anti
    dsimp only at hbad2
    have hpow_m:(∑ n∈U,w_fn n / (n.totient:ℝ))^m =
        (∑ n∈U,w_fn n / (n.totient:ℝ))*(∑ n∈U,w_fn n / (n.totient:ℝ)) *
          (∑ n∈U,w_fn n / (n.totient:ℝ))^(m - 2):=by
      have hm_eq:m=(m - 2)+2:=by omega
      conv_lhs=>rw [hm_eq]
      rw [pow_add,sq]; ring
    rw [hpow_m]
    have hnn_rest:0≤(∑ n∈U,w_fn n / (n.totient:ℝ))^(m - 2) :=
      pow_nonneg (Finset.sum_nonneg fun _ _=>div_nonneg (hw_nn _) (Nat.cast_nonneg _)) _
    have:=mul_le_mul_of_nonneg_right hbad2 hnn_rest
    linarith
  have hcard_pairs:(pairs.card:ℝ)≤(m:ℝ)^2:=by
    have hle:pairs.card≤(Finset.univ:Finset (Fin m × Fin m)).card:=Finset.card_filter_le _ _
    have h2:(Finset.univ:Finset (Fin m × Fin m)).card=m^2:=by simp [Fintype.card_prod,sq]
    exact_mod_cast hle.trans_eq h2
  calc _≤ ∑ _ij∈pairs,(2 / (D₀:ℝ))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m :=
        h1.trans (Finset.sum_le_sum hpair_le)
    _=(pairs.card:ℝ)*((2 / (D₀:ℝ))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m):=by
        rw [Finset.sum_const,nsmul_eq_mul]
    _≤(m:ℝ)^2*((2 / (D₀:ℝ))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m) :=
        mul_le_mul_of_nonneg_right hcard_pairs
          (mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun _ _=>div_nonneg (hw_nn _) (Nat.cast_nonneg _)) _))
    _=((m:ℝ)^2*(2 / (D₀:ℝ)))*(∑ n∈U,w_fn n / (n.totient:ℝ))^m:=by ring
private lemma r_rpow_quarter_le {r:ℕ} (hr16:16≤ r) :
  (r:ℝ)^(1 / 4:ℝ)≤(r:ℝ) / 4:=by
 have hr_r:(16:ℝ)≤ r:=by exact_mod_cast hr16
 have hr_pos:(0:ℝ)< r:=by linarith
 have hpow4:((r:ℝ)^(1 / 4:ℝ))^(4:ℕ)=(r:ℝ):=by
  rw [← Real.rpow_natCast,← Real.rpow_mul hr_pos.le]; norm_num
 have h4le:((r:ℝ)^(1 / 4:ℝ))^(4:ℕ)≤((r:ℝ) / 4)^(4:ℕ):=by
  rw [hpow4]
  have h1:(16:ℝ)^3≤(r:ℝ)^3:=pow_le_pow_left₀ (by norm_num) hr_r 3
  have h2:(r:ℝ)^4 / 256=(r:ℝ)*((r:ℝ)^3 / 256):=by ring
  have h3:((r:ℝ) / 4)^(4:ℕ)=(r:ℝ)^4 / 256:=by ring
  rw [h3,h2]; nlinarith
 exact le_of_pow_le_pow_left₀ (by norm_num:4 ≠ 0) (by linarith) h4le
private lemma selberg_Q1_eval {r K D₀ R:ℕ} (hr16:16≤ r) (hD:6≤ D₀) (hDr:4*r^2≤ D₀)
  (hR1:1≤ R) (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
  {α_s:ℝ} (hα:0< α_s) (hR_eq:R= ⌊Real.exp ((r:ℝ)* α_s)⌋₊)
  {g:ℝ→ ℝ} (hg01:∀ u,0≤ g u∧ g u≤1)
  (hg_anti:AntitoneOn g (Set.Ici 0))
  (hg_supp:∀ u,u<0 ∨ (r:ℝ)^(1 / 4:ℝ)≤ u→ g u=0) :
  let M:ℝ:=(r:ℝ)^(1 / 4:ℝ)
  let U:=(Finset.Icc 1 ⌊Real.exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
  let S2:=∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)
  let μ:=(∑ n∈U,(Real.log (n:ℝ) / α_s)*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
  let σ2:=(∑ n∈U,(Real.log (n:ℝ) / α_s)^2*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
  0< S2→ μ≤1 / 3→ σ2≤2*(r:ℝ)^(1 / 2:ℝ) →
  let D:=D_set r K R
  let y:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i:Fin r,g (Real.log (d i:ℝ) / α_s)
  let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
   (ArithmeticFunction.moebius (∏ i,d i):ℝ)*((∏ i,d i:ℕ):ℝ) *
     ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)
  |(∑ d∈D,∑ e∈D,
     if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
      lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
     else 0) - S2^r| ≤ (20*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ))*S2^r:=by
 intro M U S2 μ σ2 hS2 hμ hσ2 D y lam
 have hr_r:(16:ℝ)≤ r:=by exact_mod_cast hr16
 have hr_pos:(0:ℝ)< r:=by linarith
 have hD0_rpos:(0:ℝ)< D₀:=by exact_mod_cast (by omega:0< D₀)
 have hDr_r:4*(r:ℝ)^2≤ D₀:=by exact_mod_cast hDr
 have hM_le_r4:M≤(r:ℝ) / 4:=r_rpow_quarter_le hr16
 have hNmax_le_R:⌊Real.exp (M* α_s)⌋₊≤ R:=by
  rw [hR_eq]
  exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hα.le))
 have hD_pos:∀ d∈D,∀ i:Fin r,1≤ d i:=fun d hd i =>
  (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) i)).1
 have hD_sqf:∀ d∈D,Squarefree (∏ i,d i):=fun d hd=>(Finset.mem_filter.mp hd).2.1
 have hD_cop:∀ d∈D,Nat.Coprime (∏ i,d i) K:=fun d hd=>(Finset.mem_filter.mp hd).2.2.1
 have hD_le:∀ d∈D,∏ i,d i≤ R:=fun d hd=>(Finset.mem_filter.mp hd).2.2.2
 have hD_down:∀ v∈D,∀ d:Fin r→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈D:=by
  intro v hv d hd
  have hpd:(∏ i,d i)∣(∏ i,v i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>(hd i).2
  have hv_p:0< ∏ i,v i:=Finset.prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos v hv i)
  have hd_p:0< ∏ i,d i:=Finset.prod_pos fun j _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
  exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
   Finset.mem_Icc.mpr ⟨(hd i).1,(Nat.le_of_dvd hd_p
     (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD_le v hv))⟩,
   (hD_sqf v hv).squarefree_of_dvd hpd,(hD_cop v hv).coprime_dvd_left hpd,
   (Nat.le_of_dvd hv_p hpd).trans (hD_le v hv)⟩
 have hy_nn:∀ d∈D,0≤ y d:=fun d _=>Finset.prod_nonneg fun i _=>(hg01 _).1
 have hy_anti:∀ u∈D,∀ w∈D,(∀ i,u i∣ w i)→ y w≤ y u:=by
  intro u hu w hw huw
  apply Finset.prod_le_prod (fun i _=>(hg01 _).1)
  intro i _
  have hu1:1≤ u i:=hD_pos u hu i
  have hw_ge:u i≤ w i:=Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos w hw i)) (huw i)
  exact hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast hu1)) hα.le)
   (div_nonneg (Real.log_nonneg (by exact_mod_cast (hD_pos w hw i))) hα.le)
   (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
 have hg2_nat_anti:∀ a b:ℕ,1≤ a→ a≤ b →
   (g (Real.log (b:ℝ) / α_s))^2≤(g (Real.log (a:ℝ) / α_s))^2:=fun a b ha hab =>
  pow_le_pow_left₀ (hg01 _).1 (hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) hα.le)
   (div_nonneg (Real.log_nonneg (by exact_mod_cast (ha.trans hab))) hα.le)
   (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)) 2
 have hg_supp_nat:∀ n:ℕ,1≤ n→ g (Real.log (n:ℝ) / α_s) ≠ 0→ n≤ ⌊Real.exp (M* α_s)⌋₊:=by
  intro n hn hne
  have hlt:Real.log (n:ℝ) / α_s< M:=by
   by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
  exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
 set I1:ℝ:=∑ u∈D,(y u)^2 / ((∏ i,u i).totient:ℝ)
 have hdiag1:|(∑ d∈D,∑ e∈D,
     if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
      lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
     else 0) - I1| ≤ (4*(r:ℝ)^2 / (D₀:ℝ))*I1:=by
  have hinv_raw:=mobius_inversion_tuple D hD_pos hD_sqf hD_cop hD_down
   (fun n=>(n:ℝ)) (fun n=>(n.totient:ℝ))
   (fun n hsq _=>by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
   (fun n hsq _=>by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)) y
  dsimp only at hinv_raw
  have hinv:∀ v∈D,(ArithmeticFunction.moebius (∏ i,v i):ℝ)*((∏ i,v i).totient:ℝ) *
     ∑ d∈D.filter (fun d=>∀ i,v i∣ d i),lam d / ((∏ i,d i:ℕ):ℝ)=y v :=
   fun v hv=>by convert hinv_raw v hv
  have hbd:=selberg_diag_bound hR1 D hD_pos hD_sqf hD_cop hD_le hD_down
   (fun n=>(n:ℝ)) (fun n=>(n.totient:ℝ)) (by simp) (by simp)
   (fun n hsq _=>by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
   (fun n hsq _=>by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
   (fun a b _ _=>by push_cast; rfl)
   (fun a b hsq _=>by rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
   (fun n _ _=>by exact_mod_cast (Nat.sum_totient n).symm)
   lam y 1 zero_le_one hy_nn hy_anti
   (fun v hv=>by
     have hv':(ArithmeticFunction.moebius (∏ i,v i):ℝ)*((∏ i,v i).totient:ℝ) *
       ∑ d∈D.filter (fun d=>∀ i,v i∣ d i),lam d / ((∏ i,d i:ℕ):ℝ)=y v:=hinv v hv
     convert (by rw [hv',one_mul,abs_of_nonneg (hy_nn v hv)] :
      |(ArithmeticFunction.moebius (∏ i,v i):ℝ)*((∏ i,v i).totient:ℝ) *
       ∑ d∈D.filter (fun d=>∀ i,v i∣ d i),lam d / ((∏ i,d i:ℕ):ℝ)| ≤ 1*y v))
  dsimp only at hbd
  have hdiag_eq:∑ u∈D,((ArithmeticFunction.moebius (∏ i,u i):ℝ)*((∏ i,u i).totient:ℝ) *
     ∑ d∈D.filter (fun d=>∀ i,u i∣ d i),lam d / ((∏ i,d i:ℕ):ℝ))^2 / ((∏ i,u i).totient:ℝ)=I1 :=
   Finset.sum_congr rfl fun u hu=>by rw [hinv u hu]
  have hbd':|(∑ d∈D,∑ e∈D,
      if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
       lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
      else 0) - I1| ≤
     1^2*((∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
      (1:ℝ) / ((n.totient:ℝ)^2))^(Fintype.card (Fin r)*(Fintype.card (Fin r) - 1)) - 1)*I1:=by
   rw [← hdiag_eq]; convert hbd
  clear hbd; rename' hbd'=>hbd
  have hcard_fin:Fintype.card (Fin r)*(Fintype.card (Fin r) - 1)≤ r^2:=by
   rw [Fintype.card_fin]; nlinarith [Nat.sub_le r 1]
  have hS_sqf_le:=sum_inv_totient_sq_le (K:=K) (D₀:=D₀) (R:=R) (by omega) hK_primes
  have hS_sqf_ge1:(1:ℝ)≤ ∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
     (1:ℝ) / ((n.totient:ℝ)^2):=by
   have h1m:1∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K) :=
     Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hR1⟩,squarefree_one,Nat.coprime_one_left K⟩
   exact (show (1:ℝ)=(1:ℝ) / (((1:ℕ).totient:ℝ)^2) by norm_num).trans_le
     (Finset.single_le_sum (f:=fun n:ℕ=>(1:ℝ) / ((n.totient:ℝ)^2))
      (fun _ _=>by positivity) h1m)
  have hpow_le:(∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
      (1:ℝ) / ((n.totient:ℝ)^2))^(Fintype.card (Fin r)*(Fintype.card (Fin r) - 1)) - 1 ≤
     4*(r:ℝ)^2 / (D₀:ℝ):=by
   have h1:(∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
       (1:ℝ) / ((n.totient:ℝ)^2))^(Fintype.card (Fin r)*(Fintype.card (Fin r) - 1)) - 1 ≤
      (Real.exp (2 / (D₀:ℝ)))^(r^2) - 1:=by
     have hp1:=pow_le_pow_right₀ hS_sqf_ge1 hcard_fin
     have hp2:=pow_le_pow_left₀ (by linarith) hS_sqf_le (r^2)
     linarith
   have h2:(Real.exp (2 / (D₀:ℝ)))^(r^2)=Real.exp (2*(r:ℝ)^2 / (D₀:ℝ)):=by
     rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
   have ht1:2*(r:ℝ)^2 / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; linarith
   have h3:=exp_sub_one_le_two_mul (t:=2*(r:ℝ)^2 / (D₀:ℝ)) (by positivity) ht1
   have h4:2*(2*(r:ℝ)^2 / (D₀:ℝ))=4*(r:ℝ)^2 / (D₀:ℝ):=by ring
   linarith
  have hI1_nn:0≤ I1:=Finset.sum_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hbd2:1^2*((∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
     (1:ℝ) / ((n.totient:ℝ)^2))^(Fintype.card (Fin r)*(Fintype.card (Fin r) - 1)) - 1)*I1 ≤
     (4*(r:ℝ)^2 / (D₀:ℝ))*I1:=by
   rw [one_pow,one_mul]; exact mul_le_mul_of_nonneg_right hpow_le hI1_nn
  exact hbd.trans hbd2
 set Ω:=Fintype.piFinset (fun _:Fin r=>U)
 have hI1_eq_sub:I1= ∑ u∈ Ω.filter (fun u=>Squarefree (∏ i,u i)∧ ∏ i,u i≤ R),
   ∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)):=by
  have hsub:Ω.filter (fun u=>Squarefree (∏ i,u i)∧ ∏ i,u i≤ R) ⊆ D:=by
   intro u hu
   rw [Finset.mem_filter] at hu
   have huU:=Fintype.mem_piFinset.mp hu.1
   refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
     Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (huU i)).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (huU i)).1).2.trans hNmax_le_R⟩,
     hu.2.1,Nat.coprime_prod_left_iff.mpr fun i _=>(Finset.mem_filter.mp (huU i)).2.2,hu.2.2⟩
  have hzero:∀ u∈D,u ∉ Ω.filter (fun u=>Squarefree (∏ i,u i)∧ ∏ i,u i≤ R) →
     (y u)^2 / ((∏ i,u i).totient:ℝ)=0:=by
   intro u hu hnot
   have hnotΩ:u ∉ Ω:=fun hΩ=>hnot (Finset.mem_filter.mpr ⟨hΩ,hD_sqf u hu,hD_le u hu⟩)
   rw [Fintype.mem_piFinset] at hnotΩ; push Not at hnotΩ
   obtain ⟨i,hi⟩:=hnotΩ
   have hgi0:g (Real.log (u i:ℝ) / α_s)=0:=by
     by_contra hne
     exact hi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD_pos u hu i,hg_supp_nat (u i) (hD_pos u hu i) hne⟩,
      (hD_sqf u hu).squarefree_of_dvd (Finset.dvd_prod_of_mem u (Finset.mem_univ i)),
      (hD_cop u hu).coprime_dvd_left (Finset.dvd_prod_of_mem u (Finset.mem_univ i))⟩)
   have hy0:y u=0:=Finset.prod_eq_zero (Finset.mem_univ i) hgi0
   rw [hy0]; simp
  dsimp only [I1]
  rw [← Finset.sum_subset hsub hzero]
  apply Finset.sum_congr rfl; intro u hu
  have huD:=hsub hu
  dsimp only [y]
  rw [totient_prod_of_squarefree Finset.univ u (fun i _=>hD_pos u huD i) (hD_sqf u huD),
   ← Finset.prod_pow,Nat.cast_prod,Finset.prod_div_distrib]
 have hΩ_sum:∑ u∈ Ω,∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ))=S2^r:=by
  rw [← Finset.prod_univ_sum (t:=fun _:Fin r=>U)
   (f:=fun _ n=>(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)),
   Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 have hI1_le:I1≤ S2^r:=by
  rw [hI1_eq_sub,← hΩ_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
   Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
 have hI1_gap:S2^r - I1≤(2*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r:=by
  rw [hI1_eq_sub,← hΩ_sum]
  have hdiff:∑ u∈ Ω,∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)) -
     ∑ u∈ Ω.filter (fun u=>Squarefree (∏ i,u i)∧ ∏ i,u i≤ R),
      ∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)) =
     ∑ u∈ Ω.filter (fun u=>¬ (Squarefree (∏ i,u i)∧ ∏ i,u i≤ R)),
      ∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)):=by
   have:=Finset.sum_filter_add_sum_filter_not Ω (fun u=>Squarefree (∏ i,u i)∧ ∏ i,u i≤ R)
     (fun u=>∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)))
   linarith
  rw [hdiff]
  have hsub_u:Ω.filter (fun u=>¬ (Squarefree (∏ i,u i)∧ ∏ i,u i≤ R)) ⊆
     Ω.filter (fun u=>¬ Squarefree (∏ i,u i)) ∪
      Ω.filter (fun u=>(r:ℝ)< ∑ i:Fin r,Real.log (u i:ℝ) / α_s):=by
   intro u hu
   rw [Finset.mem_filter] at hu
   rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
   by_cases hsq:Squarefree (∏ i,u i)
   · right; refine ⟨hu.1,?_⟩
     have hgtR:R< ∏ i,u i:=by by_contra hle; exact hu.2 ⟨hsq,by omega⟩
     rw [hR_eq] at hgtR
     have hexp_lt:Real.exp ((r:ℝ)* α_s)<((∏ i,u i:ℕ):ℝ) :=
      (Nat.floor_lt (Real.exp_nonneg _)).mp hgtR
     have hpos_i:∀ i:Fin r,(u i:ℝ) ≠ 0:=fun i=>by
      have h1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
      exact_mod_cast (by omega:u i ≠ 0)
     have hu_prod_pos:0< ∏ i,u i:=Finset.prod_pos fun i _ =>
      Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
     have hlog_gt:(r:ℝ)* α_s< ∑ i:Fin r,Real.log (u i:ℝ):=by
      rw [← Real.log_prod (fun i _=>hpos_i i),← Nat.cast_prod]
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hu_prod_pos)).mpr hexp_lt
     rw [← Finset.sum_div,lt_div_iff₀ hα]; exact hlog_gt
   · left; exact ⟨hu.1,hsq⟩
  have hμ_eq:(∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)) / S2= μ:=by
   dsimp only [μ]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
  have hσ_eq:(∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)^2) / S2= σ2:=by
   dsimp only [σ2]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
  have hμ_lt:(r:ℝ)*((∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)) / S2)<(r:ℝ):=by
   rw [hμ_eq]; nlinarith
  have hcheb:=discrete_chebyshev U
   (fun n=>(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ))
   (fun n=>Real.log (n:ℝ) / α_s)
   (fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
   (fun n hn=>div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
   r (r:ℝ) hS2 hμ_lt
  dsimp only at hcheb
  rw [hμ_eq,hσ_eq] at hcheb
  have hcheb_le:((r:ℝ)* σ2 / ((r:ℝ) - (r:ℝ)* μ)^2)*S2^r≤(5 / √(r:ℝ))*S2^r :=
   mul_le_mul_of_nonneg_right (cheb_frac_le_Q1 hr16 hμ hσ2) (pow_nonneg hS2.le r)
  have hcop1:=cop_fail_sum_le (K:=K) (D₀:=D₀) (N:=⌊Real.exp (M* α_s)⌋₊) (m:=r)
   (by omega) hK_primes (fun n=>(g (Real.log (n:ℝ) / α_s))^2) (fun _=>sq_nonneg _) hg2_nat_anti
  dsimp only at hcop1
  have hun1:=Finset.sum_le_sum_of_subset_of_nonneg hsub_u
   (f:=fun u=>∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)))
   fun _ _ _=>Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hun2:=sum_union_le_of_nonneg
   (Ω.filter (fun u=>¬ Squarefree (∏ i,u i)))
   (Ω.filter (fun u=>(r:ℝ)< ∑ i:Fin r,Real.log (u i:ℝ) / α_s))
   (fun u=>∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)))
   fun _=>Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hunion:=hun1.trans hun2
  change ∑ u∈ Ω.filter (fun u=>¬ Squarefree (∏ i,u i)),
     ∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)) ≤
   ((r:ℝ)^2*(2 / (D₀:ℝ)))*S2^r at hcop1
  change ∑ u∈ Ω.filter (fun u=>(r:ℝ)< ∑ i:Fin r,Real.log (u i:ℝ) / α_s),
     ∏ i:Fin r,((g (Real.log (u i:ℝ) / α_s))^2 / ((u i).totient:ℝ)) ≤
   ((r:ℝ)* σ2 / ((r:ℝ) - (r:ℝ)* μ)^2)*S2^r at hcheb
  have hsum_r:((r:ℝ)^2*(2 / (D₀:ℝ)))*S2^r+(5 / √(r:ℝ))*S2^r =
     (2*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r:=by ring
  rw [hΩ_sum]
  exact (hunion.trans (add_le_add hcop1 (hcheb.trans hcheb_le))).trans_eq hsum_r
 have hI1_abs:|I1 - S2^r| ≤ (2*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r :=
  abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ)≤(2*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r by positivity]⟩
 have htri:=abs_add_le
  ((∑ d∈D,∑ e∈D,if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
     lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ) else 0) - I1) (I1 - S2^r)
 rw [sub_add_sub_cancel] at htri
 have h4I1:(4*(r:ℝ)^2 / (D₀:ℝ))*I1≤(4*(r:ℝ)^2 / (D₀:ℝ))*S2^r :=
  mul_le_mul_of_nonneg_left hI1_le (by positivity)
 have h5le:(5:ℝ) / √(r:ℝ)≤20 / √(r:ℝ):=div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
 have h6le:6*(r:ℝ)^2 / (D₀:ℝ)≤20*(r:ℝ)^2 / (D₀:ℝ) :=
  div_le_div_of_nonneg_right (by nlinarith) hD0_rpos.le
 have hS2_pow_nn:0≤ S2^r:=pow_nonneg hS2.le r
 have hsum6:(4*(r:ℝ)^2 / (D₀:ℝ))*S2^r+(2*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r =
   (6*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r:=by ring
 have hfinal:(6*(r:ℝ)^2 / (D₀:ℝ)+5 / √(r:ℝ))*S2^r ≤
   (20*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ))*S2^r :=
  mul_le_mul_of_nonneg_right (by linarith) hS2_pow_nn
 linarith [htri,hdiag1,hI1_abs,h4I1,hsum6,hfinal]
private lemma selberg_Q2_diag_approx {r K D₀ R:ℕ} (hr16:16≤ r) (hD:6≤ D₀) (hDr:4*r^2≤ D₀)
    (hR1:1≤ R) (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K) (i₀:Fin r)
    (y:(Fin r→ ℕ)→ ℝ)
    (hy_nn:∀ d∈D_set r K R,0≤ y d)
    (hy_anti:∀ u∈D_set r K R,∀ w∈D_set r K R,(∀ i,u i∣ w i)→ y w≤ y u) :
    let D:=D_set r K R
    let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
      (ArithmeticFunction.moebius (∏ i,d i):ℝ)*((∏ i,d i:ℕ):ℝ) *
        ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)
    let Z:({i:Fin r // i ≠ i₀}→ ℕ)→ ℝ:=fun v =>
      ∑ w0∈(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D),
        y (embedTuple i₀ v w0) / (w0.totient:ℝ)
    let S_Z2:=∑ u∈D0_set K R i₀,(Z u)^2 / ((∏ i,u i).totient:ℝ)
    |(∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0) - S_Z2| ≤ (108*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by
  intro D lam Z S_Z2
  let ι₀:={i:Fin r // i ≠ i₀}
  set D0:=D0_set K R i₀
  have hr_r:(16:ℝ)≤ r:=by exact_mod_cast hr16
  have hD0_rpos:(0:ℝ)< D₀:=by exact_mod_cast (by omega:0< D₀)
  have hDr_r:4*(r:ℝ)^2≤ D₀:=by exact_mod_cast hDr
  have hcard_ι₀:Fintype.card ι₀=r - 1:=by
    have h1:Fintype.card {i:Fin r // i ≠ i₀}=(Finset.univ.erase i₀).card:=by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun:=fun x=>⟨x.1,Finset.mem_erase.mpr ⟨x.2,Finset.mem_univ _⟩⟩
        invFun:=fun x=>⟨x.1,(Finset.mem_erase.mp x.2).1⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
      }
    rw [h1,Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin]
  have hD_pos:∀ d∈D,∀ i:Fin r,1≤ d i:=fun d hd i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) i)).1
  have hD_sqf:∀ d∈D,Squarefree (∏ i,d i):=fun d hd=>(Finset.mem_filter.mp hd).2.1
  have hD_cop:∀ d∈D,Nat.Coprime (∏ i,d i) K:=fun d hd=>(Finset.mem_filter.mp hd).2.2.1
  have hD_le:∀ d∈D,∏ i,d i≤ R:=fun d hd=>(Finset.mem_filter.mp hd).2.2.2
  have hD_down:∀ v∈D,∀ d:Fin r→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈D:=by
    intro v hv d hd
    have hpd:(∏ i,d i)∣(∏ i,v i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>(hd i).2
    have hv_p:0< ∏ i,v i:=Finset.prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos v hv i)
    have hd_p:0< ∏ i,d i:=Finset.prod_pos fun j _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1,(Nat.le_of_dvd hd_p
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD_le v hv))⟩,
      (hD_sqf v hv).squarefree_of_dvd hpd,(hD_cop v hv).coprime_dvd_left hpd,
      (Nat.le_of_dvd hv_p hpd).trans (hD_le v hv)⟩
  have hD0_pos:∀ v∈D0,∀ i:ι₀,1≤ v i:=fun v hv i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hD0_sqf:∀ v∈D0,Squarefree (∏ i,v i):=fun v hv=>(Finset.mem_filter.mp hv).2.1
  have hD0_cop:∀ v∈D0,Nat.Coprime (∏ i,v i) K:=fun v hv=>(Finset.mem_filter.mp hv).2.2.1
  have hD0_le:∀ v∈D0,∏ i,v i≤ R:=fun v hv=>(Finset.mem_filter.mp hv).2.2.2
  have hD0_down:∀ v∈D0,∀ d:ι₀→ ℕ,(∀ i,1≤ d i∧ d i∣ v i)→ d∈D0:=by
    intro v hv d hd
    have hpd:(∏ i,d i)∣(∏ i,v i):=Finset.prod_dvd_prod_of_dvd _ _ fun i _=>(hd i).2
    have hv_p:0< ∏ i,v i:=Finset.prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hD0_pos v hv i)
    have hd_p:0< ∏ i,d i:=Finset.prod_pos fun j _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1,(Nat.le_of_dvd hd_p
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD0_le v hv))⟩,
      (hD0_sqf v hv).squarefree_of_dvd hpd,(hD0_cop v hv).coprime_dvd_left hpd,
      (Nat.le_of_dvd hv_p hpd).trans (hD0_le v hv)⟩
  let lam0:(ι₀→ ℕ)→ ℝ:=fun d=>lam (embedTuple i₀ d 1)
  have hQ2_rew:(∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0) =
      ∑ d∈D0,∑ e∈D0,
        if (∀ i j:ι₀,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam0 d*lam0 e / ((∏ i:ι₀,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0:=by
    have hbij_D0:∀ F:(Fin r→ ℕ)→ ℝ,
        ∑ d∈D.filter (fun d=>d i₀=1),F d= ∑ d∈D0,F (embedTuple i₀ d 1):=by
      intro F; symm
      refine Finset.sum_nbij (fun d=>embedTuple i₀ d 1) ?_ ?_ ?_ ?_
      · intro d hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i=>?_,?_,?_,?_⟩,?_⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨le_rfl,hR1⟩
          · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) ⟨i,h⟩
        · rw [prod_embedTuple,one_mul]; exact hD0_sqf d hd
        · rw [prod_embedTuple,one_mul]; exact hD0_cop d hd
        · rw [prod_embedTuple,one_mul]; exact hD0_le d hd
        · simp [embedTuple]
      · intro d₁ _ d₂ _ heq; funext i; have:=congrFun heq i.1; simpa [embedTuple,i.2] using this
      · intro d hd
        rw [Finset.mem_coe,Finset.mem_filter] at hd
        let v:ι₀→ ℕ:=fun i=>d i.1
        have hv_eq:embedTuple i₀ v 1=d:=by
          funext i; dsimp only [embedTuple,v]; split_ifs with h; exact h ▸ hd.2.symm; rfl
        refine ⟨v,Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd.1).1) i.1,?_,?_,?_⟩),hv_eq⟩
        · have h1:=hD_sqf d hd.1; rw [← hv_eq,prod_embedTuple,one_mul] at h1; exact h1
        · have h1:=hD_cop d hd.1; rw [← hv_eq,prod_embedTuple,one_mul] at h1; exact h1
        · have h1:=hD_le d hd.1; rw [← hv_eq,prod_embedTuple,one_mul] at h1; exact h1
      · intro _ _; rfl
    rw [hbij_D0]; apply Finset.sum_congr rfl; intro d _
    rw [hbij_D0]; apply Finset.sum_congr rfl; intro e _
    have hiff_cop:(∀ i j:Fin r,i ≠ j→ Nat.Coprime (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 j)) ↔
        (∀ i j:ι₀,i ≠ j→ Nat.Coprime (d i) (e j)):=by
      constructor
      · intro h i j hij; simpa [embedTuple,i.2,j.2] using h i.1 j.1 (fun heq=>hij (Subtype.ext heq))
      · intro h i j hij
        dsimp only [embedTuple]
        by_cases hi:i=i₀ <;> by_cases hj:j=i₀ <;> simp only [hi,hj,↓reduceDIte]
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_right _
        · exact h ⟨i,hi⟩ ⟨j,hj⟩ (fun heq=>hij (congrArg Subtype.val heq))
    have hlcm_eq:(∏ i:Fin r,Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
        ∏ i:ι₀,Nat.lcm (d i) (e i):=by
      have hrew:(fun i:Fin r=>Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
          embedTuple i₀ (fun i:ι₀=>Nat.lcm (d i) (e i)) 1:=by
        funext i; dsimp only [embedTuple]; split_ifs <;> simp
      rw [hrew,prod_embedTuple,one_mul]
    simp only [hiff_cop,hlcm_eq,lam0]
  rw [hQ2_rew]
  let z:(ι₀→ ℕ)→ ℝ:=fun v =>
    (ArithmeticFunction.moebius (∏ i,v i):ℝ)*(phi2 (∏ i,v i):ℝ) *
      ∑ d∈D0.filter (fun d=>∀ i,v i∣ d i),lam0 d / ((∏ i,d i).totient:ℝ)
  have hZ_nn:∀ v∈D0,0≤ Z v:=fun v _ =>
    Finset.sum_nonneg fun w0 hw0=>div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _)
  have hZ_anti:∀ u∈D0,∀ v∈D0,(∀ i,u i∣ v i)→ Z v≤ Z u:=by
    intro u hu v hv huv
    dsimp only [Z]
    have hsub:(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D) ⊆
        (Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ u w0∈D):=by
      intro w0 hw0
      rw [Finset.mem_filter] at hw0 ⊢
      refine ⟨hw0.1,hD_down _ hw0.2 _ fun i=>?_⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact ⟨(Finset.mem_Icc.mp hw0.1).1,dvd_refl _⟩
      · exact ⟨hD0_pos u hu ⟨i,h⟩,huv ⟨i,h⟩⟩
    refine (Finset.sum_le_sum fun w0 hw0=>div_le_div_of_nonneg_right
      (hy_anti _ (Finset.mem_filter.mp (hsub hw0)).2 _ (Finset.mem_filter.mp hw0).2 fun i=>by
        dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact huv ⟨i,h⟩) (Nat.cast_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _))
  have hz_err:∀ v∈D0,|z v - Z v| ≤ (6*(r:ℝ) / (D₀:ℝ))*Z v:=by
    intro v hv
    have hzv:=z_wt_approx_Z_wt (by omega) hR1 hK_primes i₀ y hy_nn hy_anti v hv
    dsimp only at hzv
    have hr1_le:((r - 1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
    have ht1:2*((r - 1:ℕ):ℝ) / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; nlinarith
    have hexp:=exp_sub_one_le_two_mul (t:=2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) (by positivity) ht1
    have hbound:2 / (D₀:ℝ)+(Real.exp (2*((r - 1:ℕ):ℝ) / (D₀:ℝ)) - 1)≤6*(r:ℝ) / (D₀:ℝ):=by
      have h1:2 / (D₀:ℝ)≤2*(r:ℝ) / (D₀:ℝ):=div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have h2:2*(2*((r - 1:ℕ):ℝ) / (D₀:ℝ))≤4*(r:ℝ) / (D₀:ℝ):=by
        rw [show 2*(2*((r - 1:ℕ):ℝ) / (D₀:ℝ))=4*((r - 1:ℕ):ℝ) / (D₀:ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have hsum6:2*(r:ℝ) / (D₀:ℝ)+4*(r:ℝ) / (D₀:ℝ)=6*(r:ℝ) / (D₀:ℝ):=by ring
      linarith
    exact hzv.trans (mul_le_mul_of_nonneg_right hbound (hZ_nn v hv))
  have hz_le2:∀ v∈D0,|z v| ≤ 2*Z v:=by
    intro v hv
    have h6r:6*(r:ℝ) / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; nlinarith
    have h1:=(abs_sub_abs_le_abs_sub (z v) (Z v)).trans (hz_err v hv)
    rw [abs_of_nonneg (hZ_nn v hv)] at h1
    nlinarith [hZ_nn v hv]
  set S_z2:=∑ u∈D0,(z u)^2 / (phi2 (∏ i,u i):ℝ)
  set S_Z2_phi2:=∑ u∈D0,(Z u)^2 / (phi2 (∏ i,u i):ℝ)
  have hodd_K:∀ n,Squarefree n→ Nat.Coprime n K→ ∀ p∈n.primeFactors,3≤ p:=by
    intro n _ hcop p hp
    have hpp:=Nat.prime_of_mem_primeFactors hp
    by_contra hlt
    have:=Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
    rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
  have hdiag2:|(∑ d∈D0,∑ e∈D0,
        if (∀ i j:ι₀,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam0 d*lam0 e / ((∏ i:ι₀,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0) - S_z2| ≤ (32*(r:ℝ)^2 / (D₀:ℝ))*S_Z2_phi2:=by
    have hbd:=selberg_diag_bound hR1 D0 hD0_pos hD0_sqf hD0_cop hD0_le hD0_down
      (fun n=>(n.totient:ℝ)) (fun n=>(phi2 n:ℝ)) (by simp) (by simp [phi2_one])
      (fun n hsq _=>by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
      (fun n hsq hcop=>by exact_mod_cast phi2_pos (hodd_K n hsq hcop))
      (fun a b hsq _=>by rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
      (fun a b hsq _=>by
        rw [phi2_mul_of_coprime (Nat.squarefree_mul_iff.mp hsq).2.1.ne_zero
          (Nat.squarefree_mul_iff.mp hsq).2.2.ne_zero (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
      (fun n hsq hcop=>by exact_mod_cast (sum_divisors_phi2 hsq (hodd_K n hsq hcop)).symm)
      lam0 Z 2 (by norm_num) hZ_nn hZ_anti hz_le2
    dsimp only at hbd
    have hcard_le:Fintype.card ι₀*(Fintype.card ι₀ - 1)≤ r^2:=by
      rw [hcard_ι₀]; nlinarith [Nat.sub_le r 1,Nat.sub_le (r - 1) 1]
    have hS_phi2_le:=sum_inv_phi2_sq_le (K:=K) (D₀:=D₀) (R:=R) hD hK_primes
    have hS_phi2_ge1:(1:ℝ)≤ ∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
        (1:ℝ) / ((phi2 n:ℝ)^2):=by
      have h1m:1∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hR1⟩,squarefree_one,Nat.coprime_one_left K⟩
      exact (show (1:ℝ)=(1:ℝ) / ((phi2 1:ℝ)^2) by rw [phi2_one]; norm_num).trans_le
        (Finset.single_le_sum (f:=fun n:ℕ=>(1:ℝ) / ((phi2 n:ℝ)^2))
          (fun _ _=>by positivity) h1m)
    have hpow_le:(∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
          (1:ℝ) / ((phi2 n:ℝ)^2))^(Fintype.card ι₀*(Fintype.card ι₀ - 1)) - 1 ≤
        8*(r:ℝ)^2 / (D₀:ℝ):=by
      have h1:(∑ n∈(Finset.Icc 1 R).filter (fun n=>Squarefree n∧ Nat.Coprime n K),
            (1:ℝ) / ((phi2 n:ℝ)^2))^(Fintype.card ι₀*(Fintype.card ι₀ - 1)) - 1 ≤
          (Real.exp (4 / (D₀:ℝ)))^(r^2) - 1:=by
        have hp1:=pow_le_pow_right₀ hS_phi2_ge1 hcard_le
        have hp2:=pow_le_pow_left₀ (by linarith) hS_phi2_le (r^2)
        linarith
      have h2:(Real.exp (4 / (D₀:ℝ)))^(r^2)=Real.exp (4*(r:ℝ)^2 / (D₀:ℝ)):=by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have ht1:4*(r:ℝ)^2 / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; exact hDr_r
      have h3:=exp_sub_one_le_two_mul (t:=4*(r:ℝ)^2 / (D₀:ℝ)) (by positivity) ht1
      have h4:2*(4*(r:ℝ)^2 / (D₀:ℝ))=8*(r:ℝ)^2 / (D₀:ℝ):=by ring
      linarith
    have hSZ2_nn:0≤ S_Z2_phi2:=Finset.sum_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have h4:(2:ℝ)^2*(8*(r:ℝ)^2 / (D₀:ℝ))=32*(r:ℝ)^2 / (D₀:ℝ):=by ring
    exact hbd.trans (by rw [← h4]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hSZ2_nn)
  have hz_to_Z:|S_z2 - S_Z2_phi2| ≤ (18*(r:ℝ) / (D₀:ℝ))*S_Z2_phi2:=by
    dsimp only [S_z2,S_Z2_phi2]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu=>?_)
    have hden_abs:|(phi2 (∏ i,u i):ℝ)| = (phi2 (∏ i,u i):ℝ):=abs_of_nonneg (Nat.cast_nonneg _)
    rw [← sub_div,abs_div,hden_abs,
      show (z u)^2 - (Z u)^2=(z u - Z u)*(z u+Z u) by ring,abs_mul]
    have hsum_le:|z u+Z u| ≤ 3*Z u:=by
      calc |z u+Z u| ≤ |z u| + |Z u|:=abs_add_le _ _
        _≤2*Z u+Z u:=by rw [abs_of_nonneg (hZ_nn u hu)]; linarith [hz_le2 u hu]
        _=3*Z u:=by ring
    have hmul:|z u - Z u| * |z u+Z u| ≤ (18*(r:ℝ) / (D₀:ℝ))*(Z u)^2:=by
      have h1:=mul_le_mul (hz_err u hu) hsum_le (abs_nonneg _) (mul_nonneg (by positivity) (hZ_nn u hu))
      linarith [show (6*(r:ℝ) / (D₀:ℝ))*Z u*(3*Z u)=(18*(r:ℝ) / (D₀:ℝ))*(Z u)^2 by ring]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hphi2_bds:=inv_phi2_sum_approx hD hR1 hK_primes i₀ Z hZ_nn hZ_anti
  dsimp only at hphi2_bds
  have hphi2_exp:Real.exp (4*((r - 1:ℕ):ℝ) / (D₀:ℝ))≤1+8*(r:ℝ) / (D₀:ℝ):=by
    have hr1_le:((r - 1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
    have ht1:4*((r - 1:ℕ):ℝ) / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; nlinarith
    have h1:=exp_sub_one_le_two_mul (t:=4*((r - 1:ℕ):ℝ) / (D₀:ℝ)) (by positivity) ht1
    have h2:2*(4*((r - 1:ℕ):ℝ) / (D₀:ℝ))≤8*(r:ℝ) / (D₀:ℝ):=by
      rw [show 2*(4*((r - 1:ℕ):ℝ) / (D₀:ℝ))=8*((r - 1:ℕ):ℝ) / (D₀:ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
    linarith
  have hSZ2_nn:0≤ S_Z2:=Finset.sum_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hSZ2_phi2_le:S_Z2_phi2≤2*S_Z2:=by
    have h8r:8*(r:ℝ) / (D₀:ℝ)≤1:=by rw [div_le_one hD0_rpos]; nlinarith
    exact hphi2_bds.2.trans (mul_le_mul_of_nonneg_right (by linarith) hSZ2_nn)
  have h1_bd:|(∑ d∈D0,∑ e∈D0,if (∀ i j:ι₀,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam0 d*lam0 e / ((∏ i:ι₀,Nat.lcm (d i) (e i)).totient:ℝ) else 0) - S_z2| ≤
      (64*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by
    have hmul:=mul_le_mul_of_nonneg_left hSZ2_phi2_le (show (0:ℝ)≤32*(r:ℝ)^2 / (D₀:ℝ) by positivity)
    have h64:(32*(r:ℝ)^2 / (D₀:ℝ))*(2*S_Z2)=(64*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by ring
    exact hdiag2.trans (hmul.trans_eq h64)
  have h2_bd:|S_z2 - S_Z2_phi2| ≤ (36*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by
    have hr_le:(r:ℝ)≤(r:ℝ)^2:=by nlinarith
    have h36:(18*(r:ℝ) / (D₀:ℝ))*(2*S_Z2)≤(36*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by
      rw [show (18*(r:ℝ) / (D₀:ℝ))*(2*S_Z2)=(36*(r:ℝ) / (D₀:ℝ))*S_Z2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn
    exact (hz_to_Z.trans (mul_le_mul_of_nonneg_left hSZ2_phi2_le (by positivity))).trans h36
  have h3_bd:|S_Z2_phi2 - S_Z2| ≤ (8*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by
    rw [abs_of_nonneg (sub_nonneg.mpr hphi2_bds.1)]
    have hle:S_Z2_phi2 - S_Z2≤(8*(r:ℝ) / (D₀:ℝ))*S_Z2:=by
      have:=hphi2_bds.2.trans (mul_le_mul_of_nonneg_right hphi2_exp hSZ2_nn); linarith
    have hr_le:(r:ℝ)≤(r:ℝ)^2:=by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn)
  have htri1:=abs_add_le
    ((∑ d∈D0,∑ e∈D0,if (∀ i j:ι₀,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam0 d*lam0 e / ((∏ i:ι₀,Nat.lcm (d i) (e i)).totient:ℝ) else 0) - S_z2) (S_z2 - S_Z2)
  rw [sub_add_sub_cancel] at htri1
  have htri2:=abs_add_le (S_z2 - S_Z2_phi2) (S_Z2_phi2 - S_Z2)
  rw [sub_add_sub_cancel] at htri2
  have hsum108:(64*(r:ℝ)^2 / (D₀:ℝ))*S_Z2+(36*(r:ℝ)^2 / (D₀:ℝ))*S_Z2 +
      (8*(r:ℝ)^2 / (D₀:ℝ))*S_Z2=(108*(r:ℝ)^2 / (D₀:ℝ))*S_Z2:=by ring
  linarith [htri1,htri2,h1_bd,h2_bd,h3_bd,hsum108]
private lemma selberg_Q2_decouple {r K D₀ R:ℕ} (hr16:16≤ r) (hD:6≤ D₀) (_hDr:4*r^2≤ D₀)
    (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
    {α_s:ℝ} (hα:0< α_s) (hR_eq:R= ⌊Real.exp ((r:ℝ)* α_s)⌋₊)
    {g:ℝ→ ℝ} (hg01:∀ u,0≤ g u∧ g u≤1)
    (hg_anti:AntitoneOn g (Set.Ici 0))
    (hg_supp:∀ u,u<0 ∨ (r:ℝ)^(1 / 4:ℝ)≤ u→ g u=0)
    (i₀:Fin r) :
    let M:ℝ:=(r:ℝ)^(1 / 4:ℝ)
    let U:=(Finset.Icc 1 ⌊Real.exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
    let S2:=∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)
    let S1:=∑ n∈U,g (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)
    let μ:=(∑ n∈U,(Real.log (n:ℝ) / α_s)*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
    let σ2:=(∑ n∈U,(Real.log (n:ℝ) / α_s)^2*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
    0< S2→0< S1→ μ≤1 / 3→ σ2≤2*(r:ℝ)^(1 / 2:ℝ) →
    let D:=D_set r K R
    let y:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i:Fin r,g (Real.log (d i:ℝ) / α_s)
    let Z:({i:Fin r // i ≠ i₀}→ ℕ)→ ℝ:=fun v =>
      ∑ w0∈(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D),
        y (embedTuple i₀ v w0) / (w0.totient:ℝ)
    let S_Z2:=∑ u∈D0_set K R i₀,(Z u)^2 / ((∏ i,u i).totient:ℝ)
    S_Z2≤ S2^(r - 1)*S1^2 ∧
    S2^(r - 1)*S1^2 - S_Z2≤(6*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*(S2^(r - 1)*S1^2):=by
  intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y Z S_Z2
  let ι₀:={i:Fin r // i ≠ i₀}
  set D0:=D0_set K R i₀
  have hr_r:(16:ℝ)≤ r:=by exact_mod_cast hr16
  have hr_pos:(0:ℝ)< r:=by linarith
  have hD_pos:(0:ℝ)< D₀:=by exact_mod_cast (by omega:0< D₀)
  have hM_le_r4:M≤(r:ℝ) / 4:=r_rpow_quarter_le hr16
  have hNmax_le_R:⌊Real.exp (M* α_s)⌋₊≤ R:=by
    rw [hR_eq]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hα.le))
  have hcard_ι₀:Fintype.card ι₀=r - 1:=by
    have h1:Fintype.card {i:Fin r // i ≠ i₀}=(Finset.univ.erase i₀).card:=by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun:=fun x=>⟨x.1,Finset.mem_erase.mpr ⟨x.2,Finset.mem_univ _⟩⟩
        invFun:=fun x=>⟨x.1,(Finset.mem_erase.mp x.2).1⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl
      }
    rw [h1,Finset.card_erase_of_mem (Finset.mem_univ i₀),Finset.card_univ,Fintype.card_fin]
  have hD_sqf:∀ d∈D,Squarefree (∏ i,d i):=fun d hd=>(Finset.mem_filter.mp hd).2.1
  have hD_cop:∀ d∈D,Nat.Coprime (∏ i,d i) K:=fun d hd=>(Finset.mem_filter.mp hd).2.2.1
  have hD_le:∀ d∈D,∏ i,d i≤ R:=fun d hd=>(Finset.mem_filter.mp hd).2.2.2
  have hD0_pos:∀ v∈D0,∀ i:ι₀,1≤ v i:=fun v hv i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hD0_sqf:∀ v∈D0,Squarefree (∏ i,v i):=fun v hv=>(Finset.mem_filter.mp hv).2.1
  have hD0_cop:∀ v∈D0,Nat.Coprime (∏ i,v i) K:=fun v hv=>(Finset.mem_filter.mp hv).2.2.1
  have hD0_le:∀ v∈D0,∏ i,v i≤ R:=fun v hv=>(Finset.mem_filter.mp hv).2.2.2
  have hg_nat_anti:∀ a b:ℕ,1≤ a→ a≤ b→ g (Real.log (b:ℝ) / α_s)≤ g (Real.log (a:ℝ) / α_s) :=
    fun a b ha hab=>hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) hα.le)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (ha.trans hab))) hα.le)
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)
  have hg2_nat_anti:∀ a b:ℕ,1≤ a→ a≤ b →
      (g (Real.log (b:ℝ) / α_s))^2≤(g (Real.log (a:ℝ) / α_s))^2 :=
    fun a b ha hab=>pow_le_pow_left₀ (hg01 _).1 (hg_nat_anti a b ha hab) 2
  have hg_supp_nat:∀ n:ℕ,1≤ n→ g (Real.log (n:ℝ) / α_s) ≠ 0→ n≤ ⌊Real.exp (M* α_s)⌋₊:=by
    intro n hn hne
    have hlt:Real.log (n:ℝ) / α_s< M:=by
      by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
    exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
  set Ω0:=Fintype.piFinset (fun _:ι₀=>U)
  have hSZ2_eq:S_Z2= ∑ v∈ Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R),
      (∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))) *
        (∑ w0∈U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R),
          g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ))^2:=by
    have hsub:Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R) ⊆ D0:=by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hvU:=Fintype.mem_piFinset.mp hv.1
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (hvU i)).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (hvU i)).1).2.trans hNmax_le_R⟩,
        hv.2.1,Nat.coprime_prod_left_iff.mpr fun i _=>(Finset.mem_filter.mp (hvU i)).2.2,hv.2.2⟩
    have hzero:∀ v∈D0,v ∉ Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R) →
        (Z v)^2 / ((∏ i,v i).totient:ℝ)=0:=by
      intro v hv hnot
      have hnotΩ:v ∉ Ω0:=fun hΩ=>hnot (Finset.mem_filter.mpr ⟨hΩ,hD0_sqf v hv,hD0_le v hv⟩)
      rw [Fintype.mem_piFinset] at hnotΩ; push Not at hnotΩ
      obtain ⟨i,hi⟩:=hnotΩ
      have hgi0:g (Real.log (v i:ℝ) / α_s)=0:=by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD0_pos v hv i,hg_supp_nat (v i) (hD0_pos v hv i) hne⟩,
          (hD0_sqf v hv).squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i)),
          (hD0_cop v hv).coprime_dvd_left (Finset.dvd_prod_of_mem v (Finset.mem_univ i))⟩)
      have hZv0:Z v=0:=Finset.sum_eq_zero fun w0 _=>by
        have hy0:y (embedTuple i₀ v w0)=0 :=
          Finset.prod_eq_zero (Finset.mem_univ i.1) (by simpa [embedTuple,i.2] using hgi0)
        rw [hy0,zero_div]
      rw [hZv0]; simp
    dsimp only [S_Z2]
    rw [← Finset.sum_subset hsub hzero]
    apply Finset.sum_congr rfl; intro v hv
    have hv0:=hsub hv
    have hZ_fac:Z v=(∏ i:ι₀,g (Real.log (v i:ℝ) / α_s)) *
        ∑ w0∈U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R),
          g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ):=by
      have hsub_w:U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R) ⊆
          (Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D):=by
        intro w0 hw0
        rw [Finset.mem_filter] at hw0 ⊢
        have hwU:=Finset.mem_filter.mp hw0.1
        have hwI:=Finset.mem_Icc.mp hwU.1
        refine ⟨Finset.mem_Icc.mpr ⟨hwI.1,hwI.2.trans hNmax_le_R⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i=>?_,?_,?_,?_⟩⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨hwI.1,hwI.2.trans hNmax_le_R⟩
          · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv0).1) ⟨i,h⟩
        · rw [prod_embedTuple]; exact Nat.squarefree_mul_iff.mpr ⟨hw0.2.1,hwU.2.1,hD0_sqf v hv0⟩
        · rw [prod_embedTuple]; exact hwU.2.2.mul_left (hD0_cop v hv0)
        · rw [prod_embedTuple]; exact hw0.2.2
      have hzero_w:∀ w0∈(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ v w0∈D),
          w0 ∉ U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R) →
          y (embedTuple i₀ v w0) / (w0.totient:ℝ)=0:=by
        intro w0 hw0 hnot
        have hwD:=(Finset.mem_filter.mp hw0).2
        have hwI:=Finset.mem_Icc.mp (Finset.mem_filter.mp hw0).1
        have hsqD:=hD_sqf _ hwD; rw [prod_embedTuple,Nat.squarefree_mul_iff] at hsqD
        have hcopD:=hD_cop _ hwD; rw [prod_embedTuple,Nat.coprime_mul_iff_left] at hcopD
        have hleD:=hD_le _ hwD; rw [prod_embedTuple] at hleD
        have hnotU:w0 ∉ U:=fun hU=>hnot (Finset.mem_filter.mpr ⟨hU,hsqD.1,hleD⟩)
        have hgw0:g (Real.log (w0:ℝ) / α_s)=0:=by
          by_contra hne
          exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwI.1,hg_supp_nat w0 hwI.1 hne⟩,hsqD.2.1,hcopD.1⟩)
        have hy0:y (embedTuple i₀ v w0)=0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa [embedTuple] using hgw0)
        rw [hy0,zero_div]
      dsimp only [Z]
      rw [← Finset.sum_subset hsub_w hzero_w,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w0 _
      dsimp only [y]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hprod_ι₀:∏ i∈Finset.univ.erase i₀,g (Real.log ((embedTuple i₀ v w0 i:ℕ):ℝ) / α_s) =
          ∏ i:ι₀,g (Real.log (v i:ℝ) / α_s):=by
        symm
        refine Finset.prod_nbij (fun i:ι₀=>i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_erase.mpr ⟨i.2,Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi; rw [Finset.mem_coe,Finset.mem_erase] at hi
          exact ⟨⟨i,hi.1⟩,Finset.mem_coe.mpr (Finset.mem_univ _),rfl⟩
        · intro i _; simp [embedTuple,i.2]
      rw [hprod_ι₀]; simp only [embedTuple,↓reduceDIte]; ring
    rw [hZ_fac,mul_pow,totient_prod_of_squarefree Finset.univ v (fun i _=>hD0_pos v hv0 i) (hD0_sqf v hv0),
      ← Finset.prod_pow,Nat.cast_prod,mul_div_right_comm,Finset.prod_div_distrib]
  have hΩ0_val:∑ v∈ Ω0,∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))=S2^(r - 1):=by
    rw [← Finset.prod_univ_sum (t:=fun _:ι₀=>U)
      (f:=fun _ n=>(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)),
      Finset.prod_const,Finset.card_univ,hcard_ι₀]
  constructor
  · rw [hSZ2_eq]
    have hinner_le:∀ v∈ Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R),
        (∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))) *
          (∑ w0∈U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R),
            g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ))^2 ≤
        (∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2:=by
      intro v _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _=>div_nonneg (hg01 _).1 (Nat.cast_nonneg _)) 2
    calc _≤ ∑ v∈ Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R),
            (∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 :=
          Finset.sum_le_sum hinner_le
      _≤ ∑ v∈ Ω0,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      _=S2^(r - 1)*S1^2:=by rw [← Finset.sum_mul,hΩ0_val]
  · set GoodV:=Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ) - M)
    have hGoodV_sub:GoodV ⊆ Ω0.filter (fun v=>Squarefree (∏ i,v i)∧ ∏ i,v i≤ R):=by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1,hv.2.1,?_⟩
      rw [hR_eq]
      apply Nat.le_floor
      have hpos_i:∀ i:ι₀,(v i:ℝ) ≠ 0:=fun i=>by
        have h1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
        exact_mod_cast (by omega:v i ≠ 0)
      have hv_prod_pos:0< ∏ i:ι₀,v i:=Finset.prod_pos fun i _ =>
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast hv_prod_pos),
        Nat.cast_prod,Real.log_prod (fun i _=>hpos_i i)]
      have hM_nn:0≤ M:=Real.rpow_nonneg hr_pos.le _
      have h1:∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ):=by linarith [hv.2.2]
      rw [← Finset.sum_div,div_le_iff₀ hα] at h1
      exact h1
    have hGoodV_w:∀ v∈GoodV,∀ w0∈U,w0* ∏ i,v i≤ R:=by
      intro v hv w0 hw0
      rw [Finset.mem_filter] at hv
      rw [hR_eq]
      apply Nat.le_floor
      have hwI:=Finset.mem_Icc.mp (Finset.mem_filter.mp hw0).1
      have hw_log:Real.log (w0:ℝ) / α_s≤ M:=by
        rw [div_le_iff₀ hα,Real.log_le_iff_le_exp (by exact_mod_cast hwI.1)]
        exact (show (w0:ℝ)≤(⌊Real.exp (M* α_s)⌋₊:ℝ) by exact_mod_cast hwI.2).trans (Nat.floor_le (Real.exp_nonneg _))
      have hpos_i:∀ i:ι₀,(v i:ℝ) ≠ 0:=fun i=>by
        have h1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
        exact_mod_cast (by omega:v i ≠ 0)
      have hv_pos:0< ∏ i:ι₀,v i:=Finset.prod_pos fun i _ =>
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
      have hw0_pos:0< w0:=Nat.lt_of_lt_of_le Nat.zero_lt_one hwI.1
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast Nat.mul_pos hw0_pos hv_pos),
        Nat.cast_mul,Real.log_mul (by exact_mod_cast hw0_pos.ne') (by exact_mod_cast hv_pos.ne'),
        Nat.cast_prod,Real.log_prod (fun i _=>hpos_i i)]
      have hsum:Real.log (w0:ℝ) / α_s+ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ):=by linarith [hv.2.2]
      rw [← Finset.sum_div,← add_div,div_le_iff₀ hα] at hsum
      exact hsum
    let badW:(ι₀→ ℕ)→ ℝ:=fun v =>
      ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (∏ i,v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ)
    have hSZ2_ge:∑ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))) *
          (S1^2 - 2*S1*badW v)≤ S_Z2:=by
      rw [hSZ2_eq]
      refine (Finset.sum_le_sum fun v hv=>?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hGoodV_sub fun _ _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      have hflt_eq:U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)∧ w0* ∏ i,v i≤ R) =
          U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)):=by
        ext w0; simp only [Finset.mem_filter]; exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,hGoodV_w v hv w0 h.1⟩⟩
      rw [hflt_eq]
      have hadd:=Finset.sum_filter_add_sum_filter_not U (fun w0=>Nat.Coprime w0 (∏ i,v i))
        (fun w0=>g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ))
      have heq_sub:∑ w0∈U.filter (fun w0=>Nat.Coprime w0 (∏ i,v i)),
          g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ)=S1 - badW v:=by linarith
      rw [heq_sub]; nlinarith [sq_nonneg (badW v)]
    have hbadW_sum:∑ v∈ Ω0,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v ≤
        (((r - 1:ℕ):ℝ)*(2 / (D₀:ℝ)))*S2^(r - 1)*S1:=by
      have h1:∀ v∈ Ω0,badW v ≤
          ∑ i:ι₀,∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),
            g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ):=by
        intro v _
        have hsub:U.filter (fun w0=>¬ Nat.Coprime w0 (∏ i,v i)) ⊆
            Finset.univ.biUnion (fun i:ι₀=>U.filter (fun w0=>¬ Nat.Coprime w0 (v i))):=by
          intro w0 hw0
          rw [Finset.mem_filter,Nat.coprime_prod_right_iff] at hw0
          push Not at hw0
          obtain ⟨hwU,i,_,hnc⟩:=hw0
          exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hwU,hnc⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>div_nonneg (hg01 _).1 (Nat.cast_nonneg _)).trans
          (sum_biUnion_le_of_nonneg Finset.univ _ _ fun _=>div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
      have hstep1:∑ v∈ Ω0,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v ≤
          ∑ i:ι₀,∑ v∈ Ω0,(∏ j:ι₀,((g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))) *
            ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ):=by
        calc _≤ ∑ v∈ Ω0,(∏ j:ι₀,((g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))) *
                ∑ i:ι₀,∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ) :=
              Finset.sum_le_sum fun v hv=>mul_le_mul_of_nonneg_left (h1 v hv)
                (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          _= _:=by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hper_i:∀ i:ι₀,
          ∑ v∈ Ω0,(∏ j:ι₀,((g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))) *
            ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ) ≤
          (2 / (D₀:ℝ))*S2^(r - 1)*S1:=by
        intro i
        set Rest:=Fintype.piFinset (fun _:↥(Finset.univ.erase i)=>U)
        have hfact:∑ v∈ Ω0,(∏ j:ι₀,((g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))) *
              ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ) =
            (∑ ab∈(U ×ˢ U).filter (fun ab=>¬ Nat.Coprime ab.1 ab.2),
              ((g (Real.log (ab.1:ℝ) / α_s)) / (ab.1.totient:ℝ)) *
                ((g (Real.log (ab.2:ℝ) / α_s))^2 / (ab.2.totient:ℝ))) *
            (∑ r'∈Rest,∏ j:↥(Finset.univ.erase i),((g (Real.log (r' j:ℝ) / α_s))^2 / ((r' j).totient:ℝ))):=by
          have hbi:∑ v∈ Ω0,(∏ j:ι₀,((g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))) *
                ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 (v i)),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ) =
              ∑ x∈U ×ˢ Rest,
                (((g (Real.log (x.1:ℝ) / α_s))^2 / (x.1.totient:ℝ)) *
                  ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 x.1),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ)) *
                (∏ j:↥(Finset.univ.erase i),((g (Real.log (x.2 j:ℝ) / α_s))^2 / ((x.2 j).totient:ℝ))):=by
            refine Finset.sum_nbij (fun v=>(v i,fun j:↥(Finset.univ.erase i)=>v j.1)) ?_ ?_ ?_ ?_
            · intro v hv; have hvU:=Fintype.mem_piFinset.mp hv
              exact Finset.mem_product.mpr ⟨hvU i,Fintype.mem_piFinset.mpr fun j=>hvU j.1⟩
            · intro v₁ _ v₂ _ heq; funext j
              by_cases hj:j=i
              · subst hj; exact congrArg Prod.fst heq
              · exact congrFun (congrArg Prod.snd heq) ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
            · intro x hx
              rw [Finset.mem_coe,Finset.mem_product,Fintype.mem_piFinset] at hx
              let v:ι₀→ ℕ:=fun j=>if hj:j=i then x.1 else x.2 ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
              refine ⟨v,Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j=>?_),?_⟩
              · dsimp only [v]; split_ifs; exact hx.1; exact hx.2 _
              · refine Prod.ext ?_ (funext fun j=>?_)
                · dsimp only [v]; simp
                · dsimp only [v]; simp [(Finset.mem_erase.mp j.2).1]
            · intro v _
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                Finset.univ_eq_attach,Finset.prod_attach (Finset.univ.erase i)
                  (fun j=>(g (Real.log (v j:ℝ) / α_s))^2 / ((v j).totient:ℝ))]
              ring
          rw [hbi,Finset.sum_product]
          trans (∑ a∈U,((g (Real.log (a:ℝ) / α_s))^2 / (a.totient:ℝ) *
              ∑ w0∈U.filter (fun w0=>¬ Nat.Coprime w0 a),g (Real.log (w0:ℝ) / α_s) / (w0.totient:ℝ)) *
            ∑ r'∈Rest,∏ j:↥(Finset.univ.erase i),((g (Real.log (r' j:ℝ) / α_s))^2 / ((r' j).totient:ℝ)))
          · apply Finset.sum_congr rfl; intro a _
            dsimp only
            rw [Finset.mul_sum]
          rw [← Finset.sum_mul]
          congr 1
          symm
          rw [Finset.sum_filter,Finset.sum_product_right]
          apply Finset.sum_congr rfl; intro a _
          conv_rhs=>rw [Finset.mul_sum,Finset.sum_filter]
          apply Finset.sum_congr rfl; intro w0 _; split_ifs <;> ring
        rw [hfact]
        have hRest_val:∑ r'∈Rest,∏ j:↥(Finset.univ.erase i),
            ((g (Real.log (r' j:ℝ) / α_s))^2 / ((r' j).totient:ℝ))=S2^(r - 2):=by
          rw [← Finset.prod_univ_sum (t:=fun _:↥(Finset.univ.erase i)=>U)
            (f:=fun _ n=>(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)),
            Finset.prod_const,Finset.card_univ,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ,hcard_ι₀]
          rfl
        rw [hRest_val]
        have hshared:=shared_prime_sum_le (K:=K) (D₀:=D₀) (N:=⌊Real.exp (M* α_s)⌋₊)
          (by omega) hK_primes (fun n=>g (Real.log (n:ℝ) / α_s))
          (fun n=>(g (Real.log (n:ℝ) / α_s))^2)
          (fun _=>(hg01 _).1) (fun _=>sq_nonneg _) hg_nat_anti hg2_nat_anti
        dsimp only at hshared
        have hpow_r1:S2^(r - 1)=S2*S2^(r - 2):=by
          have heq:r - 1=(r - 2)+1:=by omega
          conv_lhs=>rw [heq]
          rw [pow_succ,mul_comm]
        have h1:=mul_le_mul_of_nonneg_right hshared (pow_nonneg hS2.le (r - 2))
        rw [hpow_r1]; linarith
      calc _≤ ∑ _i:ι₀,(2 / (D₀:ℝ))*S2^(r - 1)*S1:=hstep1.trans (Finset.sum_le_sum fun i _=>hper_i i)
        _=(((r - 1:ℕ):ℝ)*(2 / (D₀:ℝ)))*S2^(r - 1)*S1:=by
            rw [Finset.sum_const,Finset.card_univ,hcard_ι₀,nsmul_eq_mul]; ring
    let e_fin:Fin (r - 1) ≃ ι₀:=(Fintype.equivFinOfCardEq hcard_ι₀).symm
    have hGoodV_comp:∑ v∈ Ω0.filter (fun v=>¬ (Squarefree (∏ i,v i)∧ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ) - M)),
          ∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)) ≤
        ((2*(r:ℝ)^2 / (D₀:ℝ))+18 / √(r:ℝ))*S2^(r - 1):=by
      set Ωfin:=Fintype.piFinset (fun _:Fin (r - 1)=>U)
      have hreidx:∑ v∈ Ω0.filter (fun v=>¬ (Squarefree (∏ i,v i)∧ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ) - M)),
            ∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)) =
          ∑ u∈ Ωfin.filter (fun u=>¬ (Squarefree (∏ j:Fin (r - 1),u j)∧ ∑ j:Fin (r - 1),Real.log (u j:ℝ) / α_s≤(r:ℝ) - M)),
            ∏ j:Fin (r - 1),((g (Real.log (u j:ℝ) / α_s))^2 / ((u j).totient:ℝ)):=by
        refine Finset.sum_nbij (fun v j=>v (e_fin j)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Fintype.mem_piFinset.mpr fun j=>(Fintype.mem_piFinset.mp hv.1) (e_fin j),?_⟩
          rw [Equiv.prod_comp e_fin v,Equiv.sum_comp e_fin (fun i=>Real.log (v i:ℝ) / α_s)]
          exact hv.2
        · intro v₁ _ v₂ _ heq; funext i; simpa using congrFun heq (e_fin.symm i)
        · intro u hu
          rw [Finset.mem_coe,Finset.mem_filter] at hu
          refine ⟨fun i=>u (e_fin.symm i),Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i=>(Fintype.mem_piFinset.mp hu.1) (e_fin.symm i),?_⟩),?_⟩
          · rw [Equiv.prod_comp e_fin.symm u,Equiv.sum_comp e_fin.symm (fun j=>Real.log (u j:ℝ) / α_s)]
            exact hu.2
          · funext j; simp
        · intro v _; exact (Equiv.prod_comp e_fin (fun i=>(g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))).symm
      rw [hreidx]
      have hsub:Ωfin.filter (fun u=>¬ (Squarefree (∏ j:Fin (r - 1),u j)∧ ∑ j:Fin (r - 1),Real.log (u j:ℝ) / α_s≤(r:ℝ) - M)) ⊆
          Ωfin.filter (fun u=>¬ Squarefree (∏ j:Fin (r - 1),u j)) ∪
            Ωfin.filter (fun u=>(r:ℝ) - M< ∑ j:Fin (r - 1),Real.log (u j:ℝ) / α_s):=by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
        by_cases hsq:Squarefree (∏ j:Fin (r - 1),u j)
        · right; exact ⟨hu.1,lt_of_not_ge fun hle=>hu.2 ⟨hsq,hle⟩⟩
        · left; exact ⟨hu.1,hsq⟩
      have hcop_r1:=cop_fail_sum_le (K:=K) (D₀:=D₀) (N:=⌊Real.exp (M* α_s)⌋₊) (m:=r - 1)
        (by omega) hK_primes (fun n=>(g (Real.log (n:ℝ) / α_s))^2) (fun _=>sq_nonneg _) hg2_nat_anti
      dsimp only at hcop_r1
      have hr1_le:((r - 1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
      have hμ_eq:(∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)) / S2= μ:=by
        dsimp only [μ]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
      have hσ_eq:(∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)^2) / S2= σ2:=by
        dsimp only [σ2]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
      have hμ_nn:0≤ μ:=div_nonneg (Finset.sum_nonneg fun n hn =>
        div_nonneg (mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
          (sq_nonneg _)) (Nat.cast_nonneg _)) hS2.le
      have hμ_lt:((r - 1:ℕ):ℝ)*((∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)*(Real.log (n:ℝ) / α_s)) / S2)<(r:ℝ) - M:=by
        rw [hμ_eq]; nlinarith
      have hcheb2:=discrete_chebyshev U
        (fun n=>(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ))
        (fun n=>Real.log (n:ℝ) / α_s)
        (fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (fun n hn=>div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
        (r - 1) ((r:ℝ) - M) hS2 hμ_lt
      dsimp only at hcheb2
      rw [hμ_eq,hσ_eq] at hcheb2
      have hσ_nn:0≤ σ2:=div_nonneg (Finset.sum_nonneg fun n _ =>
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)) hS2.le
      have hcheb2_le:(((r - 1:ℕ):ℝ)* σ2 / ((r:ℝ) - M - ((r - 1:ℕ):ℝ)* μ)^2)*S2^(r - 1) ≤
          (18 / √(r:ℝ))*S2^(r - 1) :=
        mul_le_mul_of_nonneg_right (cheb_frac_le_Q2 hr16 hM_le_r4 hμ_nn hμ hσ_nn hσ2) (pow_nonneg hS2.le _)
      have hun1:=Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f:=fun u=>∏ j:Fin (r - 1),((g (Real.log (u j:ℝ) / α_s))^2 / ((u j).totient:ℝ)))
        fun _ _ _=>Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hun2:=sum_union_le_of_nonneg
        (Ωfin.filter (fun u=>¬ Squarefree (∏ j:Fin (r - 1),u j)))
        (Ωfin.filter (fun u=>(r:ℝ) - M< ∑ j:Fin (r - 1),Real.log (u j:ℝ) / α_s))
        (fun u=>∏ j:Fin (r - 1),((g (Real.log (u j:ℝ) / α_s))^2 / ((u j).totient:ℝ)))
        fun _=>Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hunion:=hun1.trans hun2
      have hcop_r:((r - 1:ℕ):ℝ)^2*(2 / (D₀:ℝ))*S2^(r - 1)≤(2*(r:ℝ)^2 / (D₀:ℝ))*S2^(r - 1):=by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS2.le (r - 1))
        have hsq:((r - 1:ℕ):ℝ)^2≤(r:ℝ)^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le 2
        rw [show 2*(r:ℝ)^2 / (D₀:ℝ)=(r:ℝ)^2*(2 / (D₀:ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      exact (hunion.trans (add_le_add (hcop_r1.trans hcop_r) (hcheb2.trans hcheb2_le))).trans_eq (by ring)
    have hsplit_G:=Finset.sum_filter_add_sum_filter_not Ω0
      (fun v=>Squarefree (∏ i,v i)∧ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ) - M)
      (fun v=>∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))
    have hGood_expand:∑ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))) *
          (S1^2 - 2*S1*badW v) =
        (∑ v∈GoodV,∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 -
          2*S1* ∑ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v:=by
      have h1:∀ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ))) *
            (S1^2 - 2*S1*badW v) =
          (∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 -
            2*S1*((∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v):=fun v _=>by ring
      rw [Finset.sum_congr rfl h1,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    have hbadW_sub:∑ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v ≤
        ∑ v∈ Ω0,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _=>div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _=>div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
    have hr1_le:((r - 1:ℕ):ℝ)≤(r:ℝ)^2:=by
      have:((r - 1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have h2S1_bad:2*S1* ∑ v∈GoodV,(∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*badW v ≤
        (4*(r:ℝ)^2 / (D₀:ℝ))*(S2^(r - 1)*S1^2):=by
      have h1:=mul_le_mul_of_nonneg_left (hbadW_sub.trans hbadW_sum) (by linarith:0≤2*S1)
      have h2:2*S1*((((r - 1:ℕ):ℝ)*(2 / (D₀:ℝ)))*S2^(r - 1)*S1) =
          (4*((r - 1:ℕ):ℝ) / (D₀:ℝ))*(S2^(r - 1)*S1^2):=by ring
      have h3:4*((r - 1:ℕ):ℝ) / (D₀:ℝ)≤4*(r:ℝ)^2 / (D₀:ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hD_pos.le
      have h4:=mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hS2.le (r - 1)) (sq_nonneg S1))
      linarith
    have hcomp_mul:=mul_le_mul_of_nonneg_right hGoodV_comp (sq_nonneg S1)
    have hsplit_mul:(∑ v∈GoodV,∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 +
        (∑ v∈ Ω0.filter (fun v=>¬ (Squarefree (∏ i,v i)∧ ∑ i:ι₀,Real.log (v i:ℝ) / α_s≤(r:ℝ) - M)),
          ∏ i:ι₀,((g (Real.log (v i:ℝ) / α_s))^2 / ((v i).totient:ℝ)))*S1^2 =
        S2^(r - 1)*S1^2:=by
      rw [← add_mul,hsplit_G,hΩ0_val]
    have hsum6:(4*(r:ℝ)^2 / (D₀:ℝ))*(S2^(r - 1)*S1^2) +
        (2*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*S2^(r - 1)*S1^2 =
        (6*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*(S2^(r - 1)*S1^2):=by ring
    linarith [hSZ2_ge,hGood_expand,hsplit_mul,h2S1_bad,hcomp_mul,hsum6]
lemma selberg_Q1_Q2_main {r K D₀ R:ℕ} (hr16:16≤ r) (hD:6≤ D₀) (hDr:4*r^2≤ D₀)
  (hR1:1≤ R) (hK_primes:∀ p:ℕ,p.Prime→ p≤ D₀→ p∣ K)
  {α_s:ℝ} (hα:0< α_s) (hR_eq:R= ⌊Real.exp ((r:ℝ)* α_s)⌋₊)
  {g:ℝ→ ℝ} (hg01:∀ u,0≤ g u∧ g u≤1)
  (hg_anti:AntitoneOn g (Set.Ici 0))
  (hg_supp:∀ u,u<0 ∨ (r:ℝ)^(1 / 4:ℝ)≤ u→ g u=0) :
  let M:ℝ:=(r:ℝ)^(1 / 4:ℝ)
  let U:=(Finset.Icc 1 ⌊Real.exp (M* α_s)⌋₊).filter (fun n=>Squarefree n∧ Nat.Coprime n K)
  let S2:=∑ n∈U,(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)
  let S1:=∑ n∈U,g (Real.log (n:ℝ) / α_s) / (n.totient:ℝ)
  let μ:=(∑ n∈U,(Real.log (n:ℝ) / α_s)*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
  let σ2:=(∑ n∈U,(Real.log (n:ℝ) / α_s)^2*(g (Real.log (n:ℝ) / α_s))^2 / (n.totient:ℝ)) / S2
  0< S2→0< S1→ μ≤1 / 3→ σ2≤2*(r:ℝ)^(1 / 2:ℝ) →
  let D:=D_set r K R
  let y:(Fin r→ ℕ)→ ℝ:=fun d=>∏ i:Fin r,g (Real.log (d i:ℝ) / α_s)
  let lam:(Fin r→ ℕ)→ ℝ:=fun d =>
   (ArithmeticFunction.moebius (∏ i,d i):ℝ)*((∏ i,d i:ℕ):ℝ) *
    ∑ w∈D.filter (fun w=>∀ i,d i∣ w i),y w / ((∏ i,w i).totient:ℝ)
  |(∑ d∈D,∑ e∈D,
    if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
     lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
    else 0) - S2^r| ≤ (20*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ))*S2^r ∧
  ∀ i₀:Fin r,
   |(∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
     if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
      lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
     else 0) - S2^(r - 1)*S1^2| ≤
    (200*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ))*(S2^(r - 1)*S1^2):=by
 intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam
 refine ⟨selberg_Q1_eval hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp hS2 hμ hσ2,fun i₀=>?_⟩
 have hy_nn:∀ d∈D,0≤ y d:=fun d _=>Finset.prod_nonneg fun i _=>(hg01 _).1
 have hy_anti:∀ u∈D,∀ w∈D,(∀ i,u i∣ w i)→ y w≤ y u:=by
  intro u hu w hw huw
  apply Finset.prod_le_prod (fun i _=>(hg01 _).1)
  intro i _
  have hu1:1≤ u i:=(Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
  have hw1:1≤ w i:=(Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) i)).1
  have hw_ge:u i≤ w i:=Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hw1) (huw i)
  exact hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast hu1)) hα.le)
   (div_nonneg (Real.log_nonneg (by exact_mod_cast hw1)) hα.le)
   (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
 have h1:=selberg_Q2_diag_approx hr16 hD hDr hR1 hK_primes i₀ y hy_nn hy_anti
 have h2:=selberg_Q2_decouple hr16 hD hDr hK_primes hα hR_eq hg01 hg_anti hg_supp i₀ hS2 hS1 hμ hσ2
 dsimp only at h1 h2
 set Target:=S2^(r - 1)*S1^2
 set S_Z2:=∑ u∈D0_set K R i₀,
  (∑ w0∈(Finset.Icc 1 R).filter (fun w0=>embedTuple i₀ u w0∈D),
   y (embedTuple i₀ u w0) / (w0.totient:ℝ))^2 / ((∏ i,u i).totient:ℝ)
 have hTarget_nn:0≤ Target:=mul_nonneg (pow_nonneg hS2.le _) (sq_nonneg S1)
 have hD_pos:(0:ℝ)< D₀:=by exact_mod_cast (by omega:0< D₀)
 have h1_le:(108*(r:ℝ)^2 / (D₀:ℝ))*S_Z2≤(108*(r:ℝ)^2 / (D₀:ℝ))*Target :=
  mul_le_mul_of_nonneg_left h2.1 (by positivity)
 have h2_abs:|S_Z2 - Target| ≤ (6*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*Target :=
  abs_le.mpr ⟨by linarith [h2.2],by linarith [h2.1,show (0:ℝ)≤(6*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*Target by positivity]⟩
 have htri:=abs_add_le
  ((∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
    if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
     lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
    else 0) - S_Z2) (S_Z2 - Target)
 rw [sub_add_sub_cancel] at htri
 have h18_20:(18:ℝ) / √(r:ℝ)≤20 / √(r:ℝ):=div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
 have h114_200:(114:ℝ)*(r:ℝ)^2 / (D₀:ℝ)≤200*(r:ℝ)^2 / (D₀:ℝ) :=
  div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
 have hsum_coeff:(108*(r:ℝ)^2 / (D₀:ℝ))*Target +
   (6*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*Target =
   (114*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*Target:=by ring
 have hfinal_coeff:(114*(r:ℝ)^2 / (D₀:ℝ)+18 / √(r:ℝ))*Target ≤
   (200*(r:ℝ)^2 / (D₀:ℝ)+20 / √(r:ℝ))*Target :=
  mul_le_mul_of_nonneg_right (by linarith) hTarget_nn
 dsimp only [D,lam] at htri ⊢
 linarith [htri,h1,h1_le,h2_abs,hsum_coeff,hfinal_coeff]
end B3G46Part2
theorem OMA.B3G46H4.sol2:OMA.B3G46H4.H2:=by
 intro r K D₀ R α_s g hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
  U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam cp
 have hmain:=B3G46Part2.selberg_Q1_Q2_main hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
 dsimp only [B3G46Part2.D_set] at hmain
 convert hmain hS2 hS1 hμ hσ2

namespace B3G46Part3
open scoped BigOperators Classical
private lemma interval_ap_count {a b:ℤ} (hab:a≤ b) {m:ℕ} (hm:1≤ m) (c:ZMod m) :
   |(((Finset.Icc a b).filter (fun n:ℤ=>(n:ZMod m)=c)).card:ℝ) -
     ((b - a+1:ℤ):ℝ) / (m:ℝ)| ≤ 1:=by
 have:NeZero m:=⟨by omega⟩
 have hm_pos:0< m:=by omega
 let r₀:ℕ:=(c - (a:ZMod m)).val
 have hr₀_lt:r₀< m:=ZMod.val_lt _
 let L:ℕ:=(b - a+1).toNat
 have hL_eq:(L:ℤ)=b - a+1:=Int.toNat_of_nonneg (by omega)
 let q:ℕ:=L / m
 let rem:ℕ:=L % m
 have hL_div:L=q*m+rem:=by
   dsimp only [q,rem]; rw [mul_comm]; exact (Nat.div_add_mod L m).symm
 have hrem_lt:rem< m:=Nat.mod_lt L hm_pos
 let K:ℕ:=if r₀< rem then q+1 else q
 have hcard:((Finset.Icc a b).filter (fun n:ℤ=>(n:ZMod m)=c)).card=K:=by
   rw [← Finset.card_range K]
   symm
   refine Finset.card_bij (fun k _=>a+((k*m+r₀:ℕ):ℤ)) ?_ ?_ ?_
   · intro k hk
     rw [Finset.mem_range] at hk
     have hkm_lt:k*m+r₀< L:=by
      dsimp only [K] at hk
      split_ifs at hk with hlt
      · have hk_le:k≤ q:=by omega
        rcases eq_or_lt_of_le hk_le with rfl | hkl
        · omega
        · have:(k+1)*m≤ q*m:=Nat.mul_le_mul_right m hkl
          nlinarith
      · have:(k+1)*m≤ q*m:=Nat.mul_le_mul_right m hk
        nlinarith
     refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
     push_cast
     have hm0:((m:ℕ):ZMod m)=0:=ZMod.natCast_self m
     rw [hm0,mul_zero,zero_add]
     have hr₀_cast:((r₀:ℕ):ZMod m)=c - (a:ZMod m):=ZMod.natCast_zmod_val _
     rw [hr₀_cast,add_sub_cancel]
   · intro k₁ _ k₂ _ heq
     have h1:(k₁*m+r₀:ℤ)=(k₂*m+r₀:ℤ):=by omega
     have h2:k₁*m=k₂*m:=by omega
     exact Nat.eq_of_mul_eq_mul_right hm_pos h2
   · intro n hn
     rw [Finset.mem_filter,Finset.mem_Icc] at hn
     let t:ℕ:=(n - a).toNat
     have ht_eq:(t:ℤ)=n - a:=Int.toNat_of_nonneg (by omega)
     have ht_lt:t< L:=by omega
     have ht_mod:(t:ZMod m)=(r₀:ZMod m):=by
      have h1:((t:ℤ):ZMod m)=(n:ZMod m) - (a:ZMod m):=by
        rw [ht_eq]; push_cast; rfl
      have hr₀_cast:((r₀:ℕ):ZMod m)=c - (a:ZMod m):=ZMod.natCast_zmod_val _
      rw [hr₀_cast,← hn.2]; simpa using h1
     have hmod_eq:t % m=r₀:=by
      have h1:=congrArg ZMod.val ht_mod
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hr₀_lt] at h1
      exact h1
     let k:ℕ:=t / m
     have ht_rep:k*m+r₀=t:=by
      dsimp only [k]; rw [mul_comm,← hmod_eq]; exact Nat.div_add_mod t m
     have hk_mem:k∈Finset.range K:=by
      rw [Finset.mem_range]; dsimp only [K]
      have hk_le:k≤ q:=Nat.div_le_div_right ht_lt.le
      split_ifs with hlt
      · omega
      · by_contra hge
        have hkq:k=q:=by omega
        rw [hkq] at ht_rep
        omega
     refine ⟨k,hk_mem,?_⟩
     omega
 rw [hcard,← hL_eq]
 have hm_rpos:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm_pos
 have hL_real:((L:ℤ):ℝ) / (m:ℝ)=(q:ℝ)+(rem:ℝ) / (m:ℝ):=by
   have h1:((L:ℤ):ℝ)=(q:ℝ)*(m:ℝ)+(rem:ℝ):=by exact_mod_cast hL_div
   rw [h1,add_div,mul_div_cancel_right₀ _ hm_rpos.ne']
 rw [hL_real]
 have hrem_nn:(0:ℝ)≤(rem:ℝ) / (m:ℝ):=by positivity
 have hrem_le:(rem:ℝ) / (m:ℝ)≤1:=by
   rw [div_le_one hm_rpos]; exact_mod_cast hrem_lt.le
 dsimp only [K]
 split_ifs
 · push_cast; rw [abs_le]; constructor <;> linarith
 · rw [abs_le]; constructor <;> linarith
private lemma eq_of_squarefree_primeFactors_eq {a b:ℕ} (ha:Squarefree a) (hb:Squarefree b)
  (heq:a.primeFactors=b.primeFactors):a=b:=by
 have ha_prod:∏ p∈a.primeFactors,p=a:=by
  have h1:=Nat.prod_factorization_pow_eq_self ha.ne_zero
  rw [Finsupp.prod,Nat.support_factorization] at h1
  conv_rhs=>rw [← h1]
  apply Finset.prod_congr rfl; intro p hp
  have hpp:=Nat.prime_of_mem_primeFactors hp
  have hle1:a.factorization p≤1:=by
   by_contra hgt
   have h2:p^2∣ a:=(hpp.pow_dvd_iff_le_factorization ha.ne_zero).mpr (by omega)
   exact hpp.not_isUnit (ha p (by rwa [sq] at h2))
  have hge1:1≤ a.factorization p:=by
   have:=(hpp.dvd_iff_one_le_factorization ha.ne_zero).mp (Nat.dvd_of_mem_primeFactors hp)
   exact this
  have:a.factorization p=1:=by omega
  rw [this,pow_one]
 have hb_prod:∏ p∈b.primeFactors,p=b:=by
  have h1:=Nat.prod_factorization_pow_eq_self hb.ne_zero
  rw [Finsupp.prod,Nat.support_factorization] at h1
  conv_rhs=>rw [← h1]
  apply Finset.prod_congr rfl; intro p hp
  have hpp:=Nat.prime_of_mem_primeFactors hp
  have hle1:b.factorization p≤1:=by
   by_contra hgt
   have h2:p^2∣ b:=(hpp.pow_dvd_iff_le_factorization hb.ne_zero).mpr (by omega)
   exact hpp.not_isUnit (hb p (by rwa [sq] at h2))
  have hge1:1≤ b.factorization p :=
   (hpp.dvd_iff_one_le_factorization hb.ne_zero).mp (Nat.dvd_of_mem_primeFactors hp)
  have:b.factorization p=1:=by omega
  rw [this,pow_one]
 rw [← ha_prod,← hb_prod,heq]
private lemma crt_system_int {ι:Type*} [DecidableEq ι] (s:Finset ι)
  (m:ι→ ℕ) (hcop:∀ i∈s,∀ j∈s,i ≠ j→ Nat.Coprime (m i) (m j))
  (a:ι→ ℤ) :
  ∃ c:ZMod (∏ i∈s,m i),∀ n:ℤ,
    (n:ZMod (∏ i∈s,m i))=c ↔ ∀ i∈s,(m i:ℤ)∣ n - a i:=by
 induction s using Finset.induction_on with
 | empty =>
  refine ⟨0,fun n=>?_⟩
  simp; exact Subsingleton.elim _ _
 | @insert i s hi ih =>
  have hcop_s:∀ j∈s,∀ k∈s,j ≠ k→ Nat.Coprime (m j) (m k):=fun j hj k hk hjk =>
    hcop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
  obtain ⟨c_s,hc_s⟩:=ih hcop_s
  have hcop_iM:Nat.Coprime (m i) (∏ j∈s,m j) :=
    Nat.coprime_prod_right_iff.mpr fun j hj =>
      hcop i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (fun heq=>hi (heq ▸ hj))
  let e:=ZMod.chineseRemainder hcop_iM
  rw [Finset.prod_insert hi]
  refine ⟨e.symm ((a i:ZMod (m i)),c_s),fun n=>?_⟩
  have he_int:e (n:ZMod (m i* ∏ j∈s,m j))=((n:ZMod (m i)),(n:ZMod (∏ j∈s,m j))) :=
    map_intCast e n
  constructor
  · intro h
    have h2:=congrArg e h
    rw [he_int,e.apply_symm_apply] at h2
    have h_fst:(n:ZMod (m i))=(a i:ZMod (m i)):=congrArg Prod.fst h2
    have h_snd:(n:ZMod (∏ j∈s,m j))=c_s:=congrArg Prod.snd h2
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact (ZMod.intCast_eq_intCast_iff_dvd_sub (a j) n (m j)).mp h_fst.symm
    · exact (hc_s n).mp h_snd j hjs
  · intro h
    apply e.injective
    rw [he_int,e.apply_symm_apply]
    ext
    · exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (a i) n (m i)).mpr (h i (Finset.mem_insert_self i s))).symm
    · exact (hc_s n).mpr fun j hj=>h j (Finset.mem_insert_of_mem hj)
private lemma crt_unit_system_nat {ι:Type*} [DecidableEq ι] (s:Finset ι)
  (m:ι→ ℕ) (hcop:∀ i∈s,∀ j∈s,i ≠ j→ Nat.Coprime (m i) (m j))
  (u:∀ i,(ZMod (m i))ˣ) :
  ∃ U:(ZMod (∏ i∈s,m i))ˣ,∀ p:ℕ,
    (p:ZMod (∏ i∈s,m i))=(U:ZMod (∏ i∈s,m i)) ↔
      ∀ i∈s,(p:ZMod (m i))=((u i:(ZMod (m i))ˣ):ZMod (m i)):=by
 induction s using Finset.induction_on with
 | empty =>
  refine ⟨1,fun p=>?_⟩
  simp; exact Subsingleton.elim _ _
 | @insert i s hi ih =>
  have hcop_s:∀ j∈s,∀ k∈s,j ≠ k→ Nat.Coprime (m j) (m k):=fun j hj k hk hjk =>
    hcop j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
  obtain ⟨U_s,hU_s⟩:=ih hcop_s
  have hcop_iM:Nat.Coprime (m i) (∏ j∈s,m j) :=
    Nat.coprime_prod_right_iff.mpr fun j hj =>
      hcop i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (fun heq=>hi (heq ▸ hj))
  let e:=ZMod.chineseRemainder hcop_iM
  let u_prod:(ZMod (m i) × ZMod (∏ j∈s,m j))ˣ :=
    ⟨((u i:ZMod (m i)),(U_s:ZMod (∏ j∈s,m j))),
     ((↑(u i)⁻¹:ZMod (m i)),(↑U_s⁻¹:ZMod (∏ j∈s,m j))),
     by ext <;> simp,by ext <;> simp⟩
  let U:(ZMod (m i* ∏ j∈s,m j))ˣ:=Units.map e.symm.toMonoidHom u_prod
  rw [Finset.prod_insert hi]
  refine ⟨U,fun p=>?_⟩
  have he_nat:e (p:ZMod (m i* ∏ j∈s,m j))=((p:ZMod (m i)),(p:ZMod (∏ j∈s,m j))) :=
    map_natCast e p
  have hU_val:e (U:ZMod (m i* ∏ j∈s,m j))=((u i:ZMod (m i)),(U_s:ZMod (∏ j∈s,m j))):=by
    change e (e.symm ((u i:ZMod (m i)),(U_s:ZMod (∏ j∈s,m j))))= _
    exact e.apply_symm_apply _
  constructor
  · intro h
    have h2:=congrArg e h
    rw [he_nat,hU_val] at h2
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact congrArg Prod.fst h2
    · exact (hU_s p).mp (congrArg Prod.snd h2) j hjs
  · intro h
    apply e.injective
    rw [he_nat,hU_val]
    ext
    · exact h i (Finset.mem_insert_self i s)
    · exact (hU_s p).mpr fun j hj=>h j (Finset.mem_insert_of_mem hj)
private lemma card_G1_prime {r s p:ℕ} [NeZero s] (hs:s.Prime) (hsp:¬ s∣ p) (h:Fin r→ ℕ) :
  ((Finset.univ:Finset (ZMod s)).filter
     (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod s)*(p:ZMod s)))).card =
    s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card:=by
 have:Fact s.Prime:=⟨hs⟩
 have hp0:(p:ZMod s) ≠ 0:=by
  intro h0; exact hsp ((ZMod.natCast_eq_zero_iff p s).mp h0)
 let forb:Finset (ZMod s):=Finset.univ.image (fun i:Fin r=>-((h i:ZMod s)*(p:ZMod s)))
 have hforb_card:forb.card=(Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card:=by
  have hrew:forb=(Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).image (fun x=>-(x*(p:ZMod s))):=by
    ext y; simp [forb]
  rw [hrew,Finset.card_image_of_injective]
  intro x₁ x₂ heq
  have h1:x₁*(p:ZMod s)=x₂*(p:ZMod s):=neg_inj.mp heq
  exact mul_right_cancel₀ hp0 h1
 have hflt:(Finset.univ:Finset (ZMod s)).filter
    (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod s)*(p:ZMod s))) =
    (Finset.univ:Finset (ZMod s)) \ forb:=by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_image,forb,
    isUnit_iff_ne_zero,not_exists]
  constructor
  · intro h i heq
    have:=h i
    rw [← heq,neg_add_cancel] at this
    exact this rfl
  · intro h i h0
    exact h i (eq_neg_of_add_eq_zero_left h0).symm
 rw [hflt,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ZMod.card s,hforb_card]
private lemma card_G2_prime {r s q:ℕ} [NeZero s] (hs:s.Prime) (hsq:¬ s∣ q) (h:Fin r→ ℕ) (i₀:Fin r) :
    ((Finset.univ:Finset ((ZMod s)ˣ)).filter
        (fun u:(ZMod s)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod s)+((h i:ZMod s) - (h i₀:ZMod s))*(u:ZMod s)))).card =
      s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card:=by
  have:Fact s.Prime:=⟨hs⟩
  have hq0:(q:ZMod s) ≠ 0:=by
    intro h0; exact hsq ((ZMod.natCast_eq_zero_iff q s).mp h0)
  let forb:Finset (ZMod s):=Finset.univ.image (fun i:Fin r=>(h i:ZMod s))
  have hbij:((Finset.univ:Finset ((ZMod s)ˣ)).filter
        (fun u:(ZMod s)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod s)+((h i:ZMod s) - (h i₀:ZMod s))*(u:ZMod s)))).card =
      ((Finset.univ:Finset (ZMod s)) \ forb).card:=by
    refine Finset.card_bij (fun u _=>(h i₀:ZMod s) - (q:ZMod s)*((u:ZMod s)⁻¹)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_sdiff,Finset.mem_image]
      refine ⟨Finset.mem_univ _,?_⟩
      rintro ⟨i,_,heq⟩
      have hui:(u:ZMod s) ≠ 0:=u.isUnit.ne_zero
      have hunit:=hu.2 i
      rw [isUnit_iff_ne_zero] at hunit
      have hzero:(q:ZMod s)+((h i:ZMod s) - (h i₀:ZMod s))*(u:ZMod s)=0:=by
        rw [heq]
        calc (q:ZMod s)+((h i₀:ZMod s) - (q:ZMod s)*(u:ZMod s)⁻¹ - (h i₀:ZMod s))*(u:ZMod s)
            = (q:ZMod s) - (q:ZMod s)*((u:ZMod s)⁻¹*(u:ZMod s)):=by ring
          _=(q:ZMod s) - (q:ZMod s)*1:=by rw [inv_mul_cancel₀ hui]
          _=0:=by ring
      exact hunit hzero
    · intro u₁ _ u₂ _ heq
      have h1:(q:ZMod s)*(u₁:ZMod s)⁻¹=(q:ZMod s)*(u₂:ZMod s)⁻¹:=sub_right_inj.mp heq
      have h2:(u₁:ZMod s)⁻¹=(u₂:ZMod s)⁻¹:=mul_left_cancel₀ hq0 h1
      exact Units.ext (inv_inj.mp h2)
    · intro x hx
      rw [Finset.mem_sdiff,Finset.mem_image] at hx
      have hx_ne:x ≠ (h i₀:ZMod s):=fun heq=>hx.2 ⟨i₀,Finset.mem_univ _,heq.symm⟩
      have hdiff_ne:(h i₀:ZMod s) - x ≠ 0:=sub_ne_zero.mpr hx_ne.symm
      let uval:ZMod s:=(q:ZMod s)*((h i₀:ZMod s) - x)⁻¹
      have huval_ne:uval ≠ 0:=mul_ne_zero hq0 (inv_ne_zero hdiff_ne)
      let u:(ZMod s)ˣ:=Units.mk0 uval huval_ne
      have hu_inv:(u:ZMod s)⁻¹=((h i₀:ZMod s) - x)*(q:ZMod s)⁻¹:=by
        change ((q:ZMod s)*((h i₀:ZMod s) - x)⁻¹)⁻¹= _
        rw [mul_inv,inv_inv,mul_comm]
      have hpsi:(h i₀:ZMod s) - (q:ZMod s)*(u:ZMod s)⁻¹=x:=by
        rw [hu_inv]
        calc (h i₀:ZMod s) - (q:ZMod s)*(((h i₀:ZMod s) - x)*(q:ZMod s)⁻¹)
            = (h i₀:ZMod s) - ((h i₀:ZMod s) - x)*((q:ZMod s)*(q:ZMod s)⁻¹):=by ring
          _=(h i₀:ZMod s) - ((h i₀:ZMod s) - x)*1:=by rw [mul_inv_cancel₀ hq0]
          _=x:=by ring
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>?_⟩,hpsi⟩
      rw [isUnit_iff_ne_zero]
      intro h0
      have hu0:(u:ZMod s) ≠ 0:=u.ne_zero
      have hmul:=congrArg (·*(u:ZMod s)⁻¹) h0
      simp only [zero_mul,add_mul,mul_assoc,mul_inv_cancel₀ hu0,mul_one] at hmul
      have hxi:(h i:ZMod s)=x:=by
        rw [← hpsi]
        have h1:(h i:ZMod s) - (h i₀:ZMod s)= -(q:ZMod s)*(u:ZMod s)⁻¹:=by
          have:(q:ZMod s)*(u:ZMod s)⁻¹+((h i:ZMod s) - (h i₀:ZMod s))=0:=hmul
          calc (h i:ZMod s) - (h i₀:ZMod s)= -((q:ZMod s)*(u:ZMod s)⁻¹):=eq_neg_of_add_eq_zero_right this
            _= -(q:ZMod s)*(u:ZMod s)⁻¹:=by ring
        calc (h i:ZMod s)=(h i₀:ZMod s)+((h i:ZMod s) - (h i₀:ZMod s)):=by ring
          _=(h i₀:ZMod s) - (q:ZMod s)*(u:ZMod s)⁻¹:=by rw [h1]; ring
      exact hx.2 ⟨i,Finset.mem_univ _,hxi⟩
  rw [hbij,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ZMod.card s]
private lemma card_G1_mul {r a b p:ℕ} [NeZero a] [NeZero b] (hcop:Nat.Coprime a b) (h:Fin r→ ℕ) :
   ((Finset.univ:Finset (ZMod (a*b))).filter
      (fun x=>∀ i:Fin r,IsUnit (x+(h i:ZMod (a*b))*(p:ZMod (a*b))))).card =
     ((Finset.univ:Finset (ZMod a)).filter
      (fun x=>∀ i:Fin r,IsUnit (x+(h i:ZMod a)*(p:ZMod a)))).card *
     ((Finset.univ:Finset (ZMod b)).filter
      (fun x=>∀ i:Fin r,IsUnit (x+(h i:ZMod b)*(p:ZMod b)))).card:=by
 let e:=ZMod.chineseRemainder hcop
 rw [← Finset.card_product]
 refine Finset.card_bij (fun x _=>e x) ?_ ?_ ?_
 · intro x hx
   rw [Finset.mem_filter] at hx
   rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
   refine ⟨⟨Finset.mem_univ _,fun i=>?_⟩,⟨Finset.mem_univ _,fun i=>?_⟩⟩
   · have hu:IsUnit (e (x+(h i:ZMod (a*b))*(p:ZMod (a*b)))):=(hx.2 i).map e.toMonoidHom
     have hev:e (x+(h i:ZMod (a*b))*(p:ZMod (a*b))) =
       ((e x).1+(h i:ZMod a)*(p:ZMod a),(e x).2+(h i:ZMod b)*(p:ZMod b)):=by
      rw [map_add,map_mul,map_natCast,map_natCast]; rfl
     rw [hev] at hu
     exact (Prod.isUnit_iff.mp hu).1
   · have hu:IsUnit (e (x+(h i:ZMod (a*b))*(p:ZMod (a*b)))):=(hx.2 i).map e.toMonoidHom
     have hev:e (x+(h i:ZMod (a*b))*(p:ZMod (a*b))) =
       ((e x).1+(h i:ZMod a)*(p:ZMod a),(e x).2+(h i:ZMod b)*(p:ZMod b)):=by
      rw [map_add,map_mul,map_natCast,map_natCast]; rfl
     rw [hev] at hu
     exact (Prod.isUnit_iff.mp hu).2
 · intro x₁ _ x₂ _ heq; exact e.injective heq
 · intro y hy
   rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hy
   refine ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>?_⟩,e.apply_symm_apply y⟩
   have hprod:IsUnit (y.1+(h i:ZMod a)*(p:ZMod a),y.2+(h i:ZMod b)*(p:ZMod b)) :=
     Prod.isUnit_iff.mpr ⟨hy.1.2 i,hy.2.2 i⟩
   have hu:IsUnit (e.symm (y.1+(h i:ZMod a)*(p:ZMod a),y.2+(h i:ZMod b)*(p:ZMod b))) :=
     hprod.map e.symm.toMonoidHom
   have hev:e.symm (y.1+(h i:ZMod a)*(p:ZMod a),y.2+(h i:ZMod b)*(p:ZMod b)) =
      e.symm y+(h i:ZMod (a*b))*(p:ZMod (a*b)):=by
     apply e.injective
     rw [e.apply_symm_apply,map_add,map_mul,map_natCast,map_natCast,e.apply_symm_apply]; rfl
   rwa [hev] at hu
private lemma card_G2_mul {r a b q:ℕ} [NeZero a] [NeZero b] (hcop:Nat.Coprime a b)
   (h:Fin r→ ℕ) (i₀:Fin r) :
   ((Finset.univ:Finset ((ZMod (a*b))ˣ)).filter
      (fun u:(ZMod (a*b))ˣ=>∀ i:Fin r,IsUnit ((q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*(u:ZMod (a*b))))).card =
     ((Finset.univ:Finset ((ZMod a)ˣ)).filter
      (fun u:(ZMod a)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*(u:ZMod a)))).card *
     ((Finset.univ:Finset ((ZMod b)ˣ)).filter
      (fun u:(ZMod b)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*(u:ZMod b)))).card:=by
 let e:=ZMod.chineseRemainder hcop
 let eU:(ZMod (a*b))ˣ ≃ (ZMod a)ˣ × (ZMod b)ˣ :=
   (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
 rw [← Finset.card_product]
 refine Finset.card_bij (fun u _=>eU u) ?_ ?_ ?_
 · intro u hu
   rw [Finset.mem_filter] at hu
   rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter]
   have hval:e (u:ZMod (a*b))=(((eU u).1:ZMod a),((eU u).2:ZMod b)):=rfl
   refine ⟨⟨Finset.mem_univ _,fun i=>?_⟩,⟨Finset.mem_univ _,fun i=>?_⟩⟩
   · have hu':IsUnit (e ((q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*(u:ZMod (a*b)))) :=
      (hu.2 i).map e.toMonoidHom
     have hev:e ((q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*(u:ZMod (a*b))) =
       ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*((eU u).1:ZMod a),
        (q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*((eU u).2:ZMod b)):=by
      rw [map_add,map_mul,map_sub,map_natCast,map_natCast,map_natCast,hval]; rfl
     rw [hev] at hu'
     exact (Prod.isUnit_iff.mp hu').1
   · have hu':IsUnit (e ((q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*(u:ZMod (a*b)))) :=
      (hu.2 i).map e.toMonoidHom
     have hev:e ((q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*(u:ZMod (a*b))) =
       ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*((eU u).1:ZMod a),
        (q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*((eU u).2:ZMod b)):=by
      rw [map_add,map_mul,map_sub,map_natCast,map_natCast,map_natCast,hval]; rfl
     rw [hev] at hu'
     exact (Prod.isUnit_iff.mp hu').2
 · intro u₁ _ u₂ _ heq; exact eU.injective heq
 · intro v hv
   rw [Finset.mem_product,Finset.mem_filter,Finset.mem_filter] at hv
   refine ⟨eU.symm v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>?_⟩,eU.apply_symm_apply v⟩
   have hval:e ((eU.symm v:(ZMod (a*b))ˣ):ZMod (a*b))=((v.1:ZMod a),(v.2:ZMod b)):=by
     have h1:eU (eU.symm v)=v:=eU.apply_symm_apply v
     change (((eU (eU.symm v)).1:ZMod a),((eU (eU.symm v)).2:ZMod b))= _
     rw [h1]
   have hprod:IsUnit ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*(v.1:ZMod a),
      (q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*(v.2:ZMod b)) :=
     Prod.isUnit_iff.mpr ⟨hv.1.2 i,hv.2.2 i⟩
   have hu:IsUnit (e.symm ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*(v.1:ZMod a),
      (q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*(v.2:ZMod b))) :=
     hprod.map e.symm.toMonoidHom
   have hev:e.symm ((q:ZMod a)+((h i:ZMod a) - (h i₀:ZMod a))*(v.1:ZMod a),
      (q:ZMod b)+((h i:ZMod b) - (h i₀:ZMod b))*(v.2:ZMod b)) =
      (q:ZMod (a*b))+((h i:ZMod (a*b)) - (h i₀:ZMod (a*b)))*((eU.symm v:(ZMod (a*b))ˣ):ZMod (a*b)):=by
     apply e.injective
     rw [e.apply_symm_apply,map_add,map_mul,map_sub,map_natCast,map_natCast,map_natCast,hval]; rfl
   rwa [hev] at hu
private lemma card_G1_eq_of_eq {r m n p:ℕ} [NeZero m] [NeZero n] (hmn:m=n) (h:Fin r→ ℕ) :
  ((Finset.univ:Finset (ZMod m)).filter
   (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod m)*(p:ZMod m)))).card =
  ((Finset.univ:Finset (ZMod n)).filter
   (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod n)*(p:ZMod n)))).card:=by
 subst hmn; rfl
private lemma card_G2_eq_of_eq {r m n q:ℕ} [NeZero m] [NeZero n] (hmn:m=n) (h:Fin r→ ℕ) (i₀:Fin r) :
  ((Finset.univ:Finset ((ZMod m)ˣ)).filter
   (fun u:(ZMod m)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod m)+((h i:ZMod m) - (h i₀:ZMod m))*(u:ZMod m)))).card =
  ((Finset.univ:Finset ((ZMod n)ˣ)).filter
   (fun u:(ZMod n)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod n)+((h i:ZMod n) - (h i₀:ZMod n))*(u:ZMod n)))).card:=by
 subst hmn; rfl
private lemma card_G1_squarefree {r W p:ℕ} [NeZero W] (hW_sqf:Squarefree W)
  (hWp:∀ s∈W.primeFactors,¬ s∣ p) (h:Fin r→ ℕ) :
  ((Finset.univ:Finset (ZMod W)).filter
    (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod W)*(p:ZMod W)))).card =
   ∏ s∈W.primeFactors,(s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card):=by
 induction hcard:W.primeFactors.card generalizing W with
 | zero =>
  have hW1:W=1 :=
   eq_of_squarefree_primeFactors_eq hW_sqf squarefree_one (by simp [Finset.card_eq_zero.mp hcard])
  subst hW1
  rw [Finset.filter_true_of_mem (fun _ _ _=>isUnit_of_subsingleton _)]
  simp
 | succ k ih =>
  have hne:W.primeFactors.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨s,hs⟩:=hne
  have hsp:s.Prime:=Nat.prime_of_mem_primeFactors hs
  have hsdvd:s∣ W:=Nat.dvd_of_mem_primeFactors hs
  let W':ℕ:=W / s
  have hW_eq:W=s*W':=(Nat.mul_div_cancel' hsdvd).symm
  have hW'_sqf:Squarefree W':=hW_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hsdvd)
  have hcop:Nat.Coprime s W':=by
   rw [hW_eq,Nat.squarefree_mul_iff] at hW_sqf
   exact hW_sqf.1
  have hpf_eq:W.primeFactors=insert s W'.primeFactors:=by
   rw [hW_eq,Nat.primeFactors_mul hsp.ne_zero hW'_sqf.ne_zero,hsp.primeFactors]
   simp
  have hs_not:s ∉ W'.primeFactors:=fun hmem =>
   hsp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hcard':W'.primeFactors.card=k:=by
   rw [hpf_eq,Finset.card_insert_of_notMem hs_not] at hcard; omega
  have hW'p:∀ t∈W'.primeFactors,¬ t∣ p:=fun t ht =>
   hWp t (hpf_eq ▸ Finset.mem_insert_of_mem ht)
  have:NeZero s:=⟨hsp.ne_zero⟩
  have:NeZero W':=⟨hW'_sqf.ne_zero⟩
  rw [hpf_eq,Finset.prod_insert hs_not]
  have hmul:=card_G1_mul hcop h (p:=p)
  have h1:=card_G1_prime hsp (hWp s hs) h
  have h2:=ih hW'_sqf hW'p hcard'
  rw [card_G1_eq_of_eq hW_eq h,hmul,h1,h2]
private lemma card_G2_squarefree {r W q:ℕ} [NeZero W] (hW_sqf:Squarefree W)
  (hWq:∀ s∈W.primeFactors,¬ s∣ q) (h:Fin r→ ℕ) (i₀:Fin r) :
  ((Finset.univ:Finset ((ZMod W)ˣ)).filter
    (fun u:(ZMod W)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod W)+((h i:ZMod W) - (h i₀:ZMod W))*(u:ZMod W)))).card =
   ∏ s∈W.primeFactors,(s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card):=by
 induction hcard:W.primeFactors.card generalizing W with
 | zero =>
  have hW1:W=1 :=
   eq_of_squarefree_primeFactors_eq hW_sqf squarefree_one (by simp [Finset.card_eq_zero.mp hcard])
  subst hW1
  rw [Finset.filter_true_of_mem (fun _ _ _=>isUnit_of_subsingleton _)]
  simp
 | succ k ih =>
  have hne:W.primeFactors.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨s,hs⟩:=hne
  have hsp:s.Prime:=Nat.prime_of_mem_primeFactors hs
  have hsdvd:s∣ W:=Nat.dvd_of_mem_primeFactors hs
  let W':ℕ:=W / s
  have hW_eq:W=s*W':=(Nat.mul_div_cancel' hsdvd).symm
  have hW'_sqf:Squarefree W':=hW_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hsdvd)
  have hcop:Nat.Coprime s W':=by
   rw [hW_eq,Nat.squarefree_mul_iff] at hW_sqf
   exact hW_sqf.1
  have hpf_eq:W.primeFactors=insert s W'.primeFactors:=by
   rw [hW_eq,Nat.primeFactors_mul hsp.ne_zero hW'_sqf.ne_zero,hsp.primeFactors]
   simp
  have hs_not:s ∉ W'.primeFactors:=fun hmem =>
   hsp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hcard':W'.primeFactors.card=k:=by
   rw [hpf_eq,Finset.card_insert_of_notMem hs_not] at hcard; omega
  have hW'q:∀ t∈W'.primeFactors,¬ t∣ q:=fun t ht =>
   hWq t (hpf_eq ▸ Finset.mem_insert_of_mem ht)
  have:NeZero s:=⟨hsp.ne_zero⟩
  have:NeZero W':=⟨hW'_sqf.ne_zero⟩
  rw [hpf_eq,Finset.prod_insert hs_not]
  have hmul:=card_G2_mul hcop h i₀ (q:=q)
  have h1:=card_G2_prime hsp (hWq s hs) h i₀
  have h2:=ih hW'_sqf hW'q hcard'
  rw [card_G2_eq_of_eq hW_eq h i₀,hmul,h1,h2]
private noncomputable def sieveWeight {r:ℕ} (h:Fin r→ ℕ) (T:Finset ℤ) (W:ℕ)
  (D:Finset (Fin r→ ℕ)) (lam:(Fin r→ ℕ)→ ℝ) (p:ℕ) (n:ℤ):ℝ :=
 if n∈T∧ ∀ i:Fin r,IsUnit (((n+(h i:ℤ)*(p:ℤ)):ℤ):ZMod W) then
  (∑ d∈D.filter (fun d=>∀ i:Fin r,(d i:ℤ)∣ n+(h i:ℤ)*(p:ℤ)),lam d)^2
 else 0
private lemma no_cross_prime_dvd {r K D₀ R p:ℕ}
   (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)
   (h2r2:2*r^2≤ D₀) (hp:p.Prime) (hRp:R< p)
   (h:Fin r→ ℕ) (hh_inj:Function.Injective h) (hh_le:∀ i,h i≤2*r^2)
   {d e:Fin r→ ℕ} (_hd_sqf:Squarefree (∏ i,d i)) (hd_cop:Nat.Coprime (∏ i,d i) K)
   (hd_le:∏ i,d i≤ R) (hd_pos:∀ i,1≤ d i)
   {n:ℤ} {i j:Fin r} (hij:i ≠ j)
   (hdi:(d i:ℤ)∣ n+(h i:ℤ)*(p:ℤ)) (hej:(e j:ℤ)∣ n+(h j:ℤ)*(p:ℤ)) :
   Nat.Coprime (d i) (e j):=by
 by_contra hnc
 obtain ⟨s,hsp,hsgcd⟩:=Nat.exists_prime_and_dvd hnc
 have hsd:s∣ d i:=hsgcd.trans (Nat.gcd_dvd_left _ _)
 have hse:s∣ e j:=hsgcd.trans (Nat.gcd_dvd_right _ _)
 have hs_gt:D₀< s:=by
   by_contra hle
   have hs_prod:s∣ ∏ k,d k:=hsd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
   have:=Nat.dvd_gcd hs_prod (hD_primes s hsp (by omega))
   rw [hd_cop.gcd_eq_one] at this; exact hsp.not_dvd_one this
 have hs_leR:s≤ R:=by
   have hpos:0< ∏ k,d k:=Finset.prod_pos fun k _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos k)
   exact (Nat.le_of_dvd hpos (hsd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))).trans hd_le
 have hsd_z:(s:ℤ)∣ n+(h i:ℤ)*(p:ℤ):=(Int.natCast_dvd_natCast.mpr hsd).trans hdi
 have hse_z:(s:ℤ)∣ n+(h j:ℤ)*(p:ℤ):=(Int.natCast_dvd_natCast.mpr hse).trans hej
 have hsub:(s:ℤ)∣((h i:ℤ) - (h j:ℤ))*(p:ℤ):=by
   have h1:=dvd_sub hsd_z hse_z
   simpa [sub_mul] using h1
 have hsp_int:Prime (s:ℤ):=Nat.prime_iff_prime_int.mp hsp
 rcases hsp_int.dvd_or_dvd hsub with hdiff | hsp_z
 · have hnat:s∣((h i:ℤ) - (h j:ℤ)).natAbs:=Int.natCast_dvd.mp hdiff
   have hne:((h i:ℤ) - (h j:ℤ)).natAbs ≠ 0:=by
    intro h0; exact hij (hh_inj (by omega))
   have hle:((h i:ℤ) - (h j:ℤ)).natAbs≤2*r^2:=by
    have hi:=hh_le i; have hj:=hh_le j; omega
   have hs_le_abs:s≤((h i:ℤ) - (h j:ℤ)).natAbs:=Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnat
   omega
 · have hsp_nat:s∣ p:=Int.natCast_dvd_natCast.mp hsp_z
   have hs_eq_p:s=p:=(hp.eq_one_or_self_of_dvd s hsp_nat).resolve_left hsp.ne_one
   omega
private lemma pointwise_w_bound {r K D₀ R W p:ℕ}
    (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)
    (h2r2:2*r^2≤ D₀) (hp:p.Prime) (hRp:R< p)
    (h:Fin r→ ℕ) (hh_inj:Function.Injective h) (hh_le:∀ i,h i≤2*r^2)
    (T:Finset ℤ) (D:Finset (Fin r→ ℕ))
    (hD_props:∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧ Nat.Coprime (∏ i,d i) K∧ ∏ i,d i≤ R)
    (lam:(Fin r→ ℕ)→ ℝ) (Λ:ℝ) (hΛ_nn:0≤ Λ) (hΛ:∀ d∈D,|lam d| ≤ Λ) :
    (∀ n,0≤ sieveWeight h T W D lam p n) ∧
    (∀ n,n ∉ T→ sieveWeight h T W D lam p n=0) ∧
    (∀ n,sieveWeight h T W D lam p n≤((R:ℝ)* Λ)^2):=by
  refine ⟨fun n=>?_,fun n hn=>?_,fun n=>?_⟩
  · dsimp only [sieveWeight]; split_ifs; exact sq_nonneg _; exact le_rfl
  · dsimp only [sieveWeight]; rw [if_neg]; exact fun h1=>hn h1.1
  · dsimp only [sieveWeight]
    split_ifs with hcond
    · set F:=D.filter (fun d=>∀ i:Fin r,(d i:ℤ)∣ n+(h i:ℤ)*(p:ℤ))
      have hcard_F:F.card≤ R:=by
        have hinj:Set.InjOn (fun d:Fin r→ ℕ=>∏ i,d i) (F:Set (Fin r→ ℕ)):=by
          intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_coe,Finset.mem_filter] at hd₁ hd₂
          have hp₁:=hD_props d₁ hd₁.1
          have hp₂:=hD_props d₂ hd₂.1
          funext i
          have hsq1:Squarefree (d₁ i):=hp₁.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem d₁ (Finset.mem_univ i))
          have hsq2:Squarefree (d₂ i):=hp₂.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem d₂ (Finset.mem_univ i))
          apply eq_of_squarefree_primeFactors_eq hsq1 hsq2
          ext s
          simp only [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hsp,hsd1,_⟩
            dsimp only at heq
            have hs_prod:s∣ ∏ j,d₂ j:=heq ▸ hsd1.trans (Finset.dvd_prod_of_mem d₁ (Finset.mem_univ i))
            obtain ⟨j,_,hsd2⟩:=(Prime.dvd_finsetProd_iff hsp.prime d₂).mp hs_prod
            have hij:i=j:=by
              by_contra hne
              have hcop:=no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
                hp₁.2.1 hp₁.2.2.1 hp₁.2.2.2 hp₁.1 hne (hd₁.2 i) (hd₂.2 j)
              exact hsp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hsd1 hsd2)
            subst hij
            exact ⟨hsp,hsd2,(by have:=hp₂.1 i; omega)⟩
          · rintro ⟨hsp,hsd2,_⟩
            dsimp only at heq
            have hs_prod:s∣ ∏ j,d₁ j:=heq.symm ▸ hsd2.trans (Finset.dvd_prod_of_mem d₂ (Finset.mem_univ i))
            obtain ⟨j,_,hsd1⟩:=(Prime.dvd_finsetProd_iff hsp.prime d₁).mp hs_prod
            have hij:i=j:=by
              by_contra hne
              have hcop:=no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
                hp₂.2.1 hp₂.2.2.1 hp₂.2.2.2 hp₂.1 hne (hd₂.2 i) (hd₁.2 j)
              exact hsp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hsd2 hsd1)
            subst hij
            exact ⟨hsp,hsd1,(by have:=hp₁.1 i; omega)⟩
        have hmaps:Set.MapsTo (fun d:Fin r→ ℕ=>∏ i,d i) (F:Set (Fin r→ ℕ)) ((Finset.Icc 1 R:Finset ℕ):Set ℕ):=by
          intro d hd
          rw [Finset.mem_coe,Finset.mem_filter] at hd
          have hpd:=hD_props d hd.1
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
            ⟨Finset.prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i),hpd.2.2.2⟩)
        have hle:=Finset.card_le_card_of_injOn (fun d:Fin r→ ℕ=>∏ i,d i) hmaps hinj
        simpa [Nat.card_Icc] using hle
      have habs:|∑ d∈F,lam d| ≤ (R:ℝ)* Λ:=by
        calc |∑ d∈F,lam d| ≤ ∑ d∈F,|lam d|:=Finset.abs_sum_le_sum_abs _ _
          _≤ ∑ _d∈F,Λ:=Finset.sum_le_sum fun d hd=>hΛ d (Finset.mem_filter.mp hd).1
          _=(F.card:ℝ)* Λ:=by rw [Finset.sum_const,nsmul_eq_mul]
          _≤(R:ℝ)* Λ:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_F) hΛ_nn
      calc (∑ d∈F,lam d)^2= |∑ d∈F,lam d| ^ 2:=(sq_abs _).symm
        _≤((R:ℝ)* Λ)^2:=pow_le_pow_left₀ (abs_nonneg _) habs 2
    · exact sq_nonneg _
private lemma int_natCast_lcm_dvd_iff (a b:ℕ) (z:ℤ) :
  ((Nat.lcm a b:ℕ):ℤ)∣ z ↔ (a:ℤ)∣ z∧(b:ℤ)∣ z:=by
 rw [Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd]
 exact ⟨fun h=>⟨(Nat.dvd_lcm_left a b).trans h,(Nat.dvd_lcm_right a b).trans h⟩,
  fun ⟨ha,hb⟩=>Nat.lcm_dvd ha hb⟩
private lemma lcm_pairwise_coprime {r:ℕ} {d e:Fin r→ ℕ}
  (hd_sqf:Squarefree (∏ i,d i)) (he_sqf:Squarefree (∏ i,e i))
  (hcross:∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) :
  ∀ i j:Fin r,i ≠ j→ Nat.Coprime (Nat.lcm (d i) (e i)) (Nat.lcm (d j) (e j)):=by
 have hsq_cop:∀ (f:Fin r→ ℕ),Squarefree (∏ i,f i)→ ∀ i j:Fin r,i ≠ j→ Nat.Coprime (f i) (f j):=by
  intro f hf i j hij
  have hprod_dvd:f i*f j∣ ∏ k,f k:=by
   have h1:f i*f j= ∏ k∈({i,j}:Finset (Fin r)),f k:=by
    rw [Finset.prod_pair hij]
   rw [h1]
   exact Finset.prod_dvd_prod_of_subset _ _ f (Finset.subset_univ _)
  exact (Nat.squarefree_mul_iff.mp (hf.squarefree_of_dvd hprod_dvd)).1
 intro i j hij
 have hdd:=hsq_cop d hd_sqf i j hij
 have hee:=hsq_cop e he_sqf i j hij
 have hde:=hcross i j hij
 have hed:=(hcross j i hij.symm).symm
 have hmul_cop:Nat.Coprime (d i*e i) (d j*e j) :=
  (hdd.mul_right hde).mul_left (hed.mul_right hee)
 exact (hmul_cop.coprime_dvd_left (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
private lemma S1_expansion_bound {r K D₀ R W p y_floor:ℕ}
    (hW_sqf:Squarefree W) (hW_dvd_K:W∣ K)
    (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)
    (h2r2:2*r^2≤ D₀) (hp:p.Prime) (hRp:R< p)
    (hWp:∀ s∈W.primeFactors,¬ s∣ p)
    (h:Fin r→ ℕ) (hh_inj:Function.Injective h) (hh_le:∀ i,h i≤2*r^2)
    (D:Finset (Fin r→ ℕ))
    (hD_props:∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧ Nat.Coprime (∏ i,d i) K∧ ∏ i,d i≤ R)
    (lam:(Fin r→ ℕ)→ ℝ) :
    let T:=Finset.Icc (-(y_floor:ℤ)) (y_floor:ℤ)
    let G_W:=∏ s∈W.primeFactors,(s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card)
    let Q1:=∑ d∈D,∑ e∈D,
      if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
      else 0
    |(∑ n∈T,sieveWeight h T W D lam p n) - ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1)*Q1| ≤
      (W:ℝ)*(∑ d∈D,|lam d|)^2:=by
  intro T G_W Q1
  have:NeZero W:=⟨hW_sqf.ne_zero⟩
  have hW_pos:1≤ W:=Nat.pos_of_ne_zero hW_sqf.ne_zero
  let cnt:(Fin r→ ℕ)→(Fin r→ ℕ)→ ℕ:=fun d e =>
    (T.filter (fun n=>(∀ i:Fin r,IsUnit (((n+(h i:ℤ)*(p:ℤ)):ℤ):ZMod W)) ∧
      (∀ i:Fin r,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ)))).card
  have hexpand:∑ n∈T,sieveWeight h T W D lam p n =
      ∑ d∈D,∑ e∈D,lam d*lam e*(cnt d e:ℝ):=by
    have hstep1:∑ n∈T,sieveWeight h T W D lam p n =
        ∑ n∈T,∑ d∈D,∑ e∈D,
          if (∀ i:Fin r,IsUnit (((n+(h i:ℤ)*(p:ℤ)):ℤ):ZMod W)) ∧
              (∀ i:Fin r,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ)) then
            lam d*lam e
          else 0:=by
      apply Finset.sum_congr rfl; intro n hn
      dsimp only [sieveWeight]
      by_cases hU:∀ i:Fin r,IsUnit (((n+(h i:ℤ)*(p:ℤ)):ℤ):ZMod W)
      · rw [if_pos ⟨hn,hU⟩,sq,Finset.sum_filter,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        by_cases hd:∀ i,(d i:ℤ)∣ n+(h i:ℤ)*(p:ℤ) <;>
        by_cases he:∀ i,(e i:ℤ)∣ n+(h i:ℤ)*(p:ℤ)
        · have hlcm:∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ) :=
            fun i=>(int_natCast_lcm_dvd_iff (d i) (e i) _).mpr ⟨hd i,he i⟩
          rw [if_pos hd,if_pos he,if_pos ⟨hU,hlcm⟩]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ) :=
            fun hl=>he fun i=>((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).2
          rw [if_pos hd,if_neg he,mul_zero,if_neg (fun hc=>hnlcm hc.2)]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ) :=
            fun hl=>hd fun i=>((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).1
          rw [if_neg hd,zero_mul,if_neg (fun hc=>hnlcm hc.2)]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣ n+(h i:ℤ)*(p:ℤ) :=
            fun hl=>hd fun i=>((int_natCast_lcm_dvd_iff (d i) (e i) _).mp (hl i)).1
          rw [if_neg hd,zero_mul,if_neg (fun hc=>hnlcm hc.2)]
      · rw [if_neg (fun hc=>hU hc.2)]
        symm
        apply Finset.sum_eq_zero; intro d _
        apply Finset.sum_eq_zero; intro e _
        rw [if_neg (fun hc=>hU hc.1)]
    rw [hstep1,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hcnt_est:∀ d∈D,∀ e∈D,
      |(cnt d e:ℝ) -
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1) / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
        else 0| ≤ (W:ℝ):=by
    intro d hd e he
    have hpd:=hD_props d hd
    have hpe:=hD_props e he
    by_cases hcross:∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)
    · rw [if_pos hcross]
      let m:Fin r→ ℕ:=fun i=>Nat.lcm (d i) (e i)
      let Q:ℕ:=∏ i:Fin r,m i
      have hm_cop:∀ i∈(Finset.univ:Finset (Fin r)),∀ j∈(Finset.univ:Finset (Fin r)),
          i ≠ j→ Nat.Coprime (m i) (m j):=fun i _ j _ hij =>
        lcm_pairwise_coprime hpd.2.1 hpe.2.1 hcross i j hij
      have hQ_pos:1≤ Q:=Finset.prod_pos fun i _ =>
        Nat.lcm_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i))
      have hcop_WQ:Nat.Coprime W Q:=by
        rw [Nat.coprime_prod_right_iff]
        intro i _
        have hdi_cop:Nat.Coprime W (d i) :=
          ((hpd.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).coprime_dvd_right hW_dvd_K).symm
        have hei_cop:Nat.Coprime W (e i) :=
          ((hpe.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))).coprime_dvd_right hW_dvd_K).symm
        exact (hdi_cop.mul_right hei_cop).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      obtain ⟨c_Q,hc_Q⟩:=crt_system_int Finset.univ m hm_cop (fun i=>-((h i:ℤ)*(p:ℤ)))
      let G1:Finset (ZMod W):=(Finset.univ:Finset (ZMod W)).filter
        (fun a=>∀ i:Fin r,IsUnit (a+(h i:ZMod W)*(p:ZMod W)))
      have hG1_card:G1.card=G_W:=card_G1_squarefree hW_sqf hWp h
      let eWQ:=ZMod.chineseRemainder hcop_WQ
      have hcnt_sum:cnt d e= ∑ a∈G1,(T.filter (fun n:ℤ=>(n:ZMod (W*Q))=eWQ.symm (a,c_Q))).card:=by
        dsimp only [cnt]
        rw [← Finset.card_biUnion]
        · congr 1; ext n
          simp only [Finset.mem_filter,Finset.mem_biUnion,G1,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨hnT,hU,hdvd⟩
            refine ⟨(n:ZMod W),?_,hnT,?_⟩
            · intro i; simpa [Int.cast_add,Int.cast_mul,Int.cast_natCast] using hU i
            · apply eWQ.injective
              have he_int:eWQ (n:ZMod (W*Q))=((n:ZMod W),(n:ZMod Q)) :=
                map_intCast eWQ n
              rw [he_int,eWQ.apply_symm_apply]
              ext
              · rfl
              · exact (hc_Q n).mpr fun i _=>by simpa [sub_neg_eq_add] using hdvd i
          · rintro ⟨a,haU,hnT,hmod⟩
            have he_int:eWQ (n:ZMod (W*Q))=((n:ZMod W),(n:ZMod Q)) :=
              map_intCast eWQ n
            have h2:=congrArg eWQ hmod
            rw [he_int,eWQ.apply_symm_apply] at h2
            have hnW:(n:ZMod W)=a:=congrArg Prod.fst h2
            have hnQ:(n:ZMod Q)=c_Q:=congrArg Prod.snd h2
            refine ⟨hnT,fun i=>?_,fun i=>?_⟩
            · simpa [Int.cast_add,Int.cast_mul,Int.cast_natCast,hnW] using haU i
            · simpa [sub_neg_eq_add] using (hc_Q n).mp hnQ i (Finset.mem_univ i)
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_filter] at hn1 hn2
          have:=eWQ.symm.injective (hn1.2.symm.trans hn2.2)
          exact hne (congrArg Prod.fst this)
      rw [hcnt_sum,Nat.cast_sum]
      have hmain_eq:((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1) / (Q:ℝ) =
          ∑ _a∈G1,(((y_floor:ℤ) - -(y_floor:ℤ)+1:ℤ):ℝ) / ((W*Q:ℕ):ℝ):=by
        rw [Finset.sum_const,hG1_card,nsmul_eq_mul]
        push_cast; ring
      rw [hmain_eq,← Finset.sum_sub_distrib]
      have hle_sum:|∑ a∈G1,(((T.filter (fun n:ℤ=>(n:ZMod (W*Q))=eWQ.symm (a,c_Q))).card:ℝ) -
            (((y_floor:ℤ) - -(y_floor:ℤ)+1:ℤ):ℝ) / ((W*Q:ℕ):ℝ))| ≤ (G1.card:ℝ):=by
        calc _≤ ∑ a∈G1,|((T.filter (fun n:ℤ=>(n:ZMod (W*Q))=eWQ.symm (a,c_Q))).card:ℝ) -
                (((y_floor:ℤ) - -(y_floor:ℤ)+1:ℤ):ℝ) / ((W*Q:ℕ):ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _≤ ∑ _a∈G1,(1:ℝ) :=
              Finset.sum_le_sum fun a _ =>
                interval_ap_count (a:=-(y_floor:ℤ)) (b:=(y_floor:ℤ)) (by omega) (Nat.mul_pos hW_pos hQ_pos) _
          _=(G1.card:ℝ):=by simp
      have hG1_le_W:(G1.card:ℝ)≤(W:ℝ):=by
        have h1:G1.card≤(Finset.univ:Finset (ZMod W)).card:=Finset.card_filter_le _ _
        rw [Finset.card_univ,ZMod.card W] at h1
        exact_mod_cast h1
      exact hle_sum.trans hG1_le_W
    · rw [if_neg hcross,sub_zero]
      have hcnt0:cnt d e=0:=by
        rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        intro n _ ⟨_,hdvd⟩
        push Not at hcross
        obtain ⟨i,j,hij,hnc⟩:=hcross
        have hdi:(d i:ℤ)∣ n+(h i:ℤ)*(p:ℤ):=((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd i)).1
        have hej:(e j:ℤ)∣ n+(h j:ℤ)*(p:ℤ):=((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd j)).2
        exact hnc (no_cross_prime_dvd hD_primes h2r2 hp hRp h hh_inj hh_le
          hpd.2.1 hpd.2.2.1 hpd.2.2.2 hpd.1 hij hdi hej)
      rw [hcnt0,Nat.cast_zero,abs_zero]
      positivity
  rw [hexpand]
  have hQ1_rew:((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1)*Q1 =
      ∑ d∈D,∑ e∈D,lam d*lam e *
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1) / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
        else 0:=by
    dsimp only [Q1]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
    split_ifs <;> ring
  rw [hQ1_rew,← Finset.sum_sub_distrib]
  calc |∑ d∈D,((∑ e∈D,lam d*lam e*(cnt d e:ℝ)) -
          ∑ e∈D,lam d*lam e *
            if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
              ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1) / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
            else 0)|
      ≤ ∑ d∈D,|(∑ e∈D,lam d*lam e*(cnt d e:ℝ)) -
          ∑ e∈D,lam d*lam e *
            if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
              ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1) / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
            else 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ d∈D,∑ e∈D,|lam d*lam e| * (W:ℝ):=by
        apply Finset.sum_le_sum; intro d hd
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he=>?_)
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (hcnt_est d hd e he) (abs_nonneg _)
    _=(W:ℝ)*(∑ d∈D,|lam d|)^2:=by
        simp_rw [abs_mul,mul_assoc,← Finset.mul_sum]
        rw [← Finset.sum_mul,sq]
        have:∑ e∈D,|lam e| * (W:ℝ)=(∑ e∈D,|lam e|)*(W:ℝ):=(Finset.sum_mul _ _ _).symm
        rw [this]; ring
private lemma int_isUnit_zmod_of_coprime {m:ℕ} (hm:1≤ m) {z:ℤ} (hcop:Nat.Coprime z.natAbs m) :
   IsUnit (z:ZMod m):=by
 have:NeZero m:=⟨by omega⟩
 have hu:IsUnit ((z.natAbs:ℕ):ZMod m):=(ZMod.isUnit_iff_coprime z.natAbs m).mpr hcop
 rcases Int.natAbs_eq z with hpos | hneg
 · have hcast:(z:ZMod m)=((z.natAbs:ℕ):ZMod m):=by
    conv_lhs=>rw [hpos]
    exact Int.cast_natCast z.natAbs
   rwa [hcast]
 · have hcast:(z:ZMod m)= -((z.natAbs:ℕ):ZMod m):=by
    conv_lhs=>rw [hneg]
    rw [Int.cast_neg,Int.cast_natCast]
   rw [hcast]
   exact hu.neg
private lemma fiber_card_le {r:ℕ} (D:Finset (Fin r→ ℕ))
   (hD_sqf:∀ d∈D,Squarefree (∏ i,d i))
   (Q:ℕ) (hQ_sqf:Squarefree Q) :
   ((D ×ˢ D).filter (fun de =>
       (∀ i j:Fin r,i ≠ j→ Nat.Coprime (de.1 i) (de.2 j)) ∧
       (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q)).card ≤
     (3*r)^Q.primeFactors.card:=by
 classical
 set F:=(D ×ˢ D).filter (fun de =>
   (∀ i j:Fin r,i ≠ j→ Nat.Coprime (de.1 i) (de.2 j)) ∧
   (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q)
 have hex_i:∀ de∈F,∀ s∈Q.primeFactors,∃ i:Fin r,s∣ Nat.lcm (de.1 i) (de.2 i):=by
   intro de hde s hs
   rw [Finset.mem_filter] at hde
   have hsp:=Nat.prime_of_mem_primeFactors hs
   have hsdvd:s∣ ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i):=hde.2.2.symm ▸ Nat.dvd_of_mem_primeFactors hs
   obtain ⟨i,_,hi⟩:=(Prime.dvd_finsetProd_iff hsp.prime (fun j=>Nat.lcm (de.1 j) (de.2 j))).mp hsdvd
   exact ⟨i,hi⟩
 have huniq_i:∀ de∈F,∀ s∈Q.primeFactors,∀ i j:Fin r,
     s∣ Nat.lcm (de.1 i) (de.2 i)→ s∣ Nat.lcm (de.1 j) (de.2 j)→ i=j:=by
   intro de hde s hs i j hi hj
   rw [Finset.mem_filter,Finset.mem_product] at hde
   by_contra hne
   have hcop:=lcm_pairwise_coprime (hD_sqf de.1 hde.1.1) (hD_sqf de.2 hde.1.2) hde.2.1 i j hne
   exact (Nat.prime_of_mem_primeFactors hs).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi hj)
 by_cases hr0:r=0
 · subst hr0
   by_cases hF:F.Nonempty
   · obtain ⟨de,hde⟩:=hF
     have hQ1:Q=1:=by simpa using (Finset.mem_filter.mp hde).2.2.symm
     subst hQ1
     have hcard1:F.card≤1:=by
       refine Finset.card_le_one.mpr fun a _ b _=>?_
       ext i <;> exact Fin.elim0 i
     simpa using hcard1
   · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty]; exact Nat.zero_le _
 have:Nonempty (Fin r):=⟨⟨0,by omega⟩⟩
 let enc':(Fin r→ ℕ) × (Fin r→ ℕ)→(↥Q.primeFactors→ Fin 3 × Fin r):=fun de s =>
   if hmem:de∈F then
     let i:=Classical.choose (hex_i de hmem s.1 s.2)
     let st:Fin 3 :=
       if s.1∣ de.1 i then
         if s.1∣ de.2 i then 2 else 0
       else 1
     (st,i)
   else (0,⟨0,by omega⟩)
 have hinj:Set.InjOn enc' (F:Set ((Fin r→ ℕ) × (Fin r→ ℕ))):=by
   intro a ha b hb heq
   rw [Finset.mem_coe] at ha hb
   have ha_p:=Finset.mem_filter.mp ha
   have hb_p:=Finset.mem_filter.mp hb
   have ha_pr:=Finset.mem_product.mp ha_p.1
   have hb_pr:=Finset.mem_product.mp hb_p.1
   have hkey:∀ (de:(Fin r→ ℕ) × (Fin r→ ℕ)) (hde:de∈F) (i:Fin r) (s:ℕ),
       (s∈(de.1 i).primeFactors ↔ ∃ hs:s∈Q.primeFactors,
         (enc' de ⟨s,hs⟩).2=i∧((enc' de ⟨s,hs⟩).1=0 ∨ (enc' de ⟨s,hs⟩).1=2)) ∧
       (s∈(de.2 i).primeFactors ↔ ∃ hs:s∈Q.primeFactors,
         (enc' de ⟨s,hs⟩).2=i∧((enc' de ⟨s,hs⟩).1=1 ∨ (enc' de ⟨s,hs⟩).1=2)):=by
     intro de hde i s
     have hde_f:=Finset.mem_filter.mp hde
     have hde_pr:=Finset.mem_product.mp hde_f.1
     have hsq1:Squarefree (de.1 i):=(hD_sqf de.1 hde_pr.1).squarefree_of_dvd (Finset.dvd_prod_of_mem de.1 (Finset.mem_univ i))
     have hsq2:Squarefree (de.2 i):=(hD_sqf de.2 hde_pr.2).squarefree_of_dvd (Finset.dvd_prod_of_mem de.2 (Finset.mem_univ i))
     constructor
     · constructor
       · intro hs1
         have hsp:=Nat.prime_of_mem_primeFactors hs1
         have hsd1:=Nat.dvd_of_mem_primeFactors hs1
         have hslcm:s∣ Nat.lcm (de.1 i) (de.2 i):=hsd1.trans (Nat.dvd_lcm_left _ _)
         have hsQ:s∈Q.primeFactors:=Nat.mem_primeFactors.mpr ⟨hsp,
           hde_f.2.2 ▸ hslcm.trans (Finset.dvd_prod_of_mem (fun j=>Nat.lcm (de.1 j) (de.2 j)) (Finset.mem_univ i)),
           hQ_sqf.ne_zero⟩
         refine ⟨hsQ,?_,?_⟩
         · dsimp only [enc']; rw [dif_pos hde]
           exact huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
         · dsimp only [enc']; rw [dif_pos hde]
           have hi_eq:Classical.choose (hex_i de hde s hsQ)=i :=
             huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
           rw [hi_eq,if_pos hsd1]; split_ifs <;> simp
       · rintro ⟨hsQ,hi_eq,hst⟩
         dsimp only [enc'] at hi_eq hst
         rw [dif_pos hde] at hi_eq hst
         dsimp only at hi_eq hst
         rw [hi_eq] at hst
         have hsd1:s∣ de.1 i:=by
           by_contra hnd
           rw [if_neg hnd] at hst
           rcases hst with h | h <;> exact absurd h (by decide)
         exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hsQ,hsd1,hsq1.ne_zero⟩
     · constructor
       · intro hs2
         have hsp:=Nat.prime_of_mem_primeFactors hs2
         have hsd2:=Nat.dvd_of_mem_primeFactors hs2
         have hslcm:s∣ Nat.lcm (de.1 i) (de.2 i):=hsd2.trans (Nat.dvd_lcm_right _ _)
         have hsQ:s∈Q.primeFactors:=Nat.mem_primeFactors.mpr ⟨hsp,
           hde_f.2.2 ▸ hslcm.trans (Finset.dvd_prod_of_mem (fun j=>Nat.lcm (de.1 j) (de.2 j)) (Finset.mem_univ i)),
           hQ_sqf.ne_zero⟩
         refine ⟨hsQ,?_,?_⟩
         · dsimp only [enc']; rw [dif_pos hde]
           exact huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
         · dsimp only [enc']; rw [dif_pos hde]
           have hi_eq:Classical.choose (hex_i de hde s hsQ)=i :=
             huniq_i de hde s hsQ _ i (Classical.choose_spec (hex_i de hde s hsQ)) hslcm
           rw [hi_eq]; by_cases h1:s∣ de.1 i
           · rw [if_pos h1,if_pos hsd2]; right; rfl
           · rw [if_neg h1]; left; rfl
       · rintro ⟨hsQ,hi_eq,hst⟩
         dsimp only [enc'] at hi_eq hst
         rw [dif_pos hde] at hi_eq hst
         dsimp only at hi_eq hst
         have hslcm:s∣ Nat.lcm (de.1 i) (de.2 i):=by
           have:=Classical.choose_spec (hex_i de hde s hsQ)
           rwa [hi_eq] at this
         rw [hi_eq] at hst
         have hsd2:s∣ de.2 i:=by
           by_cases h1:s∣ de.1 i
           · rw [if_pos h1] at hst
             by_contra h2
             rw [if_neg h2] at hst
             rcases hst with h | h <;> exact absurd h (by decide)
           · have hsp:=Nat.prime_of_mem_primeFactors hsQ
             have hmul:s∣ de.1 i*de.2 i:=hslcm.trans (Nat.lcm_dvd_mul _ _)
             exact (hsp.dvd_mul.mp hmul).resolve_left h1
         exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hsQ,hsd2,hsq2.ne_zero⟩
   refine Prod.ext (funext fun i=>?_) (funext fun i=>?_)
   · apply eq_of_squarefree_primeFactors_eq
       ((hD_sqf a.1 ha_pr.1).squarefree_of_dvd (Finset.dvd_prod_of_mem a.1 (Finset.mem_univ i)))
       ((hD_sqf b.1 hb_pr.1).squarefree_of_dvd (Finset.dvd_prod_of_mem b.1 (Finset.mem_univ i)))
     ext s
     rw [(hkey a ha i s).1,(hkey b hb i s).1,heq]
   · apply eq_of_squarefree_primeFactors_eq
       ((hD_sqf a.2 ha_pr.2).squarefree_of_dvd (Finset.dvd_prod_of_mem a.2 (Finset.mem_univ i)))
       ((hD_sqf b.2 hb_pr.2).squarefree_of_dvd (Finset.dvd_prod_of_mem b.2 (Finset.mem_univ i)))
     ext s
     rw [(hkey a ha i s).2,(hkey b hb i s).2,heq]
 have hle:=Finset.card_le_card_of_injOn enc' (fun _ _=>Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
 simpa [Fintype.card_pi,Fintype.card_prod,Fintype.card_fin] using hle
private lemma totient_prod_primes (s:Finset ℕ) (hs:∀ p∈s,p.Prime) :
  (∏ p∈s,p).totient= ∏ p∈s,(p - 1):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert p s hps ih =>
  have hpp:p.Prime:=hs p (Finset.mem_insert_self p s)
  have hcop:Nat.Coprime p (∏ q∈s,q):=by
   rw [Nat.coprime_prod_right_iff]
   intro q hqs
   exact (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hqs))).mpr (fun heq=>hps (heq ▸ hqs))
  rw [Finset.prod_insert hps,Finset.prod_insert hps,Nat.totient_mul hcop,Nat.totient_prime hpp,
   ih (fun q hq=>hs q (Finset.mem_insert_of_mem hq))]
private lemma euler_prod_omega_le {K D₀ R r:ℕ}
    (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K) :
    let Q_set:=(Finset.Icc 1 (R^2)).filter (fun Q=>Squarefree Q∧ Nat.Coprime Q K)
    ∑ Q∈Q_set,((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ) ≤
      Real.exp (18*(r:ℝ)^2* ∑ p∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (p:ℝ)):=by
  intro Q_set
  set P:=Nat.primesLE (R^2) \ Nat.primesLE D₀
  have hsub_pf:∀ Q∈Q_set,Q.primeFactors ⊆ P:=by
    intro Q hQ p hp
    rw [Finset.mem_filter,Finset.mem_Icc] at hQ
    have hpp:=Nat.prime_of_mem_primeFactors hp
    have hpdvd:=Nat.dvd_of_mem_primeFactors hp
    have hp_le:p≤ R^2:=(Nat.le_of_dvd (by omega) hpdvd).trans hQ.1.2
    have hp_gt:D₀< p:=by
      by_contra hle
      have:=Nat.dvd_gcd hpdvd (hD_primes p hpp (by omega))
      rw [hQ.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    exact ⟨⟨hp_le,hpp⟩,fun h=>by omega⟩
  have hterm_eq:∀ Q∈Q_set,
      ((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ) =
        ∏ p∈Q.primeFactors,(9*(r:ℝ)^2 / ((p:ℝ) - 1)):=by
    intro Q hQ
    have hsq:Squarefree Q:=(Finset.mem_filter.mp hQ).2.1
    have hQ_eq:Q= ∏ p∈Q.primeFactors,p:=by
      have h1:=Nat.prod_factorization_pow_eq_self hsq.ne_zero
      rw [Finsupp.prod,Nat.support_factorization] at h1
      conv_lhs=>rw [← h1]
      apply Finset.prod_congr rfl; intro p hp
      have hpp:=Nat.prime_of_mem_primeFactors hp
      have hle1:Q.factorization p≤1:=by
        by_contra hgt
        have h2:p^2∣ Q:=(hpp.pow_dvd_iff_le_factorization hsq.ne_zero).mpr (by omega)
        exact hpp.not_isUnit (hsq p (by rwa [sq] at h2))
      have hge1:1≤ Q.factorization p:=(hpp.dvd_iff_one_le_factorization hsq.ne_zero).mp (Nat.dvd_of_mem_primeFactors hp)
      rw [show Q.factorization p=1 by omega,pow_one]
    have htot:(Q.totient:ℝ)= ∏ p∈Q.primeFactors,((p:ℝ) - 1):=by
      conv_lhs=>rw [hQ_eq,totient_prod_primes Q.primeFactors (fun p hp=>Nat.prime_of_mem_primeFactors hp)]
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p hp
      have hpp:=Nat.prime_of_mem_primeFactors hp
      rw [Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
    rw [htot,Finset.prod_div_distrib,Finset.prod_const]
  have hsum_le_powerset:∑ Q∈Q_set,((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ) ≤
      ∑ S∈P.powerset,∏ p∈S,(9*(r:ℝ)^2 / ((p:ℝ) - 1)):=by
    rw [Finset.sum_congr rfl hterm_eq]
    have hinj:Set.InjOn Nat.primeFactors (Q_set:Set ℕ):=by
      intro a ha b hb heq
      rw [Finset.mem_coe,Finset.mem_filter] at ha hb
      exact eq_of_squarefree_primeFactors_eq ha.2.1 hb.2.1 heq
    rw [← Finset.sum_image (f:=fun S:Finset ℕ=>∏ p∈S,(9*(r:ℝ)^2 / ((p:ℝ) - 1))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro S hS
      rw [Finset.mem_image] at hS
      obtain ⟨Q,hQ,rfl⟩:=hS
      exact Finset.mem_powerset.mpr (hsub_pf Q hQ)
    · intro S hS _
      apply Finset.prod_nonneg; intro p hp
      have hpP:=(Finset.mem_powerset.mp hS) hp
      have hpp:p.Prime:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpP).1).2
      have hp1:(0:ℝ)<(p:ℝ) - 1:=by
        have:(2:ℝ)≤ p:=by exact_mod_cast hpp.two_le
        linarith
      positivity
  have hprod_eq:∑ S∈P.powerset,∏ p∈S,(9*(r:ℝ)^2 / ((p:ℝ) - 1)) =
      ∏ p∈P,(1+9*(r:ℝ)^2 / ((p:ℝ) - 1)):=by
    rw [Finset.prod_one_add]
  calc _≤ ∏ p∈P,(1+9*(r:ℝ)^2 / ((p:ℝ) - 1)):=hsum_le_powerset.trans_eq hprod_eq
    _≤ ∏ p∈P,Real.exp (18*(r:ℝ)^2*((1:ℝ) / (p:ℝ))):=by
        apply Finset.prod_le_prod
        · intro p hp
          have hpp:p.Prime:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
          have hp1:(0:ℝ)<(p:ℝ) - 1:=by
            have:(2:ℝ)≤ p:=by exact_mod_cast hpp.two_le
            linarith
          positivity
        · intro p hp
          have hpp:p.Prime:=(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
          have hp2:(2:ℝ)≤ p:=by exact_mod_cast hpp.two_le
          have hp1:(0:ℝ)<(p:ℝ) - 1:=by linarith
          have hp_pos:(0:ℝ)< p:=by linarith
          have hfrac:9*(r:ℝ)^2 / ((p:ℝ) - 1)≤18*(r:ℝ)^2*((1:ℝ) / (p:ℝ)):=by
            rw [mul_one_div,div_le_div_iff₀ hp1 hp_pos]
            nlinarith [sq_nonneg (r:ℝ)]
          calc 1+9*(r:ℝ)^2 / ((p:ℝ) - 1)
              ≤ 1+18*(r:ℝ)^2*((1:ℝ) / (p:ℝ)):=by linarith
            _≤ Real.exp (18*(r:ℝ)^2*((1:ℝ) / (p:ℝ))):=by
                linarith [Real.add_one_le_exp (18*(r:ℝ)^2*((1:ℝ) / (p:ℝ)))]
    _=Real.exp (18*(r:ℝ)^2* ∑ p∈P,(1:ℝ) / (p:ℝ)):=by
        rw [← Real.exp_sum,← Finset.mul_sum]
private lemma prime_ap_trivial_bound {x m:ℕ} (hx4:4≤ x) (hm1:1≤ m) (hmx:m≤ x)
  (a:(ZMod m)ˣ) :
  let P:=(Finset.Ioc (x / 2) x).filter Nat.Prime
  |(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) -
   (P.card:ℝ) / (m.totient:ℝ)| ≤ 2*(x:ℝ) / (m.totient:ℝ):=by
 intro P
 have htot_pos:(0:ℝ)<(m.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (by omega)
 have htot_le_m:(m.totient:ℝ)≤(m:ℝ):=by exact_mod_cast Nat.totient_le m
 have hm_le_x:(m:ℝ)≤(x:ℝ):=by exact_mod_cast hmx
 have h1_le_frac:(1:ℝ)≤(x:ℝ) / (m.totient:ℝ):=by
  rw [one_le_div htot_pos]; linarith
 have hA_le:(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) ≤
   2*(x:ℝ) / (m.totient:ℝ):=by
  let lo:ℤ:=((x / 2+1:ℕ):ℤ)
  let hi:ℤ:=(x:ℤ)
  have hlo_hi:lo≤ hi:=by dsimp only [lo,hi]; omega
  have hcard_le:((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card ≤
     ((Finset.Icc lo hi).filter (fun n:ℤ=>(n:ZMod m)=(a:ZMod m))).card:=by
   refine Finset.card_le_card_of_injOn (fun p:ℕ=>(p:ℤ)) ?_ ?_
   · intro p hp
     rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_Ioc] at hp
     refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [lo]; omega,by dsimp only [hi]; omega⟩,?_⟩)
     simpa using hp.2.2
   · intro p₁ _ p₂ _ heq; exact Int.ofNat.inj heq
  have hap:=interval_ap_count hlo_hi hm1 (a:ZMod m)
  have hlen:((hi - lo+1:ℤ):ℝ)≤(x:ℝ):=by
   have:hi - lo+1≤(x:ℤ):=by dsimp only [lo,hi]; omega
   exact_mod_cast this
  have hm_pos:(0:ℝ)<(m:ℝ):=by exact_mod_cast (by omega:0< m)
  have hdiv1:((hi - lo+1:ℤ):ℝ) / (m:ℝ)≤(x:ℝ) / (m:ℝ) :=
   div_le_div_of_nonneg_right hlen hm_pos.le
  have hdiv2:(x:ℝ) / (m:ℝ)≤(x:ℝ) / (m.totient:ℝ) :=
   div_le_div_of_nonneg_left (Nat.cast_nonneg x) htot_pos htot_le_m
  have hcast:(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) ≤
     (((Finset.Icc lo hi).filter (fun n:ℤ=>(n:ZMod m)=(a:ZMod m))).card:ℝ):=by
   exact_mod_cast hcard_le
  have hupper:=(abs_le.mp hap).2
  linarith [show 2*(x:ℝ) / (m.totient:ℝ)=(x:ℝ) / (m.totient:ℝ)+(x:ℝ) / (m.totient:ℝ) by ring]
 have hB_le:(P.card:ℝ) / (m.totient:ℝ)≤2*(x:ℝ) / (m.totient:ℝ):=by
  have hP_le:(P.card:ℝ)≤(x:ℝ):=by
   have h1:P.card≤(Finset.Ioc (x / 2) x).card:=Finset.card_filter_le _ _
   rw [Nat.card_Ioc] at h1
   have h2:x - x / 2≤ x:=Nat.sub_le _ _
   exact_mod_cast h1.trans h2
  have h1:(P.card:ℝ) / (m.totient:ℝ)≤(x:ℝ) / (m.totient:ℝ) :=
   div_le_div_of_nonneg_right hP_le htot_pos.le
  have h2:(0:ℝ)≤(x:ℝ) / (m.totient:ℝ):=by positivity
  linarith [show 2*(x:ℝ) / (m.totient:ℝ)=(x:ℝ) / (m.totient:ℝ)+(x:ℝ) / (m.totient:ℝ) by ring]
 rw [abs_le]
 have hA_nn:(0:ℝ)≤(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) :=
  Nat.cast_nonneg _
 have hB_nn:(0:ℝ)≤(P.card:ℝ) / (m.totient:ℝ):=by positivity
 constructor <;> linarith
private lemma S2_single_i0_bound {r K D₀ R W B x y_floor q:ℕ}
    (hW_sqf:Squarefree W) (hW_dvd_K:W∣ K) (hB_dvd_K:B∣ K) (hWB_cop:Nat.Coprime W B)
    (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)
    (h2r2:2*r^2≤ D₀) (hR1:1≤ R) (hRx:R< x / 2) (hDx:D₀< x / 2)
    (hW_le_D0:∀ s∈W.primeFactors,s≤ D₀)
    (hy_ge:2*r^2*x≤ y_floor)
    (hWR2:W*R^2≤ ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊)
    (hq_mem:q∈(Finset.Ioc x y_floor).filter Nat.Prime)
    (h:Fin r→ ℕ) (hh_inj:Function.Injective h) (hh_le:∀ i,h i≤2*r^2)
    (D:Finset (Fin r→ ℕ))
    (hD_props:∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧ Nat.Coprime (∏ i,d i) K∧ ∏ i,d i≤ R)
    (lam:(Fin r→ ℕ)→ ℝ) (Λ:ℝ) (hΛ_nn:0≤ Λ) (hΛ:∀ d∈D,|lam d| ≤ Λ)
    (M:ℕ→ ℝ)
    (hBV:∀ m∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊,Nat.Coprime m B→ ∀ a:(ZMod m)ˣ,
      |(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) -
        (((Finset.Ioc (x / 2) x).filter Nat.Prime).card:ℝ) / (m.totient:ℝ)| ≤ M m)
    (i₀:Fin r) :
    let P:=(Finset.Ioc (x / 2) x).filter Nat.Prime
    let T:=Finset.Icc (-(y_floor:ℤ)) (y_floor:ℤ)
    let G_W:=∏ s∈W.primeFactors,(s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card)
    let Q2:=∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
      if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
      else 0
    let E_BV:=∑ m∈(Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊).filter (fun m=>Nat.Coprime m B),M m
    |(∑ p∈P,sieveWeight h T W D lam p ((q:ℤ) - (h i₀:ℤ)*(p:ℤ))) -
      ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ)*Q2| ≤
      (W:ℝ)* Λ^2 *
        √((2*(x:ℝ) / (W.totient:ℝ)) *
          Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ))*E_BV):=by
  intro P T G_W Q2 E_BV
  have:NeZero W:=⟨hW_sqf.ne_zero⟩
  have hW_pos:1≤ W:=Nat.pos_of_ne_zero hW_sqf.ne_zero
  have hx4:4≤ x:=by omega
  have hq_Ioc:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_mem).1
  have hq_prime:q.Prime:=(Finset.mem_filter.mp hq_mem).2
  have hWq:∀ s∈W.primeFactors,¬ s∣ q:=by
    intro s hs hsdvd
    have hsp:=Nat.prime_of_mem_primeFactors hs
    have hs_le:=hW_le_D0 s hs
    have:=(hq_prime.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
    omega
  have hmemT:∀ p∈P,(q:ℤ) - (h i₀:ℤ)*(p:ℤ)∈T:=by
    intro p hp
    have hp_le:p≤ x:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hprod_le:h i₀*p≤ y_floor :=
      (Nat.mul_le_mul (hh_le i₀) hp_le).trans hy_ge
    refine Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hdvd_i0:∀ d∈D,((d i₀:ℤ)∣(q:ℤ)) ↔ d i₀=1:=by
    intro d hd
    have hpd:=hD_props d hd
    constructor
    · intro hdvd
      have hnat:d i₀∣ q:=Int.natCast_dvd_natCast.mp hdvd
      have hd_le:d i₀≤ R:=(Nat.le_of_dvd (Finset.prod_pos fun k _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 k))
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i₀))).trans hpd.2.2.2
      rcases hq_prime.eq_one_or_self_of_dvd (d i₀) hnat with h1 | hq
      · exact h1
      · omega
    · intro h1; rw [h1]; exact one_dvd _
  let D1:=D.filter (fun d=>d i₀=1)
  let cnt2:(Fin r→ ℕ)→(Fin r→ ℕ)→ ℕ:=fun d e =>
    (P.filter (fun p:ℕ=>(∀ i:Fin r,IsUnit ((((q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)):ℤ):ZMod W)) ∧
      (∀ i:Fin r,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)))).card
  have hexpand:∑ p∈P,sieveWeight h T W D lam p ((q:ℤ) - (h i₀:ℤ)*(p:ℤ)) =
      ∑ d∈D1,∑ e∈D1,lam d*lam e*(cnt2 d e:ℝ):=by
    have harg:∀ (p:ℕ) (i:Fin r),
        (q:ℤ) - (h i₀:ℤ)*(p:ℤ)+(h i:ℤ)*(p:ℤ) =
          (q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ):=fun p i=>by ring
    have hstep1:∑ p∈P,sieveWeight h T W D lam p ((q:ℤ) - (h i₀:ℤ)*(p:ℤ)) =
        ∑ p∈P,∑ d∈D1,∑ e∈D1,
          if (∀ i:Fin r,IsUnit ((((q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)):ℤ):ZMod W)) ∧
              (∀ i:Fin r,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)) then
            lam d*lam e
          else 0:=by
      apply Finset.sum_congr rfl; intro p hp
      dsimp only [sieveWeight]
      simp_rw [harg p]
      by_cases hU:∀ i:Fin r,IsUnit ((((q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)):ℤ):ZMod W)
      · rw [if_pos ⟨hmemT p hp,hU⟩]
        have hflt_eq:D.filter (fun d=>∀ i:Fin r,(d i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)) =
            D1.filter (fun d=>∀ i:Fin r,(d i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)):=by
          ext d; simp only [Finset.mem_filter,D1]
          constructor
          · intro ⟨hdD,hdvd⟩
            refine ⟨⟨hdD,(hdvd_i0 d hdD).mp ?_⟩,hdvd⟩
            simpa using hdvd i₀
          · intro ⟨⟨hdD,_⟩,hdvd⟩; exact ⟨hdD,hdvd⟩
        rw [hflt_eq,sq,Finset.sum_filter,Finset.sum_mul]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _
        by_cases hd:∀ i,(d i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) <;>
        by_cases he:∀ i,(e i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)
        · have hlcm:∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) :=
            fun i=>(int_natCast_lcm_dvd_iff _ _ _).mpr ⟨hd i,he i⟩
          rw [if_pos hd,if_pos he,if_pos ⟨hU,hlcm⟩]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) :=
            fun hl=>he fun i=>((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).2
          rw [if_pos hd,if_neg he,mul_zero,if_neg (fun hc=>hnlcm hc.2)]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) :=
            fun hl=>hd fun i=>((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).1
          rw [if_neg hd,zero_mul,if_neg (fun hc=>hnlcm hc.2)]
        · have hnlcm:¬ ∀ i,((Nat.lcm (d i) (e i):ℕ):ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) :=
            fun hl=>hd fun i=>((int_natCast_lcm_dvd_iff _ _ _).mp (hl i)).1
          rw [if_neg hd,zero_mul,if_neg (fun hc=>hnlcm hc.2)]
      · rw [if_neg (fun hc=>hU hc.2)]
        symm
        apply Finset.sum_eq_zero; intro d _
        apply Finset.sum_eq_zero; intro e _
        rw [if_neg (fun hc=>hU hc.1)]
    rw [hstep1,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  let E:ℕ→ ℝ:=fun m=>min (M m) (2*(x:ℝ) / (m.totient:ℝ))
  have hM_nn:∀ m∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊,Nat.Coprime m B→0≤ M m:=by
    intro m hm hcop
    exact (abs_nonneg _).trans (hBV m hm hcop 1)
  have hE_nn:∀ m∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊,Nat.Coprime m B→0≤ E m:=by
    intro m hm hcop
    exact le_min (hM_nn m hm hcop) (by positivity)
  have hfloor_le_x:⌊(x:ℝ)^(1 / 3:ℝ)⌋₊≤ x:=by
    have h1:(x:ℝ)^(1 / 3:ℝ)≤(x:ℝ):=by
      have hx1:(1:ℝ)≤(x:ℝ):=by exact_mod_cast (by omega:1≤ x)
      calc (x:ℝ)^(1 / 3:ℝ)≤(x:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _=(x:ℝ):=Real.rpow_one _
    exact Nat.floor_le_of_le h1
  have hcnt2_est:∀ d∈D1,∀ e∈D1,
      |(cnt2 d e:ℝ) -
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ) / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0| ≤
      if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
        (W:ℝ)*E (W* ∏ i,Nat.lcm (d i) (e i))
      else 0:=by
    intro d hd e he
    have hdD:=(Finset.mem_filter.mp hd).1
    have heD:=(Finset.mem_filter.mp he).1
    have hdi0:d i₀=1:=(Finset.mem_filter.mp hd).2
    have hei0:e i₀=1:=(Finset.mem_filter.mp he).2
    have hpd:=hD_props d hdD
    have hpe:=hD_props e heD
    by_cases hcross:∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)
    · rw [if_pos hcross,if_pos hcross]
      let m:Fin r→ ℕ:=fun i=>Nat.lcm (d i) (e i)
      let Q:ℕ:=∏ i:Fin r,m i
      have hm_pos:∀ i:Fin r,1≤ m i:=fun i =>
        Nat.lcm_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i))
      have hm_cop:∀ i∈(Finset.univ:Finset (Fin r)),∀ j∈(Finset.univ:Finset (Fin r)),
          i ≠ j→ Nat.Coprime (m i) (m j):=fun i _ j _ hij =>
        lcm_pairwise_coprime hpd.2.1 hpe.2.1 hcross i j hij
      have hQ_pos:1≤ Q:=Finset.prod_pos fun i _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hm_pos i)
      have hQ_le_R2:Q≤ R^2:=by
        calc Q≤ ∏ i:Fin r,(d i*e i):=Finset.prod_le_prod' fun i _=>Nat.le_of_dvd (Nat.mul_pos (by have:=hpd.1 i; omega) (by have:=hpe.1 i; omega)) (Nat.lcm_dvd_mul _ _)
          _=(∏ i,d i)*(∏ i,e i):=Finset.prod_mul_distrib
          _≤ R*R:=Nat.mul_le_mul hpd.2.2.2 hpe.2.2.2
          _=R^2:=(sq R).symm
      have hQ_cop_K:Nat.Coprime Q K:=by
        rw [Nat.coprime_prod_left_iff]
        intro i _
        have hdi_cop:Nat.Coprime (d i) K:=hpd.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hei_cop:Nat.Coprime (e i) K:=hpe.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        exact (hdi_cop.mul_left hei_cop).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hcop_WQ:Nat.Coprime W Q:=(hQ_cop_K.coprime_dvd_right hW_dvd_K).symm
      have hcop_WQB:Nat.Coprime (W*Q) B:=hWB_cop.mul_left (hQ_cop_K.coprime_dvd_right hB_dvd_K)
      have hWQ_mem:W*Q∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊ :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQ_pos,(Nat.mul_le_mul_left W hQ_le_R2).trans hWR2⟩
      have hex_ui:∀ i:Fin r,∃ u:(ZMod (m i))ˣ,∀ p:ℕ,
          ((m i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)) ↔ (p:ZMod (m i))=(u:ZMod (m i)):=by
        intro i
        by_cases hi:i=i₀
        · rw [hi]
          have hm1:m i₀=1:=by dsimp only [m]; rw [hdi0,hei0]; simp
          rw [hm1]
          refine ⟨1,fun p=>?_⟩
          simp; exact Subsingleton.elim _ _
        · have:NeZero (m i):=⟨by have:=hm_pos i; omega⟩
          have hm_cop_K:Nat.Coprime (m i) K :=
            hQ_cop_K.coprime_dvd_left (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
          have hq_cop_mi:Nat.Coprime q (m i):=by
            rw [hq_prime.coprime_iff_not_dvd]
            intro hq_dvd
            have hmul:q∣ d i*e i:=hq_dvd.trans (Nat.lcm_dvd_mul _ _)
            rcases hq_prime.dvd_mul.mp hmul with hqd | hqe
            · have hd_le:d i≤ R:=(Nat.le_of_dvd (Finset.prod_pos fun k _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 k))
                (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans hpd.2.2.2
              have:q≤ d i:=Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) hqd
              omega
            · have he_le:e i≤ R:=(Nat.le_of_dvd (Finset.prod_pos fun k _=>Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 k))
                (Finset.dvd_prod_of_mem e (Finset.mem_univ i))).trans hpe.2.2.2
              have:q≤ e i:=Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i)) hqe
              omega
          have hdiff_cop_mi:Nat.Coprime ((h i:ℤ) - (h i₀:ℤ)).natAbs (m i):=by
            by_contra hnc
            obtain ⟨s,hsp,hsgcd⟩:=Nat.exists_prime_and_dvd hnc
            have hs_abs:s∣((h i:ℤ) - (h i₀:ℤ)).natAbs:=hsgcd.trans (Nat.gcd_dvd_left _ _)
            have hs_mi:s∣ m i:=hsgcd.trans (Nat.gcd_dvd_right _ _)
            have hs_gt:D₀< s:=by
              by_contra hle
              have:=Nat.dvd_gcd hs_mi (hD_primes s hsp (by omega))
              rw [hm_cop_K.gcd_eq_one] at this; exact hsp.not_dvd_one this
            have habs_ne:((h i:ℤ) - (h i₀:ℤ)).natAbs ≠ 0:=by
              intro h0; exact hi (hh_inj (by omega))
            have habs_le:((h i:ℤ) - (h i₀:ℤ)).natAbs≤2*r^2:=by
              have h1:=hh_le i; have h2:=hh_le i₀; omega
            have hs_le:s≤((h i:ℤ) - (h i₀:ℤ)).natAbs:=Nat.le_of_dvd (Nat.pos_of_ne_zero habs_ne) hs_abs
            omega
          have hu_q:IsUnit (q:ZMod (m i)):=(ZMod.isUnit_iff_coprime q (m i)).mpr hq_cop_mi
          have hu_diff:IsUnit (((h i:ℤ) - (h i₀:ℤ):ℤ):ZMod (m i)) :=
            int_isUnit_zmod_of_coprime (hm_pos i) hdiff_cop_mi
          let uq:(ZMod (m i))ˣ:=hu_q.unit
          let ud:(ZMod (m i))ˣ:=hu_diff.unit
          let u:(ZMod (m i))ˣ:=(-1:(ZMod (m i))ˣ)*uq*ud⁻¹
          refine ⟨u,fun p=>?_⟩
          have hu_val:(u:ZMod (m i))= -((q:ZMod (m i))*(↑ud⁻¹:ZMod (m i))):=by
            change ((-1:ZMod (m i))*(uq:ZMod (m i)))*(↑ud⁻¹:ZMod (m i))= _
            have h1:(uq:ZMod (m i))=(q:ZMod (m i)):=hu_q.unit_spec
            rw [h1]; ring
          have hud_val:(ud:ZMod (m i))=(((h i:ℤ) - (h i₀:ℤ):ℤ):ZMod (m i)):=hu_diff.unit_spec
          have hdvd_iff:((m i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)) ↔
              (((q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ):ℤ):ZMod (m i))=0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm
          rw [hdvd_iff]
          push_cast
          constructor
          · intro h0
            have h1:(ud:ZMod (m i))*(p:ZMod (m i))= -(q:ZMod (m i)):=by
              rw [hud_val]; push_cast
              exact eq_neg_of_add_eq_zero_right h0
            have h2:=congrArg (fun z:ZMod (m i)=>(↑ud⁻¹:ZMod (m i))*z) h1
            rw [← mul_assoc,Units.inv_mul,one_mul] at h2
            rw [h2,hu_val]; ring
          · intro hp_eq
            rw [hp_eq,hu_val,← Int.cast_natCast (h i),← Int.cast_natCast (h i₀),← Int.cast_sub,← hud_val]
            calc (q:ZMod (m i))+(ud:ZMod (m i))* -((q:ZMod (m i))*(↑ud⁻¹:ZMod (m i)))
                = (q:ZMod (m i)) - (q:ZMod (m i))*((ud:ZMod (m i))*(↑ud⁻¹:ZMod (m i))):=by ring
              _=(q:ZMod (m i)) - (q:ZMod (m i))*1:=by rw [Units.mul_inv]
              _=0:=by ring
      let ui:∀ i:Fin r,(ZMod (m i))ˣ:=fun i=>Classical.choose (hex_ui i)
      have hui_spec:∀ (i:Fin r) (p:ℕ),
          ((m i:ℤ)∣(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ)) ↔ (p:ZMod (m i))=(ui i:ZMod (m i)) :=
        fun i=>Classical.choose_spec (hex_ui i)
      obtain ⟨u_Q,hu_Q⟩:=crt_unit_system_nat Finset.univ m hm_cop ui
      let G2:Finset ((ZMod W)ˣ):=(Finset.univ:Finset ((ZMod W)ˣ)).filter
        (fun u:(ZMod W)ˣ=>∀ i:Fin r,IsUnit ((q:ZMod W)+((h i:ZMod W) - (h i₀:ZMod W))*(u:ZMod W)))
      have hG2_card:G2.card=G_W:=card_G2_squarefree hW_sqf hWq h i₀
      let eWQ:=ZMod.chineseRemainder hcop_WQ
      let combU:(ZMod W)ˣ→(ZMod (W*Q))ˣ:=fun uW =>
        Units.map eWQ.symm.toMonoidHom
          ⟨((uW:ZMod W),(u_Q:ZMod Q)),((↑uW⁻¹:ZMod W),(↑u_Q⁻¹:ZMod Q)),
           by ext <;> simp,by ext <;> simp⟩
      have hcomb_val:∀ uW:(ZMod W)ˣ,eWQ ((combU uW:(ZMod (W*Q))ˣ):ZMod (W*Q))=((uW:ZMod W),(u_Q:ZMod Q)):=by
        intro uW
        change eWQ (eWQ.symm ((uW:ZMod W),(u_Q:ZMod Q)))= _
        exact eWQ.apply_symm_apply _
      have hcnt2_sum:cnt2 d e =
          ∑ uW∈G2,((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod (W*Q))=(combU uW:ZMod (W*Q)))).card:=by
        dsimp only [cnt2]
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_filter,Finset.mem_biUnion,P,G2,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨⟨hpIoc,hpp⟩,hU,hdvd⟩
            have hp_cop_W:Nat.Coprime p W:=by
              rw [hpp.coprime_iff_not_dvd]
              intro hpW
              have hp_le_D0:p≤ D₀:=hW_le_D0 p (Nat.mem_primeFactors.mpr ⟨hpp,hpW,hW_sqf.ne_zero⟩)
              have:=(Finset.mem_Ioc.mp hpIoc).1
              omega
            have hp_unit:IsUnit (p:ZMod W):=(ZMod.isUnit_iff_coprime p W).mpr hp_cop_W
            let uW:(ZMod W)ˣ:=hp_unit.unit
            have huW_val:(uW:ZMod W)=(p:ZMod W):=hp_unit.unit_spec
            refine ⟨uW,?_,hpIoc,hpp,?_⟩
            · intro i
              have h1:=hU i
              rw [huW_val]
              simpa [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using h1
            · apply eWQ.injective
              have he_nat:eWQ (p:ZMod (W*Q))=((p:ZMod W),(p:ZMod Q)) :=
                map_natCast eWQ p
              rw [he_nat,hcomb_val]
              ext
              · exact huW_val.symm
              · exact (hu_Q p).mpr fun i _=>(hui_spec i p).mp (hdvd i)
          · rintro ⟨uW,huW_good,hpIoc,hpp,hmod⟩
            have he_nat:eWQ (p:ZMod (W*Q))=((p:ZMod W),(p:ZMod Q)) :=
              map_natCast eWQ p
            have h2:=congrArg eWQ hmod
            rw [he_nat,hcomb_val] at h2
            have hpW:(p:ZMod W)=(uW:ZMod W):=congrArg Prod.fst h2
            have hpQ:(p:ZMod Q)=(u_Q:ZMod Q):=congrArg Prod.snd h2
            refine ⟨⟨hpIoc,hpp⟩,fun i=>?_,fun i=>?_⟩
            · have h1:=huW_good i
              simpa [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hpW] using h1
            · exact (hui_spec i p).mpr ((hu_Q p).mp hpQ i (Finset.mem_univ i))
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_filter] at hp1 hp2
          have h1:=congrArg eWQ (hp1.2.2.symm.trans hp2.2.2)
          rw [hcomb_val,hcomb_val] at h1
          exact hne (Units.ext (congrArg Prod.fst h1))
      rw [hcnt2_sum,Nat.cast_sum]
      have hmain_eq:((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ) / (Q.totient:ℝ) =
          ∑ _uW∈G2,(P.card:ℝ) / ((W*Q).totient:ℝ):=by
        rw [Finset.sum_const,hG2_card,nsmul_eq_mul,Nat.totient_mul hcop_WQ]
        push_cast; ring
      rw [hmain_eq,← Finset.sum_sub_distrib]
      have hWQ_le_x:W*Q≤ x:=((Finset.mem_Icc.mp hWQ_mem).2).trans hfloor_le_x
      have hterm_E:∀ uW∈G2,
          |(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod (W*Q))=(combU uW:ZMod (W*Q)))).card:ℝ) -
            (P.card:ℝ) / ((W*Q).totient:ℝ)| ≤ E (W*Q):=by
        intro uW _
        exact le_min (hBV (W*Q) hWQ_mem hcop_WQB (combU uW))
          (prime_ap_trivial_bound hx4 (Nat.mul_pos hW_pos hQ_pos) hWQ_le_x (combU uW))
      have hG2_le_W:(G2.card:ℝ)≤(W:ℝ):=by
        have h1:G2.card≤(Finset.univ:Finset ((ZMod W)ˣ)).card:=Finset.card_filter_le _ _
        rw [Finset.card_univ,ZMod.card_units_eq_totient] at h1
        exact_mod_cast h1.trans (Nat.totient_le W)
      calc _≤ ∑ uW∈G2,|(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod (W*Q))=(combU uW:ZMod (W*Q)))).card:ℝ) -
              (P.card:ℝ) / ((W*Q).totient:ℝ)|:=Finset.abs_sum_le_sum_abs _ _
        _≤ ∑ _uW∈G2,E (W*Q):=Finset.sum_le_sum hterm_E
        _=(G2.card:ℝ)*E (W*Q):=by rw [Finset.sum_const,nsmul_eq_mul]
        _≤(W:ℝ)*E (W*Q):=mul_le_mul_of_nonneg_right hG2_le_W (hE_nn (W*Q) hWQ_mem hcop_WQB)
    · rw [if_neg hcross,if_neg hcross,sub_zero]
      have hcnt0:cnt2 d e=0:=by
        rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        intro p hp ⟨_,hdvd⟩
        have hpp:p.Prime:=(Finset.mem_filter.mp hp).2
        have hRp:R< p:=lt_trans hRx (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        push Not at hcross
        obtain ⟨i,j,hij,hnc⟩:=hcross
        have hdi:(d i:ℤ)∣((q:ℤ) - (h i₀:ℤ)*(p:ℤ))+(h i:ℤ)*(p:ℤ):=by
          have h1:=((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd i)).1
          have hrew:(q:ℤ)+((h i:ℤ) - (h i₀:ℤ))*(p:ℤ) =
              ((q:ℤ) - (h i₀:ℤ)*(p:ℤ))+(h i:ℤ)*(p:ℤ):=by ring
          rwa [hrew] at h1
        have hej:(e j:ℤ)∣((q:ℤ) - (h i₀:ℤ)*(p:ℤ))+(h j:ℤ)*(p:ℤ):=by
          have h1:=((int_natCast_lcm_dvd_iff _ _ _).mp (hdvd j)).2
          have hrew:(q:ℤ)+((h j:ℤ) - (h i₀:ℤ))*(p:ℤ) =
              ((q:ℤ) - (h i₀:ℤ)*(p:ℤ))+(h j:ℤ)*(p:ℤ):=by ring
          rwa [hrew] at h1
        exact hnc (no_cross_prime_dvd hD_primes h2r2 hpp hRp h hh_inj hh_le
          hpd.2.1 hpd.2.2.1 hpd.2.2.2 hpd.1 hij hdi hej)
      rw [hcnt0,Nat.cast_zero,abs_zero]
  rw [hexpand]
  have hQ2_rew:((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ)*Q2 =
      ∑ d∈D1,∑ e∈D1,lam d*lam e *
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ) / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0:=by
    dsimp only [Q2,D1]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
    split_ifs <;> ring
  rw [hQ2_rew,← Finset.sum_sub_distrib]
  set Valid:=(D ×ˢ D).filter (fun de=>∀ i j:Fin r,i ≠ j→ Nat.Coprime (de.1 i) (de.2 j))
  set Q_set:=(Finset.Icc 1 (R^2)).filter (fun Q=>Squarefree Q∧ Nat.Coprime Q K)
  have hrem1:|∑ d∈D1,((∑ e∈D1,lam d*lam e*(cnt2 d e:ℝ)) -
        ∑ e∈D1,lam d*lam e *
          if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
            ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ) / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
          else 0)| ≤
      (W:ℝ)* Λ^2* ∑ de∈Valid,E (W* ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)):=by
    have hstep1:|∑ d∈D1,((∑ e∈D1,lam d*lam e*(cnt2 d e:ℝ)) -
          ∑ e∈D1,lam d*lam e *
            if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
              ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ) / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
            else 0)| ≤
        ∑ d∈D1,∑ e∈D1,
          if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
            (W:ℝ)* Λ^2*E (W* ∏ i:Fin r,Nat.lcm (d i) (e i))
          else 0:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd=>?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he=>?_)
      rw [← mul_sub,abs_mul]
      have hlam_bd:|lam d*lam e| ≤ Λ^2:=by
        rw [abs_mul,sq]
        exact mul_le_mul (hΛ d (Finset.mem_filter.mp hd).1) (hΛ e (Finset.mem_filter.mp he).1) (abs_nonneg _) hΛ_nn
      have h1:=mul_le_mul_of_nonneg_left (hcnt2_est d hd e he) (abs_nonneg (lam d*lam e))
      split_ifs with hcross
      · rw [if_pos hcross,if_pos hcross] at h1
        have hpd:=hD_props d (Finset.mem_filter.mp hd).1
        have hpe:=hD_props e (Finset.mem_filter.mp he).1
        have hQ_pos:1≤ ∏ i:Fin r,Nat.lcm (d i) (e i):=Finset.prod_pos fun i _ =>
          Nat.lcm_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i))
        have hQ_le:∏ i:Fin r,Nat.lcm (d i) (e i)≤ R^2:=by
          calc _≤ ∏ i:Fin r,(d i*e i):=Finset.prod_le_prod' fun i _ =>
                Nat.le_of_dvd (Nat.mul_pos (by have:=hpd.1 i; omega) (by have:=hpe.1 i; omega)) (Nat.lcm_dvd_mul _ _)
            _=(∏ i,d i)*(∏ i,e i):=Finset.prod_mul_distrib
            _≤ R*R:=Nat.mul_le_mul hpd.2.2.2 hpe.2.2.2
            _=R^2:=(sq R).symm
        have hQ_cop:Nat.Coprime (∏ i:Fin r,Nat.lcm (d i) (e i)) K:=Nat.coprime_prod_left_iff.mpr fun i _ =>
          ((hpd.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).mul_left
            (hpe.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
        have hEnn:0≤ E (W* ∏ i:Fin r,Nat.lcm (d i) (e i)) :=
          hE_nn _ (Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQ_pos,(Nat.mul_le_mul_left W hQ_le).trans hWR2⟩)
            (hWB_cop.mul_left (hQ_cop.coprime_dvd_right hB_dvd_K))
        have h2:=mul_le_mul_of_nonneg_right hlam_bd (mul_nonneg (Nat.cast_nonneg W) hEnn)
        linarith [show Λ^2*((W:ℝ)*E (W* ∏ i:Fin r,Nat.lcm (d i) (e i))) =
          (W:ℝ)* Λ^2*E (W* ∏ i:Fin r,Nat.lcm (d i) (e i)) by ring]
      · rw [if_neg hcross,if_neg hcross] at h1
        simpa using h1
    refine hstep1.trans ?_
    rw [← Finset.sum_product',← Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro de hde
      rw [Finset.mem_filter,Finset.mem_product] at hde ⊢
      exact ⟨⟨(Finset.mem_filter.mp hde.1.1).1,(Finset.mem_filter.mp hde.1.2).1⟩,hde.2⟩
    · intro de hde _
      rw [Finset.mem_filter,Finset.mem_product] at hde
      have hpd:=hD_props de.1 hde.1.1
      have hpe:=hD_props de.2 hde.1.2
      have hQ_pos:1≤ ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i):=Finset.prod_pos fun i _ =>
        Nat.lcm_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i))
      have hQ_le:∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)≤ R^2:=by
        calc _≤ ∏ i:Fin r,(de.1 i*de.2 i):=Finset.prod_le_prod' fun i _ =>
              Nat.le_of_dvd (Nat.mul_pos (by have:=hpd.1 i; omega) (by have:=hpe.1 i; omega)) (Nat.lcm_dvd_mul _ _)
          _=(∏ i,de.1 i)*(∏ i,de.2 i):=Finset.prod_mul_distrib
          _≤ R*R:=Nat.mul_le_mul hpd.2.2.2 hpe.2.2.2
          _=R^2:=(sq R).symm
      have hQ_cop:Nat.Coprime (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)) K:=Nat.coprime_prod_left_iff.mpr fun i _ =>
        ((hpd.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem de.1 (Finset.mem_univ i))).mul_left
          (hpe.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem de.2 (Finset.mem_univ i)))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hEnn:0≤ E (W* ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)) :=
        hE_nn _ (Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQ_pos,(Nat.mul_le_mul_left W hQ_le).trans hWR2⟩)
          (hWB_cop.mul_left (hQ_cop.coprime_dvd_right hB_dvd_K))
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg W) (sq_nonneg Λ)) hEnn
  have hmaps_Q:∀ de∈Valid,(∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))∈Q_set:=by
    intro de hde
    rw [Finset.mem_filter,Finset.mem_product] at hde
    have hpd:=hD_props de.1 hde.1.1
    have hpe:=hD_props de.2 hde.1.2
    have hQ_pos:1≤ ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i):=Finset.prod_pos fun i _ =>
      Nat.lcm_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpd.1 i)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpe.1 i))
    have hQ_le:∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)≤ R^2:=by
      calc _≤ ∏ i:Fin r,(de.1 i*de.2 i):=Finset.prod_le_prod' fun i _ =>
            Nat.le_of_dvd (Nat.mul_pos (by have:=hpd.1 i; omega) (by have:=hpe.1 i; omega)) (Nat.lcm_dvd_mul _ _)
        _=(∏ i,de.1 i)*(∏ i,de.2 i):=Finset.prod_mul_distrib
        _≤ R*R:=Nat.mul_le_mul hpd.2.2.2 hpe.2.2.2
        _=R^2:=(sq R).symm
    have hQ_cop:Nat.Coprime (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)) K:=Nat.coprime_prod_left_iff.mpr fun i _ =>
      ((hpd.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem de.1 (Finset.mem_univ i))).mul_left
        (hpe.2.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem de.2 (Finset.mem_univ i)))).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
    have hQ_sqf:Squarefree (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)):=by
      have hm_sq:∀ i:Fin r,Squarefree (Nat.lcm (de.1 i) (de.2 i)):=by
        intro i
        have hsq1:Squarefree (de.1 i):=hpd.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem de.1 (Finset.mem_univ i))
        have hsq2:Squarefree (de.2 i):=hpe.2.1.squarefree_of_dvd (Finset.dvd_prod_of_mem de.2 (Finset.mem_univ i))
        rw [Nat.squarefree_iff_prime_squarefree]
        intro s hsp hsq_dvd
        have hnd1:¬ s*s∣ de.1 i:=fun h=>hsp.not_isUnit (hsq1 s h)
        have hnd2:¬ s*s∣ de.2 i:=fun h=>hsp.not_isUnit (hsq2 s h)
        have hfac_lcm:(Nat.lcm (de.1 i) (de.2 i)).factorization s =
            max ((de.1 i).factorization s) ((de.2 i).factorization s):=by
          have h1:de.1 i ≠ 0:=by have:=hpd.1 i; omega
          have h2:de.2 i ≠ 0:=by have:=hpe.1 i; omega
          exact Nat.factorization_lcm h1 h2 ▸ rfl
        have hge2:2≤(Nat.lcm (de.1 i) (de.2 i)).factorization s :=
          (hsp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (by have:=hpd.1 i; omega) (by have:=hpe.1 i; omega))).mp
            (by rwa [sq])
        have hle1_1:(de.1 i).factorization s≤1:=by
          by_contra hgt; exact hnd1 (by rw [← sq]; exact (hsp.pow_dvd_iff_le_factorization (by have:=hpd.1 i; omega)).mpr (by omega))
        have hle1_2:(de.2 i).factorization s≤1:=by
          by_contra hgt; exact hnd2 (by rw [← sq]; exact (hsp.pow_dvd_iff_le_factorization (by have:=hpe.1 i; omega)).mpr (by omega))
        omega
      have hm_cop:=lcm_pairwise_coprime hpd.2.1 hpe.2.1 hde.2
      have hprod_sq:∀ (s:Finset (Fin r)),Squarefree (∏ i∈s,Nat.lcm (de.1 i) (de.2 i)):=by
        intro s
        induction s using Finset.induction_on with
        | empty=>simp
        | @insert i s hi ih =>
          rw [Finset.prod_insert hi,Nat.squarefree_mul_iff]
          exact ⟨Nat.coprime_prod_right_iff.mpr fun j hj=>hm_cop i j (fun heq=>hi (heq ▸ hj)),hm_sq i,ih⟩
      exact hprod_sq Finset.univ
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ_pos,hQ_le⟩,hQ_sqf,hQ_cop⟩
  have hgroup:∑ de∈Valid,E (W* ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)) ≤
      ∑ Q∈Q_set,((3*(r:ℝ))^Q.primeFactors.card)*E (W*Q):=by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_Q]
    apply Finset.sum_le_sum; intro Q hQ
    have hQf:=Finset.mem_filter.mp hQ
    have hQI:=Finset.mem_Icc.mp hQf.1
    have hQ_cop_B:Nat.Coprime (W*Q) B:=hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K)
    have hWQ_m:W*Q∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQI.1,(Nat.mul_le_mul_left W hQI.2).trans hWR2⟩
    have hconst:∑ de∈Valid.filter (fun de=>(∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q),
          E (W* ∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i)) =
        ((Valid.filter (fun de=>(∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q)).card:ℝ)*E (W*Q):=by
      rw [Finset.sum_congr rfl fun de hde=>by rw [(Finset.mem_filter.mp hde).2],Finset.sum_const,nsmul_eq_mul]
    rw [hconst]
    have hflt_eq:Valid.filter (fun de=>(∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q) =
        (D ×ˢ D).filter (fun de=>(∀ i j:Fin r,i ≠ j→ Nat.Coprime (de.1 i) (de.2 j)) ∧
          (∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q):=by
      ext de; simp [Valid,Finset.mem_filter,and_assoc]
    have hfib:((Valid.filter (fun de=>(∏ i:Fin r,Nat.lcm (de.1 i) (de.2 i))=Q)).card:ℝ) ≤
        (3*(r:ℝ))^Q.primeFactors.card:=by
      rw [hflt_eq]
      have h1:=fiber_card_le D (fun d hd=>(hD_props d hd).2.1) Q hQf.2.1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hfib (hE_nn (W*Q) hWQ_m hQ_cop_B)
  have hQ_Enn:∀ Q∈Q_set,0≤ E (W*Q):=by
    intro Q hQ
    have hQf:=Finset.mem_filter.mp hQ
    have hQI:=Finset.mem_Icc.mp hQf.1
    exact hE_nn (W*Q) (Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQI.1,(Nat.mul_le_mul_left W hQI.2).trans hWR2⟩)
      (hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K))
  have hCS:∑ Q∈Q_set,((3*(r:ℝ))^Q.primeFactors.card)*E (W*Q) ≤
      √((2*(x:ℝ) / (W.totient:ℝ)) *
        Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ))*E_BV):=by
    have hsum_nn:0≤ ∑ Q∈Q_set,((3*(r:ℝ))^Q.primeFactors.card)*E (W*Q) :=
      Finset.sum_nonneg fun Q hQ=>mul_nonneg (by positivity) (hQ_Enn Q hQ)
    rw [← Real.sqrt_sq hsum_nn]
    apply Real.sqrt_le_sqrt
    have hrew_sq:∑ Q∈Q_set,((3*(r:ℝ))^Q.primeFactors.card)*E (W*Q) =
        ∑ Q∈Q_set,(((3*(r:ℝ))^Q.primeFactors.card)* √(E (W*Q)))* √(E (W*Q)):=by
      apply Finset.sum_congr rfl; intro Q hQ
      rw [mul_assoc,Real.mul_self_sqrt (hQ_Enn Q hQ)]
    rw [hrew_sq]
    have hcs_ineq:=Finset.sum_mul_sq_le_sq_mul_sq Q_set
      (fun Q=>((3*(r:ℝ))^Q.primeFactors.card)* √(E (W*Q)))
      (fun Q=>√(E (W*Q)))
    have hfac1:∑ Q∈Q_set,(((3*(r:ℝ))^Q.primeFactors.card)* √(E (W*Q)))^2 ≤
        (2*(x:ℝ) / (W.totient:ℝ)) *
          Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ)):=by
      have hterm:∀ Q∈Q_set,(((3*(r:ℝ))^Q.primeFactors.card)* √(E (W*Q)))^2 ≤
          (2*(x:ℝ) / (W.totient:ℝ))*(((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ)):=by
        intro Q hQ
        have hQf:=Finset.mem_filter.mp hQ
        have hcop_WQ:Nat.Coprime W Q:=(hQf.2.2.coprime_dvd_right hW_dvd_K).symm
        rw [mul_pow,Real.sq_sqrt (hQ_Enn Q hQ),← pow_mul,mul_comm Q.primeFactors.card 2,pow_mul,
          show (3*(r:ℝ))^2=9*(r:ℝ)^2 by ring]
        have hE_le:E (W*Q)≤2*(x:ℝ) / ((W*Q).totient:ℝ):=min_le_right _ _
        have htot_eq:2*(x:ℝ) / ((W*Q).totient:ℝ)=(2*(x:ℝ) / (W.totient:ℝ)) / (Q.totient:ℝ):=by
          rw [Nat.totient_mul hcop_WQ]; push_cast; ring
        have h1:=mul_le_mul_of_nonneg_left (hE_le.trans_eq htot_eq)
          (pow_nonneg (show (0:ℝ)≤9*(r:ℝ)^2 by positivity) Q.primeFactors.card)
        linarith [show ((9*(r:ℝ)^2)^Q.primeFactors.card)*((2*(x:ℝ) / (W.totient:ℝ)) / (Q.totient:ℝ)) =
          (2*(x:ℝ) / (W.totient:ℝ))*(((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ)) by ring]
      calc _≤ ∑ Q∈Q_set,(2*(x:ℝ) / (W.totient:ℝ))*(((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ)) :=
            Finset.sum_le_sum hterm
        _=(2*(x:ℝ) / (W.totient:ℝ))* ∑ Q∈Q_set,((9*(r:ℝ)^2)^Q.primeFactors.card) / (Q.totient:ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _≤(2*(x:ℝ) / (W.totient:ℝ)) *
              Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ)) :=
            mul_le_mul_of_nonneg_left (euler_prod_omega_le hD_primes) (by positivity)
    have hfac2:∑ Q∈Q_set,(√(E (W*Q)))^2≤ E_BV:=by
      have hterm:∀ Q∈Q_set,(√(E (W*Q)))^2≤ M (W*Q):=fun Q hQ=>by
        rw [Real.sq_sqrt (hQ_Enn Q hQ)]; exact min_le_left _ _
      refine (Finset.sum_le_sum hterm).trans ?_
      have hinj:Set.InjOn (fun Q:ℕ=>W*Q) (Q_set:Set ℕ):=fun a _ b _ heq =>
        Nat.eq_of_mul_eq_mul_left hW_pos heq
      rw [← Finset.sum_image (f:=M) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨Q,hQ,rfl⟩:=hm
        have hQf:=Finset.mem_filter.mp hQ
        have hQI:=Finset.mem_Icc.mp hQf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hW_pos hQI.1,(Nat.mul_le_mul_left W hQI.2).trans hWR2⟩,
          hWB_cop.mul_left (hQf.2.2.coprime_dvd_right hB_dvd_K)⟩
      · intro m hm _; exact hM_nn m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    have hfac2_nn:0≤ ∑ Q∈Q_set,(√(E (W*Q)))^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    exact hcs_ineq.trans (mul_le_mul hfac1 hfac2 hfac2_nn (by positivity))
  exact hrem1.trans (mul_le_mul_of_nonneg_left (hgroup.trans hCS) (by positivity))
lemma selberg_crt_bv_main {r K D₀ R W B x y_floor:ℕ}
    (hW_sqf:Squarefree W) (hW_dvd_K:W∣ K) (hB_dvd_K:B∣ K) (hWB_cop:Nat.Coprime W B)
    (hD_primes:∀ s:ℕ,s.Prime→ s≤ D₀→ s∣ K)
    (h2r2:2*r^2≤ D₀) (hR1:1≤ R) (hRx:R< x / 2) (hDx:D₀< x / 2)
    (hW_le_D0:∀ s∈W.primeFactors,s≤ D₀)
    (hy_ge:2*r^2*x≤ y_floor)
    (hWR2:W*R^2≤ ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊)
    (h:Fin r→ ℕ) (hh_inj:Function.Injective h) (hh_le:∀ i,h i≤2*r^2)
    (D:Finset (Fin r→ ℕ))
    (hD_props:∀ d∈D,(∀ i,1≤ d i)∧ Squarefree (∏ i,d i)∧ Nat.Coprime (∏ i,d i) K∧ ∏ i,d i≤ R)
    (lam:(Fin r→ ℕ)→ ℝ) (Λ:ℝ) (hΛ_nn:0≤ Λ) (hΛ:∀ d∈D,|lam d| ≤ Λ)
    (M:ℕ→ ℝ)
    (hBV:∀ m∈Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊,Nat.Coprime m B→ ∀ a:(ZMod m)ˣ,
      |(((Finset.Ioc (x / 2) x).filter (fun p:ℕ=>p.Prime∧(p:ZMod m)=(a:ZMod m))).card:ℝ) -
        (((Finset.Ioc (x / 2) x).filter Nat.Prime).card:ℝ) / (m.totient:ℝ)| ≤ M m) :
    let P:=(Finset.Ioc (x / 2) x).filter Nat.Prime
    let V:=(Finset.Ioc x y_floor).filter Nat.Prime
    let T:=Finset.Icc (-(y_floor:ℤ)) (y_floor:ℤ)
    let G_W:=∏ s∈W.primeFactors,(s - (Finset.univ.image (fun i:Fin r=>(h i:ZMod s))).card)
    let Q1:=∑ d∈D,∑ e∈D,
      if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
        lam d*lam e / ((∏ i,Nat.lcm (d i) (e i):ℕ):ℝ)
      else 0
    let Q2:Fin r→ ℝ:=fun i₀ =>
      ∑ d∈D.filter (fun d=>d i₀=1),∑ e∈D.filter (fun e=>e i₀=1),
        if (∀ i j:Fin r,i ≠ j→ Nat.Coprime (d i) (e j)) then
          lam d*lam e / ((∏ i,Nat.lcm (d i) (e i)).totient:ℝ)
        else 0
    let E_BV:=∑ m∈(Finset.Icc 1 ⌊(x:ℝ)^(1 / 3:ℝ)⌋₊).filter (fun m=>Nat.Coprime m B),M m
    ∃ w:ℕ→ ℤ→ ℝ,
      (∀ p∈P,(∀ n,0≤ w p n)∧(∀ n,n ∉ T→ w p n=0)∧(∀ n,w p n≤((R:ℝ)* Λ)^2) ∧
        |(∑ n∈T,w p n) - ((G_W:ℝ) / (W:ℝ))*(2*(y_floor:ℝ)+1)*Q1| ≤
          (W:ℝ)*(∑ d∈D,|lam d|)^2) ∧
      (∀ q∈V,
        |(∑ p∈P,∑ i:Fin r,w p ((q:ℤ) - (h i:ℤ)*(p:ℤ))) -
          ((G_W:ℝ) / (W.totient:ℝ))*(P.card:ℝ)*(∑ i₀:Fin r,Q2 i₀)| ≤
          (r:ℝ)*(W:ℝ)* Λ^2 *
            √((2*(x:ℝ) / (W.totient:ℝ)) *
              Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ))*E_BV)):=by
  intro P V T G_W Q1 Q2 E_BV
  refine ⟨sieveWeight h T W D lam,?_,?_⟩
  · intro p hp
    have hpp:p.Prime:=(Finset.mem_filter.mp hp).2
    have hRp:R< p:=lt_trans hRx (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hWp:∀ s∈W.primeFactors,¬ s∣ p:=by
      intro s hs hsdvd
      have hsp:=Nat.prime_of_mem_primeFactors hs
      have hs_le:=hW_le_D0 s hs
      have hp_gt:D₀< p:=lt_trans hDx (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have:=(hpp.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
      omega
    have hpt:=pointwise_w_bound (W:=W) hD_primes h2r2 hpp hRp h hh_inj hh_le T D hD_props lam Λ hΛ_nn hΛ
    have hS1:=S1_expansion_bound hW_sqf hW_dvd_K hD_primes h2r2 hpp hRp hWp h hh_inj hh_le D hD_props lam (y_floor:=y_floor)
    exact ⟨hpt.1,hpt.2.1,hpt.2.2,hS1⟩
  · intro q hq
    rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _≤ ∑ _i₀:Fin r,(W:ℝ)* Λ^2 *
            √((2*(x:ℝ) / (W.totient:ℝ)) *
              Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ))*E_BV) :=
          Finset.sum_le_sum fun i₀ _ =>
            S2_single_i0_bound hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 hq
              h hh_inj hh_le D hD_props lam Λ hΛ_nn hΛ M hBV i₀
      _=(r:ℝ)*(W:ℝ)* Λ^2 *
            √((2*(x:ℝ) / (W.totient:ℝ)) *
              Real.exp (18*(r:ℝ)^2* ∑ s∈Nat.primesLE (R^2) \ Nat.primesLE D₀,(1:ℝ) / (s:ℝ))*E_BV):=by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
end B3G46Part3
theorem OMA.B3G46H4.sol3:OMA.B3G46H4.H3:=by
 intro r K D₀ R W B x y h D lam Λ M M₃ P hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes
  h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 hh_inj hh_le hD_props hΛ_nn hΛ hBV
  T G_W cp Q1 Q2 E_BV
 have hmain:=B3G46Part3.selberg_crt_bv_main hW_sqf hW_dvd_K hB_dvd_K hWB_cop hD_primes
  h2r2 hR1 hRx hDx hW_le_D0 hy_ge hWR2 h hh_inj hh_le D hD_props lam Λ hΛ_nn hΛ M hBV
 convert hmain

theorem OMA.solution:OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H4 :=
 OMA.B3G46H4.main OMA.B3G46H4.sol1 OMA.B3G46H4.sol2 OMA.B3G46H4.sol3
