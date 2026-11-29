import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1

/-!
# Exact binary orders after removing a bounded set of prime directions

For the odd part m of the binary exponent remove at most 44 + log₃ c prime
directions. Every nontrivial divisor d supported on the survivors contributes
a distinct ordinary prime of exact order 2^(t+1) d. Its whole geometric
quotient is squarefree, and its primes have successors coprime to the kernel.
The two residual ranks concern prime and composite singleton quotients.

Credit: the fixed-kernel setup and exponent identity come from @strantalis
(#50852), the finite-kernel construction from #43914, and the unitary divisor
product from @adammcarter. The cyclotomic evaluation and modular order argument
extends the earlier prime-power calculation in #56813.
-/

-- uses note #342106
-- uses note #344976

/- Quantitative rank and size bounds from the two Euler-product thresholds. -/
namespace KernelMassGeometry
open Finset

private theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

private theorem sum_lower (S : Finset ℕ) (f : ℕ → ℚ) (nf : ∀z∈S, 0≤f z) :
    1+∑z∈S, f z ≤ ∏z∈S,(1+f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S h ih =>
    rw [sum_insert h,prod_insert h]
    have a := nf p (mem_insert_self p S)
    have n (z) (hz:z∈S) := nf z (mem_insert_of_mem hz)
    have t := ih n
    have s : 0≤∑ z∈S,f z := sum_nonneg n
    nlinarith [mul_nonneg a (show 0≤(∏ z∈S,(1+f z))-1 by linarith)]

private theorem mass {S : Finset ℕ}
    (cross : (5001/5000:ℚ) < ∏ z∈S,(1+5/(z:ℚ))) : (1/5001:ℚ) < ∑z∈S,5/(z:ℚ) := by
  have nf (z : ℕ) (_hz:z∈S) : 0≤5/(z:ℚ) := by positivity
  have h := one_sub_sum_mul_prod_le S _ nf
  by_contra! sm
  have non : 0 ≤ ∏ z∈S, (1+5/(z:ℚ)) := prod_nonneg fun z hz => by positivity
  have lt : (1:ℚ)< (1- ∑z∈S,5/(z:ℚ))*(∏z∈S,(1+5/(z:ℚ))) :=
    calc
      1 = (1-(1/5001:ℚ))*(5001/5000) := by norm_num
      _ < (1-(1/5001:ℚ))*(∏z∈S,(1+5/(z:ℚ))) := mul_lt_mul_of_pos_left cross (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) non
  linarith

theorem rank_floor {S : Finset ℕ}
    (sep : ∀z∈S, S.card+3≤z)
    (cap : (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (cross : (5001/5000:ℚ)<∏z∈S,(1+5/(z:ℚ))) :
    S.card≤44 ∧ ∀z∈S, 2101*S.card+6299≤4*z := by
  let d (z : ℕ) : ℚ := ((S.card:ℚ)+3)/((z:ℚ)-2-S.card)
  have size (z : ℕ) (h:z∈S) : (S.card:ℚ)+3≤z := by exact_mod_cast sep z h
  have pos (z : ℕ) (h:z∈S) : 0 < (z:ℚ)-2-S.card := by linarith [size z h]
  have non (z : ℕ) (h:z∈S) : 0≤d z := div_nonneg (by positivity) (pos z h).le
  have eq (z : ℕ) (h:z∈S) : 1+d z=((z:ℚ)+1)/((z:ℚ)-2-S.card) := by
    dsimp [d]
    field_simp [(pos z h).ne']
    ring
  have upper : 1+∑z∈S, d z≤2101/2097 :=
    (sum_lower S d non).trans ((le_of_eq (prod_congr rfl eq)).trans cap)
  constructor
  · by_contra! s
    have rank : (45:ℚ)≤S.card := by exact_mod_cast s
    have term (z : ℕ) (h:z∈S) : (48/5:ℚ)*(5/(z:ℚ))≤d z := by
      have zp : 0<(z:ℚ) := by linarith [size z h, rank]
      dsimp only [d]
      rw [show (48/5:ℚ)*(5/(z:ℚ))=48/(z:ℚ) by ring,div_le_div_iff₀ zp (pos z h)]
      nlinarith [mul_nonneg (show 0≤(S.card:ℚ)+3-48 by linarith) zp.le]
    have h := sum_le_sum term
    rw [←mul_sum] at h
    linarith [mass cross]
  · intro z hz
    have h := single_le_sum non hz
    have h' : d z ≤ 4/2097 := by linarith
    dsimp only [d] at h'
    rw [div_le_iff₀ (pos z hz)] at h'
    have h'' : 2101*(S.card:ℚ)+6299≤4*(z:ℚ) := by linarith
    exact_mod_cast h''

theorem small_member {T : Finset ℕ} (pos : ∀ z∈T,0<z)
    (cross : (5001/5000:ℚ)<∏z∈T,(1+5/(z:ℚ))) : ∃ z∈T, z<25005*T.card := by
  have hm := mass cross
  have ne : T.Nonempty := by
    by_contra! hempty
    norm_num [hempty] at hm
  have cp : (0:ℚ)<T.card := by exact_mod_cast card_pos.mpr ne
  by_contra! bad
  have point (z : ℕ) (hz:z∈T) : (5001*(T.card:ℚ))*(5/(z:ℚ))≤1 := by
    rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast pos z hz)]
    have nz : (25005:ℚ)*T.card≤z := by exact_mod_cast bad z hz
    linarith
  have h := Finset.sum_le_sum point
  rw [←mul_sum] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  nlinarith [mul_pos cp (sub_pos.mpr hm)]

/-- An odd denominator gives a quantitative gap for every proper subkernel. -/
theorem next_member {A T : Finset ℕ} (sub : A⊆T) (missing : (T\A).Nonempty)
    (pr : ∀ z∈T, z.Prime ∧ 2<z)
    (cross : (5001/5000:ℚ)<∏z∈T,(1+5/(z:ℚ)))
    (mini : ∀ r∈T, (∏ z∈T.erase r,(1+5/(z:ℚ)))≤5001/5000) :
    ∃ z∈T\A, z < 25005*(T\A).card*(∏x∈A,x) := by
  classical
  let U := T\A
  let f (i : ℕ) : ℚ := 1+5/(i:ℚ)
  let D : ℕ := ∏x∈A,x
  let N : ℕ := ∏x∈A,(x+5)
  let m : ℚ := ∑x∈U,5/(x:ℚ)
  have ppos {x : ℕ} (hx:x∈T) : 0<x := (pr x hx).1.pos
  have fone (x : ℕ) : 1≤f x := by dsimp [f]; linarith [show (0:ℚ)≤5/(x:ℚ) by positivity]
  obtain ⟨r,hr⟩ := missing
  have small : ∏x∈A,f x≤5001/5000 := by
    apply le_trans _ (mini r (mem_sdiff.mp hr).1)
    apply prod_le_prod_of_subset_of_one_le _ (fun x _ => (fone x).trans' zero_le_one) (fun x _ _ => fone x)
    exact fun x hx => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hr).2 (h ▸ hx),sub hx⟩
  have eq : (∏x∈A,f x)*(D:ℚ)=(N:ℚ) := by
    dsimp [D,N]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro x hx
    dsimp [f]
    have nz : (x:ℚ)≠0 := by exact_mod_cast (ppos (sub hx)).ne'
    field_simp
  have dpos : 0<D := prod_pos (fun x hx => ppos (sub hx))
  have dne : (1:ℚ)≤D := by exact_mod_cast dpos
  have order : 5000*N≤5001*D := by
    have j := mul_le_mul_of_nonneg_right small (by positivity : (0:ℚ)≤D)
    have b : 5000*(N:ℚ)≤5001*(D:ℚ) := by rw [eq] at j; linarith
    exact_mod_cast b
  have sep : 5000*N+1≤5001*D := by
    have oddD : Odd D := by
      rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
      intro d
      obtain ⟨q,hq,dq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp d
      have eq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q (sub hq)).1).mp dq
      have gt := (pr q (sub hq)).2
      omega
    obtain ⟨k,hk⟩ := (show Odd 5001 by decide).mul oddD
    omega
  have sepq : 5000*(N:ℚ)+1≤5001*(D:ℚ) := by exact_mod_cast sep
  have split : (∏x∈U,f x)*(∏x∈A,f x)=∏x∈T,f x := prod_sdiff sub
  have env : (1-m)*(∏x∈U,f x)≤1 :=
    one_sub_sum_mul_prod_le U (fun x => 5/(x:ℚ)) (fun x _ => by positivity)
  have nega : 0≤∏x∈A,f x := prod_nonneg fun x _ => (fone x).trans' zero_le_one
  have pm : 0 ≤ m := sum_nonneg fun x _ => by positivity
  have strong : 1<5001*(D:ℚ)*m := by
    by_contra! h
    have one : 0<1-m := by nlinarith [mul_nonneg (sub_nonneg.mpr dne) pm]
    have e2 := mul_le_mul_of_nonneg_right env nega
    rw [mul_assoc,split,one_mul] at e2
    have e3 := (mul_lt_mul_of_pos_left cross one).trans_le e2
    have strict := mul_lt_mul_of_pos_right e3 (show (0:ℚ)<D by linarith)
    rw [eq] at strict
    nlinarith
  by_contra! bad
  have point (z : ℕ) (hz:z∈U) : (5001*(D:ℚ)*(U.card:ℚ))*(5/(z:ℚ))≤1 := by
    have hzb : (25005:ℚ)*(U.card:ℚ)*(D:ℚ)≤z := by exact_mod_cast bad z hz
    rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast ppos (mem_sdiff.mp hz).1)]
    linarith
  have h := sum_le_sum point
  rw [←mul_sum] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  change _ * m ≤ _ at h
  have up : (0:ℚ)<U.card := by exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨r,hr⟩)
  nlinarith [mul_pos up (sub_pos.mpr strong)]

/-- Uniform, explicit replacement of the compactness cutoff for the minimal kernel. -/
theorem all_coordinates {T : Finset ℕ} {b : ℕ} (rank : T.card≤44) (boundRank : T.card≤b)
    (pr : ∀ z∈T, z.Prime ∧ 2<z)
    (cross : (5001/5000:ℚ)<∏z∈T,(1+5/(z:ℚ)))
    (mini : ∀ r∈T, (∏ z∈T.erase r,(1+5/(z:ℚ)))≤5001/5000) :
    (∏ q∈T,q) ≤ 1100220^(2^T.card-1) ∧ ∀z∈T,z≤1100220^(2^b-1) := by
  classical
  have grow (k : ℕ) (le : k≤T.card) : ∃ A⊆T, A.card=k ∧
      (∏q∈A,q)*1100220≤1100220^(2^k) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨A,sa,card,bound⟩ := ih (by omega)
      have more : (T\A).Nonempty := by
        by_contra! emp
        have ts : T⊆A := sdiff_eq_empty_iff_subset.mp emp
        have h := card_le_card ts
        omega
      obtain ⟨q,hq,small⟩ := next_member sa more pr cross mini
      obtain ⟨mem,out⟩ := mem_sdiff.mp hq
      have card44 := (card_le_card (sdiff_subset (s:=T) (t:=A))).trans rank
      have small' : q≤(∏z∈A,z)*1100220 := by
        calc q ≤ 25005*(T\A).card*(∏z∈A,z) := small.le
             _ ≤ 25005*44*(∏z∈A,z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card44)
             _ = _ := by ring
      refine ⟨insert q A,insert_subset mem sa,by simp [out,card],?_⟩
      rw [prod_insert out]
      calc q*(∏z∈A,z)*1100220 = q*((∏z∈A,z)*1100220) := by ring
           _ ≤ (1100220^(2^k))*(1100220^(2^k)) := Nat.mul_le_mul (small'.trans bound) bound
           _ = 1100220^(2^(k+1)) := by rw [pow_succ 2 k,pow_mul,pow_two]
  obtain ⟨A,sa,card,raw⟩ := grow T.card le_rfl
  have at' : A=T := eq_of_subset_of_card_le sa card.ge
  subst A
  have pos : 0 < 2^T.card := pow_pos (by decide) _
  have e : 2^T.card=(2^T.card-1)+1 := by omega
  have fine : (∏q∈T,q)≤1100220^(2^T.card-1) := by
    have h := raw
    conv_rhs at h => rw [e,pow_succ]
    exact Nat.le_of_mul_le_mul_right h (by decide)
  refine ⟨fine,fun z hz => ?_⟩
  have rest : 1≤∏q∈T.erase z,q := prod_pos (fun q hq => (pr q (mem_of_mem_erase hq)).1.pos)
  have lo : z≤∏q∈T,q := by
    rw [←mul_prod_erase T (fun p:ℕ => p) hz]
    simpa using Nat.mul_le_mul_left z rest
  have ex : 2^T.card-1≤2^b-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) boundRank) 1
  exact lo.trans (fine.trans (Nat.pow_le_pow_right (by decide) ex))

end KernelMassGeometry

namespace KernelDonorBudget
open Finset

-- The fixed prime-power block identity is from parent #50852.
private theorem block_exp {n c : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, Nat.Prime r)
    (block : ∏ r ∈ T, r ^ n.factorization r = c) {r : ℕ} (hr : r ∈ T) :
    c.factorization r = n.factorization r := by
  rw [← block, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hT q hq).ne_zero)]
  calc
    _ = ∑ q ∈ T, if q = r then n.factorization q else 0 := by
      apply sum_congr rfl
      intro q hq
      simp [(hT q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := by simp [hr]

private theorem donor_bound {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T Q : Finset ℕ} (hT : ∀ r ∈ T, Nat.Prime r ∧ r ≠ 2)
    (block : ∏ r ∈ T, r ^ n.factorization r = c) (sub : Q ⊆ n.primeFactors)
    (donor : ∀ q ∈ Q, ∃ r ∈ T, r ∣ 1 + q ^ n.factorization q) :
    Q.card ≤ ∑ r ∈ T, c.factorization r := by
  classical
  let f (q : ℕ) := 1 + q ^ n.factorization q
  have sum_r (r : ℕ) (hr : r ∈ T) : ∑ q ∈ n.primeFactors, (f q).factorization r = c.factorization r := by
    have nz (q : ℕ) (_ : q ∈ n.primeFactors) : f q ≠ 0 := by simp [f]
    have nd : ¬r ∣ 2 := fun h => (hT r hr).2 ((Nat.prime_dvd_prime_iff_eq (hT r hr).1 Nat.prime_two).mp h)
    rw [← Nat.factorization_prod_apply nz, block_exp (fun q hq => (hT q hq).1) block hr]
    dsimp [f]
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd, zero_add]
  calc
    Q.card = ∑ q ∈ Q, 1 := by simp
    _ ≤ ∑ q ∈ Q, ∑ r ∈ T, (f q).factorization r := by
      apply sum_le_sum
      intro q hq
      obtain ⟨r, hr, hd⟩ := donor q hq
      exact ((hT r hr).1.factorization_pos_of_dvd (by simp) hd).trans_le
        (single_le_sum (f := fun r => (f q).factorization r) (fun _ _ => Nat.zero_le _) hr)
    _ = ∑ r ∈ T, ∑ q ∈ Q, (f q).factorization r := sum_comm
    _ ≤ ∑ r ∈ T, ∑ q ∈ n.primeFactors, (f q).factorization r :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_congr rfl sum_r

private theorem simple_donor_budget {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T Q : Finset ℕ} (hT : ∀ r ∈ T, Nat.Prime r ∧ r ≠ 2)
    (block : ∏ r ∈ T, r ^ n.factorization r = c) (sub : Q ⊆ n.primeFactors)
    (simple : ∀ q ∈ Q, n.factorization q = 1)
    (donor : ∀ q ∈ Q, ∃ r ∈ T, r ∣ q+1) :
    Q.card ≤ ∑ r ∈ T, c.factorization r := by
  apply donor_bound hn hT block sub
  intro q hq
  simpa [simple q hq, add_comm] using donor q hq

private theorem budget_le_log {n c : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, Nat.Prime r ∧ r ≠ 2)
    (block : ∏ r ∈ T, r ^ n.factorization r = c) :
    (∑ r ∈ T, c.factorization r) ≤ Nat.log 3 c := by
  have hc : 0 < c := by
    rw [← block]
    exact prod_pos fun r hr => pow_pos (hT r hr).1.pos _
  apply (Nat.le_log_iff_pow_le (by decide) hc.ne').mpr
  rw [← prod_pow_eq_pow_sum]
  conv_rhs => rw [← block]
  apply prod_le_prod'
  intro r hr
  rw [block_exp (fun q hq => (hT q hq).1) block hr]
  have := (hT r hr).1.two_le
  have := (hT r hr).2
  exact Nat.pow_le_pow_left (by omega) _

private theorem exceptional_card {n c : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : S.card ≤ 44) (hT : ∀ r ∈ T, Nat.Prime r ∧ r ≠ 2)
    (block : ∏ r ∈ T, r ^ n.factorization r = c) :
    ((S ∪ n.primeFactors.filter (fun q => n.factorization q = 1 ∧ ∃ r ∈ T, r ∣ q+1))).card ≤ 44 + Nat.log 3 c := by
  let D := n.primeFactors.filter (fun q => n.factorization q = 1 ∧ ∃ r ∈ T, r ∣ q+1)
  have hd := simple_donor_budget (Q:=D) hn hT block (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  exact (card_union_le S D).trans (Nat.add_le_add hS (hd.trans (budget_le_log hT block)))

private theorem quotient_facts {n t m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = 2^t*m) (hm : Odd m) (hd : d ∣ m) :
    let B := 2^(2^t)
    let V := (B^d+1)/(B+1)
    V ∣ n ∧ ¬ 2 ∣ V ∧ B^d+1 ∣ n ∧ V ∣ 2^(n.factorization 2)+1 := by
  intro B V
  obtain ⟨k, h⟩ := hd
  have ho : Odd (d*k) := h ▸ hm
  have dp := (Nat.odd_mul.mp ho).1
  have kp := (Nat.odd_mul.mp ho).2
  have den : B+1 ∣ B^d+1 := by simpa using dp.nat_add_dvd_pow_add_pow B 1
  have quotient : V ∣ B^d+1 := Nat.div_dvd_of_dvd den
  have extend : B^d+1 ∣ (B^d)^k+1 := by simpa using kp.nat_add_dvd_pow_add_pow (B^d) 1
  have sub : B^d+1 ∣ 2^(n.factorization 2)+1 := by
    simpa only [B, ← pow_mul, ha, h, Nat.mul_assoc] using extend
  have main := quotient.trans sub
  have mp : 0 < m := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hm
  have a : 0 < n.factorization 2 := by rw [ha]; positivity
  have mt : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos a.ne', hn.2.ne'⟩
  have binary : 2^(n.factorization 2)+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm]
    exact dvd_prod_of_mem (fun q => 1+q^n.factorization q) mt
  have even : 2 ∣ 2^(n.factorization 2) := dvd_pow_self _ a.ne'
  have odd : ¬ 2 ∣ V := fun hv => by have := hv.trans main; omega
  have baseOdd : ¬2 ∣ B^d+1 := fun hv => by have := hv.trans sub; omega
  have subN := (Nat.prime_two.coprime_iff_not_dvd.mpr baseOdd).symm.dvd_of_dvd_mul_left (sub.trans binary)
  exact ⟨quotient.trans subN, odd, subN, main⟩

private theorem clean_quotient {n t m d : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : n.factorization 2 = 2^t*m) (hm : Odd m) (hd : d ∣ m) :
    let B := 2^(2^t)
    let V := (B^d+1)/(B+1)
    (∀ q ∈ (S ∪ n.primeFactors.filter (fun q => n.factorization q = 1 ∧ ∃ r ∈ T, r ∣ q+1)), ¬ q ∣ V) →
      V ∣ n ∧ Squarefree V ∧ ∀ q, q.Prime → q ∣ V →
        q ≠ 2 ∧ n.factorization q = 1 ∧ ∀ r ∈ T, ¬r ∣ q+1 := by
  intro B V avoid
  have ⟨vn, odd, _, _⟩ := quotient_facts hn ha hm hd
  have primes (q : ℕ) (hp : q.Prime) (hv : q ∣ V) :
      q ≠ 2 ∧ n.factorization q = 1 ∧ ∀ r ∈ T, ¬r ∣ q+1 := by
    have h2 : q ≠ 2 := by rintro rfl; exact odd hv
    have ns : q ∉ S := fun h => avoid q (mem_union_left _ h) hv
    have nd : ¬q^2 ∣ n := fun h => ns ((hs q).mpr ⟨hp,h2,h⟩)
    have mq := Nat.mem_primeFactors.mpr ⟨hp, hv.trans vn, hn.2.ne'⟩
    have lo := hp.factorization_pos_of_dvd hn.2.ne' (hv.trans vn)
    have hi : ¬2 ≤ n.factorization q := fun z => nd ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr z)
    have eone : n.factorization q = 1 := by omega
    refine ⟨h2, eone, ?_⟩
    intro r hr dr
    exact avoid q (mem_union_right _ (mem_filter.mpr ⟨mq, eone, r, hr, dr⟩)) hv
  refine ⟨vn, Nat.squarefree_iff_prime_squarefree.mpr ?_, primes⟩
  intro q hq dd
  have hv : q ∣ V := (dvd_mul_right q q).trans dd
  have e := (primes q hq hv).2.1
  have h2 : q^2 ∣ n := by simpa [pow_two] using dd.trans vn
  have hi := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp h2
  omega

private theorem simple_residue {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3=1) (e5 : n.factorization 5=1) (hq : q.Prime)
    (eqn : n.factorization q=1) (hbin : q ∣ 2^(n.factorization 2)+1)
    (four : 4 ∣ n.factorization 2) : q%3=1 := by
  obtain ⟨k, hk⟩ := four
  have m3 : (16^k) % 3 = 1 := by simpa [Nat.ModEq] using (show Nat.ModEq 3 16 1 by decide).pow k
  have m5 : (16^k) % 5 = 1 := by simpa [Nat.ModEq] using (show Nat.ModEq 5 16 1 by decide).pow k
  rw [hk,pow_mul] at hbin
  change q ∣ 16^k+1 at hbin
  have nq3 : q ≠ 3 := fun h => by subst q; omega
  have nq5 : q ≠ 5 := fun h => by subst q; omega
  have nd0 : ¬3 ∣ q := fun h => nq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
  by_contra h
  have hd : 3 ∣ q+1 := by omega
  have sub : ({q,5}:Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have one (x) (hx : x∈({q,5}:Finset ℕ)) : n.factorization x=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have pay (x) (hx : x∈({q,5}:Finset ℕ)) : ∃ r ∈ ({3}:Finset ℕ), r ∣ x+1 := by
    refine ⟨3, by simp, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hd
    · decide
  have lim := simple_donor_budget (c:=3) hn (T:={3})
    (by intro r hr; simp only [mem_singleton] at hr; subst r; decide)
    (by simp [e3]) sub one pay
  simp [nq5, (show Nat.Prime 3 by decide).factorization_self] at lim

end KernelDonorBudget

namespace BinaryIndexPacking

private theorem order_lift {G : Type*} [Monoid G] (x : G) (t : ℕ)
    (h : 2 ∣ orderOf (x^(2^t))) : orderOf x=2^t*orderOf (x^(2^t)) := by
  induction t with
  | zero => simp
  | succ k ih =>
    let u := x^(2^k)
    have he : x^(2^(k+1))=u^2 := by rw [pow_succ, pow_mul]
    rw [he] at h ⊢
    have du : 2∣orderOf u := h.trans (orderOf_pow_dvd 2)
    have half : orderOf (u^2)=orderOf u/2 := orderOf_pow_of_dvd (by decide) du
    rw [ih du, pow_succ, Nat.mul_assoc, half, Nat.mul_div_cancel' du]

end BinaryIndexPacking

namespace OddBinarySieve
open Finset Polynomial

private theorem rep_mul {B d : ℕ} (hd : Odd d) : (∑ i ∈ range d, (-(B:ℤ))^i).natAbs*(B+1)=B^d+1 := by
  have e := geom_sum_mul_neg (-(B:ℤ)) d
  rw [hd.neg_pow] at e
  have h : (∑ i∈range d, (-(B:ℤ))^i)*((B:ℤ)+1)=(B:ℤ)^d+1 := by linarith
  have hn : (∑ i∈range d, (-(B:ℤ))^i)*((B+1:ℕ):ℤ)=((B^d+1:ℕ):ℤ) := by push_cast; exact h
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hn

/-- A prime q of the geometric sum forces one fixed prime direction in d.
In residue characteristic q, the sum at 1 equals d. Else its base has
nontrivial multiplicative order dividing d. -/
private theorem direction_mem {B q d : ℕ} (hq : Nat.Prime q) (hd : 0<d) (hit : q∣(∑ i ∈ range d, (-(B:ℤ))^i).natAbs) :
    (if -(B:ZMod q)=1 then q else (orderOf (-(B:ZMod q))).minFac) ∈ d.primeFactors := by
  let : Fact q.Prime := ⟨hq⟩
  have z : (∑ i∈range d, (-(B:ZMod q))^i)=0 := by
    have dz : (q:ℤ) ∣ ∑ i∈range d, (-(B:ℤ))^i := Int.dvd_natAbs.mp (by exact_mod_cast hit)
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dz
  by_cases h : -(B:ZMod q)=1
  · have dv : q∣d := (ZMod.natCast_eq_zero_iff d q).mp (by simpa [h] using z)
    simpa [h] using (Nat.mem_primeFactors.mpr ⟨hq,dv,hd.ne'⟩)
  · have pw : (-(B:ZMod q))^d=1 := by
      have e := geom_sum_mul (-(B:ZMod q)) d
      rw [z,zero_mul] at e
      exact sub_eq_zero.mp e.symm
    have dv := orderOf_dvd_of_pow_eq_one pw
    have ne : orderOf (-(B:ZMod q))≠1 := by
      intro ho
      apply h
      simpa [ho] using pow_orderOf_eq_one (-(B:ZMod q))
    exact Nat.mem_primeFactors.mpr ⟨by simpa only [if_neg h] using Nat.minFac_prime ne,
      by simpa [h] using (Nat.minFac_dvd _).trans dv,hd.ne'⟩

/-- Deleting at most one direction per forbidden prime suffices to purge
all odd exponents supported on the remaining directions, including powers. -/
private theorem sieve (B : ℕ) (P F : Finset ℕ) (primes : ∀ q∈F, Nat.Prime q) :
    ∃ A⊆P, P.card ≤ A.card+F.card ∧
      ∀ d : ℕ, 0<d → d.primeFactors⊆A → ∀ q∈F, ¬q∣(∑ i ∈ range d, (-(B:ℤ))^i).natAbs := by
  classical
  let I := F.image (fun q => (if -(B:ZMod q)=1 then q else (orderOf (-(B:ZMod q))).minFac))
  let A := P \ I
  have hcount := Finset.card_sdiff_add_card_inter P I
  have hinter : (P∩I).card ≤ F.card := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  refine ⟨A,Finset.sdiff_subset,by dsimp [A]; omega,?_⟩
  intro d hd hA q hq hit
  exact (Finset.mem_sdiff.mp (hA (direction_mem (primes q hq) hd hit))).2
    (Finset.mem_image_of_mem _ hq)

/-- Every nontrivial odd divisor layer occurs in the geometric quotient after
the base factor B+1 has been removed. -/
private theorem composite_layer {B d : ℕ} (hB : 1<B) (hd : 1<d) (odd : Odd d) :
    ((cyclotomic (2*d) ℤ).eval (B:ℤ)).natAbs ∣ (∑ i ∈ range d, (-(B:ℤ))^i).natAbs := by
  let D := (2*d).divisors \ d.divisors
  let v (j : ℕ) := (cyclotomic j ℤ).eval (B:ℤ)
  have dz : d≠0 := by omega
  have two : 2∈D := Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by omega⟩,
    fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_divisors h))⟩
  have top : 2*d∈D.erase 2 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩,fun h => (by omega : ¬2*d≤d) (Nat.divisor_le h)⟩⟩
  have eq := congrArg (Polynomial.eval (B:ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left d 2) (by omega : 2*d≠0))
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at eq
  change ((B:ℤ)^d-1)*(∏ j∈D,v j)=(B:ℤ)^(2*d)-1 at eq
  rw [Nat.mul_comm 2 d,pow_mul,pow_two] at eq
  have bl : 1<(B:ℤ)^d := one_lt_pow₀ (by exact_mod_cast hB) dz
  have prod : (∏ j∈D,v j)=(B:ℤ)^d+1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr bl.ne')
    rw [eq]; ring
  have div : v (2*d)∣∏ j∈D.erase 2,v j := Finset.dvd_prod_of_mem v top
  obtain ⟨w,hw⟩ := div
  have hb : v 2=(B:ℤ)+1 := by simp [v,cyclotomic_two]
  rw [←Finset.prod_erase_mul D v two,hw,hb] at prod
  have hn := congrArg Int.natAbs prod
  simp only [Int.natAbs_mul] at hn
  have hcast1 : ((B:ℤ)+1).natAbs=B+1 := by exact_mod_cast Int.natAbs_natCast (B+1)
  have hcast2 : ((B:ℤ)^d+1).natAbs=B^d+1 := by exact_mod_cast Int.natAbs_natCast (B^d+1)
  rw [hcast1,hcast2,←rep_mul odd] at hn
  exact ⟨w.natAbs,(Nat.eq_of_mul_eq_mul_right (by omega) hn).symm⟩

private theorem coprime_index_of_simple {B d q : ℕ} (hq : Nat.Prime q) (odd : Odd d)
    (hit : q∣(∑ i ∈ range d, (-(B:ℤ))^i).natAbs) (simple : ¬q^2∣B^d+1) : ¬q∣d := by
  rintro ⟨k,rfl⟩
  let : Fact q.Prime := ⟨hq⟩
  have qo : Odd q := (Nat.odd_mul.mp odd).1
  have dtop : q∣B^(q*k)+1 := by rw [←rep_mul odd]; exact hit.trans (dvd_mul_right _ _)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dtop
  push_cast at z
  rw [Nat.mul_comm q k,pow_mul,ZMod.pow_card] at z
  have low : q∣B^k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
  have minus : -((B:ZMod q)^k)=1 := by linear_combination -z
  have dh : q∣(∑ i ∈ range q, (-(((B^k):ℕ):ℤ))^i).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [minus]
  apply simple
  rw [Nat.mul_comm q k,pow_mul,←rep_mul qo,pow_two]
  exact Nat.mul_dvd_mul dh low

private theorem divisor_order {t d : ℕ} (hd : 1<d) (odd : Odd d)
    (clean : ∀ q : ℕ, q.Prime → q∣(∑ i ∈ range d, (-(((2^(2^t)):ℕ):ℤ))^i).natAbs → ¬q^2∣(2^(2^t))^d+1) :
    ∃ q : ℕ, q.Prime ∧ q∣(∑ i ∈ range d, (-(((2^(2^t)):ℕ):ℤ))^i).natAbs ∧ orderOf (2:ZMod q)=2^(t+1)*d := by
  let B : ℕ := 2^(2^t)
  have hB : 1<B := Nat.one_lt_two_pow (by positivity)
  have hval : 1<((cyclotomic (2*d) ℤ).eval (B:ℤ)).natAbs := by
    have lower := sub_one_lt_natAbs_cyclotomic_eval (q:=B) (by omega : 1<2*d) hB.ne'
    omega
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd hval.ne'
  have hit : q∣(∑ i ∈ range d, (-(B:ℤ))^i).natAbs := dv.trans (composite_layer hB hd odd)
  have ni := coprime_index_of_simple hq odd hit (clean q hq hit)
  let : Fact q.Prime := ⟨hq⟩
  have hr : IsRoot (cyclotomic (2*d) (ZMod q)) (B:ZMod q) := by
    have ev := cyclotomic.eval_apply (B:ℤ) (2*d) (Int.castRingHom (ZMod q))
    rw [IsRoot.def,show (B:ZMod q)=(Int.castRingHom (ZMod q)) (B:ℤ) by simp,ev]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_natAbs.mp (by exact_mod_cast dv)
  have hc : Nat.Coprime B q := coprime_of_root_cyclotomic (by omega : 0<2*d) hr
  have nq2 : ¬q∣2 := fun h => (hq.coprime_iff_not_dvd.mp hc.symm) (h.trans
    (dvd_pow_self 2 (by positivity : 2^t≠0)))
  have hn : ¬q∣2*d := fun h => (hq.dvd_mul.mp h).elim nq2 ni
  let : NeZero ((2*d:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hn
  have order : orderOf ((2:ZMod q)^(2^t))=2*d := by
    simpa [B] using (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm
  have full := BinaryIndexPacking.order_lift (2:ZMod q) t (order ▸ dvd_mul_right 2 d)
  refine ⟨q,hq,hit,?_⟩
  rw [full,order,pow_succ]; ring

private theorem count_cube {A G : Finset ℕ} {D : ℕ} (pos : 0<D) (primes : ∀ p∈A, Nat.Prime p)
    (each : ∀ U⊆A, U.Nonempty → ∃ q∈G, orderOf (2:ZMod q)=D*∏ p∈U,p) :
    2^A.card ≤ G.card+1 := by
  classical
  let C := A.powerset.erase ∅
  have pick : ∀ U∈C, ∃ q∈G, orderOf (2:ZMod q)=D*∏ p∈U,p := by
    intro U h
    exact each U (mem_powerset.mp (mem_erase.mp h).2) (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1)
  choose f hf horder using pick
  have bound : C.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (fun U => if h : U∈C then f U h else 0)
    · intro U h; change U∈C at h; simpa [h] using hf U h
    · intro U h V k e
      change U∈C at h
      change V∈C at k
      simp only [dif_pos h,dif_pos k] at e
      have hu := horder U h
      rw [e,horder V k] at hu
      have he := Nat.eq_of_mul_eq_mul_left pos hu
      have h1 : U⊆A := mem_powerset.mp (mem_erase.mp h).2
      have h2 : V⊆A := mem_powerset.mp (mem_erase.mp k).2
      have hU := Nat.primeFactors_prod (fun p hp => primes p (h1 hp))
      have hV := Nat.primeFactors_prod (fun p hp => primes p (h2 hp))
      rw [←hU,←hV]
      exact congrArg Nat.primeFactors he.symm
  have he := Finset.card_erase_add_one (show ∅∈A.powerset by simp)
  change (A.powerset.erase ∅).card ≤ G.card at bound
  rw [Finset.card_powerset] at he
  omega
end OddBinarySieve

namespace OddBinarySieve
open Finset

theorem good_family {n t m c : ℕ} {T S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (rank : S.card≤44) (sub : T⊆S)
    (hc : ∏p∈T,p^n.factorization p=c) (ha : n.factorization 2=2^t*m) (hm : Odd m)
    (four : 4∣n.factorization 2) (e3 : n.factorization 3=1) (e5 : n.factorization 5=1) :
    let G := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%3=1 ∧ ∀ r∈T, ¬r∣q+1)
    ∃ A⊆m.primeFactors, m.primeFactors.card ≤ A.card+44+Nat.log 3 c ∧
      (∀ d : ℕ, d∣m → 1<d → d.primeFactors⊆A →
        Squarefree ((∑ i ∈ Finset.range d, (-((2^(2^t):ℕ):ℤ))^i).natAbs) ∧ ((∑ i ∈ Finset.range d, (-((2^(2^t):ℕ):ℤ))^i).natAbs).primeFactors⊆G ∧
        ∃ q∈((∑ i ∈ Finset.range d, (-((2^(2^t):ℕ):ℤ))^i).natAbs).primeFactors,orderOf (2:ZMod q)=2^(t+1)*d) ∧
      2^A.card≤G.card+1 := by
  classical
  intro G
  let B : ℕ := 2^(2^t)
  let F := (S ∪ n.primeFactors.filter (fun q => n.factorization q=1 ∧ ∃ r∈T, r∣q+1))
  have hT (p) (h:p∈T) : Nat.Prime p ∧ p≠2 :=
    ⟨((hs _).mp (sub h)).1, ((hs _).mp (sub h)).2.1⟩
  have fbound := KernelDonorBudget.exceptional_card hn rank hT hc
  have fpr (q) (h:q∈F) : Nat.Prime q := by
    rcases mem_union.mp h with e|e
    · exact ((hs q).mp e).1
    · exact Nat.prime_of_mem_primeFactors (mem_filter.mp e).1
  obtain ⟨A,hA,sz,avoid⟩ := sieve B m.primeFactors F fpr
  change F.card≤44+Nat.log 3 c at fbound
  refine ⟨A,hA,by omega,?_⟩
  have each (d : ℕ) (dv : d∣m) (large : 1<d) (supported : d.primeFactors⊆A) :
      Squarefree ((∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs) ∧ ((∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs).primeFactors⊆G ∧
        ∃ q∈((∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs).primeFactors,orderOf (2:ZMod q)=2^(t+1)*d := by
    have odd : Odd d := by obtain ⟨k,hk⟩ := dv; exact (Nat.odd_mul.mp (hk ▸ hm)).1
    have val : (B^d+1)/(B+1)=(∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs := by rw [←rep_mul odd,Nat.mul_div_cancel _ (Nat.succ_pos B)]
    have all := KernelDonorBudget.clean_quotient (S:=S) (T:=T) hn hs ha hm dv
    have facts := KernelDonorBudget.quotient_facts hn ha hm dv
    change (∀ q∈F, ¬q∣(B^d+1)/(B+1)) → _ at all
    change (B^d+1)/(B+1)∣n ∧ ¬2∣(B^d+1)/(B+1) ∧ B^d+1∣n ∧ (B^d+1)/(B+1)∣2^(n.factorization 2)+1 at facts
    rw [val] at all facts
    obtain ⟨vn,square,point⟩ := all (avoid d (by omega) supported)
    have nz : (∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs≠0 := by intro e; rw [e] at vn; exact hn.2.ne' (by simpa using vn)
    have clean (q) (hq : Nat.Prime q) (h : q∣(∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs) : ¬q^2∣B^d+1 := by
      intro z
      have hi := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp (z.trans facts.2.2.1)
      have one := (point q hq h).2.1
      omega
    obtain ⟨q,prime,hit,order⟩ := divisor_order large odd clean
    refine ⟨square,?_,q,Nat.mem_primeFactors.mpr ⟨prime,hit,nz⟩,order⟩
    intro r hr
    obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨_,one,pay⟩ := point r pr dr
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dr.trans vn,hn.2.ne'⟩,one,
      KernelDonorBudget.simple_residue hn e3 e5 pr one (dr.trans facts.2.2.2) four,pay⟩
  refine ⟨each,count_cube (by positivity : 0<2^(t+1)) (fun p hp => Nat.prime_of_mem_primeFactors (hA hp)) ?_⟩
  intro U hu une
  let d := ∏ p∈U,p
  have up (p) (hp:p∈U) : Nat.Prime p := Nat.prime_of_mem_primeFactors (hA (hu hp))
  have eu : d.primeFactors=U := Nat.primeFactors_prod up
  have dv : d∣m := (Finset.prod_dvd_prod_of_subset _ _ _ (hu.trans hA)).trans (Nat.prod_primeFactors_dvd m)
  have dz : 0<d := Finset.prod_pos fun p h => (up p h).pos
  have large : 1<d := by
    obtain ⟨p,hp⟩ := une
    have le := Nat.le_of_dvd dz (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp)
    have lo := (up p hp).two_le
    omega
  obtain ⟨_,good,q,hq,order⟩ := each d dv large (eu ▸ hu)
  exact ⟨q,good hq,order⟩
end OddBinarySieve

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1
open Finset

def H1 : Prop := ∀ T : Finset ℕ,
    (5001/5000 < ∏p∈T,(1+5/(p:ℚ))) ∧
      (∀r∈T, (∏p∈T.erase r,(1+5/(p:ℚ)))≤5001/5000) →
    ∀ c : ℕ, ∃ K : ℕ, ∀ (n t m : ℕ) (S A : Finset ℕ),
    let B : ℕ := 2^(2^t)
    let R := fun d : ℕ => (B^d+1)/(B+1)
    let G := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%3=1 ∧ ∀r∈T, ¬r∣q+1)
    Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n=2^t*m →
    16∣padicValNat 2 n → padicValNat 2 n%64≠32 → 48≤padicValNat 2 n →
    (∀p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤44 →
    (∀z∈S, 2101*S.card+6299≤4*z) →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097 →
    ¬Squarefree (n/2^padicValNat 2 n) →
    (∀z∈S, 128≤z ∧ S.card+3≤z) → (5001/5000 < ∏p∈S,(1+5/(p:ℚ))) →
    (∀ N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card))≤2101/2097 →
      (∃z∈N, z∣2^(padicValNat 2 n)+1 ∧ z%3=2) ∧
      ∀z∈N, z%3=2 → Even (n.factorization z)) →
    (∃z∈S, z∣2^(padicValNat 2 n)+1 ∧ z%3=2) →
    (∀z∈S, z%3=2 → Even (n.factorization z)) →
    (∀p∈({3,5,7,19,31,223,607}:Finset ℕ), n.factorization p=1) →
    (∀q : ℕ, q.Prime → q∣n → q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
    T⊆S → (∏p∈T,p^n.factorization p)=c →
    (∏p∈T,p)≤1100220^(2^T.card-1) → A⊆m.primeFactors →
    (∀d : ℕ, d∣m → 1<d → d.primeFactors⊆A →
       Squarefree (R d) ∧ (R d).primeFactors⊆G ∧
       ∃q∈(R d).primeFactors, orderOf (2:ZMod q)=2^(t+1)*d) →
    2^A.card≤G.card+1 → (∀p∈A, (R p).Prime) → A.card≤K

def H2 : Prop := ∀ T : Finset ℕ,
    (5001/5000 < ∏p∈T,(1+5/(p:ℚ))) ∧
      (∀r∈T, (∏p∈T.erase r,(1+5/(p:ℚ)))≤5001/5000) →
    ∀ c : ℕ, ∃ K : ℕ, ∀ (n t m : ℕ) (S A : Finset ℕ),
    let B : ℕ := 2^(2^t)
    let R := fun d : ℕ => (B^d+1)/(B+1)
    let G := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%3=1 ∧ ∀r∈T, ¬r∣q+1)
    Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n=2^t*m →
    16∣padicValNat 2 n → padicValNat 2 n%64≠32 → 48≤padicValNat 2 n →
    (∀p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤44 →
    (∀z∈S, 2101*S.card+6299≤4*z) →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097 →
    ¬Squarefree (n/2^padicValNat 2 n) →
    (∀z∈S, 128≤z ∧ S.card+3≤z) → (5001/5000 < ∏p∈S,(1+5/(p:ℚ))) →
    (∀ N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card))≤2101/2097 →
      (∃z∈N, z∣2^(padicValNat 2 n)+1 ∧ z%3=2) ∧
      ∀z∈N, z%3=2 → Even (n.factorization z)) →
    (∃z∈S, z∣2^(padicValNat 2 n)+1 ∧ z%3=2) →
    (∀z∈S, z%3=2 → Even (n.factorization z)) →
    (∀p∈({3,5,7,19,31,223,607}:Finset ℕ), n.factorization p=1) →
    (∀q : ℕ, q.Prime → q∣n → q<2100 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
    T⊆S → (∏p∈T,p^n.factorization p)=c →
    (∏p∈T,p)≤1100220^(2^T.card-1) → A⊆m.primeFactors →
    (∀d : ℕ, d∣m → 1<d → d.primeFactors⊆A →
       Squarefree (R d) ∧ (R d).primeFactors⊆G ∧
       ∃q∈(R d).primeFactors, orderOf (2:ZMod q)=2^(t+1)*d) →
    2^A.card≤G.card+1 → (∀p∈A, ¬(R p).Prime) → A.card≤K

section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  classical
  intro first second T thick c
  obtain ⟨K,first⟩ := first T thick c
  obtain ⟨L,second⟩ := second T thick c
  refine ⟨K+L+44+Nat.log 3 c,?_⟩
  intro n hn nsq S hs sep cap four d3 d5 d7 d19 all sixteen block64 d31 small d223 d607 big cross sub fixed t m hm ha
  obtain ⟨rank,floor⟩ := KernelMassGeometry.rank_floor (fun z h => (sep z h).2) cap cross
  have prT (p : ℕ) (h:p∈T) : p.Prime ∧ 2<p :=
    ⟨((hs p).mp (sub h)).1, lt_of_lt_of_le (by decide : 2<128) (sep p (sub h)).1⟩
  have rt := (card_le_card sub).trans rank
  have product := (KernelMassGeometry.all_coordinates (b:=T.card) rt le_rfl prT thick.1 thick.2).1
  obtain ⟨seed,parity⟩ := all S (fun _ h => h) (fun z h => ⟨((hs z).mp h).1,sep z h⟩) cap
  have simple (p : ℕ) (mem : p∈({3,5,7,19,31,223,607}:Finset ℕ)) : n.factorization p=1 := by
    have ledger : ∀v∈({3,5,7,19,31,223,607}:Finset ℕ), Nat.Prime v ∧ v≠2 ∧ v≤607 := by decide +kernel
    obtain ⟨prime,nt,minor⟩ := ledger p mem
    have hit : p∣n := by
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have pos := prime.factorization_pos_of_dvd hn.2.ne' hit
    have top : ¬2≤n.factorization p := by
      intro high
      have inside := (hs p).mpr ⟨prime,nt,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩
      exact (show ∀ v k : ℕ, v≤607 → 2101*k+6299≤4*v → False by omega) p S.card minor (floor p inside)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge top)) pos
  have localSupport (q : ℕ) (pq : q.Prime) (dn : q∣n) (sz : q<2100) :
      q∈({2,3,5,7,19,31,223,607}:Finset ℕ) := by
    simpa only [mem_insert,mem_singleton] using small q pq dn sz
  let B : ℕ := 2^(2^t)
  let R := fun d : ℕ => (B^d+1)/(B+1)
  let G := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%3=1 ∧ ∀r∈T, ¬r∣q+1)
  have va := (Nat.factorization_def n Nat.prime_two).trans ha
  have vfour : 4∣n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm ▸ four
  obtain ⟨A,am,loss,allA,count⟩ :=
    OddBinarySieve.good_family hn hs rank sub fixed va hm vfour (simple 3 (by decide)) (simple 5 (by decide))
  have projected (C : Finset ℕ) (ca:C⊆A) :
      (∀d : ℕ, d∣m → 1<d → d.primeFactors⊆C →
         Squarefree (R d) ∧ (R d).primeFactors⊆G ∧
         ∃q∈(R d).primeFactors, orderOf (2:ZMod q)=2^(t+1)*d) ∧ 2^C.card≤G.card+1 := by
    refine ⟨?_,(Nat.pow_le_pow_right (by decide) (card_le_card ca)).trans count⟩
    intro d dm large cd
    have oddD : Odd d := Nat.not_even_iff_odd.mp (fun ev =>
      Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ev).trans dm)))
    have qeq : R d=(∑ i ∈ Finset.range d, (-(B:ℤ))^i).natAbs := by
      dsimp [R]
      rw [←OddBinarySieve.rep_mul oddD,Nat.mul_div_cancel _ (Nat.succ_pos B)]
    rw [qeq]
    exact allA d dm large (cd.trans ca)
  let P := A.filter (fun p => (R p).Prime)
  let C := A.filter (fun p => ¬(R p).Prime)
  have pa : P⊆A := filter_subset _ _
  have ca : C⊆A := filter_subset _ _
  obtain ⟨pvalid,pc⟩ := projected P pa
  obtain ⟨cvalid,cc⟩ := projected C ca
  have pk := first n t m S P hn hm ha sixteen block64 big hs rank floor cap nsq sep cross all seed parity simple localSupport
    sub fixed product (pa.trans am) pvalid pc (fun p h => (mem_filter.mp h).2)
  have ck := second n t m S C hn hm ha sixteen block64 big hs rank floor cap nsq sep cross all seed parity simple localSupport
    sub fixed product (ca.trans am) cvalid cc (fun p h => (mem_filter.mp h).2)
  have add : P.card+C.card=A.card := card_filter_add_card_filter_not (s:=A) (fun p => (R p).Prime)
  exact (show ∀ v a x y k l h : ℕ, v≤a+44+h → x+y=a → x≤k → y≤l → v≤k+l+44+h by omega)
    m.primeFactors.card A.card P.card C.card K L (Nat.log 3 c) loss add pk ck

theorem necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 → H1 ∧ H2 := by
  classical
  intro orig
  constructor <;> intro T thick c
  all_goals
    obtain ⟨W,bound⟩ := orig T thick c
    refine ⟨W,?_⟩
    intro n t m S A _B _R _G hn hm ha sixteen block64 big hs _rank _floor cap nsq sep cross all
      _seed _parity simple small sub fixed _product am _family _count _case
    have hit (p : ℕ) (h:p∈({3,5,7,19,31,223,607}:Finset ℕ)) : p∣n := by
      by_contra miss
      have he := simple p h
      rw [Nat.factorization_eq_zero_of_not_dvd miss] at he
      contradiction
    apply (card_le_card am).trans
    apply bound n hn nsq S hs sep cap ((by decide : 4∣16).trans sixteen)
      (hit 3 (by decide)) (hit 5 (by decide)) (hit 7 (by decide)) (hit 19 (by decide))
      all sixteen block64 (hit 31 (by decide)) _ (hit 223 (by decide))
      (hit 607 (by decide)) big cross sub fixed t m hm ha
    intro q pr dn sz
    simpa only [mem_insert,mem_singleton] using small q pr dn sz

end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H1_R1
