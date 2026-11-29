import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! # Cubic and quartic powers of seven in the fixed-core finiteness problem

For every odd powerful C coprime to 7·43·601·1201, the cores 7³C and 7⁴C
have the same admissible binary exponents. From a unitary-perfect number with
core 7³C, multiply by 7·601·1201. The cubic shift 7³+1 already uses one 43,
so the shifts of 601 and 1201 force both primes to be absent on that side.
In the reverse direction 7⁴+1 = 2·1201 and 1201+1 = 2·601 force both new
primes to occur. The equality of unitary abundancies follows from
601+1 = 14·43 and 7³+1 = 8·43. The binary exponent is preserved.

The R2 decomposition is due to @ubuwaits and its divisor-sum lemmas to
@adammcarter. The 1201→601→43 chain at a pure power of seven also appears
in [@adammcarter’s prior reduction](https://github.com/lefttosolve2/open-math-agents/blob/659176d6ff941cfa9e82fbaab56d3f07d039a6dc/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean#L2173-L2186).
The contribution here is the two-way exchange for arbitrary admissible C and
its transfer to the literal exponent sets in R2.H2. The children retain the
cubic representative and the cores outside both families. -/

namespace SevenCoreExchange
open OMA.R_Erdos1052_erdos_1052_R2


private theorem perfect_iff {n : ℕ} (hn : 0 < n) : Erdos1052.IsUnitaryPerfect n ↔ (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) n = 2*n := by
  dsimp only
  rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne']
  change ((_ = n) ∧ 0 < n) ↔ _ = _
  omega

private theorem prod_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (cop : a.Coprime b) :
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) (a*b) = (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) a * (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) b := by
  dsimp only
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union cop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have h := Finset.disjoint_left.mp cop.disjoint_primeFactors hp
    have nd : ¬ p ∣ b := fun d => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hb⟩)
    simp [Nat.factorization_mul ha hb,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd]
  · apply Finset.prod_congr rfl
    intro p hp
    have h := Finset.disjoint_left.mp cop.symm.disjoint_primeFactors hp
    have nd : ¬ p ∣ a := fun d => h (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,ha⟩)
    simp [Nat.factorization_mul ha hb,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd]

private theorem prod_pow {p k : ℕ} (pp : p.Prime) (hk : k ≠ 0) : (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) (p^k) = 1+p^k := by
  simp [Nat.primeFactors_pow p hk,pp.primeFactors,pp.factorization_pow]

private theorem prod_prime {p : ℕ} (pp : p.Prime) : (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) p = 1+p := by
  simpa using prod_pow (k:=1) pp (by decide)

theorem transfer_iff (m : ℕ) (c7 : Nat.Coprime 7 m)
    (c601 : Nat.Coprime 601 m) (c1201 : Nat.Coprime 1201 m) :
    Erdos1052.IsUnitaryPerfect (7^3*m) ↔ Erdos1052.IsUnitaryPerfect ((7^4*601*1201)*m) := by
  by_cases hn : m=0
  · simp [hn]
  have pp7 : Nat.Prime 7 := by decide
  have pp6 : Nat.Prime 601 := by norm_num
  have pp12 : Nat.Prime 1201 := by norm_num
  rw [perfect_iff (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)),
    perfect_iff (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)),
    prod_mul (by decide) hn (c7.pow_left 3),
    prod_mul (by decide) hn (((c7.pow_left 4).mul_left c601).mul_left c1201),
    prod_mul (by decide) (by decide) (by decide : (7^4*601).Coprime 1201),
    prod_mul (by decide) (by decide) (by decide : (7^4).Coprime 601),
    prod_prime pp6,prod_prime pp12,prod_pow pp7 (by decide : 3 ≠ 0),
    prod_pow pp7 (by decide : 4 ≠ 0)]
  omega

private theorem shift_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : p ∈ n.primeFactors) :
    1+p^n.factorization p ∣ 2*n := by
  rw [← (perfect_iff hn.2).mp hn]
  exact Finset.dvd_prod_of_mem _ h

private theorem shifts_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : p ≠ q) :
    (1+p^n.factorization p)*(1+q^n.factorization q) ∣ 2*n := by
  rw [← (perfect_iff hn.2).mp hn]
  have w := Finset.prod_dvd_prod_of_subset ({p,q}:Finset ℕ) n.primeFactors
    (fun z => 1 + z ^ n.factorization z) (by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp
      · exact hq)
  simpa [Finset.prod_pair hd] using w

/-- The square-capacity argument for the two new prime factors in a 7-cube completion. -/
theorem absent_at_cube {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v7 : n.factorization 7=3) (v43 : n.factorization 43 ≤ 1)
    (v601 : n.factorization 601 ≤ 1) (v1201 : n.factorization 1201 ≤ 1) :
    ¬601∣n ∧ ¬1201∣n := by
  have zero := hn.2.ne'
  have h7 : 7 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,v7]; decide
  have h6 : ¬601∣n := by
    intro d
    have pp : Nat.Prime 601 := by norm_num
    have a := (pp.dvd_iff_one_le_factorization zero).mp d
    have w := shifts_dvd hn h7 (Nat.mem_primeFactors.mpr ⟨pp,d,zero⟩) (by decide)
    rw [v7,show n.factorization 601=1 by omega] at w
    have bad : 43^2 ∣ 2*n := dvd_trans (by decide : 43^2 ∣ (1+7^3)*(1+601^1)) w
    have src : 43^2 ∣ n := (show Nat.Coprime (43^2) 2 by decide).dvd_mul_left.mp bad
    have := ((show Nat.Prime 43 by decide).pow_dvd_iff_le_factorization zero).mp src
    omega
  refine ⟨h6, fun d => h6 ?_⟩
  have pp : Nat.Prime 1201 := by norm_num
  have a := (pp.dvd_iff_one_le_factorization zero).mp d
  have w := shift_dvd hn (Nat.mem_primeFactors.mpr ⟨pp,d,zero⟩)
  rw [show n.factorization 1201=1 by omega] at w
  exact (show Nat.Coprime 601 2 by decide).dvd_mul_left.mp ((by decide : 601 ∣ 1+1201^1).trans w)

/-- Both simple factors are forced when the exponent of 7 is four. -/
theorem present_at_fourth {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v7 : n.factorization 7=4) (v601 : n.factorization 601 ≤ 1)
    (v1201 : n.factorization 1201 ≤ 1) :
    n.factorization 601=1 ∧ n.factorization 1201=1 := by
  have h7 : 7 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,v7]; decide
  have w := shift_dvd hn h7
  rw [v7] at w
  have d : 1201 ∣ n := (show Nat.Coprime 1201 2 by decide).dvd_mul_left.mp
    ((by decide : 1201 ∣ 1+7^4).trans w)
  have pp : Nat.Prime 1201 := by norm_num
  have := (pp.dvd_iff_one_le_factorization hn.2.ne').mp d
  have a : n.factorization 1201=1 := by omega
  have w' := shift_dvd hn (Nat.mem_primeFactors.mpr ⟨pp,d,hn.2.ne'⟩)
  rw [a] at w'
  have d' : 601 ∣ n := (show Nat.Coprime 601 2 by decide).dvd_mul_left.mp
    ((by decide : 601 ∣ 1+1201^1).trans w')
  have := ((show Nat.Prime 601 by norm_num).dvd_iff_one_le_factorization hn.2.ne').mp d'
  exact ⟨by omega,a⟩

/-- Transfer of an actual unitary-perfect number, without supplying a factorization of the cofactor. -/
theorem forward {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v7 : n.factorization 7=3) (v43 : n.factorization 43 ≤ 1)
    (v601 : n.factorization 601 ≤ 1) (v1201 : n.factorization 1201 ≤ 1) :
    Erdos1052.IsUnitaryPerfect (n*(7*601*1201)) := by
  obtain ⟨h6,h12⟩ := absent_at_cube hn v7 v43 v601 v1201
  let m := ordCompl[7] n
  have eqn : (7:ℕ)^3 * m = n := by
    simpa only [v7,m] using Nat.ordProj_mul_ordCompl_eq_self n 7
  have d : m ∣ n := eqn ▸ dvd_mul_left m _
  have pp : Nat.Prime 7 := by decide
  have trans := (transfer_iff m (Nat.coprime_ordCompl pp hn.2.ne')
    ((show Nat.Prime 601 by norm_num).coprime_iff_not_dvd.mpr (fun x => h6 (x.trans d)))
    ((show Nat.Prime 1201 by norm_num).coprime_iff_not_dvd.mpr (fun x => h12 (x.trans d)))).mp
    (eqn.symm ▸ hn)
  convert trans using 1
  rw [←eqn]
  ring

private theorem peel {p n k : ℕ} (pp : p.Prime) (hn : n≠0) (h : n.factorization p=k) :
    ∃ m : ℕ, 0 < m ∧ p^k*m=n ∧ p.Coprime m ∧
      ∀ q, q≠p → m.factorization q=n.factorization q := by
  refine ⟨ordCompl[p] n,Nat.ordCompl_pos p hn,?_,Nat.coprime_ordCompl pp hn,?_⟩
  · rw [←h]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  · intro q hq
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne hq]

/-- Reverse transfer. The common factor is returned with its exact coprimalities. -/
theorem backward {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (v7 : n.factorization 7=4) (v601 : n.factorization 601 ≤ 1)
    (v1201 : n.factorization 1201 ≤ 1) :
    ∃ m : ℕ, n=(7^4*601*1201)*m ∧ Erdos1052.IsUnitaryPerfect (7^3*m) ∧
      Nat.Coprime 7 m ∧ Nat.Coprime 601 m ∧ Nat.Coprime 1201 m := by
  obtain ⟨va,vb⟩ := present_at_fourth hn v7 v601 v1201
  obtain ⟨x,hx,ex,c7,fx⟩ := peel (by decide : Nat.Prime 7) hn.2.ne' v7
  obtain ⟨y,hy,ey,c6,fy⟩ := peel (by norm_num : Nat.Prime 601) hx.ne' ((fx 601 (by decide)).trans va)
  obtain ⟨m,hm,em,c12,fm⟩ := peel (by norm_num : Nat.Prime 1201) hy.ne'
    ((fy 1201 (by decide)).trans ((fx 1201 (by decide)).trans vb))
  simp only [pow_one] at em ey
  have d1 : m∣y := em ▸ dvd_mul_left m _
  have d2 : y∣x := ey ▸ dvd_mul_left y _
  have eqn : n=(7^4*601*1201)*m := by rw [←ex,←ey,←em]; ring
  have c7m := c7.coprime_dvd_right (d1.trans d2)
  have c6m := c6.coprime_dvd_right d1
  exact ⟨m,eqn,(transfer_iff m c7m c6m c12).mpr (eqn ▸ hn),c7m,c6m,c12⟩


private theorem core_pos (n : ℕ) : 0 < (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n :=
  Nat.pos_of_ne_zero (ppart_ne_zero (n:=n) (Finset.filter_subset _ _))

private theorem fact_core (n p : ℕ) :
    ((fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n).factorization p = if p ≠ 2 ∧ 2 ≤ n.factorization p then n.factorization p else 0 := by
  dsimp only
  rw [factorization_ppart (Finset.filter_subset _ _)]
  simp only [Finset.mem_filter,← Nat.support_factorization,Finsupp.mem_support_iff]
  split_ifs <;> omega

private theorem core_mul {x y : ℕ} (hx : x≠0) (hy : y≠0) (cop : x.Coprime y) :
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (x*y)=(fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) x * (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) y := by
  apply Nat.eq_of_factorization_eq (core_pos _).ne' (Nat.mul_ne_zero (core_pos _).ne' (core_pos _).ne')
  intro p
  rw [fact_core,Nat.factorization_mul hx hy,Finsupp.add_apply,
    Nat.factorization_mul (core_pos _).ne' (core_pos _).ne',Finsupp.add_apply,fact_core,fact_core]
  by_cases z : x.factorization p=0
  · simp [z]
  · have xp : p∈x.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; exact z
    have nz := Finset.disjoint_left.mp cop.disjoint_primeFactors xp
    have yz : y.factorization p=0 := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff] at nz
      simpa using nz
    simp [yz]

private theorem fixed_cores {m : ℕ} (hm : m≠0) (u : Nat.Coprime 7 m)
    (v : Nat.Coprime 601 m) (w : Nat.Coprime 1201 m) :
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (7^3*m)=7^3*(fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) m ∧ (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) ((7^4*601*1201)*m)=7^4*(fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) m := by
  have h7 : Nat.Prime 7 := by decide
  have h6 : Nat.Prime 601 := by norm_num
  have h12 : Nat.Prime 1201 := by norm_num
  rw [core_mul (by decide) hm (u.pow_left 3),
    core_mul (by decide) hm (((u.pow_left 4).mul_left v).mul_left w),
    core_mul (by decide) (by decide) (by decide : (7^4*601).Coprime 1201),
    core_mul (by decide) (by decide) (by decide : (7^4).Coprime 601)]
  have ck (k : ℕ) (h0 : k≠0) (h1 : k≠1) : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (7^k)=7^k := by
    dsimp only
    rw [Nat.primeFactors_pow _ h0,h7.primeFactors]
    simp [h7.factorization_pow,Finsupp.single_apply,h1]
  have c6 : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) 601=1 := by dsimp only; rw [h6.primeFactors]; simp [h6.factorization,Finsupp.single_apply]
  have c12 : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) 1201=1 := by dsimp only; rw [h12.primeFactors]; simp [h12.factorization,Finsupp.single_apply]
  rw [ck 3 (by decide) (by decide),ck 4 (by decide) (by decide),c6,c12]
  simp

private theorem binary_same {m : ℕ} (hm : m≠0) :
    (7^3*m).factorization 2 = ((7^4*601*1201)*m).factorization 2 := by
  rw [Nat.factorization_mul (by decide) hm, Nat.factorization_mul (by decide) hm]
  simp only [Finsupp.add_apply]
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣7^3),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣7^4*601*1201)]

private theorem decode {n C e : ℕ} (ec : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n=7^e*C) (hc : C≠0) (he : 2≤e)
    (c7 : ¬7∣C) (c43 : ¬43∣C) (c6 : ¬601∣C) (c12 : ¬1201∣C) :
    n.factorization 7=e ∧ n.factorization 43≤1 ∧ n.factorization 601≤1 ∧ n.factorization 1201≤1 := by
  have h7 : Nat.Prime 7 := by decide
  have value (p : ℕ) (nd : ¬p∣C) :
      (if p ≠ 2 ∧ 2 ≤ n.factorization p then n.factorization p else 0) = if 7=p then e else 0 := by
    have h := congrArg (fun z : ℕ => z.factorization p) ec
    simpa only [fact_core,Nat.factorization_mul (pow_ne_zero _ (by decide : (7:ℕ) ≠ 0)) hc,
      Finsupp.add_apply,h7.factorization_pow,Finsupp.single_apply,Nat.factorization_eq_zero_of_not_dvd nd,
      add_zero] using h
  have w := value 7 c7
  have x := value 43 c43
  have y := value 601 c6
  have z := value 1201 c12
  norm_num at w x y z
  refine ⟨?_,?_,?_,?_⟩
  · split_ifs at w <;> omega
  · omega
  · omega
  · omega

/-- Equivalence for each particular binary exponent, with the exact total odd powerful core.
The common multiplier C need only satisfy the displayed coprimality and positivity. -/
theorem family (a C : ℕ) (hc : C≠0) (h : (7*43*601*1201).Coprime C) :
    (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=a ∧ (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n=7^3*C) ↔
    (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=a ∧ (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n=7^4*C) := by
  have co (p : ℕ) (d : p ∣ 7*43*601*1201) (pp : p.Prime) : ¬p ∣ C :=
    pp.coprime_iff_not_dvd.mp (h.coprime_dvd_left d)
  have d7 := co 7 (by decide) (by decide)
  have d43 := co 43 (by decide) (by decide)
  have d6 := co 601 (by decide) (by norm_num)
  have d12 := co 1201 (by decide) (by norm_num)
  constructor
  · rintro ⟨n,hn,ha,ec⟩
    obtain ⟨s,u,v,w⟩ := decode ec hc (by decide) d7 d43 d6 d12
    obtain ⟨t6,t12⟩ := absent_at_cube hn s u v w
    obtain ⟨m,hm,em,c7,fm⟩ := peel (by decide : Nat.Prime 7) hn.2.ne' s
    have d : m∣n := em ▸ dvd_mul_left m _
    have c6 := (show Nat.Prime 601 by norm_num).coprime_iff_not_dvd.mpr (fun x => t6 (x.trans d))
    have c12 := (show Nat.Prime 1201 by norm_num).coprime_iff_not_dvd.mpr (fun x => t12 (x.trans d))
    have fc := fixed_cores hm.ne' c7 c6 c12
    have eq : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) m=C := Nat.eq_of_mul_eq_mul_left (by decide : 0<(7:ℕ)^3)
      (fc.1.symm.trans ((congrArg (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) em).trans ec))
    exact ⟨_,(transfer_iff m c7 c6 c12).mp (em.symm ▸ hn),
      (binary_same hm.ne').symm.trans ((congrArg (fun x : ℕ => x.factorization 2) em).trans ha),
      fc.2.trans (congrArg (fun z : ℕ => 7^4*z) eq)⟩
  · rintro ⟨n,hn,ha,ec⟩
    obtain ⟨s,u,v,w⟩ := decode ec hc (by decide) d7 d43 d6 d12
    obtain ⟨m,em,hp,c7,c6,c12⟩ := backward hn s v w
    have hm : m≠0 := fun z => hn.2.ne' (by simpa [z] using em)
    have fc := fixed_cores hm c7 c6 c12
    have eq : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) m=C := Nat.eq_of_mul_eq_mul_left (by decide : 0<(7:ℕ)^4)
      (fc.2.symm.trans ((congrArg (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) em.symm).trans ec))
    exact ⟨_,hp,(binary_same hm).trans ((congrArg (fun x : ℕ => x.factorization 2) em.symm).trans ha),
      fc.1.trans (congrArg (fun z : ℕ => 7^3*z) eq)⟩


private theorem core_of_prime {p : ℕ} (hp : p.Prime) : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) p=1 := by
  dsimp only
  rw [hp.primeFactors]
  simp [hp.factorization,Finsupp.single_apply]

private theorem squarefree_extension (b : ℕ) (hb : b≠0) (S : Finset ℕ)
    (h : ∀ p∈S, p.Prime ∧ p≠2 ∧ ¬p∣b) :
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) (b*∏ p∈S,p)=(fun (n : ℕ) => ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) b * ∏ p∈S,(1+p) ∧
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (b*∏ p∈S,p)=(fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) b ∧
    (b*∏ p∈S,p).factorization 2=b.factorization 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have old (q) (hq : q∈T) := h q (Finset.mem_insert_of_mem hq)
    obtain ⟨pp,p2,pb⟩ := h p (Finset.mem_insert_self ..)
    obtain ⟨us,cr,bi⟩ := ih old
    have t0 : (∏ q∈T,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (old q hq).1.ne_zero
    have xyz := Nat.mul_ne_zero hb t0
    have cop : p.Coprime (b*∏ q∈T,q) :=
      (pp.coprime_iff_not_dvd.mpr pb).mul_right (Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes pp (old q hq).1).mpr (fun e => hpT (e ▸ hq)))
    rw [Finset.prod_insert hpT,Finset.prod_insert hpT,show b*(p*∏ q∈T,q)=p*(b*∏ q∈T,q) by ring]
    rw [prod_mul pp.ne_zero xyz cop,core_mul pp.ne_zero xyz cop,core_of_prime pp,one_mul,
      prod_prime pp,us,cr,Nat.factorization_mul pp.ne_zero xyz,Finsupp.add_apply,bi,
      pp.factorization,Finsupp.single_apply,if_neg p2,zero_add]
    exact ⟨by ring,rfl,rfl⟩

private theorem binary_powerful_base {a c : ℕ} (ho : Odd c)
    (hp : ∀ p∈c.primeFactors, 2≤c.factorization p) :
    (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (2^a*c)=c ∧ (2^a*c).factorization 2=a := by
  have c0 : c≠0 := by rintro rfl; simp at ho
  have z : (2:ℕ)^a ≠ 0 := by positivity
  have f : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) c = c := by
    dsimp only
    have filter : c.primeFactors.filter (fun p => p≠2 ∧ c.factorization p≠1)=c.primeFactors := by
      apply Finset.filter_eq_self.mpr
      intro p h
      have v := hp p h
      exact ⟨fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h),by omega⟩
    rw [filter,prod_primeFactors_pow_self c0]
  have two : (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) (2^a)=1 := by
    apply Nat.eq_of_factorization_eq (core_pos _).ne' one_ne_zero
    intro p
    rw [fact_core,Nat.prime_two.factorization_pow,Finsupp.single_apply,Nat.factorization_one]
    split_ifs <;> simp_all
  rw [core_mul z c0 (ho.coprime_two_left.pow_left a),two,one_mul,f,
    Nat.factorization_mul z c0,Finsupp.add_apply,Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat,add_zero]
  exact ⟨rfl,rfl⟩

/-- The exact arithmetic predicate in R2.H2 recognizes precisely the actual exponents at least five.
The necessity proof reuses the decomposition of @ubuwaits and the divisor product of @adammcarter. -/
theorem test_iff_actual {a c : ℕ} (ho : Odd c) (hp : ∀ p∈c.primeFactors, 2≤c.factorization p) :
    (fun (c a : ℕ) => let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) c a ↔ 5≤a ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=a ∧ (fun (n : ℕ) => ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) n=c := by
  constructor
  · rintro ⟨ha,S,_,hi,hs,bal⟩
    let b := 2^a*c
    have c0 : c≠0 := by rintro rfl; simp at ho
    have b0 : b≠0 := Nat.mul_ne_zero (by positivity) c0
    have prop (p) (m : p∈S) : p.Prime ∧ p≠2 ∧ ¬p∣b :=
      ⟨(hs p m).1,by have := (Finset.mem_Icc.mp (hi m)).1; omega,(hs p m).2⟩
    obtain ⟨sig,cr,v⟩ := squarefree_extension b b0 S prop
    obtain ⟨base,binary⟩ := binary_powerful_base (a:=a) ho hp
    have n0 : b*(∏ p∈S,p)≠0 := Nat.mul_ne_zero b0 (Finset.prod_ne_zero_iff.mpr fun p m => (hs p m).1.ne_zero)
    refine ⟨ha,_,(perfect_iff (Nat.pos_of_ne_zero n0)).mpr ?_,v.trans binary,cr.trans base⟩
    rw [sig]
    exact bal.trans (Nat.mul_assoc _ _ _)
  · rintro ⟨ha,n,hn,va,cn⟩
    obtain ⟨_,_,S,hi,hs,eqn,_,card⟩ := decompose hn
    change (∏ p ∈ n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p ^ n.factorization p)=c at cn
    simp only [va,cn] at hi hs eqn card
    exact ⟨ha,S,card ha,hi,hs,eqn⟩

theorem seven_powerful_iff {C k : ℕ} (pos : C≠0) (hc : Nat.Coprime 7 C) (hk : 2≤k) :
    (∀ p∈(7^k*C).primeFactors, 2≤(7^k*C).factorization p) ↔
      ∀ p∈C.primeFactors, 2≤C.factorization p := by
  have pp : Nat.Prime 7 := by decide
  have nz : (7:ℕ)^k≠0 := by positivity
  have not7 (p) (h : p∈C.primeFactors) : (7:ℕ)≠p := by
    rintro rfl
    exact pp.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mem_primeFactors h)
  have support : (7^k*C).primeFactors={7}∪C.primeFactors := by
    rw [Nat.primeFactors_mul nz pos,Nat.primeFactors_pow _ (by omega),pp.primeFactors]
  have value (p) (m : p∈C.primeFactors) : (7^k*C).factorization p=C.factorization p := by
    rw [Nat.factorization_mul nz pos,Finsupp.add_apply,pp.factorization_pow,
      Finsupp.single_apply,if_neg (not7 p m),zero_add]
  constructor
  · intro f p m
    rw [←value p m]
    exact f p (support ▸ Finset.mem_union_right _ m)
  · intro f p m
    rw [support,Finset.mem_union,Finset.mem_singleton] at m
    rcases m with rfl|m
    · rw [Nat.factorization_mul nz pos,Finsupp.add_apply,pp.factorization_pow,Finsupp.single_eq_same]
      omega
    · rw [value p m]
      exact f p m

/-- The literal arithmetic-test exponent sets at the two powerful cores coincide. -/
theorem test_set_exchange (C : ℕ) (ho : Odd C)
    (pow : ∀ p∈C.primeFactors, 2≤C.factorization p) (cop : (7*43*601*1201).Coprime C) :
    {a : ℕ | (fun (c a : ℕ) => let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) (7^3*C) a} = {a : ℕ | (fun (c a : ℕ) => let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) (7^4*C) a} := by
  have z : C≠0 := by rintro rfl; simp at ho
  have c7 : Nat.Coprime 7 C := cop.coprime_dvd_left (by decide : 7∣7*43*601*1201)
  have o3 : Odd (7^3*C) := (show Odd (7^3:ℕ) by decide).mul ho
  have o4 : Odd (7^4*C) := (show Odd (7^4:ℕ) by decide).mul ho
  ext a
  apply (test_iff_actual o3 ((seven_powerful_iff z c7 (by decide : 2≤3)).mpr pow)).trans
  apply Iff.trans (and_congr_right fun _ => family a C z cop)
  exact (test_iff_actual o4 ((seven_powerful_iff z c7 (by decide : 2≤4)).mpr pow)).symm

end SevenCoreExchange

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18

/-- Finiteness for odd powerful cores outside the two coprime families. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Finiteness at the cubic representative of each cubic/quartic pair. -/
def H2 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7 * 43 * 601 * 1201).Coprime C →
    let c := 7^3 * C
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Every quartic family member inherits the cubic member's finite set of exponents. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro outside cubic c hc hp
  by_cases paired : ∃ C : ℕ, (7 * 43 * 601 * 1201).Coprime C ∧ (c = 7^3 * C ∨ c = 7^4 * C)
  · obtain ⟨C, cop, shape⟩ := paired
    have atFactor {k : ℕ} (hk : 2 ≤ k) (eqn : c = 7^k * C) :
        Odd C ∧ ∀ p ∈ C.primeFactors, 2 ≤ C.factorization p := by
      subst c
      have oddC := (Nat.odd_mul.mp hc).2
      have nonzero : C ≠ 0 := by rintro rfl; simp at oddC
      have cop7 : Nat.Coprime 7 C := cop.coprime_dvd_left (by decide : 7 ∣ 7*43*601*1201)
      exact ⟨oddC, (SevenCoreExchange.seven_powerful_iff nonzero cop7 hk).mp hp⟩
    rcases shape with cube | quartic
    · obtain ⟨oddC, powC⟩ := atFactor (by decide : 2 ≤ 3) cube
      subst c
      exact cubic C oddC powC cop
    · obtain ⟨oddC, powC⟩ := atFactor (by decide : 2 ≤ 4) quartic
      subst c
      exact (SevenCoreExchange.test_set_exchange C oddC powC cop) ▸ cubic C oddC powC cop
  · exact outside c hc hp paired

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18
