import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# A dyadic bound on successor expansions

Write the exponent of 2 as 8m. For odd divisors d | e | m, the quotient
(256^e+1)/(256^d+1) can be expanded by replacing ordinary primes by
their successors. The terminal weights 41 and 65 majorize the logarithmic
sizes of 2 and 3 on a common integer scale. Removing the known factors
257 and 82 leaves at most 37 units of excess on every divisor chain.
A quotient that expands past 256^(e-d) consumes at least one unit.
For d at least two, so does a quotient whose expansion exposes a three.

The two arithmetic hypotheses bound eligible primes and give a finite
obstruction on each remaining prime-power tower. Terminal weights and
finite markings use the successor recursion of the earlier reduction
on the rough-index child.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2

/-- The weight of a prime after expanding p into the factors of p+1.
The recursion removes one factor of two before descending. -/
private def primeWeight (g : ℕ → ℕ) (b c p : ℕ) : ℕ :=
  if _h : 3 < p then
    g p + (b + (((p+1)/2).primeFactorsList.attach.map
      (fun r => primeWeight g b c r.val)).sum)
  else if p = 3 then c else if p = 2 then b else 0
termination_by p
decreasing_by
  have le := Nat.le_of_mem_primeFactorsList r.property
  omega

/-- Additive extension, counting prime factors with multiplicity. -/
private def weight (g : ℕ → ℕ) (b c x : ℕ) : ℕ := (x.primeFactorsList.map (primeWeight g b c)).sum

theorem weight_mul (g : ℕ → ℕ) (b c : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight g b c (x*y) = weight g b c x + weight g b c y := by
  simpa [weight] using ((Nat.perm_primeFactorsList_mul hx hy).map (primeWeight g b c)).sum_eq

theorem weight_prime (g : ℕ → ℕ) (b c : ℕ) {p : ℕ} (hp : p.Prime) :
    weight g b c p = primeWeight g b c p := by simp [weight,Nat.primeFactorsList_prime hp]

theorem weight_two (g : ℕ → ℕ) (b c : ℕ) : weight g b c 2 = b := by
  rw [weight_prime g b c Nat.prime_two,primeWeight]; simp

theorem weight_three (g : ℕ → ℕ) (b c : ℕ) : weight g b c 3 = c := by
  rw [weight_prime g b c Nat.prime_three,primeWeight]; simp

theorem weight_successor (g : ℕ → ℕ) (b c : ℕ) {p : ℕ} (hp : p.Prime) (hg : 3 < p) :
    g p + weight g b c (p+1) = weight g b c p := by
  have ho := hp.eq_two_or_odd
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_lhs => rw [he, weight_mul g b c (by decide) (by omega), weight_two]
  rw [weight_prime g b c hp,primeWeight,dif_pos hg]
  simp [weight,List.map_subtype]

theorem weight_pow (g : ℕ → ℕ) (b c : ℕ) {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    weight g b c (x^k) = k * weight g b c x := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [pow_succ,weight_mul g b c (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem weight_prod (g : ℕ → ℕ) (b c : ℕ) (P : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ P, f p ≠ 0) :
    weight g b c (∏ p ∈ P, f p) = ∑ p ∈ P, weight g b c (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [weight]
  | insert p P h ih =>
    have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert h,Finset.sum_insert h,weight_mul g b c (hf p (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr h'),ih h']

/-- Both terminal counts are determined solely by the two nonsimple component sums. -/
theorem root_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (g : ℕ → ℕ) (b c : ℕ) : weight g b c (2^(padicValNat 2 n)+1) + weight g b c (1+3^764) =
      (padicValNat 2 n + 1)*b + 764*c +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, g p := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      h3 ((hs r).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),hn.2.ne'⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn mem3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hp : ∀ p ∈ P, p ≠ 0 := fun p h => (hP p h).1.ne_zero
  have hsp : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => by omega
  have eqn := congrArg (weight g b c) E
  rw [weight_mul g b c (by positivity) (Finset.prod_ne_zero_iff.mpr hsp),
    weight_mul g b c (by positivity) (by positivity),
    weight_mul g b c (by positivity) (Finset.prod_ne_zero_iff.mpr hp),
    weight_mul g b c (by positivity) (by positivity),
    weight_pow g b c (by decide : 2 ≠ 0), weight_pow g b c (by decide : 3 ≠ 0),
    weight_two,weight_three,weight_prod g b c P _ hsp,weight_prod g b c P _ hp] at eqn
  have seteq : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp [P,Finset.mem_erase,and_comm]
  rw [seteq]
  have cancel : (∑ p ∈ P, g p) + (∑ p ∈ P, weight g b c (p+1)) = ∑ p ∈ P, weight g b c p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p h
    obtain ⟨pr,two⟩ := hP p h
    have t := (Finset.mem_filter.mp h).2
    simp only [Finset.mem_singleton] at t
    have := pr.two_le
    exact weight_successor g b c pr (by omega)
  omega

/-- The dyadic majorant rounds the terminal primes 2 and 3 on a common scale. -/
private def K := weight (fun _ => 0) 41 65

private theorem kmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    K (x*y) = K x + K y := weight_mul _ _ _ hx hy

private theorem ksucc {p : ℕ} (hp : p.Prime) (big : 3 < p) :
    K p = K (p+1) := by
  simpa [K] using (weight_successor (fun _ => 0) 41 65 hp big).symm

theorem magnitude {x : ℕ} (hx : 0 < x) : x^41 ≤ 2^(K x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst x; simp [K,weight]
    by_cases pr : x.Prime
    · by_cases h2 : x = 2
      · subst x; simp [K,weight_two]
      by_cases h3 : x = 3
      · subst x; rw [K,weight_three]; decide
      have big : 3 < x := by omega
      have odd := pr.eq_two_or_odd
      have eqn : x+1 = 2*((x+1)/2) := by omega
      have sub := ih ((x+1)/2) (by omega) (by omega)
      calc
        x^41 ≤ (x+1)^41 := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2^(K x) := by
          rw [ksucc pr big,eqn,kmul (by decide) (by omega),mul_pow,pow_add,
            show K 2 = 41 from weight_two _ _ _]
          exact Nat.mul_le_mul_left _ sub
    · obtain ⟨u,v,hu,hv,eqn⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
      have nz : u*v ≠ 0 := eqn ▸ hx.ne'
      have zu := left_ne_zero_of_mul nz
      have zv := right_ne_zero_of_mul nz
      rw [← eqn,kmul zu zv,mul_pow,pow_add]
      exact Nat.mul_le_mul (ih u hu (Nat.pos_of_ne_zero zu)) (ih v hv (Nat.pos_of_ne_zero zv))


private def seed (d : ℕ) := 256^d+1
private def quotient (d e : ℕ) := seed e / seed d
private def excess (d : ℕ) := K (seed d) - 328*d

private theorem seed_dvd {d e : ℕ} (ho : Odd e) (hd : d ∣ e) : seed d ∣ seed e := by
  obtain ⟨t,rfl⟩ := hd
  have h := (Nat.odd_mul.mp ho).2.nat_add_dvd_pow_add_pow (256^d) 1
  simpa [seed,← pow_mul] using h

private theorem seed_eq {d e : ℕ} (ho : Odd e) (hd : d ∣ e) :
    seed d * quotient d e = seed e := Nat.mul_div_cancel' (seed_dvd ho hd)

private theorem exponent_eq (t : ℕ) : (256^t : ℕ)^41 = 2^(328*t) := by
  rw [show (256:ℕ) = 2^8 by decide,← pow_mul,← pow_mul]
  congr 1
  ring

private theorem base_le (d : ℕ) : 328*d ≤ K (seed d) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← exponent_eq]
  exact (Nat.pow_le_pow_left (by simp [seed] : 256^d ≤ seed d) _).trans
    (magnitude (x:=seed d) (by simp [seed]))

/-- Rounding on the denominator 41 preserves monotonicity on every odd divisor edge. -/
private theorem near_dyadic {X Y Q : ℕ} (hx : 256 ≤ X) (hq : 0 < Q)
    (eqn : (X+1)*Q = X*Y+1) : Y^41 < 2*Q^41 := by
  have cmp : 256*Y ≤ 257*Q := by
    have h : X*(256*Y) ≤ X*(257*Q) := by nlinarith [Nat.mul_le_mul_right Q hx]
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have bound := Nat.pow_le_pow_left cmp 41
  rw [mul_pow,mul_pow] at bound
  have strict := Nat.mul_lt_mul_of_pos_right
    (by decide +kernel : 257^41 < 2*256^41) (pow_pos hq 41)
  have h := bound.trans_lt strict
  rw [Nat.mul_assoc 2, Nat.mul_left_comm 2] at h
  exact Nat.lt_of_mul_lt_mul_left h

private theorem edge_data {d e : ℕ} (ho : Odd e) (hd : d ∣ e) (dp : 0 < d) :
    seed d * quotient d e = 256^d * 256^(e-d) + 1 ∧ 0 < quotient d e ∧
    256 ≤ 256^d := by
  have dl := Nat.le_of_dvd (Odd.pos ho) hd
  have eqn := seed_eq ho hd
  have power : 256^d * 256^(e-d) = (256:ℕ)^e := by rw [← pow_add,Nat.add_sub_of_le dl]
  refine ⟨by simpa [power,seed] using eqn,?_,?_⟩
  · by_contra! h
    have z : quotient d e = 0 := by omega
    simp [z,seed] at eqn
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 256) dp

private theorem edge_cost {d e : ℕ} (ho : Odd e) (hd : d ∣ e) (dp : 0 < d) :
    328*(e-d) ≤ K (quotient d e) := by
  obtain ⟨eqn,qp,hx⟩ := edge_data ho hd dp
  have le := (near_dyadic hx qp eqn).trans_le (Nat.mul_le_mul_left 2 (magnitude qp))
  rw [exponent_eq,← pow_succ'] at le
  have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le
  omega

/-- Each expansion replaces an occurrence of an ordinary prime by its successor. -/
private def Step (x y : ℕ) : Prop :=
  ∃ p u : ℕ, p.Prime ∧ 3 < p ∧ x=p*u ∧ y=(p+1)*u

private theorem expansion {x y : ℕ} (xp : 0 < x) (h : Relation.ReflTransGen Step x y) :
    0 < y ∧ K y = K x := by
  induction h with
  | refl => exact ⟨xp,rfl⟩
  | tail _ hs ih =>
    obtain ⟨p,u,pr,big,rfl,rfl⟩ := hs
    have up : u ≠ 0 := right_ne_zero_of_mul ih.1.ne'
    refine ⟨Nat.mul_pos (by omega) (Nat.pos_of_ne_zero up),?_⟩
    rw [kmul (by omega) up,← ksucc pr big,← kmul pr.ne_zero up,ih.2]

private theorem expansion_le {x y : ℕ} (h : Relation.ReflTransGen Step x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨p,u,_,_,rfl,rfl⟩ := hs
    exact ih.trans (Nat.mul_le_mul_right u (by omega))

/-- Once d is at least two, even one exposed terminal three exceeds the relative slack. -/
private theorem ternary_charge {d e z : ℕ} (ho : Odd e) (hd : d ∣ e) (large : 2 ≤ d)
    (path : Relation.ReflTransGen Step (quotient d e) z) (three : 3 ∣ z) :
    328*(e-d) < K (quotient d e) := by
  obtain ⟨eqn,qp,_⟩ := edge_data ho hd (by omega)
  let X := 256^d
  let Y := 256^(e-d)
  let Q := quotient d e
  change (X+1)*Q = X*Y+1 at eqn
  have hx : 4096 ≤ X := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 256) large
    exact le_trans (by decide : 4096 ≤ 256^2) h
  have cmp : 4096*Y ≤ 4097*Q := by
    have h : X*(4096*Y) ≤ X*(4097*Q) := by nlinarith [Nat.mul_le_mul_right Q hx]
    exact Nat.le_of_mul_le_mul_left h (by omega)
  obtain ⟨zp,eqk⟩ := expansion qp path
  obtain ⟨u,hu⟩ := three
  have up : 0 < u := by omega
  have big : 4096*Y ≤ (4097*3)*u := by
    rw [Nat.mul_assoc,← hu]
    exact cmp.trans (Nat.mul_le_mul_left 4097 (expansion_le path))
  have h := Nat.pow_le_pow_left big 41
  rw [mul_pow,mul_pow (4097*3)] at h
  have strict := Nat.mul_lt_mul_of_pos_right
    (by decide +kernel : (4097*3)^41 < 4096^41*2^65) (pow_pos up 41)
  have v := h.trans_lt strict
  rw [Nat.mul_assoc] at v
  have w := Nat.lt_of_mul_lt_mul_left v
  rw [← eqk,hu,kmul (by decide) up.ne',show K 3 = 65 from weight_three _ _ _]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [← exponent_eq,pow_add]
  exact w.trans_le (Nat.mul_le_mul_left _ (magnitude up))

private def charged (d e : ℕ) : Prop :=
  ∃ z, Relation.ReflTransGen Step (quotient d e) z ∧ (256^(e-d) < z ∨ (2 ≤ d ∧ 3 ∣ z))

/-- A small ordinary prime exposed at any stage suffices to charge the edge. -/
theorem small_factor_charges_after {d e p z : ℕ} (ho : Odd e) (hd : d ∣ e) (dp : 0 < d)
    (path : Relation.ReflTransGen Step (quotient d e) z)
    (pr : p.Prime) (big : 3 < p) (small : p ≤ 256^d) (dv : p ∣ z) :
    charged d e := by
  obtain ⟨u,hu⟩ := dv
  obtain ⟨eqn,_,_⟩ := edge_data ho hd dp
  refine ⟨(p+1)*u,path.tail ⟨p,u,pr,big,hu,rfl⟩,Or.inl ?_⟩
  by_contra! h
  have lo := expansion_le path
  have cmp := Nat.mul_le_mul_left (seed d) lo
  rw [eqn,hu] at cmp
  unfold seed at cmp
  have a := Nat.mul_le_mul_left (256^d) h
  have b := Nat.mul_le_mul_right u small
  nlinarith

theorem small_factor_charges {d e p : ℕ} (ho : Odd e) (hd : d ∣ e) (dp : 0 < d)
    (pr : p.Prime) (big : 3 < p) (small : p ≤ 256^d) (dv : p ∣ quotient d e) :
    charged d e := small_factor_charges_after ho hd dp .refl pr big small dv

theorem excess_step {d e : ℕ} (ho : Odd e) (hd : d ∣ e) (dp : 0 < d) :
    excess d ≤ excess e ∧ (charged d e → excess d < excess e) := by
  have dl := Nat.le_of_dvd (Odd.pos ho) hd
  have ed := edge_cost ho hd dp
  obtain ⟨_,qp,_⟩ := edge_data ho hd dp
  have eqn := congrArg K (seed_eq ho hd)
  rw [kmul (by simp [seed]) qp.ne'] at eqn
  have bd := base_le d
  have be := base_le e
  unfold excess
  refine ⟨by omega,?_⟩
  rintro ⟨z,path,large⟩
  rcases large with large | ⟨d2,three⟩
  · obtain ⟨zp,eqk⟩ := expansion qp path
    have gt := (Nat.pow_lt_pow_left large (by decide : 41 ≠ 0)).trans_le (magnitude zp)
    rw [exponent_eq,eqk] at gt
    have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp gt
    omega
  · have ex := ternary_charge ho hd d2 path three
    omega

/-- Removing the known component 82 before rounding gives the uniform cap. -/
private theorem core_floor : 49657 ≤ K (1+3^764) := by
  let c : ℕ := (1+3^764)/82
  have eqn : (1+3^764:ℕ) = 82*c := by decide +kernel
  have cp : 0 < c := by decide +kernel
  have lower : 2^49386 < c^41 := by decide +kernel
  have power := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lower.trans_le (magnitude cp))
  rw [eqn,kmul (by decide) cp.ne',show K 82 = 270 by decide +kernel]
  omega

private theorem initial : excess 1 = 7 := by decide +kernel

private theorem actual_balance {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) (ha : padicValNat 2 n = 8*m) :
    K (seed m) + K (1+3^764) = 328*m+49701 := by
  have eqn := root_balance hn hs he (fun _ => 0) 41 65
  rw [ha,pow_mul,show (2:ℕ)^8 = 256 by decide] at eqn
  simp only [Finset.sum_const_zero,Nat.add_zero] at eqn
  calc
    K (seed m) + K (1+3^764) = (8*m+1)*41+764*65 := eqn
    _ = _ := by omega

theorem divisor_budget {m d : ℕ} (hm : Odd m) (hd : d ∣ m)
    (bal : K (seed m)+K (1+3^764)=328*m+49701) : excess d ≤ 44 := by
  have dp := Nat.pos_of_dvd_of_pos hd (Odd.pos hm)
  have mon := (excess_step hm hd dp).1
  have c := core_floor
  unfold excess at *
  omega

theorem first_quotient_budget {m q : ℕ} (hm : Odd m) (hd : q ∣ m)
    (bal : K (seed m)+K (1+3^764)=328*m+49701) :
    K (quotient 1 q) ≤ 328*(q-1)+37 := by
  have bound := divisor_budget hm hd bal
  obtain ⟨u,hu⟩ := hd
  have ho : Odd q := (Nat.odd_mul.mp (hu ▸ hm : Odd (q*u))).1
  have pos := Odd.pos ho
  have eqn := congrArg K (seed_eq ho (one_dvd q))
  obtain ⟨_,qp,_⟩ := edge_data ho (one_dvd q) (by decide)
  rw [kmul (by decide +kernel) qp.ne',show K (seed 1) = 335 by decide +kernel] at eqn
  unfold excess at bound
  omega

private noncomputable def chargedCount (q J : ℕ) : ℕ := by
  classical
  exact ((Finset.range J).filter (fun j => charged (q^j) (q^(j+1)))).card

/-- Count the charged edges along an arbitrary chain of odd divisors. -/
theorem chain_count (f : ℕ → ℕ) (start : f 0 = 1)
    (odd : ∀ j, Odd (f j)) (divides : ∀ j, f j ∣ f (j+1)) (J : ℕ) :
    letI := Classical.propDecidable
    ((Finset.range J).filter (fun j => charged (f j) (f (j+1)))).card + 7 ≤ excess (f J) := by
  classical
  induction J with
  | zero => simp [start,initial]
  | succ j ih =>
    have step := excess_step (odd (j+1)) (divides j) (Odd.pos (odd j))
    by_cases h : charged (f j) (f (j+1))
    · have strict := step.2 h
      simpa [Finset.range_add_one,Finset.filter_insert,h,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using (Nat.succ_le_of_lt (ih.trans_lt strict))
    · simpa [Finset.range_add_one,Finset.filter_insert,h] using ih.trans step.1

theorem tower_count {q : ℕ} (ho : Odd q) (J : ℕ) :
    chargedCount q J + 7 ≤ excess (q^J) :=
  chain_count (fun j => q^j) (pow_zero _) (fun _ => ho.pow)
    (fun j => pow_dvd_pow q (Nat.le_succ j)) J

/-- Every prime-power tower inside the odd index has at most 37 charged levels. -/
theorem tower_budget {m q J : ℕ} (hm : Odd m) (ho : Odd q) (hd : q^J ∣ m)
    (bal : K (seed m)+K (1+3^764)=328*m+49701) : chargedCount q J ≤ 37 := by
  have cap := divisor_budget hm hd bal
  have lo := tower_count ho J
  omega

private def roots (d : ℕ) := seed d * (1+3^764)

theorem weight_le_of_dvd (g : ℕ → ℕ) (b c : ℕ) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    weight g b c x ≤ weight g b c y := by
  obtain ⟨t,rfl⟩ := hd
  rw [weight_mul g b c (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private theorem collected {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (ha : padicValNat 2 n = 8*m) (g : ℕ → ℕ) (b c : ℕ) :
    weight g b c (roots m) = (8*m+1)*b + 764*c +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, g p := by
  have eqn := root_balance hn hs he g b c
  rw [ha,pow_mul,show (2:ℕ)^8 = 256 by decide] at eqn
  simpa only [roots,seed,weight_mul g b c (by positivity : 256^m+1 ≠ 0)
    (by positivity : 1+3^764 ≠ 0)] using eqn

/-- Every finitely supported nonnegative marking fits its supply of ordinary
primes and the 764 available copies of three. -/
private def Fits (d : ℕ) : Prop :=
  ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
    weight g 0 c (roots d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p

theorem fits_divisors {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 764)
    (hm : Odd m) (ha : padicValNat 2 n = 8*m) {d : ℕ} (hd : d ∣ m) : Fits d := by
  classical
  intro g B c supp
  let P := (n.primeFactors.erase 2).erase 3
  have sub : (∑ p ∈ P, g p) ≤ ∑ p ∈ Finset.range (B+1), g p := by
    calc
      _ = ∑ p ∈ P.filter (· ≤ B), g p := by
        symm
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro p hp h
        apply supp
        by_contra! hl
        exact h (Finset.mem_filter.mpr ⟨hp,hl⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun p hp =>
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))
  have droot : roots d ∣ roots m := mul_dvd_mul (seed_dvd hm hd) (dvd_refl _)
  have le := weight_le_of_dvd g 0 c (by unfold roots seed; positivity : roots m ≠ 0) droot
  rw [collected hn hs he ha g 0 c] at le
  change (∑ p ∈ (n.primeFactors.erase 2).erase 3, g p) ≤ _ at sub
  omega

/-- Bound primes whose first quotient passes both the dyadic and finite marking tests,
and which extend to an odd index with the exact terminal counts. -/
def H1 : Prop :=
  ∀ W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ,
    (∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1))) →
    let R := fun d : ℕ => (256^d+1)*(1+3^764)
    let fits := fun d : ℕ => ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c (R d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p
    ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Odd q → fits q →
      W (fun _ => 0) 41 65 ((256^q+1)/257) ≤ 328*(q-1)+37 →
      (∃ m : ℕ, Odd m ∧ q ∣ m ∧ W (fun _ => 0) 1 0 (R m) = 8*m+1 ∧
        W (fun _ => 0) 0 1 (R m) = 764) → q ≤ Q

/-- For every odd prime whose tower passes all finite marking tests, find
38 distinct levels where expansions cross the indicated power or expose a three
at an index of at least two. A prime factor in (3, 256^d] suffices in one step. -/
def H2 : Prop :=
  ∀ W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ,
    (∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1))) →
    let R := fun d : ℕ => (256^d+1)*(1+3^764)
    let fits := fun d : ℕ => ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c (R d) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p
    let step := fun x y : ℕ => ∃ p u : ℕ, p.Prime ∧ 3 < p ∧ x=p*u ∧ y=(p+1)*u
    ∀ q : ℕ, q.Prime → Odd q → (∀ j : ℕ, fits (q^j)) →
      ∃ s : Finset ℕ, 38 ≤ s.card ∧ ∀ j ∈ s,
        let d := q^j
        let e := q^(j+1)
        ∃ z : ℕ, Relation.ReflTransGen step ((256^e+1)/(256^d+1)) z ∧ (256^(e-d) < z ∨ (2 ≤ d ∧ 3 ∣ z))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2
  have model : ∀ g b c, weight g b c 2 = b ∧ weight g b c 3 = c ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → weight g b c (x*y) = weight g b c x + weight g b c y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → weight g b c p = g p + weight g b c (p+1)) :=
    fun g b c => ⟨weight_two g b c,weight_three g b c,fun _ _ => weight_mul g b c,
      fun _ hp hg => (weight_successor g b c hp hg).symm⟩
  obtain ⟨Q,primeBound⟩ := h1 weight model
  let possible (d : ℕ) := ∃ m : ℕ, Odd m ∧ d ∣ m ∧ Fits d ∧
    K (seed m)+K (1+3^764) = 328*m+49701
  have heights (q : ℕ) : ∃ J : ℕ, ¬ (q.Prime ∧ Odd q) ∨ ¬ possible (q^J) := by
    by_cases hq : q.Prime ∧ Odd q
    · by_contra! all
      have tower (j : ℕ) : possible (q^j) := (all j).2
      have fit (j : ℕ) : Fits (q^j) := by
        obtain ⟨_,_,_,h,_⟩ := tower j
        exact h
      obtain ⟨s,big,chargedSet⟩ := h2 weight model q hq.1 hq.2 fit
      let J := s.sup id + 1
      obtain ⟨m,hm,hd,_,bal⟩ := tower J
      have sub : s ⊆ (Finset.range J).filter (fun j => charged (q^j) (q^(j+1))) := by
        intro j hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ?_,chargedSet j hj⟩
        exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)
      have sz := Finset.card_le_card sub
      have cap := tower_budget hm hq.2 hd bal
      change chargedCount q J ≤ 37 at cap
      change s.card ≤ chargedCount q J at sz
      omega
    · exact ⟨0,Or.inl hq⟩
  choose J hJ using heights
  let S := (Finset.range (Q+1)).erase 0
  refine ⟨8 * ∏ q ∈ S, q^(J q), ?_⟩
  intro n hn hs he residue _ _
  let m := padicValNat 2 n / 8
  have ha : padicValNat 2 n = 8*m := by dsimp [m]; omega
  have hm : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have fits {d : ℕ} (hd : d ∣ m) : Fits d := fits_divisors hn hs he hm ha hd
  have poss {d : ℕ} (hd : d ∣ m) : possible d := ⟨m,hm,hd,fits hd,actual_balance hn hs he ha⟩
  have tw := collected hn hs he ha (fun _ => 0) 1 0
  have th := collected hn hs he ha (fun _ => 0) 0 1
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Finset.sum_const_zero] at tw th
  have odd_dvd {q : ℕ} (hd : q ∣ m) : Odd q := by
    obtain ⟨u,hu⟩ := hd
    exact (Nat.odd_mul.mp (hu ▸ hm : Odd (q*u))).1
  have sub : m.primeFactors ⊆ S := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have cap := first_quotient_budget hm hd (actual_balance hn hs he ha)
    exact Finset.mem_erase.mpr ⟨hp.ne_zero,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (primeBound q hp (odd_dvd hd) (fits hd) cap ⟨m,hm,hd,tw,th⟩))⟩
  rw [ha]
  apply Nat.mul_le_mul_left
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q := Nat.prod_primeFactors_pow_factorization (Odd.pos hm).ne'
    _ ≤ ∏ q ∈ m.primeFactors, q^(J q) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      apply Nat.pow_le_pow_right hp.pos
      apply le_of_lt
      by_contra! le
      exact ((hJ q).resolve_left (fun h => h ⟨hp,odd_dvd hd⟩))
        (poss ((hp.pow_dvd_iff_le_factorization (Odd.pos hm).ne').mpr le))
    _ ≤ ∏ q ∈ S, q^(J q) := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p hp _ => Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Finset.mem_erase.mp hp).1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R2
