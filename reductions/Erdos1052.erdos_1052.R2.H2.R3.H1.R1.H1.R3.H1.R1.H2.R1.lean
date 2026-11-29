import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R1.H2
-- Credit: @romius

/-!
# Separating the powers of three in the odd quotient

Write the exponent as a = 3^h t with 3 not dividing t. Removing the odd
multiplier 3^h leaves the Fermat factor unchanged. The remaining quotient
is the product of its initial quotient at t and h factors X² − X + 1,
where X = (2^t)^(3^j). Each of the h factors has a prime divisor.
All its prime divisors are 1 modulo 3, and the factors are pairwise coprime.
The decomposition below turns these facts into uniform bounds depending
only on the fixed core c, and proves the converse bounds as well.

The fixed-core balance and the residue-two bound come from the merged
reductions. The dyadic order argument follows the parent by ApolloLaboratory.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3 (shifts_two_mod_three_bound)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1 (fermat_dvd_seed_of_pos)

/-- Bound the number of distinct prime factors in the quotient after
removing all factors of three from the exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → Even a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 2*5^t) →
      4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      ((2^(ordCompl[3] a)+1)/(2^(2^a.factorization 2)+1)).primeFactors.card ≤ K

/-- Bound the multiplicity of three in the exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → Even a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 2*5^t) →
      4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      a.factorization 3 ≤ K

/-- Bound the number of distinct prime factors of a single trinomial
in the expansion from t to 3^h t. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → Even a → 1 < ordCompl[2] a → (¬ ∃ t : ℕ, a = 2*5^t) →
      4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      ∀ j < a.factorization 3,
        let x := (2^(ordCompl[3] a))^(3^j)
        (x*(x-1)+1).primeFactors.card ≤ K

/-- Factor a sum of cubes with one summand equal to one. -/
theorem cubic_step (x : ℕ) (hx : 0 < x) :
    (x+1)*(x*(x-1)+1) = x^3+1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

theorem cubic_product (x h : ℕ) (hx : 0 < x) :
    (x+1)*(∏ j ∈ range h, (let y := x^(3^j); y*(y-1)+1)) = x^(3^h)+1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [prod_range_succ, ← mul_assoc, ih, pow_succ 3 h, pow_mul]
    exact cubic_step _ (pow_pos hx _)

/-- A prime dividing a trinomial has order three on -x. It cannot
already divide x+1. -/
theorem trinomial_prime {x p : ℕ} (hx : 1 < x) (modx : x % 3 = 1)
    (pp : p.Prime) (dv : p ∣ x*(x-1)+1) : 3 ∣ p-1 ∧ ¬ p ∣ x+1 := by
  have : Fact p.Prime := ⟨pp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have modsub : (x-1)%3 = 0 := by omega
  have p3 : p ≠ 3 := by
    rintro rfl
    have zero := Nat.mod_eq_zero_of_dvd dv
    rw [Nat.add_mod, Nat.mul_mod, modx, modsub] at zero
    contradiction
  let z := -(x : ZMod p)
  have hz : z^2+z+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at h
    dsimp [z]
    linear_combination h
  have nz : z ≠ 0 := by intro eq; rw [eq] at hz; norm_num at hz
  have ne : z ≠ 1 := by
    intro eq
    have h : ((3 : ℕ) : ZMod p) = 0 := by rw [eq] at hz; linear_combination hz
    exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have cube : z^3=1 := by linear_combination (z-1)*hz
  have order : orderOf z = 3 := orderOf_eq_prime cube ne
  refine ⟨order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz), ?_⟩
  intro h
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  exact ne (by dsimp [z]; linear_combination -eq)

/-- The prime divisors of distinct trinomials are disjoint. -/
theorem trinomial_indices {x : ℕ} (hx : 1 < x) (modx : x % 3 = 1) :
    let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
    (∀ j, 1 < L j) ∧
    (∀ j p, p.Prime → p ∣ L j → 3 ∣ p-1) ∧
    (∀ i j, i<j → Disjoint (L i).primeFactors (L j).primeFactors) ∧
    Function.Injective (fun j => (L j).minFac) := by
  let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
  change (∀ j, 1 < L j) ∧ _ ∧ _ ∧ Function.Injective (fun j => (L j).minFac)
  have power (j : ℕ) : 1 < x^(3^j) := one_lt_pow₀ hx (by positivity)
  have greater (j : ℕ) : 1 < L j := by
    have h := power j
    have hpos := Nat.mul_pos (by omega : 0 < x^(3^j)) (by omega : 0 < x^(3^j)-1)
    dsimp only [L]
    omega
  have modpow (j : ℕ) : x^(3^j)%3=1 := by
    rw [Nat.pow_mod, modx, one_pow]
    decide
  have spec (j p : ℕ) := trinomial_prime (x:=x^(3^j)) (p:=p) (power j) (modpow j)
  have apart (i j : ℕ) (lt : i<j) : Disjoint (L i).primeFactors (L j).primeFactors := by
    apply disjoint_left.mpr
    intro p pi pj
    have d1 : L i ∣ x^(3^j)+1 := by
      rw [← cubic_product x j (by omega)]
      exact (dvd_prod_of_mem L (mem_range.mpr lt)).trans (dvd_mul_left _ _)
    exact (spec j p (Nat.prime_of_mem_primeFactors pj) (Nat.dvd_of_mem_primeFactors pj)).2
      ((Nat.dvd_of_mem_primeFactors pi).trans d1)
  refine ⟨greater, fun j p pp dv => (spec j p pp dv).1, apart, ?_⟩
  have min_mem (i : ℕ) : (L i).minFac ∈ (L i).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (greater i).ne', Nat.minFac_dvd _, (greater i).pos.ne'⟩
  have distinct {i j : ℕ} (lt : i<j) : (L i).minFac ≠ (L j).minFac :=
    fun eq => disjoint_left.mp (apart i j lt) (min_mem i) (eq ▸ min_mem j)
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (distinct lt eq).elim
  · exact same
  · exact (distinct gt eq.symm).elim

theorem quotient_decomposition {a : ℕ} (ha : 0<a) (even : Even a) :
    let t := ordCompl[3] a
    let h := a.factorization 3
    let x := 2^t
    let F := 2^(2^a.factorization 2)+1
    let R := (x+1)/F
    let Q := (2^a+1)/F
    let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
    1 < x ∧ x%3=1 ∧ 0 < R ∧ Q = R*∏ j ∈ range h, L j := by
  let t := ordCompl[3] a
  let h := a.factorization 3
  let x := 2^t
  let F := 2^(2^a.factorization 2)+1
  have hm : 3^h*t=a := Nat.ordProj_mul_ordCompl_eq_self a 3
  have tp : 0<t := Nat.ordCompl_pos _ ha.ne'
  have xp : 1<x := one_lt_pow₀ (by decide) tp.ne'
  have odd3 : Odd ((3:ℕ)^h) := (by decide : Odd (3:ℕ)).pow
  have te : Even t := by
    have e : Even (3^h*t) := hm ▸ even
    exact (Nat.even_mul.mp e).resolve_left (Nat.not_even_iff_odd.mpr odd3)
  have hxm : x%3=1 := by
    obtain ⟨v, hv⟩ := te
    change 2^t % 3 = 1
    rw [show t=2*v by omega, pow_mul, Nat.pow_mod, show (2:ℕ)^2%3=1 by decide, one_pow]
    decide
  have same : t.factorization 2 = a.factorization 2 := by
    have e := congrArg (fun z : ℕ => z.factorization 2) hm
    rw [Nat.factorization_mul (by positivity) tp.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd odd3.not_two_dvd_nat, zero_add] at e
    exact e
  have divides : F ∣ x+1 := by
    have d := fermat_dvd_seed_of_pos tp
    rw [same] at d
    exact d
  have hx : x^(3^h) = 2^a := by
    change (2^t)^(3^h) = 2^a
    rw [← pow_mul, mul_comm t, hm]
  have prod := cubic_product x h (by omega)
  rw [hx] at prod
  have rp : 0 < (x+1)/F := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos x) divides) (Nat.succ_pos _)
  refine ⟨xp, hxm, rp, ?_⟩
  change (2^a+1)/F = (x+1)/F * _
  rw [← prod, mul_comm (x+1), Nat.mul_div_assoc _ divides, mul_comm _ ((x+1)/F)]

theorem dyadic_seed {p a : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (seed : p ∣ 2^a+1) :
    2^(a.factorization 2+1) ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z := (2 : ZMod p)^(ordCompl[2] a)
  have hn : (2 : ZMod p) ≠ 0 := by
    intro eq
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)))
  have z0 : z ≠ 0 := pow_ne_zero _ hn
  have minus : z^(2^a.factorization 2) = -1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at eq
    linear_combination eq
  have ne : z^(2^a.factorization 2) ≠ 1 := by
    intro eq
    rw [minus] at eq
    exact hn (by linear_combination -eq)
  have plus : z^(2^(a.factorization 2+1))=1 := by
    rw [pow_succ, pow_mul, minus]
    norm_num
  rw [← orderOf_eq_prime_pow ne plus]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one z0)

theorem support_bounds {a c Q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c) (he : Even a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (qseed : Q ∣ 2^a+1)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    let T := S.filter (fun p => p ∣ Q ∧ 3*2^(a.factorization 2+1) ∣ p-1)
    let C := c.primeFactors ∪ T
    let D := S.filter (fun p => p%3=2)
    (∀ p, p.Prime → p∣Q → 3∣p-1 → p ∈ C) ∧
      Q.primeFactors ⊆ C ∪ D ∧ D.card ≤ c.factorization 3+1 := by
  let T := S.filter (fun p => p ∣ Q ∧ 3*2^(a.factorization 2+1) ∣ p-1)
  let C := c.primeFactors ∪ T
  let D := S.filter (fun p => p%3=2)
  have ledger := odd_balance_eq ha hc hp bal
  have ds : 2^a+1 ∣ c*(∏ p ∈ S, p) := ledger ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have whereis (p : ℕ) (pp : p.Prime) (pq : p∣Q) : p ∈ c.primeFactors ∨ p ∈ S := by
    rcases pp.dvd_mul.mp (pq.trans (qseed.trans ds)) with pc|ps
    · exact .inl (Nat.mem_primeFactors.mpr ⟨pp,pc,hc.pos.ne'⟩)
    · obtain ⟨q, qs, pdq⟩ := (pp.prime.dvd_finsetProd_iff (fun k : ℕ => k)).mp ps
      exact .inr (((Nat.prime_dvd_prime_iff_eq pp (hp q qs).1).mp pdq).symm ▸ qs)
  have good (p : ℕ) (pp : p.Prime) (pq : p∣Q) (p3 : 3∣p-1) : p ∈ C := by
    rcases whereis p pp pq with pc|ps
    · exact mem_union_left _ pc
    · have d2 := dyadic_seed pp (hp p ps).2 (pq.trans qseed)
      have cop := (by decide : Nat.Coprime 3 2).pow_right (a.factorization 2+1)
      exact mem_union_right _ (mem_filter.mpr ⟨ps,pq,cop.mul_dvd_of_dvd_of_dvd p3 d2⟩)
  have noThree : ¬ 3 ∣ 2^a+1 := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [show (2:ZMod 3) = -1 by decide, he.neg_one_pow] at z
    exact (by decide : (1:ZMod 3)+1≠0) z
  refine ⟨good, ?_, ?_⟩
  · intro p mem
    obtain ⟨pp,pq,_⟩ := Nat.mem_primeFactors.mp mem
    rcases whereis p pp pq with pc|ps
    · exact mem_union_left _ (mem_union_left _ pc)
    by_cases bad : p%3=2
    · exact mem_union_right _ (mem_filter.mpr ⟨ps,bad⟩)
    have no : ¬ 3 ∣ p := fun d => noThree (d.trans (pq.trans qseed))
    have lo := pp.two_le
    exact mem_union_left _ (good p pp pq (by omega))
  · rw [sigma_power_two_times ha hc] at bal
    apply shifts_two_mod_three_bound (a:=a) (V:=∏ p ∈ c.primeFactors, (1+p^c.factorization p))
      hc.pos.ne' (fun p ps => (hp p ps).1)
    simpa only [pow_succ, Nat.add_comm, mul_assoc, mul_left_comm, mul_comm] using bal

theorem count_product (R h K : ℕ) (L : ℕ → ℕ) (hr : 0<R) (pos : ∀ j, 0<L j)
    (bound : ∀ j<h, (L j).primeFactors.card ≤ K) :
    (R*∏ j ∈ range h, L j).primeFactors.card ≤ R.primeFactors.card+h*K := by
  induction h with
  | zero => simp
  | succ h ih =>
    have nz : R*(∏ j ∈ range h, L j) ≠ 0 :=
      mul_ne_zero hr.ne' (prod_ne_zero_iff.mpr (fun j _ => (pos j).ne'))
    rw [prod_range_succ, ← mul_assoc, Nat.primeFactors_mul nz (pos h).ne']
    have prev := ih (fun j hj => bound j (by omega))
    exact (card_union_le ..).trans (by
      rw [Nat.succ_mul]
      have last := bound h (by omega)
      omega)

/-- Pointwise estimates in the reverse direction. Every ternary layer
and the number of layers use only counted primes and primes of the core. -/
theorem necessary_bounds {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (he : Even a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    let t := ordCompl[3] a
    let x := 2^t
    let h := a.factorization 3
    let F := 2^(2^a.factorization 2)+1
    let Q := (2^a+1)/F
    let R := (x+1)/F
    let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
    let T := S.filter (fun p => p∣Q ∧ 3*2^(a.factorization 2+1) ∣ p-1)
    R.primeFactors.card ≤ T.card+c.primeFactors.card+(c.factorization 3+1) ∧
    h ≤ T.card+c.primeFactors.card ∧
    ∀ j<h, (L j).primeFactors.card ≤ T.card+c.primeFactors.card := by
  let x := 2^(ordCompl[3] a)
  let h := a.factorization 3
  let F := 2^(2^a.factorization 2)+1
  let Q := (2^a+1)/F
  let R := (x+1)/F
  let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
  let T := S.filter (fun p => p∣Q ∧ 3*2^(a.factorization 2+1) ∣ p-1)
  let C := c.primeFactors ∪ T
  let D := S.filter (fun p => p%3=2)
  change R.primeFactors.card ≤ T.card+c.primeFactors.card+(c.factorization 3+1) ∧
    h ≤ T.card+c.primeFactors.card ∧ ∀ j<h, (L j).primeFactors.card ≤ T.card+c.primeFactors.card
  obtain ⟨xp, xm, rp, eq⟩ := quotient_decomposition ha he
  change Q = R*∏ j ∈ range h, L j at eq
  obtain ⟨big, modL, _, inj⟩ := trinomial_indices (x:=x) xp xm
  have pos (j : ℕ) : 1<L j := big j
  have qpos : Q ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (show 0<R from rp).ne' (prod_ne_zero_iff.mpr (fun j _ => (pos j).pos.ne'))
  have qseed : Q ∣ 2^a+1 := Nat.div_dvd_of_dvd (fermat_dvd_seed_of_pos ha)
  obtain ⟨hit,cover,bad⟩ := support_bounds ha hc he hp qseed bal
  have cc : C.card ≤ T.card+c.primeFactors.card := (card_union_le ..).trans (le_of_eq (Nat.add_comm ..))
  have dL {j : ℕ} (hj : j<h) : L j ∣ Q := by
    rw [eq]
    exact (dvd_prod_of_mem L (mem_range.mpr hj)).trans (dvd_mul_left _ _)
  have incl {j : ℕ} (hj : j<h) : (L j).primeFactors ⊆ C := by
    intro p mem
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    exact hit p pp (pd.trans (dL hj)) (modL j p pp pd)
  have dR : R ∣ Q := eq ▸ dvd_mul_right _ _
  have rbound := (card_le_card ((Nat.primeFactors_mono dR qpos).trans cover)).trans
    ((card_union_le C D).trans (Nat.add_le_add cc bad))
  have count : (range h).card ≤ C.card := card_le_card_of_injOn (fun j => (L j).minFac)
    (fun j hj => incl (mem_range.mp hj) (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (pos j).ne', Nat.minFac_dvd _, (pos j).pos.ne'⟩))
    inj.injOn
  exact ⟨rbound, (by simpa using count.trans cc), fun j hj => (card_le_card (incl hj)).trans cc⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1.H2 := by
  intro initial height layer c hc powerful
  obtain ⟨A, base⟩ := initial c hc powerful
  obtain ⟨B, high⟩ := height c hc powerful
  obtain ⟨D, each⟩ := layer c hc powerful
  refine ⟨A+B*D, ?_⟩
  intro a S
  dsimp only
  intro ha he m ex card box pp bal
  specialize base a S ha he m ex card box pp bal
  specialize high a S ha he m ex card box pp bal
  specialize each a S ha he m ex card box pp bal
  let x := 2^(ordCompl[3] a)
  let F := 2^(2^a.factorization 2)+1
  let h := a.factorization 3
  let L (j : ℕ) := let y := x^(3^j); y*(y-1)+1
  let R := (x+1)/F
  let Q := (2^a+1)/F
  obtain ⟨xp,xm,rp,eq⟩ := quotient_decomposition (by omega : 0<a) he
  change Q = R*∏ j ∈ range h, L j at eq
  have greater (j : ℕ) : 1<L j := (trinomial_indices (x:=x) xp xm).1 j
  have qpos : Q ≠ 0 := eq ▸ mul_ne_zero (show 0<R from rp).ne'
    (prod_ne_zero_iff.mpr (fun j _ => (by have := greater j; omega : 0<L j).ne'))
  have bound : Q.primeFactors.card ≤ R.primeFactors.card+h*D := eq ▸
    count_product R h D L rp (fun j => (greater j).pos) each
  refine (card_le_card (t:=Q.primeFactors) ?_).trans (bound.trans (Nat.add_le_add base (Nat.mul_le_mul_right D high)))
  intro p mem
  obtain ⟨ps, pd, _⟩ := mem_filter.mp mem
  exact Nat.mem_primeFactors.mpr ⟨(pp p ps).1, pd, qpos⟩

/-- The three estimates are also necessary. -/
theorem estimates_necessary
    (given : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1.H2) :
    H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro c hc pow <;> obtain ⟨K, hk⟩ := given c hc pow
  all_goals
    refine ⟨K+c.primeFactors.card+(c.factorization 3+1), ?_⟩
    intro a S
    dsimp only
    intro ha he m ex card box pp bal
    have primes (p : ℕ) (ps : p ∈ S) : p.Prime ∧ p ≠ 2 :=
      ⟨(pp p ps).1, by have := (mem_Icc.mp (box ps)).1; omega⟩
    have sizes := necessary_bounds (by omega : 0<a) he hc primes bal
    have cap := hk a S ha he m ex card box pp bal
    let Q := (2^a+1)/(2^(2^a.factorization 2)+1)
    let T := S.filter (fun p => p∣Q ∧ 3*2^(a.factorization 2+1) ∣ p-1)
    change T.card ≤ K at cap
    obtain ⟨ini, ht, per⟩ := sizes
  · exact ini.trans (Nat.add_le_add_right (Nat.add_le_add_right cap _) _)
  · exact ht.trans ((Nat.add_le_add_right cap _).trans (Nat.le_add_right ..))
  · intro j hj
    exact (per j hj).trans ((Nat.add_le_add_right cap _).trans (Nat.le_add_right ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1
