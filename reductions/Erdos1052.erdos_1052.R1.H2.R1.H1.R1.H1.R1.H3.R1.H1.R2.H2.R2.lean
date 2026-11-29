import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2
-- Credit: @romius

/-!
# Recovering the binary exponent from successor primes

For a positive integer m, compute T(m) by replacing each prime above 3 by the
factors of its successor, keeping multiplicities until only 2 and 3 remain.
The terminal-weight construction also occurs in the fixed-764 branch. Here
multiplicativity gives a two-variable identity for arbitrary exponents. For
a = v₂(n) and e = v₃(n) it reads T(2^a+1) T(3^e+1) = 2^(a+1) 3^e.

Since T(m) ≥ m, the first factor lies strictly between consecutive powers
2^a and 2^(a+1). Its ternary exponent is exactly e − v₃(T(3^e+1)). Thus
bounds U on v₂(T(2^a+1)) and V on this ternary deficit give a ≤ U + 2V.
Conversely, both quantities are at most a. Each can be calculated from a
single exponent. Both estimates retain the original residue sieves.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R2

open Finset

private theorem prod_map_ge (l : List ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ l, p ≤ f p) :
    l.prod ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun p hp => h p (by simp [hp])))

private theorem smooth_factor {A B a e : ℕ} (hA : A ≠ 0) (h : A*B = 2^a*3^e) :
    A = 2^A.factorization 2 * 3^A.factorization 3 := by
  have sub : A.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ A*B := dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) B
    rw [h] at hd
    rcases pp.dvd_mul.mp hd with h2 | h3
    · have h' := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h2)
      simp [h']
    · have h' := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h3)
      simp [h']
  calc
    A = ∏ p ∈ A.primeFactors, p ^ A.factorization p := Nat.prod_primeFactors_pow_factorization hA
    _ = ∏ p ∈ ({2,3} : Finset ℕ), p ^ A.factorization p := by
      apply Finset.prod_subset sub
      intro p _ hp
      have hz : A.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
    _ = _ := by simp

private theorem log_product (u w : ℕ) :
    Nat.log 2 (2^u * 3^w) = u + Nat.log 2 (3^w) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show 2^(u+1) * 3^w = (2^u * 3^w)*2 by ring, Nat.log_mul_base (by decide) (by positivity), ih]
    omega

private theorem log_three_bounds (w : ℕ) : w ≤ Nat.log 2 (3^w) ∧ Nat.log 2 (3^w) ≤ 2*w := by
  have lo : (2:ℕ)^w ≤ 3^w := Nat.pow_le_pow_left (by decide) w
  have hi : (3:ℕ)^w ≤ 2^(2*w) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) w
  exact ⟨Nat.le_log_of_pow_le (by decide) lo, (Nat.log_mono_right hi).trans_eq (Nat.log_pow (by decide) _)⟩

/-- The terminal product is obtained by factoring a prime's successor after removing 2. -/
theorem terminal_exists : ∃ T : ℕ → ℕ, T 2 = 2 ∧ T 3 = 3 ∧
    (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → T (x*y) = T x*T y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → T p = T (p+1)) ∧ (∀ n, n ≤ T n) := by
  let expand (p : ℕ) (smaller : ∀ q, q < p → ℕ) :=
    if h : 3 < p then 2 * (((p+1)/2).primeFactorsList.attach.map (fun r =>
      smaller r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega))).prod else p
  let w (p : ℕ) : ℕ := Nat.strongRecOn p expand
  have rule (p : ℕ) : w p = expand p (fun q _ => w q) := Nat.strongRecOn_eq expand p
  let T (n : ℕ) := (n.primeFactorsList.map w).prod
  have pr {p : ℕ} (hp : p.Prime) : T p = w p := by simp [T,Nat.primeFactorsList_prime hp]
  have two : T 2 = 2 := by rw [pr Nat.prime_two,rule]; rfl
  have three : T 3 = 3 := by rw [pr Nat.prime_three,rule]; rfl
  have mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : T (x*y) = T x*T y := by
    simpa [T] using ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  have expand_large {p : ℕ} (hp : 3 < p) : w p = 2 * T ((p+1)/2) := by
    rw [rule]; simp [expand,hp,T,List.map_subtype]
  refine ⟨T,two,three,mul,?_,?_⟩
  · intro p hp large
    have odd := hp.eq_two_or_odd
    have even : p+1 = 2*((p+1)/2) := by omega
    conv_rhs => rw [even,mul _ _ (by decide) (by omega),two]
    rw [pr hp,expand_large large]
  · intro n
    have primes (p : ℕ) : p.Prime → p ≤ w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro hp
        by_cases large : 3 < p
        · have odd := hp.eq_two_or_odd
          have half : 0 < (p+1)/2 := by omega
          have hprod := prod_map_ge ((p+1)/2).primeFactorsList w (by
            intro q hq
            have hle := Nat.le_of_mem_primeFactorsList hq
            exact ih q (by omega) (Nat.prime_of_mem_primeFactorsList hq))
          rw [Nat.prod_primeFactorsList half.ne'] at hprod
          change (p+1)/2 ≤ T ((p+1)/2) at hprod
          rw [expand_large large]; omega
        · rw [rule]; simp [expand,large]
    by_cases hn : n = 0
    · omega
    have h := prod_map_ge n.primeFactorsList w (fun p hp => primes p (Nat.prime_of_mem_primeFactorsList hp))
    simpa [T,Nat.prod_primeFactorsList hn] using h

section

variable {T : ℕ → ℕ}
variable (H : T 2 = 2 ∧ T 3 = 3 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → T (x*y) = T x*T y) ∧
  (∀ p : ℕ, p.Prime → 3 < p → T p = T (p+1)) ∧ (∀ n, n ≤ T n))

include H

private theorem terminal_one : T 1 = 1 := by
  have h := H.2.2.1 1 1 (by decide) (by decide)
  have hpos : 0 < T 1 := H.2.2.2.2 1
  simp only [one_mul] at h
  have h' : T 1 * 1 = T 1 * T 1 := by simpa using h
  exact (Nat.eq_of_mul_eq_mul_left hpos h').symm

private theorem terminal_pow {x : ℕ} (hx : x ≠ 0) (k : ℕ) : T (x^k) = T x ^ k := by
  induction k with
  | zero => simp [terminal_one H]
  | succ k ih => rw [pow_succ, H.2.2.1 _ _ (pow_ne_zero _ hx) hx, ih, pow_succ]

private theorem terminal_prod (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ q ∈ P, f q ≠ 0) :
    T (∏ q ∈ P, f q) = ∏ q ∈ P, T (f q) := by
  induction P using Finset.induction_on with
  | empty => simp [terminal_one H]
  | insert x P hx ih =>
    have hP : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      H.2.2.1 _ _ (hf x (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr hP), ih hP]

private theorem terminal_factorization {n : ℕ} (hn : n ≠ 0) :
    T n = ∏ p ∈ n.primeFactors, (T p)^(n.factorization p) := by
  calc
    T n = T (∏ p ∈ n.primeFactors, p^(n.factorization p)) :=
      congrArg T (Nat.prod_primeFactors_pow_factorization hn)
    _ = ∏ p ∈ n.primeFactors, T (p^(n.factorization p)) :=
      terminal_prod H _ _ (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := Finset.prod_congr rfl (fun p hp => terminal_pow H (Nat.prime_of_mem_primeFactors hp).ne_zero _)

/-- Any implementation satisfying the recurrence returns the same value at every positive input. -/
theorem terminal_unique {U : ℕ → ℕ}
    (K : U 2 = 2 ∧ U 3 = 3 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → U (x*y) = U x*U y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → U p = U (p+1)) ∧ (∀ n, n ≤ U n)) {n : ℕ} (hn : n ≠ 0) :
    T n = U n := by
  have agree (m : ℕ) (hm : m ≠ 0) (onPrimes : ∀ p ∈ m.primeFactors, T p = U p) : T m = U m := by
    rw [terminal_factorization H hm, terminal_factorization K hm]
    exact Finset.prod_congr rfl (fun p hp => by rw [onPrimes p hp])
  have primes (p : ℕ) : p.Prime → T p = U p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases large : 3 < p
      · have odd := hp.eq_two_or_odd
        have hh : (p+1)/2 ≠ 0 := by omega
        have even : p+1 = 2*((p+1)/2) := by omega
        have smaller : T ((p+1)/2) = U ((p+1)/2) := by
          apply agree _ hh
          intro q hq
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) (Nat.dvd_of_mem_primeFactors hq)
          exact ih q (by omega) (Nat.prime_of_mem_primeFactors hq)
        rw [H.2.2.2.1 p hp large, K.2.2.2.1 p hp large, even, H.2.2.1 _ _ (by decide) hh,
          K.2.2.1 _ _ (by decide) hh, H.1, K.1, smaller]
      · have hsmall : p=2 ∨ p=3 := by have := hp.two_le; omega
        rcases hsmall with rfl | rfl
        · exact H.1.trans K.1.symm
        · exact H.2.1.trans K.2.1.symm
  exact agree n hn (fun p hp => primes p (Nat.prime_of_mem_primeFactors hp))


/-- Eliminate every unknown ordinary prime from the balance. -/
theorem terminal_balance {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p) :
    T (2^a+1) * T (3^e+1) = 2^(a+1)*3^e := by
  have hn : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hn' : ∀ p ∈ P, p+1 ≠ 0 := by intros; omega
  have h := congrArg T balance
  rw [H.2.2.1 _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hn'),
    H.2.2.1 _ _ (by positivity) (by positivity),
    H.2.2.1 _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hn),
    H.2.2.1 _ _ (by positivity) (by positivity), terminal_prod H _ _ hn', terminal_prod H _ _ hn,
    terminal_pow H (by decide : 2 ≠ 0), terminal_pow H (by decide : 3 ≠ 0), H.1,
    H.2.1] at h
  have heq : (∏ p ∈ P, T (p+1)) = ∏ p ∈ P, T p :=
    Finset.prod_congr rfl (fun p hp => (H.2.2.2.1 p (hP p hp).1 (hP p hp).2).symm)
  rw [heq, Nat.add_comm 1] at h
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun p hp => (hP p hp).1.pos.trans_le (H.2.2.2.2 p))) h

theorem terminal_interval {a e : ℕ} (bal : T (2^a+1)*T (3^e+1) = 2^(a+1)*3^e) :
    2^a < T (2^a+1) ∧ T (2^a+1) < 2^(a+1) := by
  have hA := H.2.2.2.2 (2^a+1)
  have hB := H.2.2.2.2 (3^e+1)
  refine ⟨by omega, ?_⟩
  by_contra! large
  have hlt : 2^(a+1)*3^e < 2^(a+1)*T (3^e+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hle := Nat.mul_le_mul_right (T (3^e+1)) large
  omega

/-- The binary exponent is recovered exactly from the one variable `2^a+1`. -/
theorem exact_log {a e : ℕ} (bal : T (2^a+1)*T (3^e+1) = 2^(a+1)*3^e) :
    a = (T (2^a+1)).factorization 2 + Nat.log 2 (3^(T (2^a+1)).factorization 3) := by
  obtain ⟨low, high⟩ := terminal_interval H bal
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow low.le high
  have smooth := smooth_factor (show T (2^a+1) ≠ 0 by omega) bal
  calc
    a = Nat.log 2 (T (2^a+1)) := hlog.symm
    _ = Nat.log 2 (2^(T (2^a+1)).factorization 2 * 3^(T (2^a+1)).factorization 3) :=
      congrArg (Nat.log 2) smooth
    _ = _ := log_product _ _

/-- The ternary count in the first tree equals the missing ternary count in the second. -/
theorem ternary_deficit {a e : ℕ} (bal : T (2^a+1)*T (3^e+1) = 2^(a+1)*3^e) :
    (T (2^a+1)).factorization 3 = e - (T (3^e+1)).factorization 3 := by
  have ha := H.2.2.2.2 (2^a+1)
  have he := H.2.2.2.2 (3^e+1)
  have ha0 : T (2^a+1) ≠ 0 := ((Nat.succ_pos _).trans_le ha).ne'
  have he0 : T (3^e+1) ≠ 0 := ((Nat.succ_pos _).trans_le he).ne'
  have hv := congrArg (fun n : ℕ => n.factorization 3) bal
  change (T (2^a+1)*T (3^e+1)).factorization 3 = (2^(a+1)*3^e).factorization 3 at hv
  have h₂ : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro hd
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  simp only [Nat.factorization_mul ha0 he0, Nat.factorization_mul (show 2^(a+1) ≠ 0 by positivity)
    (show 3^e ≠ 0 by positivity), Finsupp.add_apply, h₂, Nat.factorization_pow_self Nat.prime_three,
    zero_add] at hv
  omega

/-- Each pair of divisors of the source factors must pass a finite numerical test. -/
theorem divisor_test {a e X Y : ℕ} (bal : T (2^a+1)*T (3^e+1) = 2^(a+1)*3^e)
    (hX : X ∣ 2^a+1) (hY : Y ∣ 3^e+1) : T X * T Y < 2 * X * Y := by
  obtain ⟨u, hu⟩ := hX
  obtain ⟨v, hv⟩ := hY
  have hXu : X*u ≠ 0 := hu ▸ Nat.succ_ne_zero _
  have hYv : Y*v ≠ 0 := hv ▸ Nat.succ_ne_zero _
  obtain ⟨hx,hu0⟩ := mul_ne_zero_iff.mp hXu
  obtain ⟨hy,hv0⟩ := mul_ne_zero_iff.mp hYv
  by_contra! bad
  have wrong : 2*(2^a+1)*(3^e+1) ≤ T (2^a+1)*T (3^e+1) := calc
    2*(2^a+1)*(3^e+1) = (2*X*Y)*(u*v) := by rw [hu,hv]; ring
    _ ≤ (T X*T Y)*(T u*T v) :=
      Nat.mul_le_mul bad (Nat.mul_le_mul (H.2.2.2.2 _) (H.2.2.2.2 _))
    _ = T (2^a+1)*T (3^e+1) := by
      rw [hu,hv,H.2.2.1 _ _ hx hu0,H.2.2.1 _ _ hy hv0]; ring
  rw [bal,pow_succ] at wrong
  nlinarith [Nat.zero_le (2^a), Nat.zero_le (3^e)]

theorem number_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : 500 < n.factorization 3) :
    T (2^(padicValNat 2 n)+1)*T (3^(n.factorization 3)+1) =
      2^(padicValNat 2 n+1)*3^(n.factorization 3) := by
  have hn := perfect.2.ne'
  have hthree : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hh =>
      h3 ((repeated p).mp ⟨pp, h2, (pp.pow_dvd_iff_le_factorization hn).mpr hh⟩)
    omega
  obtain ⟨primes, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect hthree (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  apply terminal_balance H (P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))) _ balance
  intro p hp
  obtain ⟨pp, h2⟩ := primes p hp
  have h3 : p ≠ 3 := by simpa using (Finset.mem_filter.mp hp).2
  exact ⟨pp, by have := pp.two_le; omega⟩

/-- The binary count depends only on a and the ternary deficit only on e. -/
theorem exponent_formula {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : 500 < n.factorization 3) :
    padicValNat 2 n = (T (2^(padicValNat 2 n)+1)).factorization 2 +
      Nat.log 2 (3^(n.factorization 3 - (T (3^(n.factorization 3)+1)).factorization 3)) := by
  have bal := number_balance H perfect repeated he
  have hf := exact_log H bal
  rwa [ternary_deficit H bal] at hf

end

def H1 : Prop :=
  ∃ B : ℕ, ∀ T : ℕ → ℕ,
  (T 2 = 2 ∧ T 3 = 3 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → T (x*y) = T x*T y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → T p = T (p+1)) ∧ (∀ m, m ≤ T m)) →
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
  500 < n.factorization 3 →
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,
      34,35,37,38,39,41,43,44,46,47,49,52,53,55,57,58,59,61,62,64,
      65,67,68,71,73,74,76,77,79,82,83,86,89,91,92,94,95,97,101,103,
      106,107,109,113,116,118,121,122,124,127,128,131,133,134,137,139,142,143,146,148,
      149,151,157,158,163,164,166,167,169,172,173,178,179,181,188,191,193,194,197,199,
      202,206,209,211,212,214,218,223,226,227,229,233,236,239,241,244,247,251,254,256,
      257,262,263,268,269,271,274,277,278,281,283,284,292,293,298,302,307,311,313,314,
      316,317,326,331,332,334,337,346,347,349,353,356,358,361,367,373,379,382,383,386,
      388,389,394,397,398,401,404,409,412,419,421,422,428,431,433,436,439,443,449,452,
      454,457,461,463,466,467,478,479,482,491} : Finset ℕ), n.factorization 3 % (2*d) ≠ d) →
  (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,
      46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,
      83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,
      141,142,143,146,147,149,152,155,157} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
  n.factorization 3 % 4 = 1 →
  (T (2^(padicValNat 2 n)+1)).factorization 2 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ T : ℕ → ℕ,
  (T 2 = 2 ∧ T 3 = 3 ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → T (x*y) = T x*T y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → T p = T (p+1)) ∧ (∀ m, m ≤ T m)) →
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
  500 < n.factorization 3 →
  (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,
      34,35,37,38,39,41,43,44,46,47,49,52,53,55,57,58,59,61,62,64,
      65,67,68,71,73,74,76,77,79,82,83,86,89,91,92,94,95,97,101,103,
      106,107,109,113,116,118,121,122,124,127,128,131,133,134,137,139,142,143,146,148,
      149,151,157,158,163,164,166,167,169,172,173,178,179,181,188,191,193,194,197,199,
      202,206,209,211,212,214,218,223,226,227,229,233,236,239,241,244,247,251,254,256,
      257,262,263,268,269,271,274,277,278,281,283,284,292,293,298,302,307,311,313,314,
      316,317,326,331,332,334,337,346,347,349,353,356,358,361,367,373,379,382,383,386,
      388,389,394,397,398,401,404,409,412,419,421,422,428,431,433,436,439,443,449,452,
      454,457,461,463,466,467,478,479,482,491} : Finset ℕ), n.factorization 3 % (2*d) ≠ d) →
  (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,
      46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,
      83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,
      141,142,143,146,147,149,152,155,157} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
  n.factorization 3 % 4 = 1 →
  n.factorization 3 - (T (3^(n.factorization 3)+1)).factorization 3 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨U, hU⟩ ⟨V, hV⟩
  refine ⟨U+2*V, ?_⟩
  intro n perfect repeated he hE hA hmod
  obtain ⟨T,hT⟩ := terminal_exists
  have hu := hU T hT n perfect repeated he hE hA hmod
  have hv := hV T hT n perfect repeated he hE hA hmod
  have hlog := (log_three_bounds (n.factorization 3 - (T (3^(n.factorization 3)+1)).factorization 3)).2
  have hf := exponent_formula hT perfect repeated he
  omega

/-- Each of the two hypotheses follows with the original upper bound. -/
theorem necessary (ha : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H2) : H1 ∧ H2 := by
  obtain ⟨A,hA⟩ := ha
  constructor <;> refine ⟨A,?_⟩ <;> intro T hT n perfect repeated he hE hB hmod
  all_goals
    have hf := exponent_formula hT perfect repeated he
    have hl := (log_three_bounds (n.factorization 3 - (T (3^(n.factorization 3)+1)).factorization 3)).1
    have bound := hA n perfect repeated he hE hB hmod
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R2
