import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H1
-- Credit: @usjpin

/-! With 17 dividing n the 3-adic budget is spent: every chain leaf q with 3 | q + 1 is 5, 11, 17 or R.
Graham chain weights (master_gen of the R1.H2.R1.H1.R1 file) sharpened at 13, 17 and 67
(the least possible chain parent of 67 is 401) force the suppliers of 5 and 7 to be 19 and 13.
The residue is split on 37, the least possible supplier of 19.  When 37 divides n the forced primes
5, 7, 11, 13, 17, 19, 31, 37, 43, 61, 5503 already give (244/243) * prod (1 + 1/q) > 2 * 172/173,
so no other prime below 173 divides n. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2 (eq_one_of_pos_not_ge_two)

-- Residual case: 19 supplies 5, 13 supplies 7, 17 and 37 divide n, and n has no other prime below 173.
def H1 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    13 ∣ n → 17 ∣ n → 19 ∣ n → 37 ∣ n →
    (∀ p, p.Prime → p ≤ 172 → p ∣ n → p ∈ ({2,3,5,7,11,13,17,19,31,37,43,61} : Finset ℕ)) →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 17, (q+1).factorization 3) = 0 →
    padicValNat 2 n ≤ A

-- Residual case: 19 supplies 5, 13 supplies 7, 17 divides n and 37 does not.
def H2 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    13 ∣ n → 17 ∣ n → 19 ∣ n → ¬ 37 ∣ n →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 17, (q+1).factorization 3) = 0 →
    padicValNat 2 n ≤ A

lemma B_anti' {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : ((((b : ℕ) : ℚ)+1)/(((b : ℕ) : ℚ)-1)) ≤ ((((a : ℕ) : ℚ)+1)/(((a : ℕ) : ℚ)-1)) := by
  simpa using B_anti ha hab

lemma G_bounds {a5 a7 a13 a17 : ℚ} {G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ}
    (hG : ∀ (a5 a7 a13 a17 : ℚ) (p : ℕ), G a5 a7 a13 a17 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=17 then a17 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=67 then 51/50
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (b5 : 6/5 ≤ a5 ∧ a5 ≤ 3/2) (b7 : 8/7 ≤ a7 ∧ a7 ≤ 4/3)
    (b13 : 14/13 ≤ a13 ∧ a13 ≤ 7/6) (b17 : 18/17 ≤ a17 ∧ a17 ≤ 9/8) {p : ℕ} (hp : p.Prime) :
    1 ≤ G a5 a7 a13 a17 p ∧ G a5 a7 a13 a17 p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) ∧
      (p ≠ 3 → 1+1/(p:ℚ) ≤ G a5 a7 a13 a17 p) := by
  obtain ⟨l5,r5⟩ := b5
  obtain ⟨l7,r7⟩ := b7
  obtain ⟨l13,r13⟩ := b13
  obtain ⟨l17,r17⟩ := b17
  by_cases h3 : p=3
  · subst p
    refine ⟨by simp [hG],by norm_num [hG],fun h => (h rfl).elim⟩
  by_cases h5 : p=5
  · subst p
    have e : G a5 a7 a13 a17 5 = a5 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h7 : p=7
  · subst p
    have e : G a5 a7 a13 a17 7 = a7 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h13 : p=13
  · subst p
    have e : G a5 a7 a13 a17 13 = a13 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h17 : p=17
  · subst p
    have e : G a5 a7 a13 a17 17 = a17 := by simp [hG]
    rw [e]
    refine ⟨by linarith,by norm_num ; linarith,fun _ => by norm_num; linarith⟩
  by_cases h31 : p=31
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h61 : p=61
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h11 : p=11
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h43 : p=43
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  by_cases h67 : p=67
  · subst p
    refine ⟨by norm_num [hG],by norm_num [hG],fun _ => by norm_num [hG]⟩
  have e : G a5 a7 a13 a17 p = ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) := by
    simp [hG,h3,h5,h7,h13,h17,h31,h61,h11,h43,h67]
  rw [e]
  have h := one_add_le_B hp.two_le
  have h' : 0 ≤ 1/(p:ℚ) := by positivity
  exact ⟨by linarith,le_rfl,fun _ => h⟩

lemma G_step {m : ℕ} {P : Finset ℕ} {a5 a7 a13 a17 : ℚ} {G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ}
    (hG : ∀ (a5 a7 a13 a17 : ℚ) (p : ℕ), G a5 a7 a13 a17 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=17 then a17 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=67 then 51/50
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (s5 : ∀ p ∈ P, 5 ∣ p+1 → (6/5)*G a5 a7 a13 a17 p ≤ a5)
    (s7 : ∀ p ∈ P, 7 ∣ p+1 → (8/7)*G a5 a7 a13 a17 p ≤ a7)
    (s13 : a13 ≠ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 13 ∣ p+1 → (14/13)*G a5 a7 a13 a17 p ≤ a13)
    (s17 : a17 ≠ ((((17 : ℕ) : ℚ)+1)/(((17 : ℕ) : ℚ)-1)) → ∀ p ∈ P, 17 ∣ p+1 → (18/17)*G a5 a7 a13 a17 p ≤ a17)
    (s67 : ∀ p ∈ P, 67 ∣ p+1 → (68/67)*G a5 a7 a13 a17 p ≤ 51/50)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
    (hchange : G a5 a7 a13 a17 c ≠ ((((c : ℕ) : ℚ)+1)/(((c : ℕ) : ℚ)-1))) :
    (1+1/(c:ℚ))*G a5 a7 a13 a17 p ≤ G a5 a7 a13 a17 c := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨_,_,unique,_,_,_,_,sat⟩ := facts hP hK E
  by_cases small : c ∈ ({3,5,7,13,17,31,61,11,43,67} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h3 hc).elim
    · have e : G a5 a7 a13 a17 5 = a5 := by simp [hG]
      have := s5 p hp hd
      rw [e]
      norm_num
      linarith
    · have e : G a5 a7 a13 a17 7 = a7 := by simp [hG]
      have := s7 p hp hd
      rw [e]
      norm_num
      linarith
    · have e : G a5 a7 a13 a17 13 = a13 := by simp [hG]
      rw [e] at hchange ⊢
      have := s13 hchange p hp hd
      norm_num
      linarith
    · have e : G a5 a7 a13 a17 17 = a17 := by simp [hG]
      rw [e] at hchange ⊢
      have := s17 hchange p hp hd
      norm_num
      linarith
    · rw [unique 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)]
      norm_num [hG]
    · exact (sat 61 (by decide) (by decide) (by decide) (by decide) p hp hd).elim
    · rw [unique 11 (by decide) (by decide) (by decide) p hp 43 h43 hd (by decide)]
      norm_num [hG]
    · rw [unique 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)]
      norm_num [hG]
    · have e : G a5 a7 a13 a17 67 = 51/50 := by simp [hG]
      have := s67 p hp hd
      rw [e]
      norm_num
      linarith
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at small
    obtain ⟨a,b,d,e,f,g,h,i,j,k⟩ := small
    exact (hchange (by simp [hG,a,b,d,e,f,g,h,i,j,k])).elim

lemma global_bound {m R : ℕ} {P : Finset ℕ} (β : ℕ → ℚ)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R) (hRp : R.Prime)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (hb : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 → β c ≠ ((((c : ℕ) : ℚ)+1)/(((c : ℕ) : ℚ)-1)) → (1+1/(c:ℚ))*β p ≤ β c)
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)))
    (hZ : ∀ q ∈ P, 3 ∣ q+1 → q = 5 ∨ q = 11 ∨ q = 17 ∨ q = R) :
    2 ≤ (1+1/(2:ℚ)^20)*(244/243)*
      ((β 3*β 7*β 31*β 127)*(2048/2047))*
      (β 5 * β 11 * β 17 * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1))) := by
  classical
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨L,hL,leaf,hmain⟩ := master_gen hP hK (by decide) E β hb
    (fun p hp c hc hd _ hne => step p hp c hc hd hne)
  let M := L.filter (fun q => ¬ 3 ∣ q+1)
  let Z := L.filter (fun q => ¬ ¬ 3 ∣ q+1)
  have zp (q : ℕ) (hq : q ∈ L) : 0 < β q := by linarith only [(hweak q (hP q (hL hq)).1).1]
  have boundM : ∏ q ∈ M, β q ≤ (β 3*β 7*β 31*β 127)*(2048/2047) := by
    apply mersenne_bound
    · exact fun q hq => (hP q (hL (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL,hnd⟩ := Finset.mem_filter.mp hq
      apply two_pow_of_no_odd_prime
      intro c hc hc2 hcd
      exact hnd ((Finset.mem_singleton.mp (leaf q hqL c hc hc2 hcd)) ▸ hcd)
    · exact fun q hq => ⟨zp q (Finset.mem_filter.mp hq).1,(hb q (hL (Finset.mem_filter.mp hq).1)).2⟩
    · exact ⟨(hweak 3 (by decide)).1,(hweak 7 (by decide)).1,(hweak 31 (by decide)).1,(hweak 127 (by decide)).1⟩
  have hprime : ∀ i ∈ ({5, 11, 17, R} : Finset ℕ), i.Prime := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · exact hRp
  have boundZ : ∏ q ∈ Z, β q ≤ β 5 * β 11 * β 17 * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) := by
    have hsub : Z ⊆ ({5, 11, 17, R} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hd⟩ := Finset.mem_filter.mp hq
      have hz := hZ q (hL hqL) (not_not.mp hd)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact hz
    have h1 := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (zp i (Finset.mem_filter.mp hi).1).le)
      (fun i hi _ => (hweak i (hprime i hi)).1)
    have e : ∏ q ∈ ({5, 11, 17, R} : Finset ℕ), β q = β 5 * β 11 * β 17 * β R := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
        Finset.prod_singleton]
      ring
    rw [e] at h1
    have hRb : β R ≤ ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) :=
      (hweak R hRp).2.trans (B_anti' (by decide) hR)
    have p5 := (hweak 5 (by norm_num)).1
    have p11 := (hweak 11 (by norm_num)).1
    have p17 := (hweak 17 (by norm_num)).1
    have p51117 : 0 ≤ β 5 * β 11 * β 17 := by positivity
    calc ∏ q ∈ Z, β q ≤ β 5 * β 11 * β 17 * β R := h1
      _ ≤ β 5 * β 11 * β 17 * ((((1000000 : ℕ) : ℚ)+1)/(((1000000 : ℕ) : ℚ)-1)) :=
        mul_le_mul_of_nonneg_left hRb p51117
  have hm' := one_div_le_one_div_of_le (by positivity : 0 < (2:ℚ)^20)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) hm)
  have bin : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^20 := by linarith
  have nonM : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg (fun q hq => (zp q (Finset.mem_filter.mp hq).1).le)
  have nonZ : 0 ≤ ∏ q ∈ Z, β q := Finset.prod_nonneg (fun q hq => (zp q (Finset.mem_filter.mp hq).1).le)
  have hl : ∏ q ∈ L, β q = (∏ q ∈ M, β q)*(∏ q ∈ Z, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => ¬3 ∣ q+1) β).symm
  rw [hl] at hmain
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.cast_ofNat] at hmain
  refine hmain.trans ?_
  rw [←mul_assoc _ (∏ q ∈ M, β q) _]
  gcongr <;> first | assumption | positivity | exact mul_nonneg (by positivity) (nonM.trans boundM)

set_option maxHeartbeats 4000000 in
lemma core {m R u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hm : 20 ≤ m) (hR : 1000000 ≤ R) (hRP : R ∈ P)
    (h3 : 3 ∉ P) (h43 : 43 ∈ P) (h5503 : 5503 ∈ P) (h61 : 61 ∈ P) (h17 : 17 ∈ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p)
    (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) (du : 5 ∣ u+1) (dv : 7 ∣ v+1)
    (budget : ∑ q ∈ ((P \ {11,31,43,61,5503,R}).erase 5).erase 17, (q+1).factorization 3 = 0) :
    u = 19 ∧ v = 13 := by
  classical
  obtain ⟨G,hG⟩ : ∃ G : ℚ → ℚ → ℚ → ℚ → ℕ → ℚ, ∀ (a5 a7 a13 a17 : ℚ) (p : ℕ), G a5 a7 a13 a17 p =
      if p=3 then 1 else if p=5 then a5 else if p=7 then a7 else if p=13 then a13
      else if p=17 then a17 else if p=31 then 64/61 else if p=61 then 62/61
      else if p=11 then (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=43 then (44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1))
      else if p=67 then 51/50
      else ((((p : ℕ) : ℚ)+1)/(((p : ℕ) : ℚ)-1)) := ⟨_,fun _ _ _ _ _ => rfl⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 3^5 → q ∈ ({3} : Finset ℕ) := by
    intro q hq hdq
    simpa using (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdq)
  obtain ⟨_,_,unique,_,_,nsq,_,_⟩ := facts hP hK E
  have RP := (hP R hRP).1
  have no3 : ∀ q ∈ P, q ≠ 5 → q ≠ 11 → q ≠ 17 → q ≠ R → ¬ 3 ∣ q+1 := by
    intro q hq h5 h11 h17' hqR hd
    have h31 : q ≠ 31 := by
      rintro rfl
      omega
    have h43' : q ≠ 43 := by
      rintro rfl
      omega
    have h61' : q ≠ 61 := by
      rintro rfl
      omega
    have h5503' : q ≠ 5503 := by
      rintro rfl
      omega
    have hmem : q ∈ ((P \ {11,31,43,61,5503,R}).erase 5).erase 17 := by
      refine Finset.mem_erase.mpr ⟨h17', Finset.mem_erase.mpr ⟨h5, Finset.mem_sdiff.mpr ⟨hq, ?_⟩⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h11, h31, h43', h61', h5503', hqR⟩
    have hh : (q+1).factorization 3 ≤ ∑ x ∈ ((P \ {11,31,43,61,5503,R}).erase 5).erase 17, (x+1).factorization 3 :=
      Finset.single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hmem
    rw [budget] at hh
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
    omega
  have hZ : ∀ q ∈ P, 3 ∣ q+1 → q = 5 ∨ q = 11 ∨ q = 17 ∨ q = R := by
    intro q hq hd
    by_contra hc
    push_neg at hc
    exact no3 q hq hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hd
  have floor5 {p : ℕ} (hp : p.Prime) (h : 5 ∣ p+1) (h3' : ¬ 3 ∣ p+1) (h19 : p ≠ 19) : 79 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 79, 5 ∣ x.val+1 → ¬ 3 ∣ x.val+1 → x.val.Prime → x.val = 19 := by
      decide +kernel
    exact h19 (check ⟨p,hh⟩ h h3' hp)
  have floor7 {p : ℕ} (hp : p.Prime) (h : 7 ∣ p+1) (h3' : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1)
      (h49 : ¬ 7 * 7 ∣ p+1) (h13 : p ≠ 13) : 181 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 181, 7 ∣ x.val+1 → ¬ 3 ∣ x.val+1 → ¬ 5 ∣ x.val+1 → ¬ 7 * 7 ∣ x.val+1 →
        x.val.Prime → x.val = 13 := by
      decide +kernel
    exact h13 (check ⟨p,hh⟩ h h3' h5 h49 hp)
  have floor13 {p : ℕ} (hp : p.Prime) (h : 13 ∣ p+1) : 103 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 103, 13 ∣ x.val+1 → ¬ x.val.Prime := by decide +kernel
    exact check ⟨p,hh⟩ h hp
  have floor17 {p : ℕ} (hp : p.Prime) (h : 17 ∣ p+1) (h67 : p ≠ 67) : 101 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 101, 17 ∣ x.val+1 → x.val.Prime → x.val = 67 := by decide +kernel
    exact h67 (check ⟨p,hh⟩ h hp)
  have floor67 {p : ℕ} (hp : p.Prime) (h : 67 ∣ p+1) : 401 ≤ p := by
    by_contra! hh
    have check : ∀ x : Fin 401, 67 ∣ x.val+1 → ¬ x.val.Prime := by decide +kernel
    exact check ⟨p,hh⟩ h hp
  -- 3 does not divide q + 1 for the suppliers of 5 and 7 (or they are R, which is huge)
  have three_free {q : ℕ} (hq : q ∈ P) (hqR : q ≠ R) (hs : 5 ∣ q+1 ∨ 7 ∣ q+1) : ¬ 3 ∣ q+1 := by
    refine no3 q hq ?_ ?_ ?_ hqR
    · rintro rfl
      omega
    · rintro rfl
      omega
    · rintro rfl
      omega
  have e3 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 3 = 1 := by simp [hG]
  have e5 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 5 = a5 := by simp [hG]
  have e7 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 7 = a7 := by simp [hG]
  have e13 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 13 = a13 := by simp [hG]
  have e17 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 17 = a17 := by simp [hG]
  have e19 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 19 = ((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)) := by
    simp [hG]
  have e31 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 31 = 64/61 := by simp [hG]
  have e67 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 67 = 51/50 := by simp [hG]
  have e127 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 127 = ((((127 : ℕ) : ℚ)+1)/(((127 : ℕ) : ℚ)-1)) := by
    simp [hG]
  have e11 (a5 a7 a13 a17 : ℚ) : G a5 a7 a13 a17 11 =
      (12/11)*(44/43)*((((5503 : ℕ) : ℚ)+1)/(((5503 : ℕ) : ℚ)-1)) := by simp [hG]
  have b17 : (18:ℚ)/17 ≤ 27/25 ∧ (27:ℚ)/25 ≤ 9/8 := by norm_num
  by_cases hu19 : u = 19
  · subst hu19
    by_cases hv13 : v = 13
    · exact ⟨rfl, hv13⟩
    exfalso
    have b5 : (6:ℚ)/5 ≤ (6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)) ∧
        (6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)) ≤ (3:ℚ)/2 := by norm_num
    have b7 : (8:ℚ)/7 ≤ (8/7)*((((181 : ℕ) : ℚ)+1)/(((181 : ℕ) : ℚ)-1)) ∧
        (8/7)*((((181 : ℕ) : ℚ)+1)/(((181 : ℕ) : ℚ)-1)) ≤ (4:ℚ)/3 := by norm_num
    have b13 : (14:ℚ)/13 ≤ ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) ∧
        ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) ≤ (7:ℚ)/6 := by norm_num
    have gb {p : ℕ} (hp : p.Prime) := G_bounds hG b5 b7 b13 b17 hp
    have gle {p f : ℕ} (hp : p ∈ P) (hf2 : 2 ≤ f) (hf : f ≤ p) :
        G ((6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1))) ((8/7)*((((181 : ℕ) : ℚ)+1)/(((181 : ℕ) : ℚ)-1)))
          ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) (27/25) p ≤ ((((f : ℕ) : ℚ)+1)/(((f : ℕ) : ℚ)-1)) :=
      (gb (hP p hp).1).2.1.trans (B_anti' hf2 hf)
    have bound := global_bound (G ((6/5)*((((19 : ℕ) : ℚ)+1)/(((19 : ℕ) : ℚ)-1)))
        ((8/7)*((((181 : ℕ) : ℚ)+1)/(((181 : ℕ) : ℚ)-1))) ((((13 : ℕ) : ℚ)+1)/(((13 : ℕ) : ℚ)-1)) (27/25))
      hP hm hR RP E
      (fun p hp => ⟨(gb (hP p hp).1).2.2 (fun h => h3 (h ▸ hp)),(gb (hP p hp).1).2.1⟩)
      (fun _ hp _ hc hd hne => G_step hG hP h3 h43 h5503 h61 E
        (by
          intro p hp hd
          have := unique 5 (by decide) (by decide) (by decide) p hp 19 hu hd du
          subst p
          exact le_of_eq (by simp [hG]))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp v hv hd dv
          subst p
          have v181 : 181 ≤ v := by
            by_cases hvR : v = R
            · omega
            refine floor7 (hP v hv).1 dv (three_free hv hvR (Or.inr dv)) ?_
              (nsq 7 (by decide) (by decide) (by decide) v hv) hv13
            intro h5
            exact huv (unique 5 (by decide) (by decide) (by decide) 19 hu v hv du h5)
          exact mul_le_mul_of_nonneg_left (gle hv (by decide) v181) (by norm_num))
        (fun h => (h rfl).elim)
        (by
          intro _ p hp hd
          by_cases h67 : p = 67
          · subst p
            rw [e67]
            norm_num
          · have := gle hp (by decide) (floor17 (hP p hp).1 hd h67)
            calc (18/17 : ℚ) * _ ≤ (18/17) * ((((101 : ℕ) : ℚ)+1)/(((101 : ℕ) : ℚ)-1)) :=
                  mul_le_mul_of_nonneg_left this (by norm_num)
              _ = 27/25 := by norm_num)
        (by
          intro p hp hd
          have := gle hp (by decide) (floor67 (hP p hp).1 hd)
          calc (68/67 : ℚ) * _ ≤ (68/67) * ((((401 : ℕ) : ℚ)+1)/(((401 : ℕ) : ℚ)-1)) :=
                mul_le_mul_of_nonneg_left this (by norm_num)
            _ = 51/50 := by norm_num)
        hp hc hd hne)
      (fun _ hp => ⟨(gb hp).1,(gb hp).2.1⟩) hZ
    rw [e3,e7,e31,e127,e5,e11,e17] at bound
    norm_num at bound
  · exfalso
    have b5 : (6:ℚ)/5 ≤ (6/5)*((((79 : ℕ) : ℚ)+1)/(((79 : ℕ) : ℚ)-1)) ∧
        (6/5)*((((79 : ℕ) : ℚ)+1)/(((79 : ℕ) : ℚ)-1)) ≤ (3:ℚ)/2 := by norm_num
    have b7 : (8:ℚ)/7 ≤ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ∧
        (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) ≤ (4:ℚ)/3 := by norm_num
    have b13 : (14:ℚ)/13 ≤ (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ∧
        (14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1)) ≤ (7:ℚ)/6 := by norm_num
    have gb {p : ℕ} (hp : p.Prime) := G_bounds hG b5 b7 b13 b17 hp
    have gle {p f : ℕ} (hp : p ∈ P) (hf2 : 2 ≤ f) (hf : f ≤ p) :
        G ((6/5)*((((79 : ℕ) : ℚ)+1)/(((79 : ℕ) : ℚ)-1))) ((8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))))
          ((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) (27/25) p ≤ ((((f : ℕ) : ℚ)+1)/(((f : ℕ) : ℚ)-1)) :=
      (gb (hP p hp).1).2.1.trans (B_anti' hf2 hf)
    have bound := global_bound (G ((6/5)*((((79 : ℕ) : ℚ)+1)/(((79 : ℕ) : ℚ)-1)))
        ((8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))))
        ((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) (27/25))
      hP hm hR RP E
      (fun p hp => ⟨(gb (hP p hp).1).2.2 (fun h => h3 (h ▸ hp)),(gb (hP p hp).1).2.1⟩)
      (fun _ hp _ hc hd hne => G_step hG hP h3 h43 h5503 h61 E
        (by
          intro p hp hd
          have := unique 5 (by decide) (by decide) (by decide) p hp u hu hd du
          subst p
          have u79 : 79 ≤ u := by
            by_cases huR : u = R
            · omega
            exact floor5 (hP u hu).1 du (three_free hu huR (Or.inl du)) hu19
          exact mul_le_mul_of_nonneg_left (gle hu (by decide) u79) (by norm_num))
        (by
          intro p hp hd
          have := unique 7 (by decide) (by decide) (by decide) p hp v hv hd dv
          subst p
          by_cases hv13 : v = 13
          · subst v
            exact le_of_eq (by simp [hG])
          · have v181 : 181 ≤ v := by
              by_cases hvR : v = R
              · omega
              refine floor7 (hP v hv).1 dv (three_free hv hvR (Or.inr dv)) ?_
                (nsq 7 (by decide) (by decide) (by decide) v hv) hv13
              intro h5
              exact huv (unique 5 (by decide) (by decide) (by decide) u hu v hv du h5)
            have := gle hv (by decide) v181
            calc (8/7 : ℚ) * _ ≤ (8/7) * ((((181 : ℕ) : ℚ)+1)/(((181 : ℕ) : ℚ)-1)) :=
                  mul_le_mul_of_nonneg_left this (by norm_num)
              _ ≤ (8/7)*((14/13)*((((103 : ℕ) : ℚ)+1)/(((103 : ℕ) : ℚ)-1))) := by norm_num)
        (by
          intro _ p hp hd
          exact mul_le_mul_of_nonneg_left (gle hp (by decide) (floor13 (hP p hp).1 hd)) (by norm_num))
        (by
          intro _ p hp hd
          by_cases h67 : p = 67
          · subst p
            rw [e67]
            norm_num
          · have := gle hp (by decide) (floor17 (hP p hp).1 hd h67)
            calc (18/17 : ℚ) * _ ≤ (18/17) * ((((101 : ℕ) : ℚ)+1)/(((101 : ℕ) : ℚ)-1)) :=
                  mul_le_mul_of_nonneg_left this (by norm_num)
              _ = 27/25 := by norm_num)
        (by
          intro p hp hd
          have := gle hp (by decide) (floor67 (hP p hp).1 hd)
          calc (68/67 : ℚ) * _ ≤ (68/67) * ((((401 : ℕ) : ℚ)+1)/(((401 : ℕ) : ℚ)-1)) :=
                mul_le_mul_of_nonneg_left this (by norm_num)
            _ = 51/50 := by norm_num)
        hp hc hd hne)
      (fun _ hp => ⟨(gb hp).1,(gb hp).2.1⟩) hZ
    rw [e3,e7,e31,e127,e5,e11,e17] at bound
    norm_num at bound

lemma abundance_lt {m : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (hS : S ⊆ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) = 2^(m+1)*3^5*∏ p ∈ P,p) :
    (244/243 : ℚ) * ∏ p ∈ S, (1 + 1/(p:ℚ)) < 2 := by
  have hpos : ∀ p ∈ P, (0:ℚ) < p := fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hE : ((2:ℚ)^m+1)*244*∏ p ∈ P, ((p:ℚ)+1) = 2*2^m*243*∏ p ∈ P, (p:ℚ) := by
    have h : (((2^m+1)*(1+3^5)*∏ p ∈ P,(p+1) : ℕ) : ℚ) = ((2^(m+1)*3^5*∏ p ∈ P,p : ℕ) : ℚ) := by
      rw [E]
    push_cast at h
    linear_combination h
  have hprodP : ∏ p ∈ P, (1 + 1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := (hpos p hp).ne'
    rw [add_div, div_self this]
  have hPpos : 0 < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos hpos
  have h2m : (0:ℚ) < 2^m := by positivity
  have key : (244 : ℚ) * ∏ p ∈ P, ((p:ℚ)+1) < 486 * ∏ p ∈ P, (p:ℚ) := by
    by_contra h
    push_neg at h
    have h' : 486 * (∏ p ∈ P, (p:ℚ)) * (2^m+1) ≤ 244 * (∏ p ∈ P, ((p:ℚ)+1)) * (2^m+1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith
  have hPlt : (244/243 : ℚ) * ∏ p ∈ P, (1 + 1/(p:ℚ)) < 2 := by
    rw [hprodP, mul_div_assoc', div_lt_iff₀ hPpos]
    linarith
  have hsub : ∏ p ∈ S, (1 + 1/(p:ℚ)) ≤ ∏ p ∈ P, (1 + 1/(p:ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS
      (fun i hi => by have := hpos i (hS hi); positivity)
      (fun i hi _ => by
        have := hpos i hi
        have : 0 ≤ 1/(i:ℚ) := by positivity
        linarith)
  calc (244/243 : ℚ) * ∏ p ∈ S, (1 + 1/(p:ℚ)) ≤ (244/243) * ∏ p ∈ P, (1 + 1/(p:ℚ)) :=
        mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ < 2 := hPlt

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 20 (max A B),?_⟩
  intro n R u v hall sup n17 _ hbudget
  have hall' := hall
  obtain ⟨hn,hiff,he,h33,h117,h367,known,sat,hR,hmod,hr,hseed⟩ := hall
  obtain ⟨hu,hv,huv,du,dv⟩ := sup
  by_cases hm0 : padicValNat 2 n < 20
  · omega
  have hm : 20 ≤ padicValNat 2 n := by omega
  have n0 : n≠0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr' hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr'
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hr')
    apply eq_one_of_pos_not_ge_two pos
    exact fun h => hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization n0).mpr h⟩)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by rw [he]; decide),n0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have heq : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [Finset.mem_erase,and_comm]
  rw [heq] at hp E
  have mem (p : ℕ) (hpp : p.Prime) (h2 : p≠2) (h3 : p≠3) :
      p ∈ (n.primeFactors.erase 2).erase 3 ↔ p ∣ n := by
    simp [Finset.mem_erase,h2,h3,Nat.mem_primeFactors,hpp,n0]
  have m43 := (mem 43 (by decide) (by decide) (by decide)).mpr (known 43 (by decide))
  have m61 := (mem 61 (by decide) (by decide) (by decide)).mpr (known 61 (by decide))
  have m5503 := (mem 5503 (by norm_num) (by decide) (by decide)).mpr (known 5503 (by decide))
  have m17 := (mem 17 (by decide) (by decide) (by decide)).mpr n17
  have no3 : 3 ∉ (n.primeFactors.erase 2).erase 3 := Finset.notMem_erase 3 _
  have hR' : 1000000 ≤ R := by omega
  obtain ⟨rfl,rfl⟩ := core hp hm hR' hR no3 m43 m5503 m61 m17 E hu hv huv du dv hbudget
  have d19 := (mem 19 (by decide) (by decide) (by decide)).mp hu
  have d13 := (mem 13 (by decide) (by decide) (by decide)).mp hv
  by_cases n37 : 37 ∣ n
  · have m37 := (mem 37 (by decide) (by decide) (by decide)).mpr n37
    have small : ∀ p, p.Prime → p ≤ 172 → p ∣ n →
        p ∈ ({2,3,5,7,11,13,17,19,31,37,43,61} : Finset ℕ) := by
      intro p pp p172 pd
      by_contra hns
      have hns' : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31 ∨
          p = 37 ∨ p = 43 ∨ p = 61) := by
        intro h
        apply hns
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact h
      have mp := (mem p pp (by omega) (by omega)).mpr pd
      have m5 := (mem 5 (by decide) (by decide) (by decide)).mpr (known 5 (by decide))
      have m7 := (mem 7 (by decide) (by decide) (by decide)).mpr (known 7 (by decide))
      have m11 := (mem 11 (by decide) (by decide) (by decide)).mpr (known 11 (by decide))
      have m31 := (mem 31 (by decide) (by decide) (by decide)).mpr (known 31 (by decide))
      have hS : insert p ({5,7,11,13,17,19,31,37,43,61,5503} : Finset ℕ) ⊆
          (n.primeFactors.erase 2).erase 3 := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact mp
        · exact m5
        · exact m7
        · exact m11
        · exact hv
        · exact m17
        · exact hu
        · exact m31
        · exact m37
        · exact m43
        · exact m61
        · exact m5503
      have hlt := abundance_lt hp hS E
      have hpS : p ∉ ({5,7,11,13,17,19,31,37,43,61,5503} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [Finset.prod_insert hpS] at hlt
      have hS0 : ∏ q ∈ ({5,7,11,13,17,19,31,37,43,61,5503} : Finset ℕ), (1 + 1/(q:ℚ)) =
          5435817984/2744879891 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_singleton]
        norm_num
      rw [hS0] at hlt
      have hp0 : (0:ℚ) < p := by exact_mod_cast pp.pos
      have hp172 : (p:ℚ) ≤ 172 := by exact_mod_cast p172
      have hinv : 1/(172:ℚ) ≤ 1/(p:ℚ) := one_div_le_one_div_of_le hp0 hp172
      have hp1 : (173/172 : ℚ) ≤ 1 + 1/(p:ℚ) := by linarith
      have : (2:ℚ) ≤ 244/243 * ((173/172) * (5435817984/2744879891)) := by norm_num
      linarith
    have hh := hA n R hall' d13 n17 d19 n37 small hbudget
    omega
  · have hh := hB n R hall' d13 n17 d19 n37 hbudget
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H1_R1
