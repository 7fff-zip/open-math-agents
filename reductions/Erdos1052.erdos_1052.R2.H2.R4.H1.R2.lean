import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-!
Expand each odd prime p by factoring p+1, recording p at the time
of expansion. The odd valuations of T x count the recorded labels and
the valuation at two counts terminal twos. Keep one copy of each odd
label in s and collect the extra copies in d. Their product divides B.
The successor factors from s multiply to its ordinary divisor sum.

For x = 2^(2^k)+1 the majorant test bounds the terminal power of two
between 2^(2^k) and 4 * f c times that power. Thus its quotient by
2^(2^k) takes only finitely many values. Together with d these values
determine the two coefficients in the divisor sum equation.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2

def H1 : Prop :=
  ∀ T : ℕ →* ℕ, T 2 = 2 → (∀ n, n ≠ 0 → T n ≠ 0) →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ x B : ℕ, x ≠ 0 → B ≠ 0 →
      (∀ p, Nat.Prime p → p ≠ 2 →
        (T x).factorization p ≤ 1 + B.factorization p) →
      ∃ d s : ℕ, d ∣ B ∧ Odd d ∧ Odd s ∧ Squarefree s ∧
        x * (∏ p ∈ d.primeFactors, (1+p)^d.factorization p) *
            (∑ j ∈ s.divisors, j) =
          2^((T x).factorization 2) * d * s

-- For fixed coefficients this is a question solely about divisor sums
-- on odd squarefree integers and the Fermat numbers.
def H2 : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B →
    {k : ℕ | ∃ s : ℕ, Odd s ∧ Squarefree s ∧
      B * (2^(2^k : ℕ)+1) * (∑ j ∈ s.divisors, j) =
        A * 2^(2^k : ℕ) * s}.Finite

-- Recursive construction and valuation tests from the first reduction.
lemma half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1+p = 2*((1+p)/2) := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

lemma forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1+p)/2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t,ha]
      by_cases hb : b = 0
      · simp [t,hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T,htwo,?_,?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t,hn]
  · intro p hp h
    have hh : (1+p)/2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1+p)/2))
    simp only [t,if_neg hh]
    exact Nat.mul_assoc p 2 _

lemma valuation_test (T : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → T n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (T n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (T n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g,ha]
    by_cases hb : b = 0
    · simp [g,hb]
    simp [g,ha,hb,mul_ne_zero ha hb, Nat.factorization_mul (hnz _ ha) (hnz _ hb),pow_add]
  · intro n hn
    exact if_neg hn

lemma dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1+p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1+n)/2) (by omega)
      omega
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d*(n/d) := he.symm
           _ ≤ f d * f (n/d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H1 := by
  intro hcollect hfinite c hc _
  obtain ⟨T, h2, hnz, hstep⟩ := forest_exists
  obtain ⟨f,hf⟩ := valuation_test T hnz 2
  have hf2 : f 2 = 2 := by simp [hf, h2,Nat.prime_two.factorization_self]
  have hfac (p r : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) :
      (T p).factorization r = p.factorization r + (T (1+p)).factorization r := by
    rw [hstep p hp h,Nat.factorization_mul hp.ne_zero (hnz _ (by omega)), Finsupp.add_apply]
  have hfs (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) : f p = f (1+p) := by
    rw [hf _ hp.ne_zero,hf _ (by omega),hfac p 2 hp h]
    simp [hp.factorization, show p ≠ 2 by omega]
  let weight (d : ℕ) := ∏ p ∈ d.primeFactors, (1+p)^d.factorization p
  have hwpos (d : ℕ) : 0 < weight d :=
    Finset.prod_pos fun p _ => pow_pos (by omega) _
  let C := 4 * f c
  have hfamily := (T c).divisors.finite_toSet.biUnion fun d hd =>
    (Finset.Icc 1 C).finite_toSet.biUnion fun a ha =>
      hfinite (a*d) (weight d)
        (Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Nat.pos_of_mem_divisors hd)) (hwpos d)
  apply hfamily.subset
  intro k hk
  let x : ℕ := 2^(2^k : ℕ)+1
  have hx : x ≠ 0 := by dsimp [x]; positivity
  obtain ⟨ht,hm⟩ := hk
  have hm' (r : ℕ) (hr : Nat.Prime r) (hr2 : r ≠ 2) :
      (T x).factorization r ≤ 1 + (T c).factorization r := by
    obtain ⟨g,hg⟩ := valuation_test T hnz r
    have hg2 : g 2 = 1 := by
      simp [hg,h2,Nat.prime_two.factorization,Ne.symm hr2]
    have hgs (p : ℕ) (hp : Nat.Prime p) (h : 3 ≤ p) :
        g p ≤ (if p = r then 2 else 1) * g (1+p) := by
      rw [hg _ hp.ne_zero,hg _ (by omega),hfac p r hp h,pow_add]
      by_cases he : p = r
      · subst r; simp [hp.factorization_self]
      · simp [hp.factorization,he]
    have hb := hm r g hg2 (fun n h => by rw [hg _ h.ne']; positivity) hgs
    change g x ≤ 2 * g c at hb
    rw [hg x hx,hg c hc.pos.ne', ← pow_succ'] at hb
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Nat.add_comm] using hb)
  obtain ⟨d,s,hd,_,hs,hfree,he⟩ :=
    hcollect T h2 hnz hstep x (T c) hx (hnz c hc.pos.ne') hm'
  let t := (T x).factorization 2
  have hfval : f x = 2^t := hf x hx
  have hdom := dominates f hf2 hfs x
  have hbound : f x ≤ 2 * f c * x :=
    ht f hf2 (dominates f hf2 hfs) (fun p hp h => (hfs p hp h).le)
  have hpow : (2:ℕ)^(2^k : ℕ) ≤ 2^t := by
    rw [← hfval]
    exact (Nat.le_succ _).trans hdom
  have hidx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  let a := 2^(t-2^k : ℕ)
  have hsplit : 2^t = a * 2^(2^k : ℕ) := by
    change 2^t = 2^(t-2^k : ℕ) * 2^(2^k : ℕ)
    rw [← pow_add, Nat.sub_add_cancel hidx]
  have hapos : 0 < a := by dsimp [a]; positivity
  have hbase : 0 < (2:ℕ)^(2^k : ℕ) := by positivity
  have hsmall : a ≤ C := by
    apply Nat.le_of_mul_le_mul_right (c := (2:ℕ)^(2^k : ℕ)) _ hbase
    calc a * 2^(2^k : ℕ) = f x := hsplit.symm.trans hfval.symm
         _ ≤ 2 * f c * x := hbound
         _ ≤ 2 * f c * (2 * 2^(2^k : ℕ)) := Nat.mul_le_mul_left _ (by dsimp [x]; omega)
         _ = C * 2^(2^k : ℕ) := by dsimp [C]; ring
  refine Set.mem_biUnion (x := d) (Nat.mem_divisors.mpr ⟨hd,hnz c hc.pos.ne'⟩)
    (Set.mem_biUnion (x := a) (Finset.mem_Icc.mpr ⟨hapos,hsmall⟩) ⟨s,hs,hfree,?_⟩)
  change weight d * x * _ = (a*d) * 2^(2^k : ℕ) * s
  change x * weight d * _ = 2^t * d * s at he
  rw [hsplit] at he
  simpa only [mul_comm, mul_left_comm, mul_assoc] using he

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2
