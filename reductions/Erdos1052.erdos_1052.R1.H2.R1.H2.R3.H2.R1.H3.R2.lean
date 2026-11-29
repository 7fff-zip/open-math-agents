import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Successor chains among small simple primes

Put a = v₂(n). Among the odd primes of multiplicity one up to a+1, an edge
from q to p means q < p and q divides p+1. A vertex q has at most one
possible larger neighbour because q² does not divide 2n. Thus a bound on
the number of starts and a bound on chain length control the whole set.
Chebyshev's estimate handles larger simple primes. The given lower bound
on repeated primes in terms of their count permits a separate square-tail
estimate. The omitted binary factor makes the gap at 1/2 strict. The admissibility product forces each repeated
prime to be at least 2100. Successor collisions exclude all odd multiples
of 4, 8, 32, 48, 112, and 192 before the two estimates are applied.

Credit: @Pixelstorm44. The bounded-product gap and prime-counting estimates
are adapted from the earlier prefix argument for Erdős 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R2

private theorem wt_nonneg (z : ℕ) : 0 ≤ ((z:ℚ)/((z:ℚ)+1)) := by positivity

private theorem wt_le (z : ℕ) : ((z:ℚ)/((z:ℚ)+1)) ≤ 1 := by
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem wt_lt (z : ℕ) : ((z:ℚ)/((z:ℚ)+1)) < 1 := by
  exact (div_lt_one (by positivity)).mpr (by linarith)

-- U and V are the numerator and denominator of the partial product.
private theorem tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]


private lemma product_loss (P : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∏ p ∈ P, ((f p:ℚ)/((f p:ℚ)+1)) ≤ ∑ p ∈ P, (1/((f p:ℚ)+1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp,Finset.sum_insert hp]
    have U : ∏ q ∈ P, ((f q:ℚ)/((f q:ℚ)+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
    have one : 1-((f p:ℚ)/((f p:ℚ)+1)) = 1/((f p:ℚ)+1) := by
      field_simp
      ring
    nlinarith only [ih,one,mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr (wt_le (f p)))]

private lemma sum_cut (P : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) (xp : 0<x)
    (hx : ∀ p ∈ P, x ≤ f p + 1) :
    ∑ p ∈ P, (1/((f p:ℚ)+1)) ≤ (P.card:ℚ)/x := by
  calc
    _ ≤ ∑ _ ∈ P, (1/(x:ℚ)) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast xp) (by exact_mod_cast hx p hp)
    _ = _ := by simp [div_eq_mul_inv]

/-- Removing one class of primes adds the bounds for the two remaining sums. -/
private lemma split_sum (P A : Finset ℕ) (s : A ⊆ P) (g : ℕ → ℚ) {a b : ℚ}
    (hA : ∑ p ∈ A, g p ≤ a) (hB : ∑ p ∈ P \ A, g p ≤ b) :
    ∑ p ∈ P, g p ≤ a+b := by
  linarith only [Finset.sum_sdiff s (f := g),hA,hB]

private lemma count_cut (P : Finset ℕ) (f : ℕ → ℕ) {k D : ℕ} (dp : 0<D) (kp : 0<k)
    (size : P.card ≤ k) (lo : ∀ p ∈ P, D*k ≤ f p+1) :
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  have h := sum_cut P f (D*k) (Nat.mul_pos dp kp) lo
  apply h.trans
  rw [Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast dp)).mpr
  have v := Nat.mul_le_mul_right D size
  exact_mod_cast (by simpa [mul_comm] using v : P.card*D ≤ 1*(D*k))

/-- Distinct repeated bases beyond D cost at most 1/D, irrespective of their number. -/
private lemma square_sum (P : Finset ℕ) (f : ℕ → ℕ) :
    ∀ D : ℕ, 0 < D → (∀ p ∈ P, D < p ∧ p^2 ≤ f p) →
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  intro D dp cond
  by_cases ne : P.Nonempty
  · let p := P.min' ne
    have mem : p ∈ P := P.min'_mem ne
    obtain ⟨lo,sq⟩ := cond p mem
    have tail := ih (P.erase p) (Finset.erase_ssubset mem) p (by omega) (by
      intro r hr
      obtain ⟨neq,rm⟩ := Finset.mem_erase.mp hr
      have le := P.min'_le r rm
      exact ⟨lt_of_le_of_ne le (Ne.symm neq),(cond r rm).2⟩)
    rw [← Finset.add_sum_erase P _ mem]
    have s : (p:ℚ)^2 ≤ f p := by exact_mod_cast sq
    have d : (D:ℚ)+1 ≤ p := by exact_mod_cast lo
    have pp : (0:ℚ)<p := by exact_mod_cast dp.trans lo
    have dd : (0:ℚ)<D := by exact_mod_cast dp
    have part : 1/((f p:ℚ)+1) + 1/(p:ℚ) ≤ 1/(D:ℚ) := by
      apply le_trans (b := 1/((p:ℚ)^2+1) + 1/p)
      · exact add_le_add_left (one_div_le_one_div_of_le (by positivity) (add_le_add_left s 1)) _
      · field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ (p:ℚ)^2+p+1 by positivity),pp.le]
    linarith only [part,tail]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]



private theorem head_gap (k : ℕ) : ∃ δ : ℚ, 0 < δ ∧
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (1/2 : ℚ) < ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) →
    1/2 + δ ≤ ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) := by
  obtain ⟨C,hC⟩ := separation k 2
  refine ⟨1/(2*((C:ℚ)+1)),by positivity,?_⟩
  intro s f hk
  let u := ∏ p ∈ s, (f p + 1)
  let v := ∏ p ∈ s, f p
  have up : 0 < u := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have uq : (0:ℚ) < u := by exact_mod_cast up
  have eq : (∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1))) = (v:ℚ)/u := by
    simp [u,v,Finset.prod_div_distrib]
  rw [eq]
  intro gt
  have gt' := (lt_div_iff₀ uq).mp gt
  have h : u < 2*v := by exact_mod_cast (show (u:ℚ) < 2*v by linarith)
  have sep := hC s f 1 2 hk (by decide) (by decide) (by simpa [u,v] using h)
  change u ≤ C*(2*v-1*u) at sep
  simp only [one_mul] at sep
  have qsep : (u:ℚ) ≤ (C:ℚ)*(2*(v:ℚ)-u) := by
    have q := (Nat.cast_le (α:=ℚ)).mpr sep
    simpa only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_ofNat] using q
  have hCpos : (0:ℚ) < (C:ℚ)+1 := by positivity
  rw [le_div_iff₀ uq]
  field_simp
  nlinarith only [qsep,gt']

/-- Splitting at D*m, the contribution from m < p ≤ D*m is bounded by
π(D*m)/m, and the remaining primes contribute at most 1/D. -/
private theorem prime_density (D : ℕ) (dp : 0 < D) : ∃ M : ℕ, ∀ m ≥ M,
    D * Nat.primeCounting (D*m) ≤ m := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  obtain ⟨M,hM⟩ := exists_nat_gt (max X (Real.exp ((Real.log 4 + 1)*(D:ℝ)^2)))
  refine ⟨M,fun m hm => ?_⟩
  let t := D*m
  have mt : m ≤ t := by simpa [t] using Nat.mul_le_mul_right m dp
  have mt' : (M:ℝ) ≤ t := by exact_mod_cast hm.trans mt
  have hx : X ≤ (t:ℝ) := (le_max_left ..).trans (hM.le.trans mt')
  have he : Real.exp ((Real.log 4 + 1)*(D:ℝ)^2) < t :=
    (le_max_right ..).trans_lt (hM.trans_le mt')
  have tp : (0:ℝ) < t := (Real.exp_pos _).trans he
  have hl := (Real.lt_log_iff_exp_lt tp).mpr he
  have logpos : 0 < Real.log (t:ℝ) := by
    have : 0 ≤ (Real.log 4 + 1)*(D:ℝ)^2 := by positivity
    linarith
  have count := hX (t:ℝ) hx
  rw [Nat.floor_natCast] at count
  have bound := (le_div_iff₀ logpos).mp count
  have tm : (t:ℝ) = (D:ℝ)*m := by simp [t]
  have dm : (0:ℝ) < D := by exact_mod_cast dp
  have res : (D:ℝ)*(Nat.primeCounting t:ℝ) ≤ m := by
    apply le_of_mul_le_mul_right (a:=Real.log (t:ℝ)) _ logpos
    nlinarith only [mul_le_mul_of_nonneg_left bound dm.le,
      mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg m),tm,
      show (Real.log 4+1)*(D:ℝ)*t = (Real.log 4+1)*(D:ℝ)^2*m by rw [tm]; ring]
  exact_mod_cast res

private theorem far_sum {P : Finset ℕ} {m D : ℕ} (dp : 0<D)
    (sz : P.card ≤ m) (pr : ∀ p ∈ P, p.Prime)
    (hd : D * Nat.primeCounting (D*m) ≤ m) :
    ∑ p ∈ P.filter (m < ·), 1/((p:ℚ)+1) ≤ 1/(D:ℚ)+1/D := by
  let F := P.filter (m < ·)
  let L := F.filter (· ≤ D*m)
  apply split_sum F L (Finset.filter_subset _ _) (fun p => 1/((p:ℚ)+1))
  · let k := Nat.primeCounting (D*m)
    by_cases kz : k=0
    · have sub : L ⊆ Nat.primesLE (D*m) := fun p h => Nat.mem_primesLE.mpr
          ⟨(Finset.mem_filter.mp h).2,pr p (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1⟩
      have z := Finset.card_le_card sub
      rw [Nat.primesLE_card_eq_primeCounting] at z
      change L.card ≤ k at z
      simp [Finset.card_eq_zero.mp (by omega : L.card = 0)]
    · apply count_cut L id dp (Nat.pos_of_ne_zero kz)
      · have sub : L ⊆ Nat.primesLE (D*m) := fun p h => Nat.mem_primesLE.mpr
            ⟨(Finset.mem_filter.mp h).2,pr p (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1⟩
        simpa [k] using Finset.card_le_card sub
      · intro p hp
        exact hd.trans (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; dsimp; omega)
  · by_cases mz : m=0
    · have : P=∅ := Finset.card_eq_zero.mp (by omega)
      simp [F,L,this]
    · apply count_cut _ id dp (Nat.pos_of_ne_zero mz)
      · exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).trans sz
      · intro p hp
        obtain ⟨pf,pl⟩ := Finset.mem_sdiff.mp hp
        have : D*m < p := lt_of_not_ge fun le => pl (Finset.mem_filter.mpr ⟨pf,le⟩)
        dsimp; omega

private theorem all_weights {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1))) = 1/2 := by
  open OMA.R_Erdos1052_erdos_1052_R1 in
    have prod := prod_eq_two_mul hn
    have num := prod_primeFactors_pow_self hn.2.ne'
    have denom : (∏ p ∈ n.primeFactors, (((p^n.factorization p:ℕ):ℚ)+1)) = 2*(n:ℚ) := by
      exact_mod_cast (by simpa only [Nat.add_comm 1] using prod :
        (∏ p ∈ n.primeFactors, (p^n.factorization p+1)) = 2*n)
    simp only [Finset.prod_div_distrib,denom,← Nat.cast_prod,num]
    have pos : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp

private theorem one_predecessor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {B : Finset ℕ} (simple : ∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    {q p t : ℕ} (hq : q ∈ B) (hp : p ∈ B) (ht : t ∈ B)
    (dp : q ∣ p+1) (dt : q ∣ t+1) : p = t := by
  by_contra ne
  have sub : ({p,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (simple _ hp).1
    · exact (simple _ ht).1
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) sub
  rw [Finset.prod_pair ne, (simple _ hp).2.2, (simple _ ht).2.2, pow_one, pow_one,
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at div
  have d2 : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [add_comm] using dp : q ∣ 1+p)
      (by simpa [add_comm] using dt : q ∣ 1+t)).trans div
  have pr := Nat.prime_of_mem_primeFactors (simple _ hq).1
  have cop := (Nat.coprime_primes pr Nat.prime_two).mpr (simple _ hq).2.1
  have v := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left d2)
  rw [(simple _ hq).2.2] at v
  omega

/-- Six families of exponents disappear before either chain estimate is needed. -/
private theorem seed_sieve {n a : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (seed : 2^a+1 ∣ n) :
    ∀ d ∈ ({4,8,32,48,112,192} : Finset ℕ), ∀ j : ℕ, a ≠ d*(2*j+1) := by
  classical
  let ratio (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-2-S.card)
  have lower (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := by
    have pos (q : ℕ) (hq : q ∈ S) : 0 < (q:ℚ)-2-S.card := by
      have h : (S.card:ℚ)+3 ≤ q := by exact_mod_cast (size q hq).2
      linarith
    have other : 1 ≤ ∏ q ∈ S.erase z, ratio q := by
      calc
        (1:ℚ) = ∏ _ ∈ S.erase z, (1:ℚ) := by simp
        _ ≤ _ := Finset.prod_le_prod (by intros; norm_num) (fun q hq => by
          apply (le_div_iff₀ (pos q (Finset.mem_of_mem_erase hq))).mpr
          have : (0:ℚ) ≤ S.card := by positivity
          linarith)
    have hz0 : 0 ≤ ratio z := div_nonneg (by positivity) (pos z hz).le
    have h := (le_mul_of_one_le_right hz0 other).trans
      ((Finset.mul_prod_erase S ratio hz).le.trans prod)
    have num := (div_le_iff₀ (pos z hz)).mp h
    have one : (1:ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr (⟨z,hz⟩ : S.Nonempty)
    exact_mod_cast (show (2100:ℚ) ≤ z by linarith)
  let B := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have info : ∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    fun _ hp => Finset.mem_filter.mp hp
  have noSq (p : ℕ) (pr : p.Prime) (odd : p ≠ 2) (small : p < 2100) : ¬p^2 ∣ n :=
    fun dvd => small.not_ge (lower p ((hS p).mpr ⟨pr,odd,dvd⟩))
  have simple (p : ℕ) (pr : p.Prime) (odd : p ≠ 2) (small : p < 2100) (dvd : p ∣ n) : p ∈ B := by
    have lo := pr.factorization_pos_of_dvd hn.2.ne' dvd
    have hi := noSq p pr odd small
    rw [pr.pow_dvd_iff_le_factorization hn.2.ne'] at hi
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dvd,hn.2.ne'⟩,odd,by omega⟩
  have shift {p : ℕ} (hp : p ∈ B) : p+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [(info p hp).2.2,pow_one,add_comm p 1] using
      Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) (info p hp).1
  have force {p q : ℕ} (hp : p ∈ B) (pr : q.Prime) (odd : q ≠ 2)
      (small : q < 2100) (dv : q ∣ p+1) : q ∈ B :=
    simple q pr odd small (((Nat.coprime_primes pr Nat.prime_two).mpr odd).dvd_of_dvd_mul_left
      (dv.trans (shift hp)))
  have bad {p q : ℕ} (hp : p ∈ B) (pr : q.Prime) (odd : q ≠ 2)
      (small : q < 2100) (dv : q^2 ∣ p+1) : False :=
    noSq q pr odd small ((((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2).dvd_of_dvd_mul_left
      (dv.trans (shift hp)))
  intro d hd j eqn
  have odd : Odd (2*j+1) := ⟨j,rfl⟩
  have lift : 2^d+1 ∣ n := by
    apply dvd_trans _ seed
    rw [eqn,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1
  have start (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) (small : p < 2100)
      (dv : p ∣ 2^d+1) : p ∈ B := simple p pr ne small (dv.trans lift)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := start 17 (by norm_num) (by decide) (by decide) (by decide)
    exact bad (q:=3) h (by decide) (by decide) (by decide) (by decide)
  · have h := start 257 (by norm_num) (by decide) (by decide) (by decide)
    have h43 := force (q:=43) h (by decide) (by decide) (by decide) (by decide)
    have h11 := force (q:=11) h43 (by decide) (by decide) (by decide) (by decide)
    have h3 := force (q:=3) h (by decide) (by decide) (by decide) (by decide)
    exact (by decide : 257 ≠ 11) (one_predecessor hn info h3 h h11 (by decide) (by decide))
  · have h := start 641 (by norm_num) (by decide) (by decide) (by decide)
    have h107 := force (q:=107) h (by decide) (by decide) (by decide) (by decide)
    exact bad (q:=3) h107 (by decide) (by decide) (by decide) (by decide)
  · have h := start 193 (by norm_num) (by decide) (by decide) (by decide)
    have h97 := force (q:=97) h (by decide) (by decide) (by decide) (by decide)
    exact bad (q:=7) h97 (by decide) (by decide) (by decide) (by decide)
  · have h := start 449 (by norm_num) (by decide) (by decide) (by decide)
    exact bad (q:=3) h (by decide) (by decide) (by decide) (by decide)
  · have h := start 769 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := force (q:=5) h (by decide) (by decide) (by decide) (by decide)
    have h11 := force (q:=11) h (by decide) (by decide) (by decide) (by decide)
    have h3 := force (q:=3) h5 (by decide) (by decide) (by decide) (by decide)
    exact (by decide : 5 ≠ 11) (one_predecessor hn info h3 h5 h11 (by decide) (by decide))

private theorem chain_cover {B : Finset ℕ} {K L : ℕ}
    (unique : ∀ q ∈ B, ∀ p ∈ B, ∀ t ∈ B, q ∣ p+1 → q ∣ t+1 → p=t)
    (roots : (B.filter (fun p => ∀ q ∈ B, q < p → ¬ q ∣ p+1)).card ≤ K)
    (lengthBound : ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ B) →
      (∀ i < k, f i < f (i+1) ∧ f i ∣ f (i+1)+1) → k ≤ L) :
    B.card ≤ K*(L+1) := by
  classical
  let R := B.filter (fun p => ∀ q ∈ B, q < p → ¬ q ∣ p+1)
  let up (q : ℕ) := if h : ∃ p ∈ B, q ∣ p+1 then h.choose else 0
  have step {q p : ℕ} (hq : q ∈ B) (hp : p ∈ B) (hd : q ∣ p+1) : up q = p := by
    have existsParent : ∃ t ∈ B, q ∣ t+1 := ⟨p,hp,hd⟩
    dsimp only [up]
    rw [dif_pos existsParent]
    exact unique q hq _ existsParent.choose_spec.1 p hp existsParent.choose_spec.2 hd
  have cover (p : ℕ) : p ∈ B → ∃ r ∈ R, ∃ k : ℕ, up^[k] r = p ∧
      (∀ i ≤ k, up^[i] r ∈ B) ∧
      ∀ i < k, up^[i] r < up^[i+1] r ∧ up^[i] r ∣ up^[i+1] r + 1 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases endpt : ∀ q ∈ B, q < p → ¬ q ∣ p+1
      · exact ⟨p,Finset.mem_filter.mpr ⟨hp,endpt⟩,0,rfl,by simpa,by simp⟩
      push Not at endpt
      obtain ⟨q,hq,lt,hd⟩ := endpt
      obtain ⟨r,hr,k,last,mem,edges⟩ := ih q lt hq
      have next : up^[k+1] r = p := by rw [Function.iterate_succ_apply',last,step hq hp hd]
      refine ⟨r,hr,k+1,next,?_,?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact mem i (by omega)
        · simpa only [next] using hp
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact edges i hi
        · simpa only [last,next] using And.intro lt hd
  let X := R ×ˢ Finset.range (L+1)
  have subset : B ⊆ X.image (fun x : ℕ × ℕ => up^[x.2] x.1) := by
    intro p hp
    obtain ⟨r,hr,k,last,mem,edges⟩ := cover p hp
    have h := lengthBound (fun i => up^[i] r) k mem edges
    exact Finset.mem_image.mpr ⟨(r,k),Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr (by omega)⟩,last⟩
  have count := (Finset.card_le_card subset).trans Finset.card_image_le
  exact count.trans (by simpa [X] using Nat.mul_le_mul_right (L+1) roots)

/-- If no more than k odd blocks are retained, omitting the binary block,
simple primes above a+1, and repeated primes above D is impossible for large a. -/
private theorem bounded_head (k : ℕ) : ∃ D A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S T : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    T ⊆ S → (∀ p ∈ T, D < p) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    P.card ≤ padicValNat 2 n + 1 →
    (P.filter (· ≤ padicValNat 2 n + 1)).card + (S \ T).card ≤ k →
    padicValNat 2 n ≤ A := by
  classical
  obtain ⟨δ,δpos,gap⟩ := head_gap k
  obtain ⟨D,hD⟩ := exists_nat_gt (4/δ)
  have dp : 0 < D := by exact_mod_cast ((by positivity : (0:ℚ)<4/δ).trans hD)
  obtain ⟨M,hM⟩ := prime_density D dp
  refine ⟨D,max D M,?_⟩
  intro n hn ha S T hS ts large P hpc hc
  let a := padicValNat 2 n
  let m := a+1
  let F := P.filter (m < ·)
  let tail := insert 2 (T ∪ F)
  let kept := n.primeFactors \ tail
  let f := fun p : ℕ => p ^ n.factorization p
  let w := fun p : ℕ => (f p:ℚ)/((f p:ℚ)+1)
  let g := fun p : ℕ => 1/((f p:ℚ)+1)
  have pInfo {p : ℕ} (h : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    Finset.mem_filter.mp h
  have nz := hn.2.ne'
  have rep {p : ℕ} (h : p ∈ S) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    obtain ⟨pr,odd,sq⟩ := (hS p).mp h
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans sq,nz⟩,
      odd,(pr.pow_dvd_iff_le_factorization nz).mp sq⟩
  have e2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization nz).mpr (by dsimp [a] at e2; omega),nz⟩
  have tails : tail ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact two
    rcases Finset.mem_union.mp h with ht | hf
    · exact (rep (ts ht)).1
    · exact (pInfo (Finset.mem_filter.mp hf).1).1
  have ks : kept ⊆ P.filter (· ≤ m) ∪ (S \ T) := by
    intro p hp
    obtain ⟨pf,out⟩ := Finset.mem_sdiff.mp hp
    have hp2 : p ≠ 2 := fun h => out (Finset.mem_insert.mpr (Or.inl h))
    by_cases ex : n.factorization p = 1
    · have pm : p ∈ P := Finset.mem_filter.mpr ⟨pf,hp2,ex⟩
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨pm,le_of_not_gt fun h => out (Finset.mem_insert_of_mem
        (Finset.mem_union_right T (Finset.mem_filter.mpr ⟨pm,h⟩)))⟩
    · obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
      have pos := pr.factorization_pos_of_dvd nz dv
      have ps := (hS p).mpr ⟨pr,hp2,(pr.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ps,fun h => out
        (Finset.mem_insert_of_mem (Finset.mem_union_left F h))⟩)
  have size := ((Finset.card_le_card ks).trans (Finset.card_union_le ..)).trans hc
  by_contra! big
  change max D M < a at big
  have Da : D ≤ a := (le_max_left ..).trans big.le
  have dens := hM m ((le_max_right ..).trans (big.le.trans (Nat.le_succ a)))
  have fs := far_sum dp hpc (fun p hp => Nat.prime_of_mem_primeFactors (pInfo hp).1) dens
  have fs' : ∑ p ∈ F, g p ≤ 1/(D:ℚ)+1/D := by
    have eq : ∑ p ∈ F, g p = ∑ p ∈ F, 1/((p:ℚ)+1) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [g,f,(pInfo (Finset.mem_filter.mp hp).1).2.2,pow_one]
    exact eq.le.trans fs
  have rs := square_sum T f D dp (fun p hp => ⟨large p hp,
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (rep (ts hp)).1).pos (rep (ts hp)).2.2⟩)
  have bs : g 2 ≤ 1/(D:ℚ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast dp)
    dsimp [f]
    rw [e2]
    exact_mod_cast (Da.trans ((Nat.lt_two_pow_self (n:=a)).le.trans (Nat.le_succ _)))
  have tj : Disjoint T F := Finset.disjoint_left.mpr fun p ht hf => by
    have h := (rep (ts ht)).2.2
    have j := (pInfo (Finset.mem_filter.mp hf).1).2.2
    omega
  have t2 : 2 ∉ T ∪ F := by
    intro h
    rcases Finset.mem_union.mp h with ht | hf
    · exact (rep (ts ht)).2.1 rfl
    · exact (pInfo (Finset.mem_filter.mp hf).1).2.1 rfl
  have loss := product_loss tail f
  change 1 - ∏ p ∈ tail, w p ≤ ∑ p ∈ insert 2 (T ∪ F), g p at loss
  rw [Finset.sum_insert t2,Finset.sum_union tj] at loss
  change ∑ p ∈ T, g p ≤ _ at rs
  have wpos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < w p := by
    have fp : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    dsimp [w]
    positivity
  let h := ∏ p ∈ kept, w p
  let t := ∏ p ∈ tail, w p
  have bal : h*t = 1/2 := by
    dsimp only [h,t,kept]
    rw [Finset.prod_sdiff tails]
    exact all_weights hn
  have pos : 0 < h := Finset.prod_pos fun p hp => wpos (Finset.mem_sdiff.mp hp).1
  have le : h ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
  have lt : t < 1 := by
    simpa [t] using Finset.prod_lt_prod_of_nonempty (fun p hp => wpos (tails hp))
      (fun p (_ : p ∈ tail) => wt_lt (f p)) (Finset.insert_nonempty 2 (T ∪ F))
  have lower := gap kept f size (show 1/2 < h by
    rw [← bal]; exact (mul_lt_mul_of_pos_left lt pos).trans_eq (mul_one h))
  change 1/2 + δ ≤ h at lower
  change 1-t ≤ _ at loss
  have err : 4/(D:ℚ) < δ := by
    apply (div_lt_iff₀ (by exact_mod_cast dp)).mpr
    linarith only [(div_lt_iff₀ δpos).mp hD]
  have scale : (4:ℚ)/D = 1/D+1/D+1/D+1/D := by ring
  nlinarith only [bal,lower,loss,rs,fs',bs,err,scale,
    mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr lt.le)]

/-- Bound the number of small simple primes with no smaller simple divisor of their successor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ d ∈ ({4,8,32,48,112,192} : Finset ℕ), ∀ j : ℕ, padicValNat 2 n ≠ d*(2*j+1)) →
    let B := P.filter (· ≤ padicValNat 2 n + 1)
    (B.filter (fun p => ∀ q ∈ B, q < p → ¬ q ∣ p+1)).card ≤ K

/-- Bound the length of an increasing sequence of small simple primes in which each prime divides one plus the next. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    (∀ d ∈ ({4,8,32,48,112,192} : Finset ℕ), ∀ j : ℕ, padicValNat 2 n ≠ d*(2*j+1)) →
    let B := P.filter (· ≤ padicValNat 2 n + 1)
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ B) →
      (∀ i < k, f i < f (i+1) ∧ f i ∣ f (i+1)+1) → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1.H3 := by
  classical
  rintro ⟨K,starts⟩ ⟨L,lengths⟩
  let k := K*(L+1)
  obtain ⟨D,A,bigSupport⟩ := bounded_head k
  obtain ⟨E,C,smallSupport⟩ := bounded_head (k+D)
  refine ⟨max A C,?_⟩
  intro n hn ns S hS size prod ha d4 odd3 odd h3 fermat z P card seed cross
  let B := P.filter (· ≤ padicValNat 2 n + 1)
  have info : ∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
    fun p hp => Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have seedN : 2 ^ padicValNat 2 n + 1 ∣ n := seed.trans (by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordCompl_dvd n 2)
  have sieve := seed_sieve hn hS size prod seedN
  have bnd : B.card ≤ k := chain_cover (fun _ hq _ hp _ ht =>
    one_predecessor hn info hq hp ht)
    (starts n hn ns S hS size prod ha d4 odd3 odd h3 fermat z card seed cross sieve)
    (lengths n hn ns S hS size prod ha d4 odd3 odd h3 fermat z card seed cross sieve)
  have pc : P.card ≤ padicValNat 2 n + 1 := by omega
  by_cases many : D < S.card
  · apply le_trans _ (le_max_left A C)
    exact bigSupport n hn ha S S hS (Finset.Subset.refl _) (fun p hp =>
      many.trans_le ((Nat.le_add_right S.card 3).trans (size p hp).2)) pc (by simpa [B] using bnd)
  · apply le_trans _ (le_max_right A C)
    exact smallSupport n hn ha S ∅ hS (Finset.empty_subset _) (by simp) pc
      (by simpa [B] using Nat.add_le_add bnd (Nat.le_of_not_gt many))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R2
