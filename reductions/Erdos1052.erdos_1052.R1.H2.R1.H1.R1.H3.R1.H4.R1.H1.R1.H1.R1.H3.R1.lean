import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
# Repeated odd primes beyond five and forty-one

Let E be the repeated odd prime divisors other than 5 and 41. In the branch
of the assigned parent (PR #46056), their reciprocals sum to more than 1/8
when the exponent of 5 is two, and to more than 1/10 when it is at least four.
There are at least three primes in E. After any two distinct primes are removed
from E, the remaining reciprocals still sum to more than 1/280.

The ordinary-prime paths follow Graham's chain argument. The finite reciprocal
estimates use futurum-dev's PR #49803. PR #71042 gives earlier estimates for
the full repeated support and after deleting primes. The half-shift (q+1)/2
at each terminal q is congruent to one modulo three. Its signed reciprocal
estimate gives fourteen exact rational certificates with 208 integer entries
covering all pairs of extra primes. At q=7 the chain weight is at most 64/51.
The two hypotheses ask for the remaining binary-exponent bounds.
-/

/- Rational upper bounds for the ordinary paths through 7 and 13. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

theorem seven_weight_bounds {c : ℕ} (hc : 1 < c) :
    1+1/(c:ℚ) ≤ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c ∧ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c ≤ ((c:ℚ)+1)/((c:ℚ)-1) := by
  by_cases h7 : c = 7
  · subst c; norm_num
  by_cases h13 : c = 13
  · subst c; norm_num
  simp only [if_neg h7, if_neg h13, le_refl, and_true]
  have hq : 1 < (c:ℚ) := by exact_mod_cast hc
  have cp : 0 < (c:ℚ) := by linarith
  have cm : 0 < (c:ℚ)-1 := by linarith
  rw [le_div_iff₀ cm]
  field_simp
  nlinarith

theorem one_le_seven_weight {c : ℕ} (hc : 1 < c) : 1 ≤ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c :=
  (le_add_of_nonneg_right (by positivity)).trans (seven_weight_bounds hc).1

private theorem ratio_le {p k : ℕ} (hk : 1 < k) (h : k ≤ p) :
    ((p:ℚ)+1)/((p:ℚ)-1) ≤ ((k:ℚ)+1)/((k:ℚ)-1) := by
  have qk : 1 < (k:ℚ) := by exact_mod_cast hk
  have qp : (k:ℚ) ≤ p := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem seven_weight_step {c p : ℕ} (hc : c=7 ∨ c=13)
    (hp : p.Prime) (odd : p≠2) (mod : p%3=1) (dvd : c∣p+1) :
    (1+1/(c:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) c := by
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two odd)
  have upper := (seven_weight_bounds hp.one_lt).2
  rcases hc with rfl | rfl
  · by_cases h13 : p=13
    · subst p; norm_num
    have large : 55 ≤ p := by omega
    have ub := upper.trans (ratio_le (by decide : 1 < 55) large)
    change (1+1/(7:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ 64/51
    norm_num at ub
    linarith
  · have ne25 : p≠25 := by
      rintro rfl
      exact (by decide : ¬Nat.Prime 25) hp
    have large : 103 ≤ p := by omega
    have ub := upper.trans (ratio_le (by decide : 1 < 103) large)
    change (1+1/(13:ℚ))*(fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) p ≤ 56/51
    norm_num at ub
    linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Projection of the unitary balance onto the product over simple primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

/-- Cancel the binary and repeated-prime factors in the terminal-path bound. -/
theorem simple_from_master {m K K' : ℕ} {P : Finset ℕ} {U : ℚ}
    (kpos : 0 < K) (numpos : 0 < K') (pos : ∀ p ∈ P, 0 < p)
    (E : (2^m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2^(m+1) * K * ∏ p ∈ P, p)
    (bound : (2 : ℚ) ≤ (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K) * U) :
    ∏ p ∈ P, (1 + 1/(p:ℚ)) ≤ U := by
  have kpos' : (0 : ℚ) < K := by exact_mod_cast kpos
  have numpos' : (0 : ℚ) < K' := by exact_mod_cast numpos
  have prodpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    prod_pos fun p hp => by exact_mod_cast pos p hp
  have balance : ((2 : ℚ)^m + 1) * K' * ∏ p ∈ P, ((p:ℚ) + 1) =
      2^(m+1) * K * ∏ p ∈ P, (p:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have ratio : ∏ p ∈ P, (1 + 1/(p:ℚ)) =
      (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0 : ℚ) < p := by exact_mod_cast pos p hp
    field_simp
  have equality : (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K) * ∏ p ∈ P, (1 + 1/(p:ℚ)) = 2 := by
    rw [ratio]
    field_simp
    rw [pow_succ] at balance
    linarith
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (1 + 1/(2:ℚ)^m) * ((K':ℚ)/K))).mp
    (equality.le.trans bound)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- A sharper Graham path weight for the ordinary terminal 7 in the 3-free branch.
The path construction and its uniqueness are supplied by the ancestor's `master_gen`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem tightSeven_bounds {q : ℕ} (hq : 1 < q) :
    1 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q ∧ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q ≤ ((q:ℚ)+1)/((q:ℚ)-1) := by
  by_cases h : q = 7
  · subst q
    norm_num
  · simp only [if_neg h]
    have hp : (1 : ℚ) < q := by exact_mod_cast hq
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith), le_rfl⟩

/-- The same terminal set bounds both the abundance of the simple prime components and the
unitary-perfect balance with the kernel components included. -/
theorem seven_master_leaves {m K K' : ℕ} {S P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (residue : ∀ p∈P, p%3=1)
    (kernel : ∀ c : ℕ, c.Prime → c∣K → c∈S) (hK : 0<K) (hK' : 0<K')
    (E : (2^m+1)*K'*(∏ p∈P, (p+1)) = 2^(m+1)*K*∏ p∈P,p) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀ q∈L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (∏ p∈P, (1+1/(p:ℚ))) ≤ (∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  classical
  obtain ⟨L, sub, terminal, lower⟩ := master_gen prime kernel hK E (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1))
    (fun p hp => seven_weight_bounds (prime p hp).1.one_lt) (by
      intro p hp c _ dvd _ changed
      apply seven_weight_step (p := p) _ (prime p hp).1 (prime p hp).2 (residue p hp) dvd
      by_contra! neither
      exact changed (by simp [neither.1, neither.2]))
  have mono : (∏ q∈L, (fun c : ℕ => if c=7 then (64/51 : ℚ) else if c=13 then 56/51 else ((c:ℚ)+1)/((c:ℚ)-1)) q) ≤ ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
    apply Finset.prod_le_prod
    · intro q hq
      have := (seven_weight_bounds (prime q (sub hq)).1.one_lt).1
      exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans this
    · intro q hq
      by_cases seven : q=7
      · simp [seven]
      · simpa [seven] using (seven_weight_bounds (prime q (sub hq)).1.one_lt).2
  have combined := lower.trans (mul_le_mul_of_nonneg_left mono (by positivity))
  exact ⟨L, sub, terminal, simple_from_master hK hK' (fun p hp => (prime p hp).1.pos) E combined,
    combined⟩

theorem physical_leaves_tightSeven {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    ∃ L : Finset ℕ, (∀ q∈L, q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) ∧ Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n)) *
        (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  have source (p : ℕ) (hp : p∈S) := (support p).mp hp
  have zpf {p : ℕ} (hp : p∈S) : p∈T := by
    obtain ⟨pp,p2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,
      (dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have hs (r : ℕ) (hr : r∈n.primeFactors) (r2 : r≠2) (out : r∉S) : n.factorization r=1 := by
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact out ((support r).mpr ⟨pp,r2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (·∈S)=S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨zpf h,h⟩⟩
  have E := kernel_balance hn two hs
  change (2^n.factorization 2+1)*(∏ z∈T.filter (·∈S),(1+z^n.factorization z))*(∏ p∈P,(p+1)) =
    2^(n.factorization 2+1)*(∏ z∈T.filter (·∈S),z^n.factorization z)*(∏ p∈P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c∣∏ z∈S,z^n.factorization z) : c∈S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pin {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨pf,out⟩ := mem_filter.mp hp
    obtain ⟨ne,mem⟩ := mem_erase.mp pf
    exact ⟨mem,ne,hs p mem ne out⟩
  have pp (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pin hp).1,(pin hp).2.1⟩
  have mod (p : ℕ) (hp : p∈P) := ordinary p (pin hp).1 (pin hp).2.1 (pin hp).2.2
  have Kpos := Finset.prod_pos (s:=S) (f:=fun z => z^n.factorization z)
    (fun z hz => pow_pos (source z hz).1.pos _)
  have K'pos : 0 < ∏ z∈S, (1+z^n.factorization z) := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨L,sub,term,_,lower⟩ := seven_master_leaves pp mod hK Kpos K'pos E
  refine ⟨L,fun _ hq => pin (sub hq),
    Finset.disjoint_left.mpr (fun _ hq => (mem_filter.mp (sub hq)).2),?_,?_⟩
  · exact fun q hq => ⟨(pp q (sub hq)).1,mod q (sub hq),(pp q (sub hq)).1.one_lt,term q hq⟩
  · have power (z : ℕ) (hz : z∈S) :
        (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z ≤ 1+1/(z:ℚ)^2 := by
      obtain ⟨pr,_,sq⟩ := source z hz
      have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
      have zp : (0:ℚ) < z := by linarith
      have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
      rw [add_div,div_self (pow_pos zp _).ne']
      linarith
    have ratio : ((∏ z∈S,(1+z^n.factorization z) : ℕ):ℚ)/((∏ z∈S,z^n.factorization z : ℕ):ℚ) ≤
        ∏ z∈S,(1+1/(z:ℚ)^2) := by
      push_cast
      rw [←Finset.prod_div_distrib]
      exact prod_le_prod (fun z _ => by positivity) power
    have pos := prod_nonneg (s:=L) (fun q hq => zero_le_one.trans (tightSeven_bounds
      (pp q (sub hq)).1.one_lt).1)
    rw [←Nat.factorization_def n Nat.prime_two]
    exact lower.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by positivity)) pos)

theorem physical_leaves_tightSeven_of_le {n A : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (large : A ≤ padicValNat 2 n) :
    ∃ L : Finset ℕ, Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^A) * (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  obtain ⟨L,_,dis,leaf,bound⟩ := physical_leaves_tightSeven hn two support ordinary
  refine ⟨L,dis,leaf,bound.trans ?_⟩
  have one := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^A)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large)
  have rp := Finset.prod_nonneg (s:=S) (f:=fun z:ℕ => (1+1/(z:ℚ)^2)) (fun _ _ => by positivity)
  have lp := Finset.prod_nonneg (s:=L) (f:=(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)))
    (fun q hq => zero_le_one.trans (tightSeven_bounds (leaf q hq).2.2.1).1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right one 1) rp) lp

/-- The uniform binary bound comes from the checked 3-free lower bound on its exponent. -/
theorem physical_leaves_tightSeven_125 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n) :
    ∃ L : Finset ℕ, Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^125) * (∏ z∈S, (1+1/(z:ℚ)^2)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q :=
  physical_leaves_tightSeven_of_le hn (two_dvd_of_isUnitaryPerfect hn) support
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_none hn support no3).2.2.1
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.lower_bound hn support no3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The finite reciprocal-mass estimate is from futurum-dev's merged PR #49803.
    Separating the nontrivial component on the additional primes gives the excess-mass estimate. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset
theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, (fun x : ℕ => 1 / (x:ℚ)) n ≤ ∏ p∈S, (fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    unfold geom
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom

/-- The mass of integers having at least one prime factor outside the old support. -/
theorem excess_mass {B E X : Finset ℕ} (bd : Disjoint B E)
    (bp : ∀ p ∈ B, p.Prime) (ep : ∀ p ∈ E, p.Prime)
    (xs : ∀ m∈X, m≠0 ∧ m.primeFactors ⊆ B∪E ∧ ¬m.primeFactors ⊆ B) :
    ∑ m∈X, (fun x : ℕ => 1 / (x:ℚ)) m ≤ (∏ p∈B,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p)*((∏ p∈E,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p) - 1) := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let part (S : Finset ℕ) (m : ℕ) := ∏ p∈S,p^m.factorization p
  have good (S : Finset ℕ) (pr : ∀ p∈S,p.Prime) (m : ℕ) :
      part S m ≠ 0 ∧ (part S m).primeFactors ⊆ S := by
    constructor
    · exact (prod_pos fun p hp => pow_pos (pr p hp).pos _).ne'
    · intro q hq
      have qp := Nat.prime_of_mem_primeFactors hq
      obtain ⟨p,hp,d⟩ := (qp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
      have eq := (Nat.prime_dvd_prime_iff_eq qp (pr p hp)).mp (qp.dvd_of_dvd_pow d)
      simpa [eq] using hp
  have eq (m : ℕ) (hm : m∈X) : m = part B m * part E m := by
    calc m = ∏p∈B∪E,p^m.factorization p := expand (xs m hm).1 (xs m hm).2.1
         _ = _ := prod_union bd
  let A := X.image (part B)
  let C := X.image (part E)
  have no : 1 ∉ C := by
    intro h
    obtain ⟨m,hm,he⟩ := mem_image.mp h
    have e := eq m hm
    rw [he,mul_one] at e
    apply (xs m hm).2.2
    calc m.primeFactors = (part B m).primeFactors := congrArg Nat.primeFactors e
         _ ⊆ B := (good B bp m).2
  have mb := mass (S:=B) (X:=A) (fun p hp => (bp p hp).two_le) (fun x hx => by
    obtain ⟨m,_,rfl⟩ := mem_image.mp hx
    exact good B bp m)
  have me := mass (S:=E) (X:=insert 1 C) (fun p hp => (ep p hp).two_le) (fun x hx => by
    rcases mem_insert.mp hx with h | h
    · subst x; simp
    · obtain ⟨m,_,rfl⟩ := mem_image.mp h
      exact good E ep m)
  rw [sum_insert no] at me
  have ec : ∑m∈C,invNat m ≤ (∏p∈E,geom p)-1 := by
    have h : invNat 1 = 1 := by norm_num [invNat]
    linarith
  let f (m : ℕ) := (part B m,part E m)
  let w (u : ℕ × ℕ) := invNat u.1 * invNat u.2
  have inj : Set.InjOn f X := by
    intro x hx y hy e
    have pair := congrArg (fun p : ℕ×ℕ => p.1*p.2) e
    exact (eq x hx).trans (pair.trans (eq y hy).symm)
  have cover : X.image f ⊆ A ×ˢ C := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hm,mem_image_of_mem _ hm⟩
  have we (m : ℕ) (hm : m∈X) : invNat m = w (f m) := by
    conv_lhs => rw [eq m hm]
    simp [w,f,invNat,one_div,mul_inv_rev,mul_comm]
  calc
    ∑m∈X,invNat m = ∑u∈X.image f,w u := by
      rw [sum_image inj]; exact sum_congr rfl we
    _ ≤ ∑u∈A ×ˢ C,w u := sum_le_sum_of_subset_of_nonneg cover
      (fun u _ _ => by dsimp [w,invNat]; positivity)
    _ = (∑m∈A,invNat m)*(∑m∈C,invNat m) := by
      simp only [sum_product,w,←mul_sum,←sum_mul]
    _ ≤ _ := mul_le_mul mb ec (sum_nonneg fun _ _ => by dsimp [invNat]; positivity)
      ((sum_nonneg (fun _ _ => by positivity)).trans mb)

theorem bad_terminal_mass {S D : Finset ℕ} (sp : ∀p∈S,p.Prime ∧ p≠2)
    (hD : ∀q∈D, q.Prime ∧ q≠2 ∧
      (∀c:ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      ∃z∈S \ ({5,41}:Finset ℕ), z∣q+1) :
    ∑ q∈D, (2:ℚ)/((q:ℚ)+1) ≤
      (41/16:ℚ)*((∏z∈S \ ({5,41}:Finset ℕ),(z:ℚ)/((z:ℚ)-1))-1) := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let E := S \ ({5,41}:Finset ℕ)
  let B : Finset ℕ := {2,5,41}
  let f (q : ℕ) := (q+1)/2
  have avec {q : ℕ} (hq : q∈D) : 2*f q = q+1 :=
    Nat.mul_div_cancel' ((even_iff_two_dvd.mp ((hD q hq).1.odd_of_ne_two (hD q hq).2.1).add_one))
  have inS {z : ℕ} (hz : z∈E) : z∈S := (mem_sdiff.mp hz).1
  have outside {z : ℕ} (hz : z∈E) : z∉B := by
    rcases mem_sdiff.mp hz with ⟨hs,ha⟩
    simpa only [B,mem_insert,mem_singleton,not_or] using And.intro (sp z hs).2
      (show z≠5 ∧ z≠41 by simpa using ha)
  have bj : Disjoint B E := disjoint_left.mpr (fun _ h1 h2 => outside h2 h1)
  have bij : Set.InjOn f D := by
    intro p hp q hq e
    have := avec hp; have := avec hq; omega
  have shape (q : ℕ) (hq : q∈D) :
      f q ≠0 ∧ (f q).primeFactors ⊆ B∪E ∧ ¬(f q).primeFactors ⊆ B := by
    have e := avec hq
    have nz : f q ≠ 0 := by omega
    refine ⟨nz,?_,?_⟩
    · intro z hz
      by_cases b : z∈B
      · exact mem_union_left _ b
      · have zp := Nat.prime_of_mem_primeFactors hz
        have z2 : z≠2 := by rintro rfl; exact b (by simp [B])
        have d : z∣q+1 := e ▸ (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hz) 2)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(hD q hq).2.2.1 z zp z2 d,
          fun h => b (mem_insert_of_mem h)⟩)
    · obtain ⟨z,ze,zd⟩ := (hD q hq).2.2.2
      have zp := (sp z (inS ze)).1
      have z2 := (sp z (inS ze)).2
      rw [← e] at zd
      have zp2 : ¬z∣2 := fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h)
      have zm := (zp.dvd_mul.mp zd).resolve_left zp2
      exact fun h => outside ze (h (Nat.mem_primeFactors.mpr ⟨zp,zm,nz⟩))
  have hh := excess_mass (X:=D.image f) bj (by decide : ∀p∈B,p.Prime)
    (fun p hp => (sp p (inS hp)).1) (fun m hm => by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      exact shape q hq)
  have bc : (∏p∈B,geom p) = (41/16:ℚ) := by norm_num [B,geom,prod_insert]
  rw [sum_image bij,bc] at hh
  calc ∑q∈D,(2:ℚ)/((q:ℚ)+1) = ∑q∈D,invNat (f q) := by
         apply sum_congr rfl
         intro q hq
         have eq : (2:ℚ)*(f q:ℚ)=q+1 := by exact_mod_cast avec hq
         rw [←eq]; unfold invNat; ring
       _ ≤ _ := hh

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The contribution of new prime factors respects the residue of the old part
    in each fiber over the new part. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem excess_mass_mod3 {B E X : Finset ℕ} (bd : Disjoint B E)
    (bp : ∀ p ∈ B, p.Prime) (ep : ∀ p ∈ E, p.Prime)
    (xs : ∀ m∈X, m≠0 ∧ m.primeFactors ⊆ B∪E ∧ ¬m.primeFactors ⊆ B)
    (residue : ∀m∈X,m%3=1)
    (P : ℚ) (Ppos : 0≤P)
    (band : ∀ (A : Finset ℕ) (r : ℕ), (∀a∈A,a≠0 ∧ a.primeFactors⊆B) →
       (∀a∈A,a%3=r) → ∑a∈A,(fun x : ℕ => 1 / (x:ℚ)) a ≤ P) :
    ∑m∈X,(fun x : ℕ => 1 / (x:ℚ)) m ≤ P*((∏p∈E,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p)-1) := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let part (S : Finset ℕ) (m : ℕ) := ∏ p∈S,p^m.factorization p
  have good (S : Finset ℕ) (pr : ∀ p∈S,p.Prime) (m : ℕ) :
      part S m ≠ 0 ∧ (part S m).primeFactors ⊆ S := by
    constructor
    · exact (prod_pos fun p hp => pow_pos (pr p hp).pos _).ne'
    · intro q hq
      have qp := Nat.prime_of_mem_primeFactors hq
      obtain ⟨p,hp,d⟩ := (qp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hq)
      have eq := (Nat.prime_dvd_prime_iff_eq qp (pr p hp)).mp (qp.dvd_of_dvd_pow d)
      simpa [eq] using hp
  have eq (m : ℕ) (hm : m∈X) : m = part B m * part E m := by
    calc m = ∏p∈B∪E,p^m.factorization p := expand (xs m hm).1 (xs m hm).2.1
         _ = _ := prod_union bd
  let C := X.image (part E)
  have no : 1 ∉ C := by
    intro h
    obtain ⟨m,hm,he⟩ := mem_image.mp h
    have e := eq m hm
    rw [he,mul_one] at e
    apply (xs m hm).2.2
    calc m.primeFactors = (part B m).primeFactors := congrArg Nat.primeFactors e
         _ ⊆ B := (good B bp m).2
  have me := mass (S:=E) (X:=insert 1 C) (fun p hp => (ep p hp).two_le) (fun x hx => by
    rcases mem_insert.mp hx with h | h
    · subst x; simp
    · obtain ⟨m,_,rfl⟩ := mem_image.mp h
      exact good E ep m)
  rw [sum_insert no] at me
  have ec : ∑m∈C,invNat m ≤ (∏p∈E,geom p)-1 := by
    have h : invNat 1 = 1 := by norm_num [invNat]
    linarith
  have fiber (e : ℕ) :
      ∑m∈X.filter (fun m => part E m=e),invNat m ≤ P*invNat e := by
    let A := X.filter (fun m => part E m=e)
    have ma (m : ℕ) (hm : m∈A) : m=part B m*e := by
      have ⟨mx,me⟩ := mem_filter.mp hm
      exact (eq m mx).trans (congrArg ((part B m)*·) me)
    have inj : Set.InjOn (part B) A := by
      intro m hm n hn d
      exact (ma m hm).trans ((congrArg (·*e) d).trans (ma n hn).symm)
    have congruent (m : ℕ) (hm : m∈A) : part B m % 3 = e%3 := by
      have h := residue m (mem_filter.mp hm).1
      have h' : ((part B m%3)*(e%3))%3=1 := by
        rw [← Nat.mul_mod,← ma m hm,h]
      have small : ∀x : Fin 3, ∀y : Fin 3, (x.val*y.val)%3=1 → x.val=y.val := by decide
      exact small ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ h'
    have hcap : ∑a∈A.image (part B),invNat a ≤ P := by
      apply band _ (e%3)
      · intro a ha
        obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
        exact good B bp m
      · intro a ha
        obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
        exact congruent m hm
    calc (∑m∈A,invNat m) = (∑a∈A.image (part B),invNat a)*invNat e := by
               rw [sum_image inj,sum_mul]
               apply sum_congr rfl
               intro m hm
               conv_lhs => rw [ma m hm]
               simp [invNat,one_div,mul_inv_rev,mul_comm]
         _ ≤ _ := mul_le_mul_of_nonneg_right hcap (by dsimp [invNat]; positivity)
  calc _ = ∑e∈C,∑m∈X.filter (fun m => part E m=e),invNat m :=
            (sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem (part E) hm) invNat).symm
       _ ≤ ∑e∈C,P*invNat e := sum_le_sum fun e _ => fiber e
       _ = P*(∑e∈C,invNat e) := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left ec Ppos

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Parity of the exponents of 2, 5 and 41 determines the residue of their product modulo 3. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem mod_three_shape {x r : ℕ} (nz : x≠0) (sub : x.primeFactors⊆({2,5,41}:Finset ℕ))
    (residue : x%3=r) :
    ∃ c j u v : ℕ, c∈(if r=1 then ({1,10,82,205}:Finset ℕ) else {2,5,41,410}) ∧
      x=c*4^j*25^u*1681^v := by
  let a := x.factorization 2
  let b := x.factorization 5
  let e := x.factorization 41
  let c := 2^(a%2)*5^(b%2)*41^(e%2)
  have initial : x=2^a*(5^b*41^e) := by
    simpa [a,b,e,prod_insert] using expand nz sub
  have split (q k : ℕ) : q^k = q^(k%2)*(q^2)^(k/2) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have result : x=c*4^(a/2)*25^(b/2)*1681^(e/2) := by
    calc
      x = 2^a*(5^b*41^e) := initial
      _ = _ := by
        rw [split 2 a,split 5 b,split 41 e]
        norm_num [c]
        ring
  have same : x ≡ c [MOD 3] := by
    rw [result]
    have h4 := (show 4 ≡ 1 [MOD 3] by decide).pow (a/2)
    have h25 := (show 25 ≡ 1 [MOD 3] by decide).pow (b/2)
    have h1681 := (show 1681 ≡ 1 [MOD 3] by decide).pow (e/2)
    simpa using ((Nat.ModEq.refl c).mul h4 |>.mul h25 |>.mul h1681)
  have mr : c%3=r := (show c%3=x%3 from same.symm).trans residue
  have table : ∀ f g h : Fin 2, let t := 2^f.val*5^g.val*41^h.val
      t∈(if t%3=1 then ({1,10,82,205}:Finset ℕ) else {2,5,41,410}) := by decide
  refine ⟨c,a/2,b/2,e/2,?_,result⟩
  rw [←mr]
  exact table ⟨a%2,Nat.mod_lt _ (by decide)⟩ ⟨b%2,Nat.mod_lt _ (by decide)⟩
    ⟨e%2,Nat.mod_lt _ (by decide)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- A reciprocal bound for integers of the form c times a product of powers of
4, 25 and 1681. The finite set of c records the possible parities of the exponents. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem squared_base_box (X C : Finset ℕ)
    (shape : ∀ x ∈ X, ∃ c j u v : ℕ, c∈C ∧ x=c*4^j*25^u*1681^v) :
    ∑ x∈X, 1/(x:ℚ) ≤ (∑c∈C,1/(c:ℚ)) * (4/3) * (25/24) * (1681/1680) := by
  classical
  have lift (x : ℕ) : ∃ t : ℕ × ℕ × ℕ × ℕ, x ∉ X ∨
      t.1 ∈ C ∧ x=t.1*4^t.2.1*25^t.2.2.1*1681^t.2.2.2 := by
    by_cases hx : x ∈ X
    · obtain ⟨c,j,u,v,mem,eq⟩ := shape x hx
      exact ⟨(c,j,u,v),Or.inr ⟨mem,eq⟩⟩
    · exact ⟨(0,0,0,0),Or.inl hx⟩
  choose t tr using lift
  have repr (x : ℕ) (hx : x∈X) := (tr x).resolve_left (not_not_intro hx)
  let R := X.image t
  let J := R.image (fun z => z.2.1)
  let U := R.image (fun z => z.2.2.1)
  let V := R.image (fun z => z.2.2.2)
  let w (z : ℕ × ℕ × ℕ × ℕ) :=
    (1/(z.1:ℚ))*((1/4:ℚ)^z.2.1)*((1/25:ℚ)^z.2.2.1)*((1/1681:ℚ)^z.2.2.2)
  have inj : Set.InjOn t X := by
    intro a ha b hb eq
    have A := (repr a ha).2
    rw [eq, ←(repr b hb).2] at A
    exact A
  have box : R ⊆ C ×ˢ J ×ˢ U ×ˢ V := by
    intro z hz
    have hC : z.1∈C := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (repr x hx).1
    exact mem_product.mpr ⟨hC,mem_product.mpr ⟨mem_image_of_mem _ hz,
      mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩⟩⟩
  have a := geom_inv_le (z:=4) (by decide) J
  have b := geom_inv_le (z:=25) (by decide) U
  have c := geom_inv_le (z:=1681) (by decide) V
  norm_num at a b c
  calc
    _ = ∑ z ∈ R, w z := by
      rw [show R=X.image t from rfl, sum_image inj]
      apply sum_congr rfl
      intro x hx
      have castEq : (x:ℚ)=(t x).1*4^(t x).2.1*25^(t x).2.2.1*1681^(t x).2.2.2 := by
        exact_mod_cast (repr x hx).2
      rw [castEq]
      simp [w,one_div,inv_pow,mul_inv_rev, mul_comm,mul_assoc]
    _ ≤ ∑ z ∈ C ×ˢ J ×ˢ U ×ˢ V, w z :=
      sum_le_sum_of_subset_of_nonneg box (fun z _ _ => by dsimp [w]; positivity)
    _ = (∑i∈C,1/(i:ℚ))*(∑j∈J,(1/4:ℚ)^j)*(∑u∈U,(1/25:ℚ)^u)*(∑v∈V,(1/1681:ℚ)^v) := by
      simp only [sum_product,w,←mul_sum,←sum_mul]
    _ ≤ _ := by
      gcongr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The reciprocal mass of smooth integers in one residue class modulo three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem parity_base_sharp {X : Finset ℕ} {r : ℕ}
    (xs : ∀x∈X,x≠0 ∧ x.primeFactors⊆({2,5,41}:Finset ℕ))
    (residue : ∀x∈X,x%3=r) :
    ∑x∈X,1/(x:ℚ) ≤ if r=1 then 9389/6048 else 6109/6048 := by
  let C : Finset ℕ := if r=1 then {1,10,82,205} else {2,5,41,410}
  have box := squared_base_box X C (fun x hx =>
    mod_three_shape (xs x hx).1 (xs x hx).2 (residue x hx))
  by_cases one : r=1
  · norm_num [C,one] at box ⊢
    exact box
  · norm_num [C,one] at box ⊢
    exact box

theorem parity_base {X : Finset ℕ} {r : ℕ}
    (xs : ∀x∈X,x≠0 ∧ x.primeFactors⊆({2,5,41}:Finset ℕ))
    (residue : ∀x∈X,x%3=r) :
    ∑x∈X,1/(x:ℚ) ≤ 9389/6048 := by
  refine (parity_base_sharp xs residue).trans ?_
  split <;> norm_num

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Every charged terminal has shift congruent to two modulo three, furnishing a signed mass bound. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem signed_terminal_mass {S D : Finset ℕ} (sp : ∀p∈S,p.Prime ∧ p≠2)
    (hD : ∀q∈D, q.Prime ∧ q≠2 ∧
      (∀c:ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      ∃z∈S \ ({5,41}:Finset ℕ), z∣q+1)
    (res : ∀q∈D,q%3=1) :
    ∑ q∈D, (2:ℚ)/((q:ℚ)+1) ≤
      (9389/6048:ℚ)*((∏z∈S \ ({5,41}:Finset ℕ),(z:ℚ)/((z:ℚ)-1))-1) := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  classical
  let E := S \ ({5,41}:Finset ℕ)
  let B : Finset ℕ := {2,5,41}
  let f (q : ℕ) := (q+1)/2
  have avec {q : ℕ} (hq : q∈D) : 2*f q = q+1 :=
    Nat.mul_div_cancel' ((even_iff_two_dvd.mp ((hD q hq).1.odd_of_ne_two (hD q hq).2.1).add_one))
  have inS {z : ℕ} (hz : z∈E) : z∈S := (mem_sdiff.mp hz).1
  have outside {z : ℕ} (hz : z∈E) : z∉B := by
    rcases mem_sdiff.mp hz with ⟨hs,ha⟩
    simpa only [B,mem_insert,mem_singleton,not_or] using And.intro (sp z hs).2
      (show z≠5 ∧ z≠41 by simpa using ha)
  have bj : Disjoint B E := disjoint_left.mpr (fun _ h1 h2 => outside h2 h1)
  have bij : Set.InjOn f D := by
    intro p hp q hq e
    have := avec hp; have := avec hq; omega
  have shape (q : ℕ) (hq : q∈D) :
      f q ≠0 ∧ (f q).primeFactors ⊆ B∪E ∧ ¬(f q).primeFactors ⊆ B := by
    have e := avec hq
    have nz : f q ≠ 0 := by omega
    refine ⟨nz,?_,?_⟩
    · intro z hz
      by_cases b : z∈B
      · exact mem_union_left _ b
      · have zp := Nat.prime_of_mem_primeFactors hz
        have z2 : z≠2 := by rintro rfl; exact b (by simp [B])
        have d : z∣q+1 := e ▸ (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hz) 2)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(hD q hq).2.2.1 z zp z2 d,
          fun h => b (mem_insert_of_mem h)⟩)
    · obtain ⟨z,ze,zd⟩ := (hD q hq).2.2.2
      have zp := (sp z (inS ze)).1
      have z2 := (sp z (inS ze)).2
      rw [← e] at zd
      have zp2 : ¬z∣2 := fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h)
      have zm := (zp.dvd_mul.mp zd).resolve_left zp2
      exact fun h => outside ze (h (Nat.mem_primeFactors.mpr ⟨zp,zm,nz⟩))
  have hh := excess_mass_mod3 (X:=D.image f) bj (by decide : ∀p∈B,p.Prime)
    (fun p hp => (sp p (inS hp)).1) (fun m hm => by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      exact shape q hq) (fun m hm => by
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
        have h := avec hq
        have r := res q hq
        omega) (9389/6048) (by norm_num) (fun A r hyp rs => parity_base hyp rs)
  rw [sum_image bij] at hh
  calc ∑q∈D,(2:ℚ)/((q:ℚ)+1) = ∑q∈D,invNat (f q) := by
         apply sum_congr rfl
         intro q hq
         have eq : (2:ℚ)*(f q:ℚ)=q+1 := by exact_mod_cast avec hq
         rw [←eq]; unfold invNat; ring
       _ ≤ _ := hh

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem one_sub_sum_le_finite_prod (D : Finset ℕ) (x : ℕ → ℚ)
    (clamp : ∀ d∈D, 0≤x d ∧ x d≤1) :
    1-∑ d∈D,x d ≤ ∏ d∈D,(1-x d) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D absent ih =>
    have ca := clamp a (mem_insert_self ..)
    have rest := fun d (hd : d∈D) => clamp d (mem_insert_of_mem hd)
    have mul := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr ca.2)
    have nonnegative := mul_nonneg ca.1 (sum_nonneg fun d hd => (rest d hd).1)
    rw [sum_insert absent, prod_insert absent]
    nlinarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Reciprocal mass outside the pair of repeated bases 5 and 41. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem gain_bound {D : Finset ℕ} (x g : ℕ → ℚ) {M : ℚ}
    (lo : ∀d∈D, 0≤x d ∧ x d≤1) (pos : ∀d∈D, 0≤g d)
    (unit : ∀d∈D, (1-x d)*g d≤1) (sum : ∑d∈D,x d ≤ M) (small : M<1) :
    (∏d∈D,g d) ≤ 1/(1-M) := by
  have pg : 0 ≤ ∏d∈D,g d := prod_nonneg pos
  have one : (∏d∈D, (1-x d)) * (∏d∈D,g d) ≤ 1 := by
    rw [←prod_mul_distrib]
    calc
      _ ≤ ∏ _d∈D,(1:ℚ) := prod_le_prod (fun d hd => mul_nonneg (sub_nonneg.mpr (lo d hd).2) (pos d hd)) unit
      _ = 1 := by simp
  apply (le_div_iff₀ (show 0<1-M by linarith)).mpr
  rw [mul_comm]
  have h := one_sub_sum_le_finite_prod D x lo
  exact (mul_le_mul_of_nonneg_right (show 1-M ≤ ∏d∈D,(1-x d) by linarith) pg).trans one

theorem new_repeat_bounds {E : Finset ℕ} {w : ℚ} (large : ∀z∈E,7≤z)
    (small : w<1) (mass : ∑z∈E, (1:ℚ)/z ≤ w) :
    (∏z∈E,(z:ℚ)/(z-1:ℚ)) ≤ 1/(1-w) ∧ (∏z∈E,(1+1/(z:ℚ)^2)) ≤ 1/(1-w/7) := by
  have zval (z : ℕ) (hz : z∈E) : (7:ℚ)≤z := by exact_mod_cast large z hz
  have x (z : ℕ) (hz : z∈E) : 0≤(1:ℚ)/z ∧ (1:ℚ)/z≤1 := by
    have hp : (0:ℚ)<z := by linarith [zval z hz]
    exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith [zval z hz])⟩
  constructor
  · have g := gain_bound (D:=E) (fun z => (1:ℚ)/z) (fun z => (z:ℚ)/(z-1:ℚ)) x
      (fun z hz => div_nonneg (by positivity) (by linarith [zval z hz])) (fun z hz => by
        have p : (0:ℚ)<z := by linarith [zval z hz]
        have q : (0:ℚ)<z-1 := by linarith [zval z hz]
        exact (le_of_eq (by field_simp))) mass small
    exact g
  · have each (z : ℕ) (hz : z∈E) : (1:ℚ)/(z:ℚ)^2 ≤ (1/7)*((1:ℚ)/z) := by
      have p : (0:ℚ)<z := by linarith [zval z hz]
      field_simp
      nlinarith [(zval z hz),mul_nonneg p.le (sub_nonneg.mpr (zval z hz))]
    have sm : ∑z∈E,(1:ℚ)/(z:ℚ)^2 ≤ w/7 := by
      have s := Finset.sum_le_sum each
      rw [←mul_sum] at s
      linarith
    have g := gain_bound (D:=E) (fun z => (1:ℚ)/(z:ℚ)^2) (fun z=>1+1/(z:ℚ)^2)
      (fun z hz => ⟨by positivity,by linarith [each z hz,(x z hz).2]⟩)
      (fun _ _ => by positivity) (fun z _ => by nlinarith [sq_nonneg ((1:ℚ)/(z:ℚ)^2)]) sm (by linarith)
    exact g

theorem extra_reciprocal_gap {E D : Finset ℕ} {head w H K : ℚ}
    (large : ∀z∈E,7≤z) (valid : ∀d∈D,3≤d)
    (head_cap : head≤H) (head_pos : 0≤head) (Kpos : 0≤K) (small : w<1)
    (loss : K*(1/(1-w)-1)<1)
    (numeric : (1025/1024:ℚ)*(26/25)*(1682/1681)*(1/(1-w/7))*H*(1/(1-K*(1/(1-w)-1)))<2)
    (budget : ∑d∈D, (2:ℚ)/((d:ℚ)+1) ≤ K*((∏z∈E,(z:ℚ)/(z-1:ℚ))-1))
    (physical : (2:ℚ) ≤ (1025/1024)*(26/25)*(1682/1681)*(∏z∈E,(1+1/(z:ℚ)^2))*head*
      (∏d∈D, ((d:ℚ)+1)/((d:ℚ)-1))) : w < ∑z∈E,(1:ℚ)/z := by
  by_contra! mass
  obtain ⟨geom,rep⟩ := new_repeat_bounds large small mass
  have sm := budget.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right geom 1) Kpos)
  have dv (d : ℕ) (hd : d∈D) : (3:ℚ) ≤ d := by exact_mod_cast valid d hd
  have tail := gain_bound (D:=D) (fun d => (2:ℚ)/((d:ℚ)+1)) (fun d => ((d:ℚ)+1)/((d:ℚ)-1))
    (fun d hd => ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [dv d hd])⟩)
    (fun d hd => div_nonneg (by positivity) (by linarith [dv d hd]))
    (fun d hd => by
      have pp : (0:ℚ)<d+1 := by positivity
      have qq : (0:ℚ)<d-1 := by linarith [dv d hd]
      exact le_of_eq (by field_simp; ring)) sm loss
  have tail_pos : 0 ≤ ∏d∈D,((d:ℚ)+1)/((d:ℚ)-1) :=
    prod_nonneg fun d hd => div_nonneg (by positivity) (by linarith [dv d hd])
  have rep_pos : 0 ≤ ∏z∈E,(1+1/(z:ℚ)^2) := prod_nonneg (fun _ _ => by positivity)
  have Hpos : 0≤H := head_pos.trans head_cap
  have factor_pos : 0≤1/(1-w/7) := rep_pos.trans rep
  have upper : (1025/1024:ℚ)*(26/25)*(1682/1681)*(∏z∈E,(1+1/(z:ℚ)^2))*head*
      (∏d∈D,((d:ℚ)+1)/((d:ℚ)-1)) ≤ (1025/1024)*(26/25)*(1682/1681)*(1/(1-w/7))*H*(1/(1-K*(1/(1-w)-1))) := by
    gcongr
  exact (not_lt_of_ge (physical.trans upper)) numeric

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The tightened price of terminal 7 can be combined with any certified bound
for the terminals whose odd successor factors all lie in {5,41}. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem mass_of_scaled_seven_cap {S : Finset ℕ} {n : ℕ}
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (a10 : 10≤padicValNat 2 n)
    (five : 5∈S) (fortyone : 41∈S)
    (scale : ℚ) (hscale : 0 ≤ scale)
    (witness : ∃L : Finset ℕ, (∀ q∈L, q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n))*scale*(∏z∈S,(1+1/(z:ℚ)^2))*(∏q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q))
    (w H : ℚ) (small : w<1) (loss : (9389/6048:ℚ)*(1/(1-w)-1)<1)
    (numeric : (1025/1024:ℚ)*(26/25)*(1682/1681)*(1/(1-w/7))*H*
      (1/(1-(9389/6048:ℚ)*(1/(1-w)-1)))<2)
    (head : ∀ L : Finset ℕ,
      (∀ q∈L, q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) →
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) →
      scale*(∏q∈L\L.filter (fun q => ∃z∈S\({5,41}:Finset ℕ),z∣q+1),(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ H) :
    w < ∑ z∈S \ ({5,41}:Finset ℕ), (1:ℚ)/z := by
  classical
  let E := S \ ({5,41} : Finset ℕ)
  obtain ⟨L,lin,leaf,balance⟩ := witness
  let D := L.filter (fun q => ∃z∈E,z∣q+1)
  let G := L \ D
  let b (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let r (p : ℕ) := 1+1/(p:ℚ)^2
  have sub : D ⊆ L := filter_subset _ _
  have sp (p : ℕ) (hp : p∈S) := (support p).mp hp
  have cap : scale*(∏q∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ H := head L lin leaf
  have bad (q : ℕ) (hq : q∈D) := (mem_filter.mp hq).2
  have ht (q : ℕ) (hq : q∈L) : q≠2 := by
    have := (leaf q hq).2.1; omega
  have bud := signed_terminal_mass (D:=D) (S:=S)
    (fun p hp => ⟨(sp p hp).1,(sp p hp).2.1⟩)
    (fun q hq => ⟨(leaf q (sub hq)).1,ht q (sub hq),(leaf q (sub hq)).2.2.2,bad q hq⟩) (fun q hq => (leaf q (sub hq)).2.1)
  have big (z : ℕ) (hz : z∈E) : 7≤z := by
    obtain ⟨inc,out⟩ := mem_sdiff.mp hz
    obtain ⟨pr,nt,square⟩ := sp z inc
    have n3 : z≠3 := by
      rintro rfl; exact no3 ((by decide : 3∣3^2).trans square)
    have n5 : z≠5 := by rintro rfl; exact out (by simp)
    by_contra! lt
    interval_cases z <;> norm_num at *
  have sep : S = insert 5 (insert 41 E) := by
    ext z
    simp only [E,mem_insert,mem_sdiff,mem_singleton]
    grind
  have ef : 5∉insert 41 E := by simp [E]
  have ez : 41∉E := by simp [E]
  have re : (∏ z∈S,r z) = (26/25:ℚ)*(1682/1681)*(∏z∈E,r z) := by
    conv_lhs => rw [sep,prod_insert ef,prod_insert ez]
    norm_num [r,mul_assoc]
    ring
  have bino : 1+1/(2:ℚ)^(padicValNat 2 n) ≤ 1025/1024 := by
    have e : (2:ℚ)^10 ≤ (2:ℚ)^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) a10
    have i := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^10) e
    norm_num at i ⊢
    linarith
  have pos (p : ℕ) (hp : p∈L) : 0 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p :=
    zero_le_one.trans (tightSeven_bounds (leaf p hp).2.2.1).1
  have Gpos : 0 ≤ ∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p := prod_nonneg fun p hp => pos p (mem_sdiff.mp hp).1
  have Dmono : (∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) ≤ ∏p∈D,b p :=
    prod_le_prod (fun p hp => pos p (sub hp)) (fun p hp => (tightSeven_bounds (leaf p (sub hp)).2.2.1).2)
  have hi : (∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)*(∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)=∏p∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p := prod_sdiff sub
  change (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n))*scale*(∏z∈S,r z)*(∏p∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) at balance
  have phys : (2:ℚ) ≤ (1025/1024)*(26/25)*(1682/1681)*(∏z∈E,r z)*(scale*(∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p))*(∏p∈D,b p) := by
    apply balance.trans
    calc _ ≤ (1025/1024)*scale*(∏z∈S,r z)*(∏p∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bino hscale) (prod_nonneg (fun z hz => by dsimp [r]; positivity)))
                (prod_nonneg pos)
         _ = ((1025/1024)*(26/25)*(1682/1681)*(∏z∈E,r z)*(scale*(∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)))*(∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) := by rw [re,←hi]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left Dmono (mul_nonneg
           (mul_nonneg (by norm_num) (prod_nonneg (fun z hz => by dsimp [r]; positivity))) (mul_nonneg hscale Gpos))
  apply extra_reciprocal_gap (E:=E) (D:=D) (head:=scale*(∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)) (H:=H) (K:=9389/6048) big
    (fun p hp => by have := (leaf p (sub hp)).2.2.1; have := ht p (sub hp); omega)
    cap (mul_nonneg hscale Gpos) (by norm_num) small loss numeric bud phys

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Reindex terminal products by the half of each shifted odd prime.
The inverse on the resulting finite set is the map taking m to 2*m-1. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem terminal_half_denominators {α : Type*} [CommMonoid α]
    (L S : Finset ℕ) (weight : ℕ → α) (ok : ℕ → Prop)
    (leaf : ∀q∈L, q.Prime ∧ q≠2 ∧ ∀p, p.Prime → p≠2 → p∣q+1 → p∈S)
    (valid : ∀q∈L, ok q) :
    let M := L.image (fun q => (q+1)/2)
    (∏q∈L,weight q) = (∏m∈M,weight (2*m-1)) ∧
    ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 S ∧ (2*m-1)∈L ∧ ok (2*m-1) := by
  let f (q : ℕ) := (q+1)/2
  have twice (q : ℕ) (hq : q∈L) : 2*f q=q+1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp ((leaf q hq).1.odd_of_ne_two (leaf q hq).2.1).add_one)
  have back (q : ℕ) (hq : q∈L) : 2*f q-1=q := by have := twice q hq; omega
  have inj : Set.InjOn f L := by
    intro q hq r hr eq
    exact (back q hq).symm.trans ((congrArg (fun m => 2*m-1) eq).trans (back r hr))
  change (∏q∈L,weight q) = (∏m∈L.image f,weight (2*m-1)) ∧ _
  constructor
  · rw [prod_image inj]
    exact prod_congr rfl fun q hq => congrArg weight (back q hq).symm
  intro m hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  change 2≤f q ∧ (f q).primeFactors⊆insert 2 S ∧ 2*f q-1∈L ∧ ok (2*f q-1)
  have eq := twice q hq
  have le := (leaf q hq).1.two_le
  have nt := (leaf q hq).2.1
  rw [back q hq]
  refine ⟨by omega,?_,hq,valid q hq⟩
  intro p hp
  by_cases p2 : p=2
  · simp [p2]
  have d : p∣q+1 := eq ▸ Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hp) 2
  exact mem_insert_of_mem ((leaf q hq).2.2 p (Nat.prime_of_mem_primeFactors hp) p2 d)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem smooth_base_inputs {α : Type*} [CommMonoid α]
    (D : Finset ℕ) (weight : ℕ → α)
    (prime : ∀ d∈D,d.Prime) (mod : ∀ d∈D,d%3=1)
    (shape : ∀ d∈D,∃ j u v : ℕ,d+1=2^(j+1)*5^u*41^v) :
    let M := D.image (fun d => (d+1)/2)
    (∏ d∈D,weight d) = (∏ m∈M,weight (2*m-1)) ∧
    ∀ m∈M, m≠0 ∧ m.primeFactors⊆({2,5,41}:Finset ℕ) ∧ m%3=1 ∧ (2*m-1).Prime := by
  have leaf (d : ℕ) (hd : d∈D) :
      d.Prime ∧ d≠2 ∧ ∀p, p.Prime → p≠2 → p∣d+1 → p∈({5,41}:Finset ℕ) := by
    refine ⟨prime d hd,fun eq => by have := mod d hd; omega,?_⟩
    intro p pp ne dv
    obtain ⟨j,u,v,eq⟩ := shape d hd
    rw [eq] at dv
    rcases pp.dvd_mul.mp dv with h | h
    · rcases pp.dvd_mul.mp h with h | h
      · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))).elim
      · have hit := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp (pp.dvd_of_dvd_pow h)
        simp [hit]
    · have hit := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 41)).mp (pp.dvd_of_dvd_pow h)
      simp [hit]
  obtain ⟨eq,good⟩ := terminal_half_denominators D {5,41} weight
    (fun d => d%3=1 ∧ d.Prime) leaf (fun d hd => ⟨mod d hd,prime d hd⟩)
  refine ⟨eq,?_⟩
  intro m hm
  obtain ⟨lo,sub,_,rem,pr⟩ := good m hm
  exact ⟨by omega,sub,by omega,pr⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Finite reciprocal certificates for terminal primes. Each key `m` encodes
the odd candidate `2*m-1`. The remembered smooth keys can use any subset
of the physical prime bases, so the same certificate applies to a range of bases. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes
open Finset

theorem certificate (B M H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ)
    (massUpper pre target : ℚ)
    (bases : ∀p∈B,2 ≤ p)
    (holes : ∀m∈H,m≠0 ∧ m.primeFactors⊆B)
    (actual : ∀ m ∈ M, (2 ≤ m) ∧ (m.primeFactors ⊆ B) ∧ ok m = true)
    (one : ∀m,ok m=true → 1 ≤ weight (2*m-1))
    (price : ∀m∈M,weight (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1))
    (budget : (∏p∈B,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p) ≤ massUpper) (nonneg : 0 ≤ pre)
    (pass : (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H ok weight massUpper pre target) :
    (∏m∈M,weight (2*m-1))*pre < target := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let T := M.filter (fun m => m∉H)
  let K := M.filter (fun m => m∈H)
  let C := H.filter (fun m => ok m)
  let left := massUpper - ∑m∈H,invNat m
  have passed : left<1 ∧ (∏m∈C,weight (2*m-1))*pre < target*(1-left) := pass
  have dis : Disjoint H T := disjoint_left.mpr fun m hm hT => (mem_filter.mp hT).2 hm
  have all := mass (X:=H∪T) bases (fun m hm => (mem_union.mp hm).elim (holes m) (fun h => by
    have e := actual m (mem_filter.mp h).1
    exact ⟨by omega,e.2.1⟩))
  rw [sum_union dis] at all
  have tailmass : ∑m∈T,invNat m ≤ left := by dsimp [left]; linarith
  have tail (m : ℕ) (hm : m∈T) := actual m (mem_filter.mp hm).1
  have clamp (m : ℕ) (hm : m∈T) : 0 ≤ invNat m ∧ invNat m ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    dsimp [invNat]
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have unit (m : ℕ) (hm : m∈T) : (1-invNat m)*weight (2*m-1) ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    calc _ ≤ (1-invNat m)*((m:ℚ)/((m:ℚ)-1)) :=
            mul_le_mul_of_nonneg_left (price m (mem_filter.mp hm).1) (sub_nonneg.mpr (clamp m hm).2)
         _ = 1 := by unfold invNat; field_simp [(by linarith : (m:ℚ)≠0),(by linarith : (m:ℚ)-1≠0)]
  have tailbound := gain_bound (D:=T) invNat (fun m => weight (2*m-1)) clamp
    (fun m hm => zero_le_one.trans (one m (tail m hm).2.2)) unit tailmass passed.1
  have sub : K ⊆ C := fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,(actual m (mem_filter.mp hm).1).2.2⟩
  have cpos (m : ℕ) (hm : m∈C) : 1 ≤ weight (2*m-1) := one m (mem_filter.mp hm).2
  have cmp : (∏m∈K,weight (2*m-1)) ≤ ∏m∈C,weight (2*m-1) :=
    prod_le_prod_of_subset_of_one_le sub (fun m hm => zero_le_one.trans (cpos m (sub hm)))
      (fun m hm _ => cpos m hm)
  have cpos' : 0 ≤ (∏m∈C,weight (2*m-1))*pre :=
    mul_nonneg (prod_nonneg fun m hm => zero_le_one.trans (cpos m hm)) nonneg
  have tailpos : 0 ≤ ∏m∈T,weight (2*m-1) :=
    prod_nonneg fun m hm => zero_le_one.trans (one m (tail m hm).2.2)
  have split : (∏m∈M,weight (2*m-1)) = (∏m∈K,weight (2*m-1))*(∏m∈T,weight (2*m-1)) :=
    (prod_filter_mul_prod_filter_not M (fun m => m∈H) _).symm
  rw [split]
  calc
    _ = ((∏m∈K,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) := by ring
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp nonneg) tailpos
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(1/(1-left)) := mul_le_mul_of_nonneg_left tailbound cpos'
    _ = ((∏m∈C,weight (2*m-1))*pre)/(1-left) := by rw [one_div,div_eq_mul_inv]
    _ < target := (div_lt_iff₀ (by linarith [passed.1])).mpr passed.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes

/- A terminal product certificate from an independently bounded reciprocal sum. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes
open Finset

theorem certificate_of_mass (M H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ)
    (massUpper pre target : ℚ)
    (mass : ∑m∈H∪M, (fun x : ℕ => 1 / (x:ℚ)) m ≤ massUpper)
    (accepted : ∀m∈M, 2 ≤ m ∧ ok m = true)
    (one : ∀m, ok m=true → 1 ≤ weight (2*m-1))
    (price : ∀m∈M, weight (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1))
    (nonneg : 0 ≤ pre) (pass : (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H ok weight massUpper pre target) :
    (∏m∈M, weight (2*m-1))*pre < target := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let T := M.filter (fun m => m∉H)
  let K := M.filter (fun m => m∈H)
  let C := H.filter (fun m => ok m)
  let left := massUpper - ∑m∈H,invNat m
  have passed : left<1 ∧ (∏m∈C,weight (2*m-1))*pre < target*(1-left) := pass
  have dis : Disjoint H T := disjoint_left.mpr fun m hm hT => (mem_filter.mp hT).2 hm
  have cover : H ∪ T = H ∪ M := by
    ext m
    simp only [T,mem_union,mem_filter]
    tauto
  rw [← cover,sum_union dis] at mass
  have tailmass : ∑m∈T,invNat m ≤ left := by dsimp [left]; linarith
  have tail (m : ℕ) (hm : m∈T) := accepted m (mem_filter.mp hm).1
  have clamp (m : ℕ) (hm : m∈T) : 0 ≤ invNat m ∧ invNat m ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    dsimp [invNat]
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have unit (m : ℕ) (hm : m∈T) : (1-invNat m)*weight (2*m-1) ≤ 1 := by
    have ht : (2:ℚ) ≤ m := by exact_mod_cast (tail m hm).1
    calc _ ≤ (1-invNat m)*((m:ℚ)/((m:ℚ)-1)) :=
            mul_le_mul_of_nonneg_left (price m (mem_filter.mp hm).1) (sub_nonneg.mpr (clamp m hm).2)
         _ = 1 := by unfold invNat; field_simp [(by linarith : (m:ℚ)≠0),(by linarith : (m:ℚ)-1≠0)]
  have tailbound := gain_bound (D:=T) invNat (fun m => weight (2*m-1)) clamp
    (fun m hm => zero_le_one.trans (one m (tail m hm).2)) unit tailmass passed.1
  have sub : K ⊆ C := fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).2,(accepted m (mem_filter.mp hm).1).2⟩
  have cpos (m : ℕ) (hm : m∈C) : 1 ≤ weight (2*m-1) := one m (mem_filter.mp hm).2
  have cmp : (∏m∈K,weight (2*m-1)) ≤ ∏m∈C,weight (2*m-1) :=
    prod_le_prod_of_subset_of_one_le sub (fun m hm => zero_le_one.trans (cpos m (sub hm)))
      (fun m hm _ => cpos m hm)
  have headpos : 0 ≤ (∏m∈C,weight (2*m-1))*pre :=
    mul_nonneg (prod_nonneg fun m hm => zero_le_one.trans (cpos m hm)) nonneg
  have tailpos : 0 ≤ ∏m∈T,weight (2*m-1) :=
    prod_nonneg fun m hm => zero_le_one.trans (one m (tail m hm).2)
  have split : (∏m∈M,weight (2*m-1)) = (∏m∈K,weight (2*m-1))*(∏m∈T,weight (2*m-1)) :=
    (prod_filter_mul_prod_filter_not M (fun m => m∈H) _).symm
  rw [split]
  calc
    _ = ((∏m∈K,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) := by ring
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(∏m∈T,weight (2*m-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp nonneg) tailpos
    _ ≤ ((∏m∈C,weight (2*m-1))*pre)*(1/(1-left)) := mul_le_mul_of_nonneg_left tailbound headpos
    _ = ((∏m∈C,weight (2*m-1))*pre)/(1-left) := by rw [one_div,div_eq_mul_inv]
    _ < target := (div_lt_iff₀ (by linarith [passed.1])).mpr passed.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.Holes

/- Twelve half-denominators of residue one certify the base terminal product.
The admitted terminal primes in the table are 7, 19, 31 and 79. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem terminal_base_43_25 (D : Finset ℕ) (prime : ∀d∈D,d.Prime)
    (mod : ∀d∈D,d%3=1) (shape : ∀d∈D, ∃ j u v : ℕ,d+1=2^(j+1)*5^u*41^v) :
    (∏ d∈D, ((d:ℚ)+1)/((d:ℚ)-1)) ≤ 43/25 := by
  let M := D.image (fun d => (d+1)/2)
  let H : Finset ℕ := {1,4,10,16,25,40,160,256,328,400,820,1024}
  let ok (m : ℕ) := decide (2*m-1).Prime
  let g (d : ℕ) := ((d:ℚ)+1)/((d:ℚ)-1)
  have inputs := smooth_base_inputs D g prime mod shape
  have actual (m : ℕ) (hm : m∈M) := inputs.2 m hm
  have hole : ∀m∈H,m≠0 ∧ m.primeFactors ⊆ ({2,5,41}:Finset ℕ) ∧ m%3=1 := by decide +kernel
  have sm (m : ℕ) (hm : m∈H∪M) : m≠0 ∧ m.primeFactors ⊆ ({2,5,41}:Finset ℕ) ∧ m%3=1 := by
    rcases mem_union.mp hm with a|a
    · exact hole m a
    · exact ⟨(actual m a).1,(actual m a).2.1,(actual m a).2.2.1⟩
  have mb := parity_base_sharp (X:=H∪M) (r:=1) (fun m hm => ⟨(sm m hm).1,(sm m hm).2.1⟩)
    (fun m hm => (sm m hm).2.2)
  have accept (m : ℕ) (hm : m∈M) : 2 ≤ m ∧ ok m = true := by
    have pr := (actual m hm).2.2.2
    exact ⟨by have := pr.two_le; omega,decide_eq_true pr⟩
  have one (m : ℕ) (hm : ok m = true) : 1 ≤ g (2*m-1) := by
    have hp : (2*m-1).Prime := of_decide_eq_true hm
    have ht : (1:ℚ) < (2*m-1:ℕ) := by exact_mod_cast hp.one_lt
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have price (m : ℕ) (hm : m∈M) : g (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1) := by
    have b := (accept m hm).1
    have eq : ((2*m-1 : ℕ):ℚ) = 2*(m:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have pos : (1:ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    apply le_of_eq
    dsimp [g]
    rw [eq]
    field_simp [(by linarith : (m:ℚ)-1≠0),(by linarith : 2*(m:ℚ)-1-1≠0)]
    ring
  have pass : (9389/6048-(∑m∈H,(1:ℚ)/m)<1) ∧
      (∏m∈H.filter (fun m => ok m),g (2*m-1))*1 < (43/25)*(1-(9389/6048-∑m∈H,(1:ℚ)/m)) := by decide +kernel
  have bound := Holes.certificate_of_mass M H ok g (9389/6048) 1 (43/25)
    (by change (∑m∈H∪M,(1:ℚ)/m) ≤ 9389/6048; simpa only [if_true] using mb)
    accept one price (by norm_num) pass
  change (∏d∈D,g d) ≤ 43/25
  rw [inputs.1]
  simpa only [mul_one] using bound.le

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The terminals with shifts supported by 2, 5 and 41 contribute at most 43/25. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem smooth_leaves_43 (L S : Finset ℕ)
    (leaf : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 1<q ∧
      ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) :
    (∏ q ∈ L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1),
      ((q:ℚ)+1)/((q:ℚ)-1)) ≤ 43/25 := by
  classical
  let E := S \ {5,41}
  let D := L.filter (fun q => ∃ z ∈ E, z ∣ q+1)
  let G := L \ D
  have gsub : G ⊆ L := sdiff_subset
  have shape (q : ℕ) (hq : q∈G) : ∃ j u v : ℕ, q+1=2^(j+1)*5^u*41^v := by
    obtain ⟨prime,mod,_,closed⟩ := leaf q (gsub hq)
    have notTwo : q≠2 := by intro e; norm_num [e] at mod
    obtain ⟨t,ht⟩ := prime.odd_of_ne_two notTwo
    have even : 2 ∣ q+1 := ⟨t+1,by omega⟩
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) even
    have cover : (q+1).primeFactors ⊆ ({2,5,41} : Finset ℕ) := by
      intro p hp
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
      by_cases eq : p=2
      · simp [eq]
      have ps := closed p pp eq dv
      by_contra no
      have extra : p∈E := mem_sdiff.mpr ⟨ps,fun hit => no (mem_insert_of_mem hit)⟩
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨gsub hq,p,extra,dv⟩)
    have expand := prod_subset (f:=fun p => p^(q+1).factorization p) cover (by
      intro p _ absent
      have vz : (q+1).factorization p=0 := by simpa [← Finsupp.notMem_support_iff] using absent
      simp [vz])
    refine ⟨(q+1).factorization 2-1,(q+1).factorization 5,(q+1).factorization 41,?_⟩
    calc
      q+1 = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)).trans expand
      _ = _ := by
        rw [prod_insert (by decide),prod_insert (by decide),prod_singleton,
          Nat.sub_add_cancel (show 1 ≤ (q+1).factorization 2 from pos),Nat.mul_assoc]
  exact terminal_base_43_25 G (fun q hq => (leaf q (gsub hq)).1)
      (fun q hq => (leaf q (gsub hq)).2.1) shape

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The factor available at 7 sharpens the smooth terminal product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem smooth_leaves_erase_seven (L S : Finset ℕ)
    (leaf : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 1<q ∧
      ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) :
    (∏ q ∈ (L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1)).erase 7,
      ((q:ℚ)+1)/((q:ℚ)-1)) ≤ (43/25)*(3/4) := by
  classical
  let B := ({5,41} : Finset ℕ)
  let D := L.filter (fun q => ∃ z ∈ S \ B, z ∣ q+1)
  let G := L \ D
  let H := G.erase 7
  let g (q : ℕ) := ((q:ℚ)+1)/((q:ℚ)-1)
  have fresh (q : ℕ) (hq : q∈insert 7 H) :
      q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈B := by
    rcases mem_insert.mp hq with rfl | hH
    · refine ⟨by decide,by decide,by decide,?_⟩
      intro c hc hne hd
      have dv : c ∣ 2^3 := hd
      exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp
        (hc.dvd_of_dvd_pow dv)))
    · obtain ⟨inL,outD⟩ := mem_sdiff.mp (mem_erase.mp hH).2
      obtain ⟨pr,md,lo,closed⟩ := leaf q inL
      refine ⟨pr,md,lo,?_⟩
      intro c hc hne hd
      by_contra outB
      exact outD (mem_filter.mpr ⟨inL,c,mem_sdiff.mpr ⟨closed c hc hne hd,outB⟩,hd⟩)
  have upper := smooth_leaves_43 (insert 7 H) B fresh
  have allSmooth : (insert 7 H) \ (insert 7 H).filter
      (fun q => ∃ z ∈ B \ ({5,41} : Finset ℕ), z ∣ q+1) = insert 7 H := by simp [B]
  rw [allSmooth,prod_insert (show 7 ∉ H from notMem_erase _ _)] at upper
  change g 7 * (∏ q∈H,g q) ≤ 43/25 at upper
  have seven : g 7 = 4/3 := by norm_num [g]
  rw [seven] at upper
  change (∏ q∈H,g q) ≤ (43/25)*(3/4)
  linarith

theorem smooth_leaves_seven (L S : Finset ℕ)
    (leaf : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 1<q ∧
      ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) :
    (∏ q ∈ L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1),
      (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ (43/25)*(16/17) := by
  classical
  let G := L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1)
  let g (q : ℕ) := ((q:ℚ)+1)/((q:ℚ)-1)
  have old := smooth_leaves_erase_seven L S leaf
  change (∏ q∈G.erase 7,g q) ≤ (43/25)*(3/4) at old
  have eq : (∏ q∈G.erase 7,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) = ∏ q∈G.erase 7,g q := by
    exact prod_congr rfl (fun q hq => by simp [g, (mem_erase.mp hq).1])
  change (∏ q∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ (43/25)*(16/17)
  by_cases mem : 7 ∈ G
  · rw [← mul_prod_erase G (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) mem,eq]
    change (64/51 : ℚ) * (∏q∈G.erase 7,g q) ≤ _
    linarith
  · rw [erase_eq_of_notMem mem] at eq old
    rw [eq]
    linarith

theorem smooth_leaves_no_seven (L S : Finset ℕ)
    (leaf : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 1<q ∧
      ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) (no : 7 ∉ L) :
    (∏ q ∈ L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1),
      ((q:ℚ)+1)/((q:ℚ)-1)) ≤ (43/25)*(3/4) := by
  have h := smooth_leaves_erase_seven L S leaf
  have n : 7 ∉ L \ L.filter (fun q => ∃ z ∈ S \ {5,41}, z ∣ q+1) :=
    fun m => no (mem_sdiff.mp m).1
  rwa [erase_eq_of_notMem n] at h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- A binary component supplying 25 excludes every other supply of 5
when the valuation of the unitary perfect number at 5 is two. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem no_other_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (binary : padicValNat 2 n % 20=10) (five : n.factorization 5=2)
    {p : ℕ} (pn : p∈n.primeFactors) (p2 : p≠2) :
    ¬5 ∣ 1+p^n.factorization p := by
  let a := n.factorization 2
  have modA : a%20=10 := by simpa [a,Nat.factorization_def n Nat.prime_two] using binary
  have eq : a=10+20*(a/20) := by omega
  have mod20 : Nat.ModEq 25 (2^20) 1 := by decide
  have div : 25 ∣ 1+2^a := by
    have m := (Nat.ModEq.refl (2^10)).mul (mod20.pow (a/20))
    rw [one_pow,mul_one,←pow_mul,←pow_add,←eq] at m
    apply Nat.dvd_of_mod_eq_zero
    have e : (1+2^a)%25=(1+2^10)%25 := (Nat.ModEq.refl 1).add m
    exact e.trans (by decide)
  have pm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have sub : ({2,p}:Finset ℕ) ⊆ n.primeFactors := by simpa [Finset.insert_subset_iff,pn] using pm
  intro new
  have supply := Finset.prod_dvd_prod_of_subset _ _ (fun z : ℕ => 1+z^n.factorization z) sub
  rw [Finset.prod_pair p2.symm,prod_eq_two_mul hn] at supply
  have d125 : 5^3 ∣ n := (by decide : Nat.Coprime (5^3) 2).dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul div new).trans supply)
  have pp : Nat.Prime 5 := by decide
  have low := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp d125
  omega

theorem no_simple_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (binary : padicValNat 2 n % 20=10) (five : n.factorization 5=2)
    {p : ℕ} (pn : p∈n.primeFactors) (p2 : p≠2) (one : n.factorization p=1) :
    ¬5 ∣ p+1 := by
  simpa only [one,pow_one,Nat.add_comm 1] using no_other_five hn binary five pn p2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Uniform lower bounds for the reciprocal mass of repeats other than 5 and 41. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem physical_mass_twelfth {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (a10 : 10≤padicValNat 2 n)
    (ordinary : ∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (fortyone : 41∈S) :
    (1/12:ℚ) < ∑ z∈S \ ({5,41}:Finset ℕ), (1:ℚ)/z := by
  classical
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  obtain ⟨L,lin,_,leaf,balance⟩ := physical_leaves_tightSeven hn two support ordinary
  apply mass_of_scaled_seven_cap support no3 a10 five fortyone 1 (by norm_num)
    ⟨L,lin,leaf,by simpa only [mul_one] using balance⟩ _ ((43/25)*(16/17)) (by norm_num) (by norm_num) (by norm_num)
  intro T pin valid
  rw [one_mul]
  exact smooth_leaves_seven T S valid

theorem low_five_mass_eighth {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (a10 : 10≤padicValNat 2 n)
    (ordinary : ∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (fortyone : 41∈S)
    (binary : padicValNat 2 n % 20=10) (saturated : n.factorization 5=2) :
    (1/8:ℚ) < ∑ z∈S \ ({5,41}:Finset ℕ), (1:ℚ)/z := by
  classical
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  obtain ⟨L,lin,_,leaf,balance⟩ := physical_leaves_tightSeven hn two support ordinary
  apply mass_of_scaled_seven_cap support no3 a10 five fortyone 1 (by norm_num)
    ⟨L,lin,leaf,by simpa only [mul_one] using balance⟩ _ ((43/25)*(16/17)*(9/10)) (by norm_num) (by norm_num) (by norm_num)
  intro T pin valid
  rw [one_mul]
  let E := S \ ({5,41} : Finset ℕ)
  let D := T.filter (fun q => ∃z∈E,z∣q+1)
  let G := T \ D
  have sp (p : ℕ) (hp : p∈S) := (support p).mp hp
  have outside : 19 ∉ T := by
    intro mem
    obtain ⟨pn,ne,one⟩ := pin 19 mem
    exact no_simple_five hn binary saturated pn ne one (by decide)
  have forced (c : ℕ) (prime : c.Prime) (odd : c≠2) (dvd : c∣19+1) : c=5 := by
    have factor : c∣4*5 := dvd
    rcases prime.dvd_mul.mp factor with a|a
    · have le := Nat.le_of_dvd (by decide : 0<4) a
      interval_cases c <;> norm_num at *
    · exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp a
  have noExtra : ¬∃ z∈E, z∣19+1 := by
    rintro ⟨z,hz,d⟩
    obtain ⟨mem,nmem⟩ := mem_sdiff.mp hz
    have data := sp z mem
    exact nmem (by simp [forced z data.1 data.2.1 d])
  have fresh (q : ℕ) (hq : q∈insert 19 T) : q.Prime ∧ q%3=1 ∧ 1<q ∧
      ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S := by
    rcases mem_insert.mp hq with rfl|mem
    · exact ⟨by decide,by decide,by decide,fun c pr ne d => (forced c pr ne d) ▸ five⟩
    · exact valid q mem
  have enlarge : (insert 19 T) \ (insert 19 T).filter (fun q => ∃ z∈E,z∣q+1) = insert 19 G := by
    ext q
    by_cases eq : q=19
    · subst q
      simp [noExtra]
    · simp [G,D,eq,E]
  have upper := smooth_leaves_seven (insert 19 T) S fresh
  change (∏q∈(insert 19 T) \ (insert 19 T).filter (fun t => ∃ z∈E,z∣t+1), (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ _ at upper
  rw [enlarge,prod_insert (fun h => outside (mem_sdiff.mp h).1)] at upper
  have price : (if (19:ℕ)=7 then (64/51 : ℚ) else (((19:ℕ):ℚ)+1)/(((19:ℕ):ℚ)-1)) = 10/9 := by norm_num
  rw [price] at upper
  change (∏q∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) ≤ _
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The terminal witness with its exact repeated components. Isolating the
5-component recovers the factor (1+5⁻⁴)/(1+5⁻²) when its exponent is at least four. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem physical_leaves_tightSeven_raw {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∣ n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) :
    ∃ L : Finset ℕ, (∀ q∈L, q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) ∧ Disjoint L S ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n)) *
        (((∏ z∈S,(1+z^n.factorization z) : ℕ):ℚ) / ((∏ z∈S,z^n.factorization z : ℕ):ℚ)) * ∏ q∈L, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  have source (p : ℕ) (hp : p∈S) := (support p).mp hp
  have zpf {p : ℕ} (hp : p∈S) : p∈T := by
    obtain ⟨pp,p2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,
      (dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have hs (r : ℕ) (hr : r∈n.primeFactors) (r2 : r≠2) (out : r∉S) : n.factorization r=1 := by
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact out ((support r).mpr ⟨pp,r2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (·∈S)=S := by
    ext r
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨zpf h,h⟩⟩
  have E := kernel_balance hn two hs
  change (2^n.factorization 2+1)*(∏ z∈T.filter (·∈S),(1+z^n.factorization z))*(∏ p∈P,(p+1)) =
    2^(n.factorization 2+1)*(∏ z∈T.filter (·∈S),z^n.factorization z)*(∏ p∈P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c∣∏ z∈S,z^n.factorization z) : c∈S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pin {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨pf,out⟩ := mem_filter.mp hp
    obtain ⟨ne,mem⟩ := mem_erase.mp pf
    exact ⟨mem,ne,hs p mem ne out⟩
  have pp (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pin hp).1,(pin hp).2.1⟩
  have mod (p : ℕ) (hp : p∈P) := ordinary p (pin hp).1 (pin hp).2.1 (pin hp).2.2
  have Kpos := Finset.prod_pos (s:=S) (f:=fun z => z^n.factorization z)
    (fun z hz => pow_pos (source z hz).1.pos _)
  have K'pos : 0 < ∏ z∈S, (1+z^n.factorization z) := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨L,sub,term,_,lower⟩ := seven_master_leaves pp mod hK Kpos K'pos E
  refine ⟨L,fun _ hq => pin (sub hq),
    Finset.disjoint_left.mpr (fun _ hq => (mem_filter.mp (sub hq)).2),?_,?_⟩
  · exact fun q hq => ⟨(pp q (sub hq)).1,mod q (sub hq),(pp q (sub hq)).1.one_lt,term q hq⟩
  · rw [←Nat.factorization_def n Nat.prime_two]
    exact lower

theorem repeated_ratio_high_five {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (five : 5∈S) (high : 4≤n.factorization 5) :
    ((∏ z∈S,(1+z^n.factorization z) : ℕ):ℚ) / ((∏ z∈S,z^n.factorization z : ℕ):ℚ) ≤
      (313/325)*(∏ z∈S,(1+1/(z:ℚ)^2)) := by
  let f (z : ℕ) : ℚ := (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z
  let r (z : ℕ) : ℚ := 1+1/(z:ℚ)^2
  have cap (z k : ℕ) (pr : z.Prime) (threshold : k≤n.factorization z) :
      f z ≤ 1+1/(z:ℚ)^k := by
    have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0:ℚ)<z := by linarith
    have h := one_div_le_one_div_of_le (pow_pos zp k) (pow_le_pow_right₀ one threshold)
    dsimp only [f]
    rw [add_div,div_self (pow_pos zp _).ne']
    linarith
  have step : f 5 ≤ (313/325)*r 5 := (cap 5 4 (by decide) high).trans (by norm_num [r])
  have tail : (∏ z∈S.erase 5,f z) ≤ ∏ z∈S.erase 5,r z := by
    apply prod_le_prod (fun z _ => by dsimp [f]; positivity)
    intro z hz
    obtain ⟨pr,_,sq⟩ := (support z).mp (mem_of_mem_erase hz)
    exact cap z 2 pr ((pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq)
  push_cast
  rw [←prod_div_distrib]
  change (∏ z∈S,f z) ≤ (313/325)*(∏ z∈S,r z)
  rw [←mul_prod_erase S f five,←mul_prod_erase S r five]
  calc
    _ ≤ ((313/325)*r 5)*(∏ z∈S.erase 5,r z) :=
      mul_le_mul step tail (prod_nonneg (fun z _ => by dsimp [f]; positivity)) (by norm_num [r])
    _ = _ := by ring

theorem physical_leaves_tightSeven_high {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ordinary : ∀ p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (high : 4≤n.factorization 5) :
    ∃ L : Finset ℕ, (∀ q∈L,q∈n.primeFactors ∧ q≠2 ∧ n.factorization q=1) ∧ Disjoint L S ∧
      (∀ q∈L,q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈S) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^(padicValNat 2 n))*(313/325)*
        (∏z∈S,(1+1/(z:ℚ)^2))*(∏q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q) := by
  obtain ⟨L,lin,dis,leaf,bound⟩ := physical_leaves_tightSeven_raw hn
    (two_dvd_of_isUnitaryPerfect hn) support ordinary
  refine ⟨L,lin,dis,leaf,bound.trans ?_⟩
  have cap := repeated_ratio_high_five hn support five high
  have pos := prod_nonneg (s:=L) (fun q hq => zero_le_one.trans (tightSeven_bounds (leaf q hq).2.2.1).1)
  rw [mul_assoc (1+1/(2:ℚ)^(padicValNat 2 n)) (313/325)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (by positivity)) pos

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The contribution of 5 decreases from 26/25 to at most 626/625 when its
exponent is at least four. The sharpened terminal at 7 supplies a uniform gap. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem high_five_mass_tenth {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (a10 : 10 ≤ padicValNat 2 n)
    (ordinary : ∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1)
    (five : 5∈S) (fortyone : 41∈S) (high : 4 ≤ n.factorization 5) :
    (1/10:ℚ) < ∑ z∈S\({5,41}:Finset ℕ),(1:ℚ)/z := by
  classical
  obtain ⟨L,lin,_,leaf,bound⟩ := physical_leaves_tightSeven_high hn support ordinary five high
  apply mass_of_scaled_seven_cap support no3 a10 five fortyone (313/325) (by norm_num)
    ⟨L,lin,leaf,bound⟩ _ ((313/325)*((43/25)*(16/17))) (by norm_num) (by norm_num) (by norm_num)
  intro T _ valid
  exact mul_le_mul_of_nonneg_left (smooth_leaves_seven T S valid) (by norm_num)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- The binary supply of 5 at exponents congruent to 10 modulo 20,
and the exact total obtained by adjoining all odd suppliers. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem binary_supply_five (a : ℕ) (hit : a%20=10) :
    (1+2^a).factorization 5 = 2 + padicValNat 5 (a/10) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e : a=10*(a/10) := by omega
  have odd : Odd (a/10) := Nat.odd_iff.mpr (by omega)
  have base : padicValNat 5 (2^10+1)=2 := by
    rw [← Nat.factorization_def _ (by decide : Nat.Prime 5)]
    decide +kernel
  have lte := padicValNat.pow_add_pow (p:=5) (x:=2^10) (y:=1) (by decide)
    (by decide) (by decide) odd
  rw [one_pow,base] at lte
  rw [Nat.factorization_def _ (by decide : Nat.Prime 5),add_comm 1]
  conv_lhs => rw [e,pow_mul]
  exact lte

theorem exact_five_ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hit : padicValNat 2 n%20=10) :
    n.factorization 5 = 2+padicValNat 5 (padicValNat 2 n/10)+
      ∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization 5 := by
  have sum : (∑ p∈n.primeFactors,(1+p^n.factorization p).factorization 5)=n.factorization 5 := by
    rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors) => by omega),
      prod_eq_two_mul hn,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2)]
  have pm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  rw [←add_sum_erase _ _ pm,Nat.factorization_def n Nat.prime_two,binary_supply_five _ hit] at sum
  exact sum.symm

theorem five_exp_two_excludes_five_in_quotient {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hit : padicValNat 2 n%20=10) (e : n.factorization 5=2) :
    ¬5∣padicValNat 2 n/10 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have sum := exact_five_ledger hn hit
  have nz : padicValNat 2 n/10≠0 := by omega
  intro div
  have nonzero := (dvd_iff_padicValNat_ne_zero (p:=5) nz).mp div
  omega

theorem high_five_exp_forces_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hit : padicValNat 2 n%20=10) (e : 4≤n.factorization 5) :
    25∣padicValNat 2 n/10 ∨
      ∃ p∈n.primeFactors, p≠2 ∧ 5∣1+p^n.factorization p := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases found : ∃p∈n.primeFactors,p≠2 ∧ 5∣1+p^n.factorization p
  · exact Or.inr found
  have absent : (∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization 5)=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd fun dvd =>
      found ⟨p,mem_of_mem_erase hp,ne_of_mem_erase hp,dvd⟩
  have sum := exact_five_ledger hn hit
  rw [absent,add_zero] at sum
  have nz : padicValNat 2 n/10≠0 := by omega
  exact Or.inl ((padicValNat_dvd_iff_le (p:=5) (n:=2) nz).mpr (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Separate the two ways the repeated prime 5 can occur after bounding the mass of the other repeated primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let E := S \ ({5,41}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    ¬3∣n → 130≤a → a%20=10 → a%820≠410 → 5∈S → 41∈S →
    (∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) →
    (∀p∈n.primeFactors, p%3=2 → n.factorization p%2=0) →
    (∃z∈S, z%3=2 ∧ z∣2^a+1) → n.primeFactors.card%2=1 →
    (∀z∈S,z^2∣2^a+1 ∨ ∃q∈n.primeFactors,q≠2 ∧ q≠z ∧ z∣1+q^n.factorization q) →
    (∃q∈n.primeFactors, q∉S ∧ n.factorization q=1 ∧ q%246=163 ∧ 163≤q ∧ 41∣1+q) →
    3≤E.card →
    (∀ z∈E, ∀ w∈E, z≠w → (1/280:ℚ)<∑ p∈(E.erase z).erase w,(1:ℚ)/p) →
    n.factorization 5=2 → ¬5∣a/10 →
    (∀p∈n.primeFactors, p≠2 → ¬5∣1+p^n.factorization p) →
    (1/8:ℚ)<∑p∈E,(1:ℚ)/p → a≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let E := S \ ({5,41}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    ¬3∣n → 130≤a → a%20=10 → a%820≠410 → 5∈S → 41∈S →
    (∀p∈n.primeFactors, p≠2 → n.factorization p=1 → p%3=1) →
    (∀p∈n.primeFactors, p%3=2 → n.factorization p%2=0) →
    (∃z∈S, z%3=2 ∧ z∣2^a+1) → n.primeFactors.card%2=1 →
    (∀z∈S,z^2∣2^a+1 ∨ ∃q∈n.primeFactors,q≠2 ∧ q≠z ∧ z∣1+q^n.factorization q) →
    (∃q∈n.primeFactors, q∉S ∧ n.factorization q=1 ∧ q%246=163 ∧ 163≤q ∧ 41∣1+q) →
    3≤E.card →
    (∀ z∈E, ∀ w∈E, z≠w → (1/280:ℚ)<∑ p∈(E.erase z).erase w,(1:ℚ)/p) →
    4≤n.factorization 5 →
    (25∣a/10 ∨ ∃p∈n.primeFactors,p≠2 ∧ 5∣1+p^n.factorization p) →
    (1/10:ℚ)<∑p∈E,(1:ℚ)/p → a≤A

theorem reduce_from_mass
    (mass : ∀ {n : ℕ} {S : Finset ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → ¬3∣n → 5∈S → 41∈S →
      130≤padicValNat 2 n → padicValNat 2 n%20=10 →
      (∀p∈n.primeFactors,p≠2 → n.factorization p=1 → p%3=1) →
      let E := S \ ({5,41}:Finset ℕ)
      3≤E.card ∧ ∀z∈E,∀w∈E,z≠w → (1/280:ℚ)<∑p∈(E.erase z).erase w,(1:ℚ)/p) :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S support _ _ no3 early ordinary even seed parity donors binary five forty off simple
  obtain ⟨rank,deleted⟩ := mass hn support no3 five forty early binary ordinary
  have a10 : 10≤padicValNat 2 n := by omega
  by_cases sat : n.factorization 5=2
  · have small := low_five_mass_eighth hn support no3 a10 ordinary five forty binary sat
    have closed := hA n S hn support no3 early binary off five forty ordinary even seed parity
      donors simple rank deleted sat (five_exp_two_excludes_five_in_quotient hn binary sat)
      (fun _ hp h2 => no_other_five hn binary sat hp h2) small
    exact closed.trans (le_max_left _ _)
  · obtain ⟨pr,_,sq⟩ := (support 5).mp five
    have lower := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have vp := even 5 (Nat.mem_primeFactors.mpr ⟨pr,
      (dvd_pow_self 5 (by decide : 2≠0)).trans sq,hn.2.ne'⟩) (by decide)
    have four : 4≤n.factorization 5 := by omega
    have small := high_five_mass_tenth hn support no3 a10 ordinary five forty four
    have closed := hB n S hn support no3 early binary off five forty ordinary even seed parity
      donors simple rank deleted four (high_five_exp_forces_supply hn binary four) small
    exact closed.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

private theorem signed_expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏p∈S,p^n.factorization p := by
  calc n = ∏p∈n.primeFactors,p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have z : n.factorization p = 0 := by
        by_contra he
        exact hp ((Nat.support_factorization n) ▸ Finsupp.mem_support_iff.mpr he)
      simp [z]

theorem residueSign_eq (p : ℕ) :
    (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p = if p%3=1 then 1 else if p%3=2 then -1 else 0 := rfl

theorem residueSign_bounds (p : ℕ) : -1 ≤ (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p ∧ (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p ≤ 1 := by
  by_cases one : p%3=1 <;> by_cases two : p%3=2 <;> simp [one,two]

private theorem signed_geometric (k p : ℕ) (hp : 2≤p) (t : ℚ) (ht : -1≤t) (ut : t≤1) :
    0 ≤ ∑i∈range (2*k), (t/(p:ℚ))^i ∧
    (∑i∈range (2*k),(t/(p:ℚ))^i) ≤ (p:ℚ)/((p:ℚ)-t) := by
  let r := t/(p:ℚ)
  have hp' : 1 < (p:ℚ) := by exact_mod_cast (by omega : 1<p)
  have pos : 0 < (p:ℚ) := by linarith
  have lo : -1 < r := (lt_div_iff₀ pos).mpr (by linarith)
  have hi : r < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have pow0 : 0≤r^(2*k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have pow1 : r^(2*k)≤1 := by
    rw [pow_mul]
    apply pow_le_one₀ (sq_nonneg _)
    nlinarith [mul_nonneg (show 0≤1+r by linarith) (show 0≤1-r by linarith)]
  let s := ∑i∈range (2*k),r^i
  have e : s*(r-1)=r^(2*k)-1 := geom_sum_mul r (2*k)
  have h : s = (1-r^(2*k))/(1-r) := (eq_div_iff (by linarith)).mpr (by linarith)
  change (0 : ℚ) ≤ s ∧ s ≤ (p:ℚ)/((p:ℚ)-t)
  rw [h]
  refine ⟨div_nonneg (sub_nonneg.mpr pow1) (by linarith),?_⟩
  calc (1-r^(2*k))/(1-r) ≤ 1/(1-r) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = (p:ℚ)/((p:ℚ)-t) := by
      apply (div_eq_div_iff (by linarith) (by linarith)).mpr
      dsimp [r]; field_simp

theorem signed_smooth_mass {B X : Finset ℕ} (base : ∀p∈B,2≤p)
    (smooth : ∀m∈X,m≠0 ∧ m.primeFactors⊆B) (one : ∀m∈X,m%3=1) :
    (∑m∈X,1/(m:ℚ)) ≤ ((∏p∈B,(p:ℚ)/((p:ℚ)-1))+(∏p∈B,(fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p))/2 := by
  classical
  let signedInv (x : ℕ) : ℚ := 1/(x:ℚ)
  let ordinaryGeom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let rawSign := (fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0)
  let residueSign : ℕ →* ℚ := {
    toFun := rawSign
    map_one' := by decide
    map_mul' a b := by
      have h (u v : Fin 3) : rawSign (u.val*v.val) = rawSign u.val * rawSign v.val := by
        fin_cases u <;> fin_cases v <;> norm_num [rawSign,Fin.val_zero]
      have red (n : ℕ) : rawSign (n%3) = rawSign n := by simp [rawSign]
      calc rawSign (a*b) = rawSign ((a*b)%3) := (red _).symm
        _ = rawSign ((a%3)*(b%3)) := by rw [Nat.mul_mod a b 3,red]
        _ = rawSign (a%3) * rawSign (b%3) :=
              h ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩
        _ = rawSign a * rawSign b := by rw [red,red]
  }
  let signedGeom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-residueSign p)
  have sign_eval (p : ℕ) :
      residueSign p = if p%3=1 then 1 else if p%3=2 then -1 else 0 := rfl
  have sign_bounds (p : ℕ) : -1≤residueSign p ∧ residueSign p≤1 := residueSign_bounds p
  change (∑m∈X,1/(m:ℚ)) ≤ ((∏p∈B,(p:ℚ)/((p:ℚ)-1))+(∏p∈B,signedGeom p))/2
  let k := X.sup (fun n => B.sup (fun p => n.factorization p)) + 1
  let f (n : ℕ) (p : B) := n.factorization p.val
  let d (g : B → ℕ) := ∏p : B,p.val^(g p)
  let w (g : B → ℕ) : ℚ := ∏p : B,(1/(p.val:ℚ))^(g p)
  let a (g : B → ℕ) : ℚ := ∏p : B,(residueSign p.val/(p.val:ℚ))^(g p)
  let box := Fintype.piFinset (fun _ : B => range (2*k))
  have de (n : ℕ) (hn : n∈X) : d (f n)=n :=
    (Finset.prod_coe_sort B (fun p => p^n.factorization p)).trans
      (signed_expand (smooth n hn).1 (smooth n hn).2).symm
  have we (g : B → ℕ) : w g = signedInv (d g) := by
    simp [w,signedInv,d,one_div,inv_pow,Finset.prod_inv_distrib]
  have ae (g : B → ℕ) : a g = residueSign (d g) * w g := by
    simp [a,w,d,map_prod,map_pow,div_eq_mul_inv,mul_pow,Finset.prod_mul_distrib]
  have nonneg (g : B → ℕ) : 0≤w g+a g := by
    rw [ae,←one_add_mul]
    exact mul_nonneg (by linarith [(sign_bounds (d g)).1])
      (prod_nonneg fun p _ => by positivity)
  have inj : Set.InjOn f X := by
    intro m hm n hn h
    exact (de m hm).symm.trans ((congrArg d h).trans (de n hn))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun q => n.factorization q) p.property).trans
      (Finset.le_sup (f:=fun x => B.sup (fun q => x.factorization q)) hn)
    change n.factorization p.val ∈ range (2*(X.sup (fun n => B.sup (fun p => n.factorization p))+1))
    exact mem_range.mpr (by omega)
  have small : ∑g∈X.image f,(w g+a g) = 2*∑n∈X,signedInv n := by
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [ae,we,de n hn,sign_eval,if_pos (one n hn)]
    ring
  have full (h : B → ℚ) (hlo : ∀p,-1≤h p) (hhi : ∀p,h p≤1) :
      (∑g∈box,∏p : B,(h p/(p.val:ℚ))^(g p)) ≤
      ∏p : B,(p.val:ℚ)/((p.val:ℚ)-h p) := by
    calc _ = ∏p : B,∑j∈range (2*k),(h p/(p.val:ℚ))^j :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ _ := prod_le_prod
        (fun p _ => (signed_geometric k p.val (base _ p.property) (h p) (hlo p) (hhi p)).1)
        (fun p _ => (signed_geometric k p.val (base _ p.property) (h p) (hlo p) (hhi p)).2)
  have ub : (∑g∈box,w g) ≤ ∏p∈B,ordinaryGeom p := by
    change (∑g∈box,∏p : B,((1:ℚ)/(p.val:ℚ))^(g p)) ≤ _
    exact (full (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)).trans_eq
      (Finset.prod_coe_sort B ordinaryGeom)
  have sb : (∑g∈box,a g) ≤ ∏p∈B,signedGeom p := by
    change (∑g∈box,∏p : B,(residueSign p.val/(p.val:ℚ))^(g p)) ≤ _
    exact (full (fun p => residueSign p.val) (fun p => (sign_bounds p.val).1)
      (fun p => (sign_bounds p.val).2)).trans_eq (Finset.prod_coe_sort B signedGeom)
  have dom := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => nonneg g)
  rw [small,sum_add_distrib] at dom
  change (∑n∈X,signedInv n) ≤ ((∏p∈B,ordinaryGeom p)+(∏p∈B,signedGeom p))/2
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

theorem geomCap_antitone {T z : ℕ} (hT : 2 ≤ T) (hz : T ≤ z) :
    (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T := by
  have h₁ : (1 : ℚ) < T := by exact_mod_cast (by omega : 1 < T)
  have h₂ : (T : ℚ) ≤ z := by exact_mod_cast hz
  apply (div_le_div_iff₀ (by linarith : 0 < (z : ℚ) - 1) (sub_pos.mpr h₁)).2
  nlinarith

theorem repeatCap_antitone {T z : ℕ} (hT : 2 ≤ T) (hz : T ≤ z) :
    (fun p : ℕ => 1 + 1 / (p : ℚ)^2) z ≤ (fun p : ℕ => 1 + 1 / (p : ℚ)^2) T := by
  have h₁ : (0 : ℚ) < T := by exact_mod_cast (by omega : 0 < T)
  have h₂ : (T : ℚ) ≤ z := by exact_mod_cast hz
  dsimp only
  gcongr

theorem total_geom_cap {T W z w : ℕ} (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) :
    (41/16 : ℚ) * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w ≤ (41/16 : ℚ) * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W := by
  have geom_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
    have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr h)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (geomCap_antitone hT hz) (by norm_num))
    (geomCap_antitone hW hw) (geom_nonneg (hW.trans hw))
    (mul_nonneg (by norm_num) (geom_nonneg hT))

theorem abundance_cap {a T W z w : ℕ} (ha : 125 ≤ a) (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (5 : ℚ) ^ 2) * (1 + 1 / (41 : ℚ) ^ 2) *
        (fun p : ℕ => 1 + 1 / (p : ℚ)^2) z * (fun p : ℕ => 1 + 1 / (p : ℚ)^2) w ≤
    (1 + 1 / (2 : ℚ) ^ 125) * (1 + 1 / (5 : ℚ) ^ 2) * (1 + 1 / (41 : ℚ) ^ 2) *
        (fun p : ℕ => 1 + 1 / (p : ℚ)^2) T * (fun p : ℕ => 1 + 1 / (p : ℚ)^2) W := by
  have h₂ : 1 / (2 : ℚ)^a ≤ 1 / (2 : ℚ)^125 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have h₃ := repeatCap_antitone hT hz
  have h₄ := repeatCap_antitone hW hw
  gcongr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

private theorem signed_geom_le {p : ℕ} (hp : 2 ≤ p) : (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  by_cases h : p % 3 = 2
  · simp only [if_pos h]
    have two : (2 : ℚ) ≤ p := by exact_mod_cast hp
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  · simp [h]

private theorem sign_cap_bound {T z : ℕ} {K : Finset ℕ} (hT : 2 ≤ T)
    (hz : T ≤ z) (fixed : T ∈ K → T = z) : (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z ≤ (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K := by
  by_cases h : T ∈ K ∧ T % 3 = 2
  · have same := fixed h.1
    subst z
    simp [h]
  · simp only [if_neg h]
    exact (signed_geom_le (hT.trans hz)).trans (geomCap_antitone hT hz)

private theorem geom_cap_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have one : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr one)

private theorem signed_geom_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p := by
  dsimp only
  split
  · positivity
  · exact geom_cap_nonneg hp

private theorem sign_cap_nonneg {p : ℕ} (K : Finset ℕ) (hp : 2 ≤ p) : 0 ≤ (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p K := by
  dsimp only
  split
  · positivity
  · exact geom_cap_nonneg hp

theorem signed_pair_mass_cap {T W z w : ℕ} {K : Finset ℕ} (hT : 2 ≤ T) (hW : 2 ≤ W)
    (hz : T ≤ z) (hw : W ≤ w) (fixT : T ∈ K → T = z) (fixW : W ∈ K → W = w) :
    (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w + 205/378 * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) w) / 2
      ≤ (fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K := by
  dsimp only
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add (total_geom_cap hT hW hz hw)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (sign_cap_bound hT hz fixT) (by norm_num))
    (sign_cap_bound hW hw fixW) (signed_geom_nonneg (hW.trans hw))
    (mul_nonneg (by norm_num) (sign_cap_nonneg K hT))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Apply the residue-one smooth-mass estimate to both the holes and the actual half-denominators. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem signed_pair_terminal_budget_of_data {a z w : ℕ} (ha : 125 ≤ a)
    (zp : z.Prime) (wp : w.Prime) (low : 7 ≤ z) (zw : z < w)
    (z41 : z ≠ 41) (w41 : w ≠ 41) (M : Finset ℕ)
    (actual : ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w} : Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w} : Finset ℕ))
    (data : ∃ T W : ℕ, ∃ K H : Finset ℕ, 2 ≤ T ∧ 2 ≤ W ∧ T ≤ z ∧ W ≤ w ∧
      K ⊆ {z,w} ∧ (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m ∈ H, m ≠ 0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ) ∪ K) ∧
      (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H (fun m => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K))
        (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ((fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K)
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) T*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) W)
        (197/100)) :
    (∏ m ∈ M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
      ((1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) < 197/100 := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  obtain ⟨T,W,K,H,hT,hW,hz,hw,ksub,fixT,fixW,holes,pass⟩ := data
  let B := insert 2 ({5,41,z,w} : Finset ℕ)
  let ok (m : ℕ) := decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K)
  have well (p : ℕ) (hp : p ∈ B) : 2 ≤ p := by
    simp only [B, mem_insert, mem_singleton] at hp
    omega
  have ks : K ⊆ ({5,41,z,w} : Finset ℕ) := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem (ksub hp))
  have sub : ({2,5,41} : Finset ℕ) ∪ K ⊆ B := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · simp only [B, mem_insert, mem_singleton] at *
      tauto
    · exact mem_insert_of_mem (ks hp)
  have certified_input (m : ℕ) (hm : m ∈ H∪M) : m≠0 ∧ m.primeFactors ⊆ B ∧ m%3=1 := by
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨nz,r,s⟩ := holes m hm
      exact ⟨nz,s.trans sub,r⟩
    · obtain ⟨b,s,_,r,_⟩ := actual m hm
      exact ⟨by omega,s,by omega⟩
  have all := signed_smooth_mass (B:=B) (X:=H∪M) well
    (fun m hm => ⟨(certified_input m hm).1,(certified_input m hm).2.1⟩)
    (fun m hm => (certified_input m hm).2.2)
  change (∑m∈H∪M, invNat m) ≤ ((∏p∈B, geom p)+(∏p∈B, (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p))/2 at all
  have z2 : (2:ℕ) ≠ z := by omega
  have z5 : (5:ℕ) ≠ z := by omega
  have w2 : (2:ℕ) ≠ w := by omega
  have w5 : (5:ℕ) ≠ w := by omega
  have split (f : ℕ → ℚ) : (∏ p ∈ B, f p) = f 2 * f 5 * f 41 * f z * f w := by
    simp [B,z2,z5,w2,w5,Ne.symm z41,Ne.symm w41,zw.ne]
    ring
  have normal : (∏ p ∈ B, geom p) = 41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w := by
    rw [split]
    change geom 2 * geom 5 * geom 41 * geom z * geom w = 41/16 * geom z * geom w
    rw [show geom 2 * geom 5 * geom 41 = 41/16 by norm_num [geom]]
  have signed_eq (p : ℕ) (pp : p.Prime) (big : 3 < p) : (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p = (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) p := by
    have r0 : p%3 ≠ 0 := by
      intro eq
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero eq)
      omega
    have r : p%3=1 ∨ p%3=2 := by omega
    rcases r with r|r <;> simp [r]
  have signed : (∏ p ∈ B, (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) p) = 205/378 * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) w := by
    have coeff : (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 2 * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 5 * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) 41 = (205/378:ℚ) := by
      norm_num
    refine (split (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p))).trans ?_
    calc
      _ = (205/378:ℚ) * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w :=
        congrArg (fun b : ℚ => b * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w) coeff
      _ = (205/378:ℚ) * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w :=
        congrArg (fun b : ℚ => (205/378:ℚ) * b * (fun p : ℕ => (p:ℚ)/((p:ℚ)-(fun n : ℕ => if n%3=1 then (1:ℚ) else if n%3=2 then -1 else 0) p)) w) (signed_eq z zp (by omega))
      _ = _ :=
        congrArg (fun b : ℚ => (205/378:ℚ) * (fun p : ℕ => if p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) z * b) (signed_eq w wp (by omega))
  rw [normal,signed] at all
  have mb := all.trans (signed_pair_mass_cap hT hW hz hw fixT fixW)
  have accepted (m : ℕ) (hm : m ∈ M) : 2 ≤ m ∧ ok m = true := by
    obtain ⟨b,_,p,r,out⟩ := actual m hm
    exact ⟨b,decide_eq_true ⟨p,r,fun h => out (ks h)⟩⟩
  have one (m : ℕ) (hm : ok m = true) : 1 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) := by
    have e : (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K := of_decide_eq_true hm
    exact (tightSeven_bounds e.1.one_lt).1
  have price (m : ℕ) (hm : m ∈ M) : (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1) := by
    obtain ⟨b,_,p,_,_⟩ := actual m hm
    apply (tightSeven_bounds p.one_lt).2.trans_eq
    have q : ((2*m-1 : ℕ) : ℚ) = 2*(m:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      rfl
    rw [q]
    have pos : (1 : ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    field_simp [(by linarith : (m:ℚ)-1 ≠ 0), (by linarith : 2*(m:ℚ)-1-1 ≠ 0)]
    ring
  have certified := Holes.certificate_of_mass M H ok (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) _ _ _ mb accepted one price
    (by dsimp only; positivity) pass
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abundance_cap ha hT hW hz hw)
    (prod_nonneg fun m hm => zero_le_one.trans (one m (accepted m hm).2))) certified

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Standalone rational inequalities for the fourteen residue-one boxes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.SignedPairArithmetic
open Finset

private theorem primes_in_interval {x lo hi : ℕ} (choices : List ℕ) (prime : x.Prime)
    (lower : lo ≤ x) (upper : x<hi)
    (cert : ∀ i : Fin hi, lo ≤ i.val → i.val.Prime → i.val ∈ choices) : x ∈ choices :=
  cert ⟨x,upper⟩ lower prime

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow0 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 25 25 ∅ H := by
  let keys : List ℕ := [1,25,4,10,16,160,256,40,328,400]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow1 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 16 {7} H := by
  let keys : List ℕ := [1,4,25,28,10,16,160,196,256,280,40,328,343,
    49,7,400,64,448,70,490,82]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow2 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 11 {7,11} H := by
  let keys : List ℕ := [1,4,25,28,88,10,16,160,22,196,256,280,40,
    328,343,49,7,352]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow3 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 7 13 {7,13} H := by
  let keys : List ℕ := [1,4,7,13,25]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow4 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 29 {11} H := by
  let keys : List ℕ := [1,25,4,88,10,16,160,22,256,40,328,352,55,
    400,64,451,82,550,100,121,820,1024,1210,1312,205,1408,
    220]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow5 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 13 {11,13} H := by
  let keys : List ℕ := [1,13,25,4,88,130,10,16,160,22,208,256,40,
    325,328,352,52,55,400,64,451]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow6 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 17 {11,17} H := by
  let keys : List ℕ := [1,25,4,85,88,10,16,160,22,34,256,40,328,
    340,352,55,400,64,451,82,550,100,697,748,121,820,
    136,1024,187,1210]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow7 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 19 {11,19} H := by
  let keys : List ℕ := [1,10,25,4,88,16,160]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow8 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 11 23 {11,23} H := by
  let keys : List ℕ := [1,25,4,46,88,10,16,160,22,253,256]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow9 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 13 18 {13} H := by
  let keys : List ℕ := [1,13,25,4,130,10,16,160,208,256,40,325,328,
    52,400,64,82,100]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow10 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 13 17 {13,17} H := by
  let keys : List ℕ := [1,13,25,4,85,130,10,16]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow11 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 17 18 {17} H := by
  let keys : List ℕ := [1,25,4,85,10,16,160,34,256,40,328,340,400,
    64,82,100,697,820,136,1024,1312,205]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow12 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 19 20 {19} H := by
  let keys : List ℕ := [1,10,25,4,16]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem signedRow13 :
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  ∃ H, signedRow 23 24 {23} H := by
  let keys : List ℕ := [1,25,4,46,10]
  let H : Finset ℕ := ⟨keys, by decide +kernel⟩
  refine ⟨H, ?_⟩
  dsimp only
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem case_data {z w : ℕ} (zp : z.Prime) (wp : w.Prime)
    (low : 7≤z) (order : z<w) :
    ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
      let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
      let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
      let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
      let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
      let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
      let left := total - ∑m∈H, (1:ℚ)/m
      let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
      let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
      left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left) := by
  let signedRow (T W : ℕ) (K H : Finset ℕ) : Prop :=
    (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    let geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
    let sign (p : ℕ) := if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else geom p
    let price (q : ℕ) : ℚ := if q=7 then 64/51 else ((q:ℚ)+1)/((q:ℚ)-1)
    let repeatWeight (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
    let total := (41/16*geom T*geom W + 205/378*sign T*sign W)/2
    let left := total - ∑m∈H, (1:ℚ)/m
    let pre := (1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*repeatWeight T*repeatWeight W
    let ok := fun m : ℕ => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K)
    left < 1 ∧ (∏m∈H.filter (fun m => ok m),price (2*m-1))*pre < (197/100)*(1-left)
  change ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧ signedRow T W K H
  by_cases high : 25 ≤ z
  · obtain ⟨H,good⟩ := signedRow0
    exact ⟨25,25,∅,H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  have upper : z<25 := by omega
  have exactZ := primes_in_interval [7,11,13,17,19,23] zp low upper (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exactZ
  rcases exactZ with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases high : 16 ≤ w
    · obtain ⟨H,good⟩ := signedRow1
      exact ⟨7,16,{7},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<16 := by omega
    have exactW := primes_in_interval [11,13] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl | rfl
    · obtain ⟨H,good⟩ := signedRow2
      exact ⟨7,11,{7,11},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow3
      exact ⟨7,13,{7,13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · by_cases high : 29 ≤ w
    · obtain ⟨H,good⟩ := signedRow4
      exact ⟨11,29,{11},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<29 := by omega
    have exactW := primes_in_interval [13,17,19,23] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl | rfl | rfl | rfl
    · obtain ⟨H,good⟩ := signedRow5
      exact ⟨11,13,{11,13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow6
      exact ⟨11,17,{11,17},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow7
      exact ⟨11,19,{11,19},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    · obtain ⟨H,good⟩ := signedRow8
      exact ⟨11,23,{11,23},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · by_cases high : 18 ≤ w
    · obtain ⟨H,good⟩ := signedRow9
      exact ⟨13,18,{13},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
    have upper : w<18 := by omega
    have exactW := primes_in_interval [17] wp (Nat.succ_le_of_lt order) upper (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at exactW
    rcases exactW with rfl
    · obtain ⟨H,good⟩ := signedRow10
      exact ⟨13,17,{13,17},H,by decide,by decide,by omega,by omega,by simp,
        by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow11
    exact ⟨17,18,{17},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow12
    exact ⟨19,20,{19},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩
  · obtain ⟨H,good⟩ := signedRow13
    exact ⟨23,24,{23},H,by decide,by decide,by omega,by omega,by simp,
      by simp,by simp,good⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne.SignedPairArithmetic

/- The terminal half-shifts have residue one modulo three. The corresponding
smooth reciprocal mass bounds all ordered pairs using fourteen certificates. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem signed_pair_case_data {z w : ℕ} (zp : z.Prime) (wp : w.Prime)
    (low : 7≤z) (order : z<w) :
    ∃ T W : ℕ, ∃ K H : Finset ℕ, 2≤T ∧ 2≤W ∧ T≤z ∧ W≤w ∧ K⊆{z,w} ∧
      (T∈K → T=z) ∧ (W∈K → W=w) ∧
      (∀ m∈H, m≠0 ∧ m%3=1 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ)∪K) ∧
    (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H (fun m => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1∉K))
      (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ((fun (T W : ℕ) (K : Finset ℕ) => (41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W + 205/378 * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) T K * (fun (p : ℕ) (K : Finset ℕ) => if p∈K ∧ p%3=2 then (p:ℚ)/(p+1) else (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) W K)/2) T W K)
      ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) T*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) W)
      (197/100) :=
  SignedPairArithmetic.case_data zp wp low order

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Uniform product bound for two additional repeated odd primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem pair_terminal_budget {a z w : ℕ} (ha : 125 ≤ a) (zp : z.Prime) (wp : w.Prime)
    (low : 7 ≤ z) (zw : z < w) (z41 : z ≠ 41) (w41 : w ≠ 41) (M : Finset ℕ)
    (actual : ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w} : Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w} : Finset ℕ)) :
    (∏ m ∈ M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
      ((1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) < 197/100 :=
  signed_pair_terminal_budget_of_data ha zp wp low zw z41 w41 M actual (signed_pair_case_data zp wp low zw)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Terminals whose shifts are supported on 2, 5, 41 and one additional prime
are separated from those requiring more repeated primes. The mass calculation
uses the reciprocal decomposition adapted from PR #49803 in `ExtraMass`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem mass_outside_adjoined_base {S A D : Finset ℕ}
    (sp : ∀ p∈S,p.Prime ∧ p≠2) (primeA : ∀ p∈A,p.Prime)
    (hD : ∀ q∈D, q.Prime ∧ q≠2 ∧ (∀p:ℕ,p.Prime → p≠2 → p∣q+1 → p∈S) ∧
      ∃ p∈S \ A,p∣q+1) :
    (∑q∈D,(2:ℚ)/((q:ℚ)+1)) ≤ (∏p∈insert 2 A,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p)*((∏p∈S\A,(fun p : ℕ => (p:ℚ)/((p:ℚ)-1)) p)-1) := by
  let invNat := (fun x : ℕ => 1 / (x:ℚ))
  classical
  let B := insert 2 A
  let E := S \ A
  let f (q : ℕ) := (q+1)/2
  have twice {q : ℕ} (hq : q∈D) : 2*f q=q+1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp ((hD q hq).1.odd_of_ne_two (hD q hq).2.1).add_one)
  have outside {p : ℕ} (hp : p∈E) : p∉B := by
    obtain ⟨hs,ha⟩ := mem_sdiff.mp hp
    exact fun h => (mem_insert.mp h).elim (sp p hs).2 ha
  have dis : Disjoint B E := disjoint_left.mpr (fun _ h1 h2 => outside h2 h1)
  have bij : Set.InjOn f D := by
    intro q hq r hr eq
    have := twice hq; have := twice hr; omega
  have shape (q : ℕ) (hq : q∈D) : f q≠0 ∧ (f q).primeFactors ⊆ B∪E ∧ ¬(f q).primeFactors ⊆ B := by
    have eq := twice hq
    have nz : f q≠0 := by omega
    refine ⟨nz,?_,?_⟩
    · intro p hp
      by_cases hit : p∈B
      · exact mem_union_left _ hit
      have pp := Nat.prime_of_mem_primeFactors hp
      have nt : p≠2 := by rintro rfl; exact hit (mem_insert_self ..)
      have d : p∣q+1 := eq ▸ (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_primeFactors hp) 2)
      exact mem_union_right _ (mem_sdiff.mpr ⟨(hD q hq).2.2.1 p pp nt d,fun ha => hit (mem_insert_of_mem ha)⟩)
    · obtain ⟨p,he,d⟩ := (hD q hq).2.2.2
      obtain ⟨pp,nt⟩ := sp p (mem_sdiff.mp he).1
      rw [←eq] at d
      have nt' : ¬p∣2 := fun dv => nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv)
      have df := (pp.dvd_mul.mp d).resolve_left nt'
      exact fun h => outside he (h (Nat.mem_primeFactors.mpr ⟨pp,df,nz⟩))
  have pb (p : ℕ) (hp : p∈B) : p.Prime := by
    rcases mem_insert.mp hp with rfl | ha
    · exact Nat.prime_two
    · exact primeA p ha
  have hh := excess_mass (X:=D.image f) dis pb (fun p hp => (sp p (mem_sdiff.mp hp).1).1) (fun n hn => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    exact shape q hq)
  rw [sum_image bij] at hh
  calc
    (∑q∈D,(2:ℚ)/((q:ℚ)+1)) = ∑q∈D,invNat (f q) := by
      apply sum_congr rfl
      intro q hq
      have eq : (2:ℚ)*(f q:ℚ)=q+1 := by exact_mod_cast twice hq
      rw [←eq]; unfold invNat; ring
    _ ≤ _ := hh

theorem three_base_split (L S : Finset ℕ) {z : ℕ} (zPrime : z.Prime) (z7 : 7≤z) (z41 : z≠41)
    (sp : ∀ p∈S,p.Prime ∧ p≠2)
    (leaf : ∀q∈L,q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈S) :
    let E := S \ {5,41,z}
    let D := L.filter (fun q => ∃ r∈E,r∣q+1)
    (∀q∈L\D,∃j u v w : ℕ,q+1=2^(j+1)*5^u*41^v*z^w) ∧
      (∑q∈D,(2:ℚ)/((q:ℚ)+1)) ≤ 3*((∏r∈E,(r:ℚ)/((r:ℚ)-1))-1) := by
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let A : Finset ℕ := {5,41,z}
  let E := S \ A
  let D := L.filter (fun q => ∃r∈E,r∣q+1)
  have nt (q : ℕ) (hq : q∈L) : q≠2 := by have := (leaf q hq).2.1; omega
  have z2 : (2:ℕ)≠z := by omega
  have z5 : (5:ℕ)≠z := by omega
  have z41' : (41:ℕ)≠z := Ne.symm z41
  have pa (p : ℕ) (hp : p∈A) : p.Prime := by
    rcases (by simpa only [A,mem_insert,mem_singleton] using hp : p=5 ∨ p=41 ∨ p=z) with rfl|rfl|rfl
    · decide
    · decide
    · exact zPrime
  constructor
  · intro q hq
    change q∈L\D at hq
    obtain ⟨hqL,none⟩ := mem_sdiff.mp hq
    have prime := (leaf q hqL).1
    have dv2 := even_iff_two_dvd.mp (prime.odd_of_ne_two (nt q hqL)).add_one
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv2
    have cover : (q+1).primeFactors ⊆ insert 2 A := by
      intro p hp
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
      by_cases hit : p=2
      · simp [hit]
      have ps := (leaf q hqL).2.2.2 p pp hit dv
      by_contra absent
      have extra : p∈E := mem_sdiff.mpr ⟨ps, fun ha => absent (mem_insert_of_mem ha)⟩
      exact none (mem_filter.mpr ⟨hqL,p,extra,dv⟩)
    refine ⟨(q+1).factorization 2-1,(q+1).factorization 5,(q+1).factorization 41,(q+1).factorization z,?_⟩
    calc
      q+1 = _ := expand (Nat.succ_ne_zero q) cover
      _ = _ := by
        simp only [A,prod_insert (by simp [A,z2] : 2∉A),prod_insert (by simp [z5] : 5∉({41,z}:Finset ℕ)),
          prod_insert (by simp [z41'] : 41∉({z}:Finset ℕ)),prod_singleton,
          Nat.sub_add_cancel (show 1≤(q+1).factorization 2 from pos),Nat.mul_assoc]
  · have hd (q : ℕ) (hq : q∈D) := mem_filter.mp hq
    have bound := mass_outside_adjoined_base (D:=D) sp pa (fun q hq =>
      ⟨(leaf q (hd q hq).1).1,nt q (hd q hq).1,(leaf q (hd q hq).1).2.2.2,(hd q hq).2⟩)
    have factor : (∏p∈insert 2 A,geom p) ≤ 3 := by
      rw [prod_insert (by simp [A,z2])]
      dsimp only [A]
      rw [prod_insert (by simp [z5]),prod_insert (by simp [z41']),prod_singleton]
      have zr : (7:ℚ) ≤ z := by exact_mod_cast z7
      have pos : (0:ℚ) < z-1 := by linarith
      norm_num [geom]
      field_simp [pos.ne']
      nlinarith
    have eg : 1≤∏p∈E,geom p := by
      apply Finset.one_le_prod
      intro p hp
      have pp := (sp p (mem_sdiff.mp hp).1).1.two_le
      have rp : (2:ℚ)≤p := by exact_mod_cast pp
      have pos : (0:ℚ)<p-1 := by linarith
      exact (le_div_iff₀ pos).mpr (by linarith)
    exact bound.trans (mul_le_mul_of_nonneg_right factor (sub_nonneg.mpr eg))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Separate terminals whose odd shift factors lie among 5, 41 and two specified
repeated primes from terminals that require a further repeated prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset Classical

theorem four_base_split (L S : Finset ℕ) {z w : ℕ} (zp : z.Prime) (wp : w.Prime)
    (z7 : 7≤z) (w7 : 7≤w) (z41 : z≠41) (w41 : w≠41) (zw : z≠w)
    (sp : ∀ p∈S,p.Prime ∧ p≠2)
    (leaf : ∀q∈L,q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀c : ℕ,c.Prime → c≠2 → c∣q+1 → c∈S) :
    let A : Finset ℕ := {5,41,z,w}
    let F := S \ A
    let D := L.filter (fun q => ∃ r∈F,r∣q+1)
    (∀q∈L\D,∀r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈A) ∧
    (∀q∈L\D, ((q+1)/2).primeFactors ⊆ insert 2 A) ∧
    (∑q∈D,(2:ℚ)/((q:ℚ)+1)) ≤ 4*((∏r∈F,(r:ℚ)/((r:ℚ)-1))-1) := by
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  classical
  let A : Finset ℕ := {5,41,z,w}
  let F := S \ A
  let D := L.filter (fun q => ∃r∈F,r∣q+1)
  have nt (q : ℕ) (hq : q∈L) : q≠2 := by have := (leaf q hq).2.1; omega
  have closure (q : ℕ) (hq : q∈L\D) (r : ℕ) (rp : r.Prime) (ro : r≠2) (rd : r∣q+1) : r∈A := by
    obtain ⟨inL,no⟩ := mem_sdiff.mp hq
    by_contra outside
    have inF : r∈F := mem_sdiff.mpr ⟨(leaf q inL).2.2.2 r rp ro rd,outside⟩
    exact no (mem_filter.mpr ⟨inL,r,inF,rd⟩)
  refine ⟨closure,?_,?_⟩
  · intro q hq r hr
    by_cases ro : r=2
    · exact mem_insert.mpr (Or.inl ro)
    have rd : r∣q+1 := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd (by
      have inL := (mem_sdiff.mp hq).1
      exact even_iff_two_dvd.mp ((leaf q inL).1.odd_of_ne_two (nt q inL)).add_one))
    exact mem_insert_of_mem (closure q hq r (Nat.prime_of_mem_primeFactors hr) ro rd)
  · have pa (p : ℕ) (hp : p∈A) : p.Prime := by
      rcases (by simpa only [A,mem_insert,mem_singleton] using hp : p=5 ∨ p=41 ∨ p=z ∨ p=w) with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact zp
      · exact wp
    have hd (q : ℕ) (hq : q∈D) := mem_filter.mp hq
    have bound := mass_outside_adjoined_base (D:=D) sp pa (fun q hq =>
      ⟨(leaf q (hd q hq).1).1,nt q (hd q hq).1,(leaf q (hd q hq).1).2.2.2,(hd q hq).2⟩)
    have small (r : ℕ) (hr : 7≤r) : geom r ≤ 7/6 := by
      have rr : (7:ℚ)≤r := by exact_mod_cast hr
      exact (div_le_iff₀ (by linarith : (0:ℚ)<r-1)).mpr (by linarith)
    have z2 : (2:ℕ)≠z := by omega
    have w2 : (2:ℕ)≠w := by omega
    have z5 : (5:ℕ)≠z := by omega
    have w5 : (5:ℕ)≠w := by omega
    have factor : (∏p∈insert 2 A,geom p) ≤ 4 := by
      rw [prod_insert (by simp [A,z2,w2])]
      dsimp only [A]
      rw [prod_insert (by simp [z5,w5]),prod_insert (by simp [Ne.symm z41,Ne.symm w41]),
        prod_insert (by simp [zw]),prod_singleton]
      have wr : (7:ℚ)≤w := by exact_mod_cast w7
      have z0 : 0≤geom w := div_nonneg (Nat.cast_nonneg w) (by linarith)
      have pair := mul_le_mul (small z z7) (small w w7) z0 (by norm_num)
      norm_num [show geom 2=(2:ℚ) by norm_num [geom],show geom 5=(5/4:ℚ) by norm_num [geom],
        show geom 41=(41/40:ℚ) by norm_num [geom]]
      linarith
    have eg : 1≤∏p∈F,geom p := by
      apply Finset.one_le_prod
      intro p hp
      have rr : (2:ℚ)≤p := by exact_mod_cast (sp p (mem_sdiff.mp hp).1).1.two_le
      exact (le_div_iff₀ (by linarith : (0:ℚ)<p-1)).mpr (by linarith)
    exact bound.trans (mul_le_mul_of_nonneg_right factor (sub_nonneg.mpr eg))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Stability of terminal-product certificates after additional repeated bases are allowed. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem leave_one_gap {E D : Finset ℕ} {head : ℚ}
    (large : ∀z∈E,7≤z) (valid : ∀d∈D,3≤d)
    (cap : head ≤ 2-19/100000) (pos : 0≤head)
    (budget : ∑d∈D, (2:ℚ)/((d:ℚ)+1) ≤ 3*((∏z∈E,(z:ℚ)/(z-1:ℚ))-1))
    (physical : (2:ℚ) ≤ head*(∏z∈E,(1+1/(z:ℚ)^2))*
      (∏d∈D,((d:ℚ)+1)/((d:ℚ)-1))) : (1/40000:ℚ) < ∑z∈E,(1:ℚ)/z := by
  let C : ℚ := (1025/1024)*(26/25)*(1682/1681)
  have cp : 0<C := by norm_num [C]
  apply extra_reciprocal_gap (E:=E) (D:=D) (head:=head/C) (H:=(2-19/100000)/C) (K:=3)
    large valid (div_le_div_of_nonneg_right cap cp.le) (div_nonneg pos cp.le)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [C]) budget
  convert physical using 1
  dsimp [C]
  ring

theorem leave_two_gap {E D : Finset ℕ} {head : ℚ}
    (large : ∀z∈E,7≤z) (valid : ∀d∈D,3≤d)
    (cap : head ≤ 197/100) (pos : 0≤head)
    (budget : ∑d∈D, (2:ℚ)/((d:ℚ)+1) ≤ 4*((∏z∈E,(z:ℚ)/(z-1:ℚ))-1))
    (physical : (2:ℚ) ≤ head*(∏z∈E,(1+1/(z:ℚ)^2))*
      (∏d∈D,((d:ℚ)+1)/((d:ℚ)-1))) : (1/280:ℚ) < ∑z∈E,(1:ℚ)/z := by
  let C : ℚ := (1025/1024)*(26/25)*(1682/1681)
  have cp : 0<C := by norm_num [C]
  apply extra_reciprocal_gap (E:=E) (D:=D) (head:=head/C) (H:=(197/100)/C) (K:=4)
    large valid (div_le_div_of_nonneg_right cap cp.le) (div_nonneg pos cp.le)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [C]) budget
  convert physical using 1
  dsimp [C]
  ring

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Reciprocal mass remaining after two arbitrary repeated primes outside
    five and forty-one have been removed. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem physical_leave_two_general_of_cap {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n)
    (z : ℕ) (hz : z∈S \ ({5,41}:Finset ℕ))
    (w : ℕ) (hw : w∈S \ ({5,41}:Finset ℕ)) (zw : z≠w)
    (envelope : ∀ M : Finset ℕ, (∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1)∉({5,41,z,w}:Finset ℕ)) →
      (∏m∈M,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1))*((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*
        (1+1/(z:ℚ)^2)*(1+1/(w:ℚ)^2)) < 197/100) :
    (1/280:ℚ) < ∑r∈((S \ ({5,41}:Finset ℕ)).erase z).erase w,(1:ℚ)/r := by
  classical
  let E := S \ ({5,41}:Finset ℕ)
  let A : Finset ℕ := {5,41,z,w}
  let F := S \ A
  have eqF : F=(E.erase z).erase w := by
    ext p; simp only [F,E,A,mem_insert,mem_singleton,mem_erase,mem_sdiff]; grind
  have whole (p : ℕ) (hp : p∈E) := (mem_sdiff.mp hp).1
  have z5 : z≠5 := by rintro rfl; exact (mem_sdiff.mp hz).2 (by simp)
  have z41 : z≠41 := by rintro rfl; exact (mem_sdiff.mp hz).2 (by simp)
  have w5 : w≠5 := by rintro rfl; exact (mem_sdiff.mp hw).2 (by simp)
  have w41 : w≠41 := by rintro rfl; exact (mem_sdiff.mp hw).2 (by simp)
  have sp (p : ℕ) (hp : p∈S) := (support p).mp hp
  have big (p : ℕ) (hp : p∈E) : 7≤p := by
    obtain ⟨pr,nt,square⟩ := sp p (whole p hp)
    have n3 : p≠3 := by rintro rfl; exact no3 ((by decide : 3∣3^2).trans square)
    have n5 : p≠5 := by rintro rfl; exact (mem_sdiff.mp hp).2 (by simp)
    by_contra! lt
    interval_cases p <;> norm_num at *
  obtain ⟨L,dis,leaf,balance⟩ := physical_leaves_tightSeven_125 hn support no3
  let D := L.filter (fun q => ∃r∈F,r∣q+1)
  let G := L \ D
  let half (q : ℕ) := (q+1)/2
  let M := G.image half
  let r (p : ℕ) := 1+1/(p:ℚ)^2
  let b (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let head := (∏q∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q)*((1+1/(2:ℚ)^125)*r 5*r 41*r z*r w)
  have sub : D⊆L := filter_subset _ _
  have sg : G⊆L := sdiff_subset
  obtain ⟨_,shape,budget⟩ := four_base_split L S (sp z (whole z hz)).1 (sp w (whole w hw)).1
    (big z hz) (big w hw) z41 w41 zw (fun p hp => ⟨(sp p hp).1,(sp p hp).2.1⟩) leaf
  have recover (p : ℕ) (hp : p∈G) : 2*half p=p+1 := by
    obtain ⟨pr,mod,_,_⟩ := leaf p (sg hp)
    have p2 : p≠2 := by omega
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (pr.odd_of_ne_two p2).add_one)
  have rev (p : ℕ) (hp : p∈G) : 2*half p-1=p := by have := recover p hp; omega
  have inj : Set.InjOn half G := by
    intro x hx y hy eq
    have := recover x hx; have := recover y hy; omega
  have absent (p : ℕ) (hp : p∈A) (hl : p∈L) : False := by
    have md := (leaf p hl).2.1
    rcases (by simpa only [A,mem_insert,mem_singleton] using hp : p=5 ∨ p=41 ∨ p=z ∨ p=w)
      with rfl|rfl|rfl|rfl
    · norm_num at md
    · norm_num at md
    · exact (disjoint_left.mp dis) hl (whole _ hz)
    · exact (disjoint_left.mp dis) hl (whole _ hw)
  have cap : head≤197/100 := by
    have ev := envelope M (fun m hm => by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      have dat := leaf p (sg hp)
      have rf := recover p hp
      rw [rev p hp]
      refine ⟨by have := dat.2.2.1; omega,shape p hp,dat.1,dat.2.1,?_⟩
      exact fun h => absent p h (sg hp))
    have pe : (∏m∈M,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) = ∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p := by
      dsimp only [M]
      rw [prod_image inj]
      exact prod_congr rfl fun p hp => congrArg (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (rev p hp)
    rw [pe] at ev
    exact ev.le
  have tpos (p : ℕ) (hp : p∈L) : 0≤(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p :=
    zero_le_one.trans (tightSeven_bounds (leaf p hp).2.2.1).1
  have hpos : 0≤head := by
    have gp : 0≤∏q∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := prod_nonneg fun q hq => tpos q (sg hq)
    dsimp only [head,r]
    positivity
  have sep : S ⊆ insert 5 (insert 41 (insert z (insert w F))) := by
    intro p hp
    simp only [F,A,mem_sdiff,mem_insert,mem_singleton]
    grind
  have rep : (∏p∈S,r p) ≤ r 5*(r 41*(r z*(r w*∏p∈F,r p))) := by
    calc _ ≤ ∏p∈insert 5 (insert 41 (insert z (insert w F))),r p :=
               prod_le_prod_of_subset_of_one_le sep (fun _ _ => by dsimp [r]; positivity)
                (fun _ _ _ => le_add_of_nonneg_right (by positivity))
         _ = _ := by
               rw [prod_insert (by simp [F,A,Ne.symm z5,Ne.symm w5]),
                 prod_insert (by simp [F,A,Ne.symm z41,Ne.symm w41]),
                 prod_insert (by simp [F,A,zw]),prod_insert (by simp [F,A])]
  have divs : (∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)*(∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)=∏p∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p := prod_sdiff sub
  have tcap : (∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) ≤ ∏p∈D,b p :=
    prod_le_prod (fun p hp => tpos p (sub hp)) (fun p hp => (tightSeven_bounds (leaf p (sub hp)).2.2.1).2)
  change (1/280:ℚ) < ∑r∈(E.erase z).erase w,(1:ℚ)/r
  rw [←eqF]
  apply leave_two_gap (E:=F) (D:=D) (head:=head)
    (fun p hp => by rw [eqF] at hp; exact big p (mem_of_mem_erase (mem_of_mem_erase hp))) (fun d hd => by
      obtain ⟨_,mod,low,_⟩ := leaf d (sub hd); omega) cap hpos budget
  change (2:ℚ) ≤ (1+1/(2:ℚ)^125)*(∏p∈S,r p)*(∏p∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) at balance
  have extended := balance.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rep (by positivity : 0≤(1+1/(2:ℚ)^125))) (prod_nonneg tpos))
  rw [←divs] at extended
  have value : (2:ℚ) ≤ head*(∏p∈F,r p)*(∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p) := by
    calc (2:ℚ) ≤ (1+1/(2:ℚ)^125)*(r 5*(r 41*(r z*(r w*∏p∈F,r p))))*
          ((∏p∈G,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)*(∏p∈D,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) p)) := extended
         _ = _ := by dsimp only [head]; ring
  exact value.trans (mul_le_mul_of_nonneg_left tcap
    (mul_nonneg hpos (prod_nonneg fun p hp => by dsimp [r]; positivity)))

theorem physical_leave_two_of_cap {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (_five : 5∈S) (_fortyone : 41∈S)
    (z : ℕ) (hz : z∈S \ ({5,41}:Finset ℕ))
    (w : ℕ) (hw : w∈S \ ({5,41}:Finset ℕ)) (zw : z≠w)
    (envelope : ∀ M : Finset ℕ, (∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1)∉({5,41,z,w}:Finset ℕ)) →
      (∏m∈M,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1))*((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*
        (1+1/(z:ℚ)^2)*(1+1/(w:ℚ)^2)) < 197/100) :
    (1/280:ℚ) < ∑r∈((S \ ({5,41}:Finset ℕ)).erase z).erase w,(1:ℚ)/r :=
  physical_leave_two_general_of_cap hn support no3 z hz w hw zw envelope

theorem physical_leave_two_general {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n)
    (z : ℕ) (hz : z∈S \ ({5,41}:Finset ℕ))
    (w : ℕ) (hw : w∈S \ ({5,41}:Finset ℕ)) (zw : z≠w) :
    (1/280:ℚ) < ∑r∈((S \ ({5,41}:Finset ℕ)).erase z).erase w,(1:ℚ)/r := by
  classical
  let E := S \ ({5,41}:Finset ℕ)
  have info (p : ℕ) (hp : p∈E) : p.Prime ∧ 7 ≤ p ∧ p≠41 := by
    obtain ⟨inc,out⟩ := mem_sdiff.mp hp
    obtain ⟨pr,nt,sq⟩ := (support p).mp inc
    refine ⟨pr,?_,fun h => out (by simp [h])⟩
    have n3 : p≠3 := by rintro rfl; exact no3 ((by decide : 3∣3^2).trans sq)
    have n5 : p≠5 := by rintro rfl; exact out (by simp)
    by_contra! lt
    interval_cases p <;> norm_num at *
  have sorted (u v : ℕ) (hu : u∈E) (hv : v∈E) (ord : u<v) :
      (1/280:ℚ) < ∑r∈(E.erase u).erase v,(1:ℚ)/r := by
    exact physical_leave_two_general_of_cap hn support no3 u hu v hv ord.ne
      (fun M actual => pair_terminal_budget (a:=125) le_rfl (info u hu).1 (info v hv).1
        (info u hu).2.1 ord (info u hu).2.2 (info v hv).2.2 M actual)
  rcases lt_or_gt_of_ne zw with h | h
  · exact sorted z w hz hw h
  · rw [Finset.erase_right_comm]
    exact sorted w z hw hz h

theorem physical_leave_two {S : Finset ℕ} {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no3 : ¬3∣n) (_five : 5∈S) (_fortyone : 41∈S)
    (z : ℕ) (hz : z∈S \ ({5,41}:Finset ℕ))
    (w : ℕ) (hw : w∈S \ ({5,41}:Finset ℕ)) (zw : z≠w) :
    (1/280:ℚ) < ∑r∈((S \ ({5,41}:Finset ℕ)).erase z).erase w,(1:ℚ)/r :=
  physical_leave_two_general hn support no3 z hz w hw zw

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

/-- Extend at most two allowed primes to an ordered pair avoiding a finite set. -/
theorem pad_two_primes (E L : Finset ℕ) (small : E.card ≤ 2)
    (good : ∀ p ∈ E, p.Prime ∧ 7 ≤ p ∧ p ≠ 41 ∧ p ∉ L) :
    ∃ z w : ℕ, z.Prime ∧ w.Prime ∧ 7 ≤ z ∧ z < w ∧ z ≠ 41 ∧ w ≠ 41 ∧
      z ∉ L ∧ w ∉ L ∧ E ⊆ {z,w} := by
  classical
  obtain ⟨u, hu, up⟩ := Nat.exists_infinite_primes (42 + L.sup id)
  obtain ⟨v, hv, vp⟩ := Nat.exists_infinite_primes (u + 1)
  have uv : u ≠ v := by omega
  have fresh {r : ℕ} (hr : u ≤ r) : r ∉ L := by
    intro mem
    have bound : r ≤ L.sup id := Finset.le_sup (f := id) mem
    omega
  let D : Finset ℕ := E ∪ {u,v}
  have two : 2 ≤ D.card := by
    have h : ({u,v} : Finset ℕ) ⊆ D := Finset.subset_union_right
    simpa [uv] using Finset.card_le_card h
  obtain ⟨C, eC, cD, card⟩ := Finset.exists_subsuperset_card_eq
    (show E ⊆ D from Finset.subset_union_left) small two
  obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp card
  have all {p : ℕ} (hp : p ∈ ({x,y} : Finset ℕ)) :
      p.Prime ∧ 7 ≤ p ∧ p ≠ 41 ∧ p ∉ L := by
    rcases Finset.mem_union.mp (cD hp) with pe | h
    · exact good p pe
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact ⟨up,by omega,by omega,fresh le_rfl⟩
      · exact ⟨vp,by omega,by omega,fresh (by omega)⟩
  obtain ⟨xp,x7,x41,xL⟩ := all (show x ∈ ({x,y} : Finset ℕ) by simp)
  obtain ⟨yp,y7,y41,yL⟩ := all (show y ∈ ({x,y} : Finset ℕ) by simp)
  rcases lt_or_gt_of_ne xy with lt | gt
  · exact ⟨x,y,xp,yp,x7,lt,x41,y41,xL,yL,eC⟩
  · exact ⟨y,x,yp,xp,y7,gt,y41,x41,yL,xL,by simpa [Finset.pair_comm] using eC⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Translate finite smooth-denominator certificates into a bound for physical terminal products. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem pair_terminal_budget_of_data {a z w : ℕ} (ha : 125 ≤ a) (low : 7 ≤ z)
    (zw : z < w) (z41 : z ≠ 41) (w41 : w ≠ 41) (M : Finset ℕ)
    (actual : ∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w} : Finset ℕ) ∧
      (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w} : Finset ℕ))
    (data : ∃ T W : ℕ, ∃ K H : Finset ℕ, 2 ≤ T ∧ 2 ≤ W ∧ T ≤ z ∧ W ≤ w ∧
      K ⊆ {z,w} ∧ (∀ m ∈ H, m ≠ 0 ∧ m.primeFactors ⊆ ({2,5,41} : Finset ℕ) ∪ K) ∧
      (fun (H : Finset ℕ) (ok : ℕ → Bool) (weight : ℕ → ℚ) (massUpper pre target : ℚ) => let left := massUpper - ∑m∈H,1/(m:ℚ); left < 1 ∧ (∏m∈H.filter (fun m => ok m),weight (2*m-1)) * pre < target*(1-left)) H (fun m => decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K))
        (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (41/16*(fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) T*(fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) W)
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) T*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) W)
        (197/100)) :
    (∏ m ∈ M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
      ((1+1/(2:ℚ)^a)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) < 197/100 := by
  let geom := (fun p : ℕ => (p:ℚ)/((p:ℚ)-1))
  obtain ⟨T,W,K,H,hT,hW,hz,hw,ksub,holes,pass⟩ := data
  let B := insert 2 ({5,41,z,w} : Finset ℕ)
  let ok (m : ℕ) := decide ((2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K)
  have well (p : ℕ) (hp : p ∈ B) : 2 ≤ p := by
    simp only [B, mem_insert, mem_singleton] at hp
    omega
  have ks : K ⊆ ({5,41,z,w} : Finset ℕ) := by
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem (ksub hp))
  have sub : ({2,5,41} : Finset ℕ) ∪ K ⊆ B := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · simp only [B, mem_insert, mem_singleton] at *
      tauto
    · exact mem_insert_of_mem (ks hp)
  have accepted (m : ℕ) (hm : m ∈ M) : 2 ≤ m ∧ m.primeFactors ⊆ B ∧ ok m = true := by
    obtain ⟨b,s,p,r,out⟩ := actual m hm
    exact ⟨b,s,decide_eq_true ⟨p,r,fun h => out (ks h)⟩⟩
  have one (m : ℕ) (hm : ok m = true) : 1 ≤ (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) := by
    have e : (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ 2*m-1 ∉ K := of_decide_eq_true hm
    exact (tightSeven_bounds e.1.one_lt).1
  have price (m : ℕ) (hm : m ∈ M) : (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1) ≤ (m:ℚ)/((m:ℚ)-1) := by
    obtain ⟨b,_,p,_,_⟩ := actual m hm
    apply (tightSeven_bounds p.one_lt).2.trans_eq
    have q : ((2*m-1 : ℕ) : ℚ) = 2*(m:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      rfl
    rw [q]
    have pos : (1 : ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    field_simp [(by linarith : (m:ℚ)-1 ≠ 0), (by linarith : 2*(m:ℚ)-1-1 ≠ 0)]
    ring
  have mass_eq : (∏ p ∈ B, geom p) = 41/16 * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) z * (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) w := by
    have z2 : (2:ℕ) ≠ z := by omega
    have z5 : (5:ℕ) ≠ z := by omega
    have w2 : (2:ℕ) ≠ w := by omega
    have w5 : (5:ℕ) ≠ w := by omega
    change (∏ p ∈ B, geom p) = 41/16 * geom z * geom w
    have c2 : geom 2 = 2 := by norm_num [geom]
    have c5 : geom 5 = 5/4 := by norm_num [geom]
    have c41 : geom 41 = 41/40 := by norm_num [geom]
    simp [B,z2,z5,w2,w5,Ne.symm z41,Ne.symm w41,zw.ne,c2,c5,c41]
    ring
  have certified := Holes.certificate B M H ok (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) _ _ _ well
    (fun m hm => ⟨(holes m hm).1, (holes m hm).2.trans sub⟩) accepted one price
    (mass_eq.le.trans (total_geom_cap hT hW hz hw))
    (by dsimp only; positivity) pass
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abundance_cap ha hT hW hz hw)
    (prod_nonneg fun m hm => zero_le_one.trans (one m (accepted m hm).2.2))) certified

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- A two-extra-prime terminal budget contradicts the physical unitary balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

theorem physical_four_leaf_of_budget {z w : ℕ} {S L : Finset ℕ}
    (low : 7 ≤ z) (zw : z < w) (z41 : z ≠ 41) (w41 : w ≠ 41)
    (sub : S ⊆ ({5,41,z,w}:Finset ℕ)) (dis : Disjoint L ({5,41,z,w}:Finset ℕ))
    (leaf : ∀ q∈L, q.Prime ∧ q%3=1 ∧ 1<q ∧ ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c∈S)
    (lower : (2:ℚ) ≤ (1+1/(2:ℚ)^125)*(∏ p∈S, (1+1/(p:ℚ)^2))*∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (budget : ∀ M : Finset ℕ,
      (∀ m∈M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
        (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1)∉({5,41,z,w}:Finset ℕ)) →
      (∏ m∈M, (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w) <
        197/100) : False := by
  obtain ⟨reindex,half⟩ := terminal_half_denominators L ({5,41,z,w}:Finset ℕ) (fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))
    (fun q => q.Prime ∧ q%3=1 ∧ q∉({5,41,z,w}:Finset ℕ))
    (fun q hq => ⟨(leaf q hq).1,by have := (leaf q hq).2.1; omega,
      fun c pc ne dv => sub ((leaf q hq).2.2.2 c pc ne dv)⟩)
    (fun q hq => ⟨(leaf q hq).1,(leaf q hq).2.1,disjoint_left.mp dis hq⟩)
  have upper := budget (L.image (fun q => (q+1)/2)) (fun m hm =>
    ⟨(half m hm).1,(half m hm).2.1,(half m hm).2.2.2⟩)
  rw [← reindex] at upper
  have z5 : (5:ℕ) ≠ z := by omega
  have w5 : (5:ℕ) ≠ w := by omega
  have factors : (∏ p∈({5,41,z,w}:Finset ℕ), (1+1/(p:ℚ)^2)) =
      (1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w := by
    simp [z5, w5, Ne.symm z41, Ne.symm w41, zw.ne]
    ring
  have cmp : (∏ p∈S, (1+1/(p:ℚ)^2)) ≤ ∏ p∈({5,41,z,w}:Finset ℕ), (1+1/(p:ℚ)^2) :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  rw [factors] at cmp
  have ln : 0 ≤ ∏ q∈L,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) q := prod_nonneg fun q hq =>
    zero_le_one.trans (tightSeven_bounds (leaf q hq).2.2.1).1
  have padded := lower.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp (by positivity)) ln)
  have ordered : (2:ℚ) < 197/100 := padded.trans_lt (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using upper)
  norm_num at ordered

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Padding the repeated prime support to a four-base terminal bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open Finset

/-- A three-free unitary perfect number has at least three repeated odd prime divisors
outside the distinguished pair 5 and 41. -/
theorem three_extra_primes_of_budget {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (budget : ∀ {z w : ℕ}, z.Prime → w.Prime → 7≤z → z<w → z≠41 → w≠41 →
      ∀ M : Finset ℕ, (∀ m ∈ M, 2 ≤ m ∧ m.primeFactors ⊆ insert 2 ({5,41,z,w}:Finset ℕ) ∧
        (2*m-1).Prime ∧ (2*m-1)%3=1 ∧ (2*m-1) ∉ ({5,41,z,w}:Finset ℕ)) →
      (∏ m∈M,(fun q : ℕ => if q=7 then (64/51 : ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) (2*m-1)) *
        ((1+1/(2:ℚ)^125)*(1+1/(5:ℚ)^2)*(1+1/(41:ℚ)^2)*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) z*(fun p : ℕ => 1 + 1 / (p : ℚ)^2) w)
        < 197/100) :
    3 ≤ (S \ {5,41}).card := by
  classical
  by_contra! small
  obtain ⟨L,disjointLS,leaf,lower⟩ := physical_leaves_tightSeven_125 hn support no3
  let E : Finset ℕ := S \ {5,41}
  have good (p : ℕ) (hp : p ∈ E) : p.Prime ∧ 7≤p ∧ p≠41 ∧ p∉L := by
    obtain ⟨mem,off⟩ := mem_sdiff.mp hp
    obtain ⟨pp,p2,sq⟩ := (support p).mp mem
    simp only [mem_insert,mem_singleton,not_or] at off
    have p3 : p≠3 := by
      rintro rfl
      exact no3 ((by decide : 3∣3^2).trans sq)
    have floor {r : ℕ} (pr : r.Prime) (r2 : r≠2) (r3 : r≠3) (r5 : r≠5) : 7≤r := by
      by_contra! lt
      interval_cases r <;> norm_num at *
    exact ⟨pp,floor pp p2 p3 off.1,off.2,fun h => disjoint_left.mp disjointLS h mem⟩
  obtain ⟨z,w,zp,wp,hz,zw,z41,w41,zL,wL,cover⟩ :=
    pad_two_primes E L (by dsimp [E]; omega) good
  have sub : S ⊆ ({5,41,z,w}:Finset ℕ) := by
    intro p hp
    by_cases core : p∈({5,41}:Finset ℕ)
    · simp only [mem_insert,mem_singleton] at core ⊢
      tauto
    · exact mem_insert_of_mem (mem_insert_of_mem (cover (mem_sdiff.mpr ⟨hp,core⟩)))
  have dis : Disjoint L ({5,41,z,w}:Finset ℕ) := by
    apply disjoint_left.mpr
    intro p hp inside
    have residue := (leaf p hp).2.1
    simp only [mem_insert,mem_singleton] at inside
    rcases inside with rfl|rfl|rfl|rfl
    · norm_num at residue
    · norm_num at residue
    · exact zL hp
    · exact wL hp
  exact physical_four_leaf_of_budget hz zw z41 w41 sub dis leaf lower
    (budget zp wp hz zw z41 w41)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- A lower bound for the number of repeated odd prime divisors of the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

theorem three_extra_primes {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n) :
    3 ≤ (S \ {5,41}).card :=
  three_extra_primes_of_budget hn support no3
    (fun zp wp hz zw z41 w41 => pair_terminal_budget (a:=125) le_rfl zp wp hz zw z41 w41)

theorem five_repeated_primes {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (five : 5∈S) (fortyone : 41∈S) : 5 ≤ S.card := by
  have sub : ({5,41}:Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    exact hp.elim (fun h => h ▸ five) (fun h => h ▸ fortyone)
  have card := Finset.card_sdiff_add_card_eq_card sub
  have two : ({5,41}:Finset ℕ).card = 2 := by decide
  have bound := three_extra_primes hn support no3
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

/- Deduce the assigned statement from the saturated and higher-valuation cases at 5. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.FiveFortyOne

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  apply reduce_from_mass
  intro n S hn support no3 five fortyone _ _ _
  exact ⟨three_extra_primes hn support no3, physical_leave_two hn support no3 five fortyone⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
