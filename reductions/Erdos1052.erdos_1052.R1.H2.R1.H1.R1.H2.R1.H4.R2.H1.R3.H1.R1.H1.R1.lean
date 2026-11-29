import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1

/-! A supplier is a simple odd prime p of n with 257 dividing p+1.
When p+1 is a product of powers of 2 and 257, its exponents are coprime
and have opposite parity. A finite certificate leaves 17 exponent pairs
with both exponents at most 16. Among the other suppliers, each ordinary
odd prime dividing p+1 can be used by at most one supplier. This bounds
the suppliers having an auxiliary prime at most 257 by 53. All but
at most 70 suppliers belong to the two remaining classes. The exact budgets and the rectangle estimate also quantify the
loss when either exponent cutoff is used in a finite search. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1_H1_R1

open Finset

lemma rectangle_count (S : Finset ℕ) (u v : ℕ → ℕ) {J T : ℕ}
    (code : ∀ p ∈ S, p+1 = 2^(u p)*257^(v p))
    (hu : ∀ p ∈ S, u p ≤ J) (hv : ∀ p ∈ S, v p ≤ T) :
    S.card ≤ (J+1)*(T+1) := by
  rw [← card_range (J+1), ← card_range (T+1), ← card_product]
  apply card_le_card_of_injOn (fun p => (u p, v p))
  · intro p hp
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hu p hp)),
      mem_range.mpr (Nat.lt_succ_of_le (hv p hp))⟩
  · intro p hp q hq h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change u p = u q at h1
    change v p = v q at h2
    exact Nat.succ.inj ((code p hp).trans (by rw [h1,h2,← code q hq]))

lemma coordinate_tail (S : Finset ℕ) (w : ℕ → ℕ) (J : ℕ) :
    (S.filter (fun p => J < w p)).card ≤ (∑ p ∈ S, w p)/(J+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mpr
  let H := S.filter (fun p => J < w p)
  calc
    H.card*(J+1) = ∑ _p ∈ H, (J+1) := by simp
    _ ≤ ∑ p ∈ H, w p := sum_le_sum (fun p h => (mem_filter.mp h).2)
    _ ≤ ∑ p ∈ S, w p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

lemma pure_budget (S : Finset ℕ) (u v : ℕ → ℕ) (J T : ℕ)
    (code : ∀ p ∈ S, p+1 = 2^(u p)*257^(v p)) :
    S.card ≤ (J+1)*(T+1) + (∑ p ∈ S, u p)/(J+1) + (∑ p ∈ S, v p)/(T+1) := by
  let I := S.filter (fun p => u p ≤ J ∧ v p ≤ T)
  let U := S.filter (fun p => J < u p)
  let V := S.filter (fun p => T < v p)
  have inside := rectangle_count I u v (fun p h => code p (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have cover : S ⊆ I ∪ U ∪ V := by
    intro p hp
    by_cases hu : u p ≤ J
    · by_cases hv : v p ≤ T
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hu,hv⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge hv⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge hu⟩))
  have b := card_le_card cover
  have b1 := card_union_le I U
  have b2 := card_union_le (I ∪ U) V
  have bu : U.card ≤ _ := coordinate_tail S u J
  have bv : V.card ≤ _ := coordinate_tail S v T
  omega

lemma small_auxiliary (P R : Finset ℕ)
    (unique : ∀ r ∈ R, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q) :
    (P.filter (fun p => ∃ r ∈ R, r ∣ p+1)).card ≤ R.card := by
  classical
  let f (p : ℕ) : ℕ := if h : ∃ r ∈ R, r ∣ p+1 then h.choose else 0
  have spec {p : ℕ} (h : ∃ r ∈ R, r ∣ p+1) : f p ∈ R ∧ f p ∣ p+1 := by
    simpa only [f,dif_pos h] using h.choose_spec
  apply card_le_card_of_injOn f
  · intro p hp
    exact (spec (mem_filter.mp hp).2).1
  · intro p hp q hq heq
    obtain ⟨hpP,ep⟩ := mem_filter.mp hp
    obtain ⟨hqP,eq⟩ := mem_filter.mp hq
    exact unique (f p) (spec ep).1 p hpP q hqP (spec ep).2 (heq ▸ (spec eq).2)

lemma pure_shape {p u v : ℕ} (hp : p.Prime) (hv : 0<v) (code : p+1=2^u*257^v) :
    u.Coprime v ∧ Odd (u+v) := by
  have h257 : 257 ≤ 257^v := Nat.le_self_pow hv.ne' _
  have lower : 257 ≤ p+1 := by
    rw [code]
    exact h257.trans (Nat.le_mul_of_pos_left _ (by positivity))
  constructor
  · change Nat.gcd u v = 1
    by_contra hn
    obtain ⟨d,hd,hdg⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨s,hs⟩ := hdg.trans (Nat.gcd_dvd_left u v)
    obtain ⟨t,ht⟩ := hdg.trans (Nat.gcd_dvd_right u v)
    have ht0 : t ≠ 0 := by rintro rfl; simp_all
    let b := 2^s*257^t
    have hb : 257 ≤ b := (Nat.le_self_pow ht0 257).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    have hpow : p+1 = b^d := by
      rw [code,hs,ht,Nat.mul_comm d s,Nat.mul_comm d t,pow_mul,pow_mul,mul_pow]
    have hdvd : b-1 ∣ p := by
      have hh := Nat.sub_one_dvd_pow_sub_one b d
      rwa [← hpow, Nat.add_sub_cancel] at hh
    have heq := (Nat.dvd_prime_two_le hp (show 2 ≤ b-1 by omega)).mp hdvd
    have hlt := Nat.pow_lt_pow_right (show 1 < b by omega) hd.one_lt
    rw [pow_one] at hlt
    omega
  · by_contra hn
    have ev : Even (u+v) := Nat.not_odd_iff_even.mp hn
    obtain ⟨j,hj⟩ := ev
    have hpow : 2^(u+v) ≡ 1 [MOD 3] := by
      rw [show u+v=2*j by omega, pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
    have hcon : p+1 ≡ 2^(u+v) [MOD 3] := by
      rw [code,pow_add]
      exact ((show 257 ≡ 2 [MOD 3] by decide).pow v).mul_left (2^u)
    have hh : (p+1)%3=1 := hcon.trans hpow
    have hpd : 3 ∣ p := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hpd
    omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1800000 in
lemma small_pure_pairs {p u v : ℕ} (hp : p.Prime) (hu : 0<u) (hv : 0<v) (ju : u≤16) (tv : v≤16)
    (code : p+1=2^u*257^v) :
    (u,v) ∈ ({(2,15),(3,2),(4,1),(5,2),(6,1),(7,4),(7,16),(8,13),(10,1),(10,7),(10,13),(11,6),(11,12),(12,7),(13,4),(15,2),(16,1)} : Finset (ℕ × ℕ)) := by
  let blockers : List ℕ := [7, 11, 13, 23, 29, 31, 41, 59, 67, 73, 89, 97, 173, 223, 239, 281, 317, 373, 419, 523, 643, 719, 743, 997, 1223, 2281, 2399, 2423, 2543, 3257, 8353, 8761, 16103, 33569, 40847, 41381, 52321, 65537, 125497, 167711, 498101, 2243281, 6081323, 32681783, 347468431, 1421286833, 1743771959, 6546039943, 4991666067247, 11382739008962231, 18591509337829991]
  let openPair := fun (s t : ℕ) =>
    s.Coprime t ∧ Odd (s+t) ∧ ∀ r ∈ blockers, 1<r → r<2^s*257^t-1 → ¬ r ∣ 2^s*257^t-1
  have table : ∀ s : Fin 17, ∀ t : Fin 17, 0<s.val → 0<t.val → openPair s.val t.val →
      (s.val,t.val) ∈ ({(2,15),(3,2),(4,1),(5,2),(6,1),(7,4),(7,16),(8,13),(10,1),(10,7),(10,13),(11,6),(11,12),(12,7),(13,4),(15,2),(16,1)} : Finset (ℕ × ℕ)) := by decide +kernel
  apply table ⟨u,by omega⟩ ⟨v,by omega⟩ hu hv
  obtain ⟨cop,odd⟩ := pure_shape hp hv code
  refine ⟨cop,odd,?_⟩
  have value : 2^u*257^v-1=p := by omega
  intro r _ hr hlt hd
  rw [value] at hlt hd
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation)

lemma exact_budgets {a e : ℕ} {P : Finset ℕ} (ha : a%16=8) (he : 0<e)
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2) (hzP : 257 ∉ P)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P, p)) :
    (∑ p ∈ P, (p+1).factorization 2)=a ∧ 1+(∑ p ∈ P, (p+1).factorization 257)=e := by
  have pn : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).1.ne_zero
  have sn : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have base (q : ℕ) :
      (2^a+1).factorization q + (1+257^e).factorization q + ∑ p ∈ P, (p+1).factorization q =
      (2^(a+1)).factorization q + (257^e).factorization q + ∑ p ∈ P, p.factorization q := by
    have h := congrArg (fun x : ℕ => x.factorization q) E
    simpa only [Nat.factorization_mul (by positivity : (2^a+1)*(1+257^e)≠0) (prod_ne_zero_iff.mpr sn),
      Nat.factorization_mul (by positivity : 2^(a+1)*257^e≠0) (prod_ne_zero_iff.mpr pn),
      Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 1+257^e≠0),
      Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 257^e≠0),
      Finsupp.add_apply,Nat.factorization_prod_apply sn,Nat.factorization_prod_apply pn] using h
  have noPrime (q : ℕ) (hq : q.Prime) (nq : q ∉ P) : (∑ p ∈ P, p.factorization q)=0 := by
    apply sum_eq_zero
    intro p h
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact nq (((Nat.prime_dvd_prime_iff_eq hq (hp p h).1).mp hd).symm ▸ h)
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨_,root,unique,_⟩ := facts hp (prime_dvd_prime_pow hz) E
  have hnot := exclude_seed_multiple (P := P) ha
    (fun p h h2 h257 => root p h h2 (by simpa only [Finset.mem_singleton] using h257))
    (unique 3 (by decide) (by decide) (by decide))
  constructor
  · have h := base 2
    have hw : (2^a+1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hd : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
      exact fun hy => (by decide : ¬ (2:ℕ) ∣ 1) ((Nat.dvd_add_right hd).mp hy)
    have hz2 : (257^e).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hd => (by decide : ¬(2:ℕ) ∣ 257) (Nat.prime_two.dvd_of_dvd_pow hd))
    rw [hw,Low257.seed_weight,Nat.factorization_pow_self Nat.prime_two,hz2,
      noPrime 2 Nat.prime_two (fun h => (hp 2 h).2 rfl)] at h
    omega
  · have h := base 257
    have hu : (1+257^e).factorization 257 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hd := dvd_pow_self 257 he.ne'
      exact fun hy => (by decide : ¬(257:ℕ) ∣ 1) ((Nat.dvd_add_left hd).mp hy)
    have h2 : (2^(a+1)).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hd => (by decide : ¬(257:ℕ) ∣ 2) (hz.dvd_of_dvd_pow hd))
    rw [seed_valuation ha hnot,hu,h2,Nat.factorization_pow_self hz,noPrime 257 hz hzP] at h
    omega

set_option maxRecDepth 20000 in
lemma covered_suppliers (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (unique : ∀ r : ℕ, r.Prime → r≠2 → r≠257 → ∀ p ∈ P, ∀ q ∈ P, r∣p+1 → r∣q+1 → p=q) :
    let Q := P.filter (fun p => 257 ∣ p+1)
    let u := fun p : ℕ => (p+1).factorization 2
    let v := fun p : ℕ => (p+1).factorization 257
    let R := (Icc 3 257).filter (fun r : ℕ => r.Prime ∧ r≠257)
    (Q.filter (fun p => (p+1=2^(u p)*257^(v p) ∧ u p ≤ 16 ∧ v p ≤ 16) ∨ ∃ r ∈ R, r ∣ p+1)).card ≤ 70 := by
  classical
  dsimp only
  let Q := P.filter (fun p => 257 ∣ p+1)
  let u := fun p : ℕ => (p+1).factorization 2
  let v := fun p : ℕ => (p+1).factorization 257
  let R := (Icc 3 257).filter (fun r : ℕ => r.Prime ∧ r≠257)
  let I := Q.filter (fun p => p+1=2^(u p)*257^(v p) ∧ u p ≤ 16 ∧ v p ≤ 16)
  let M := Q.filter (fun p => ∃ r ∈ R, r ∣ p+1)
  let L : Finset (ℕ × ℕ) := {(2,15),(3,2),(4,1),(5,2),(6,1),(7,4),(7,16),(8,13),(10,1),(10,7),(10,13),(11,6),(11,12),(12,7),(13,4),(15,2),(16,1)}
  have hI : I.card ≤ L.card := by
    apply card_le_card_of_injOn (fun p => (u p,v p))
    · intro p h
      obtain ⟨hq,code,hu,hv⟩ := mem_filter.mp h
      obtain ⟨hpP,hdiv⟩ := mem_filter.mp hq
      exact small_pure_pairs (hp p hpP).1 (Low257.even_successor_weight (hp p hpP).1 (hp p hpP).2)
        ((by norm_num : Nat.Prime 257).factorization_pos_of_dvd (Nat.succ_ne_zero p) hdiv) hu hv code
    · intro p h q g hpair
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      change u p=u q at h1
      change v p=v q at h2
      have hc : p+1=2^(u p)*257^(v p) := (mem_filter.mp h).2.1
      have hd : q+1=2^(u q)*257^(v q) := (mem_filter.mp g).2.1
      exact Nat.succ.inj (hc.trans (by rw [h1,h2,←hd]))
  have hM : M.card ≤ R.card := by
    apply small_auxiliary Q R
    intro r hr p hq q hq'
    obtain ⟨hrI,hpr,hrz⟩ := mem_filter.mp hr
    exact unique r hpr (by have := (mem_Icc.mp hrI).1; omega) hrz p (mem_filter.mp hq).1 q (mem_filter.mp hq').1
  have hL : L.card=17 := by decide +kernel
  have hR : R.card=53 := by decide +kernel
  have union := card_union_le I M
  apply le_trans (card_le_card (t := I ∪ M) ?_)
  · omega
  · intro x hx
    obtain ⟨hq,he|he⟩ := mem_filter.mp hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq, he⟩)

def H1 : Prop :=
  ∃ C : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) → padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257}:Finset ℕ))
    let Q := P.filter (fun p => 257 ∣ p+1)
    let u := fun p : ℕ => (p+1).factorization 2
    let v := fun p : ℕ => (p+1).factorization 257
    (Q.filter (fun p => p+1=2^(u p)*257^(v p) ∧ (u p).Coprime (v p) ∧ Odd (u p+v p) ∧
      (16 < u p ∨ 16 < v p))).card ≤ C

def H2 : Prop :=
  ∃ D : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) → padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257}:Finset ℕ))
    let Q := P.filter (fun p => 257 ∣ p+1)
    let u := fun p : ℕ => (p+1).factorization 2
    let v := fun p : ℕ => (p+1).factorization 257
    let R := (Icc 3 257).filter (fun r => r.Prime ∧ r ≠ 257)
    (Q.filter (fun p => p+1 ≠ 2^(u p)*257^(v p) ∧ ¬ ∃ r ∈ R, r ∣ p+1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1.H1 := by
  classical
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨70+C+D,?_⟩
  intro n hn only ha _ heven _ _ _ _ _ _
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257}:Finset ℕ))
  let Q := P.filter (fun p => 257 ∣ p+1)
  let u := fun p : ℕ => (p+1).factorization 2
  let v := fun p : ℕ => (p+1).factorization 257
  let R := (Icc 3 257).filter (fun r : ℕ => r.Prime ∧ r≠257)
  let pure := fun p : ℕ => p+1=2^(u p)*257^(v p)
  let W := Q.filter (fun p => (pure p ∧ u p ≤ 16 ∧ v p ≤ 16) ∨ ∃ r ∈ R, r ∣ p+1)
  let H := Q.filter (fun p => pure p ∧ (u p).Coprime (v p) ∧ Odd (u p+v p) ∧ (16<u p ∨ 16<v p))
  let Y := Q.filter (fun p => ¬ pure p ∧ ¬ ∃ r ∈ R, r ∣ p+1)
  have hH : H.card ≤ C := hC n hn only ha heven
  have hY : Y.card ≤ D := hD n hn only ha heven
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' only
  obtain ⟨hp,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hs
  obtain ⟨_,_,unique,_⟩ := facts hp (prime_dvd_prime_pow hz) E
  have hW : W.card ≤ 70 := covered_suppliers P hp (fun r hpr h2 hrz =>
    unique r hpr h2 (by simpa using hrz))
  have cover : Q ⊆ W ∪ H ∪ Y := by
    intro p h
    by_cases hc : pure p
    · by_cases hh : 16<u p ∨ 16<v p
      · have hval : 0<v p := hz.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp h).2
        have shape := pure_shape (hp p (mem_filter.mp h).1).1 hval hc
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hc,shape.1,shape.2,hh⟩))
      · have hu : u p ≤ 16 := by omega
        have hv : v p ≤ 16 := by omega
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,Or.inl ⟨hc,hu,hv⟩⟩))
    · by_cases small : ∃ r ∈ R, r ∣ p+1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,Or.inr small⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hc,small⟩)
  change Q.card ≤ _
  have h0 := card_le_card cover
  have h1 := card_union_le W H
  have h2 := card_union_le (W ∪ H) Y
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1_H1_R1
