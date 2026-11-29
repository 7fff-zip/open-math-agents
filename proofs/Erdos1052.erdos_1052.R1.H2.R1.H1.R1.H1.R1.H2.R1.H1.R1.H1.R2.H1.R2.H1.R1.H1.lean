import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1
import Mathlib
/-! The five-anchor least-prime split and its proof are from @bennybuoy (antigravity+codex) in PR #68123. The forest remainder bound is from the exponent-eleven reduction and the finite-support recursion extends PR #61629. The two cases close in 96 and 5,258 adaptive states. -/
namespace FiveAnchorPartition

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1

private lemma support_edges {d : ℕ} {R : Finset ℕ} (lo : 163 ≤ d)
    (pr : ∀ r ∈ R, r.Prime ∧ 19 ≤ r)
    (bal : (2^d+1)*(∏ r ∈ R, (r+1)) = 2^(d-7)*135*(∏ r ∈ R, r)) :
    (∀ i ∈ R, ∀ q : ℕ, q.Prime → 3 < q → q ∣ i+1 → q ∈ insert 5 R) ∧
    (∀ q ∈ R, ∀ i ∈ R, ∀ j ∈ R, q ∣ i+1 → q ∣ j+1 → i=j) := by
  have n5 : 5 ∉ R := fun h => by have := (pr 5 h).2; omega
  let T := insert 5 R
  have balT : (2^d+1)*(∏ r ∈ T, (r+1)) = 2^(d-6)*3^4*(∏ r ∈ T, r) := by
    have sh : d-6 = d-7+1 := by omega
    simp only [T, Finset.prod_insert n5, sh, pow_succ (2:ℕ) (d-7)]
    linear_combination 6 * bal
  have prT : ∀ r ∈ T, r.Prime ∧ 3 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · decide
    · exact ⟨(pr r h).1, by have := (pr r h).2; omega⟩
  obtain ⟨_,edge,uniq,_⟩ := ledger_data (by positivity) prT balT
  exact ⟨fun i hi => edge i (Finset.mem_insert_of_mem hi), fun q hq i hi j hj =>
    uniq q (Finset.mem_insert_of_mem hq) i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)⟩

/-- Every support has an element at most 127. Above that threshold the three
exceptional leaves and the Mersenne tail together have insufficient reciprocal mass. -/
private lemma small_member {d : ℕ} {R : Finset ℕ} (lo : 163 ≤ d)
    (pr : ∀ r ∈ R, r.Prime ∧ 19 ≤ r)
    (supplier : ∃! t : ℕ, t ∈ R ∧ 5 ∣ t+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) ≤ 2)
    (bal : (2^d+1)*(∏ r ∈ R, (r+1)) = 2^(d-7)*135*(∏ r ∈ R, r)) :
    ∃ r ∈ R, r ≤ 127 := by
  classical
  by_contra! high
  obtain ⟨edge,uniq⟩ := support_edges lo pr bal
  let E := R.filter (fun i => ¬ ∃ q ∈ R, q ∣ i+1)
  have sub : E ⊆ R := Finset.filter_subset _ _
  have child : ∀ i ∈ R \ E, ∃ q ∈ R, q ∣ i+1 := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨mem,he⟩
    by_contra missing
    exact he (Finset.mem_filter.mpr ⟨mem,missing⟩)
  obtain ⟨w,charge,cap,_,_⟩ := leaf_cap R E sub
    (fun r hr => ⟨(pr r hr).1, by have := high r hr; omega⟩) child uniq
  obtain ⟨t,ht,unique⟩ := supplier
  let M := E.filter (fun r => ¬3 ∣ r+1 ∧ r ≠ t)
  have powers : ∀ r ∈ M, ∃ e : ℕ, 13 ≤ e ∧ r+1 = 2^e := by
    intro r hr
    obtain ⟨he,h3,ne⟩ := Finset.mem_filter.mp hr
    apply large_exponent (pr r (sub he)).1 (high r (sub he))
    · apply plain_leaf
      intro q qp q2 dv
      by_cases h : q = 3
      · exact h3 (h ▸ dv)
      have q3 : 3 < q := by have := qp.two_le; omega
      rcases Finset.mem_insert.mp (edge r (sub he) q qp q3 dv) with rfl | mem
      · exact ne (unique r ⟨sub he,dv⟩)
      · exact (Finset.mem_filter.mp he).2 ⟨q,mem,dv⟩
    · intro i x hx h
      fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
  have tern := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (r+1).factorization 3) sub (by simp)
  have three : (∑ r ∈ E, ((r+1).factorization 3 : ℚ)) ≤ 2 := by exact_mod_cast tern.trans budget
  have single : (∑ r ∈ E, if r=t then (1:ℚ) else 0) ≤ 1 := by simp; split <;> norm_num
  have cost : ∀ r ∈ E, w r ≤ (2/127:ℚ)*((r+1).factorization 3) +
      (2/127)*(if r=t then 1 else 0) + (if r∈M then 4/((r:ℚ)+1) else 0) := by
    intro r hr
    have hg := high r (sub hr)
    have hq : (128:ℚ) ≤ r := by exact_mod_cast hg
    have bound : w r ≤ 2/127 := (cap r hr).trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
    by_cases hm : r∈M
    · rw [if_pos hm]
      have z := (cap r hr).trans (pot_four (r:=r) (by omega))
      split <;> linarith [Nat.cast_nonneg (α:=ℚ) ((r+1).factorization 3)]
    · rw [if_neg hm,add_zero]
      by_cases ht : r=t
      · rw [if_pos ht]; linarith [Nat.cast_nonneg (α:=ℚ) ((r+1).factorization 3)]
      rw [if_neg ht,mul_zero,add_zero]
      have hd : 3 ∣ r+1 := by by_contra no; exact hm (Finset.mem_filter.mpr ⟨hr,no,ht⟩)
      have val := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) hd
      have one : (1:ℚ) ≤ (r+1).factorization 3 := by exact_mod_cast val
      linarith
  have filt : E.filter (fun r => r∈M) = M := by
    ext r
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have upper := charge.trans (Finset.sum_le_sum cost)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, filt] at upper
  have tail := pure_tail M 13 powers
  have lower := (ratios (by omega : 7 ≤ d) (by decide) bal).1
  have expo : (8192:ℚ) ≤ 2^d := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 13≤d))
  have gap : (128:ℚ)*(2^d+1)/(135*2^d) < 19/20 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  simp only [← Finset.sum_filter] at single
  simp only [one_div] at upper
  norm_num at lower tail
  linarith

/-- The order of minus two rules out every small prime as a source divisor. -/
private lemma no_small_source {d m : ℕ} (odd : Odd d)
    (rough : ∀ q : ℕ, q.Prime → q ∣ d → 163 ≤ q ∧ q%3=1)
    (mp : m.Prime) (low : 19 ≤ m) (high : m ≤ 127) : ¬ m ∣ 2^d+1 := by
  let _ : Fact m.Prime := ⟨mp⟩
  have cop : d.Coprime (m-1) := by
    apply Nat.coprime_of_dvd
    intro q qp qd qm
    have := (rough q qp qd).1
    have := Nat.le_of_dvd (by omega : 0 < m-1) qm
    omega
  have two : (2 : ZMod m) ≠ 0 := by
    change ((2:ℕ) : ZMod m) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  intro dv
  have h := (ZMod.natCast_eq_zero_iff _ m).mpr dv
  push_cast at h
  have pow : (-2 : ZMod m)^d = 1 := by rw [odd.neg_pow]; linear_combination -h
  have one := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one pow) (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr two)))
  have zero : ((3:ℕ) : ZMod m) = 0 := by push_cast; linear_combination -one
  have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ m).mp zero)
  omega

set_option maxRecDepth 4000 in
/-- Enumerate the smooth successors of a least prime and record the coefficients
obtained by cancelling its contribution to the balance. -/
private lemma profiles {m : ℕ} (mp : m.Prime) (lo : 19 ≤ m) (hi : m ≤ 127)
    (smooth : (m+1).primeFactors ⊆ {2,3,5}) (no27 : ¬27 ∣ m+1) :
    ∃ v c : ℕ, 7 ≤ v ∧ v ≤ 14 ∧ m ∣ c ∧ c*(m+1) = 2^(v-7)*135*m ∧
      ((5 ∣ m+1 ∧ (m,v,c) ∈ ({(19,9,513), (29,8,261), (59,9,531), (79,11,2133), (89,8,267)} : Finset (ℕ × ℕ × ℕ))) ∨
       (¬5 ∣ m+1 ∧ (m,v,c) ∈ ({(23,10,1035), (31,12,4185), (47,11,2115), (71,10,1065), (127,14,17145)} : Finset (ℕ × ℕ × ℕ)))) := by
  have tab : ∀ i : Fin 128, i.val.Prime → 19 ≤ i.val →
      (∀ j ∈ ({7,11,13,17,19,31,37} : Finset ℕ), ¬j ∣ i.val+1) → ¬27 ∣ i.val+1 →
      i.val ∈ ({19,23,29,31,47,59,71,79,89,127} : Finset ℕ) := by decide
  have primes : ∀ j ∈ ({7,11,13,17,19,31,37} : Finset ℕ), j.Prime ∧ 5 < j := by decide
  have onlySmall (j : ℕ) (hj : j ∈ ({7,11,13,17,19,31,37} : Finset ℕ)) (dv : j ∣ m+1) : False := by
    obtain ⟨jp,j5⟩ := primes j hj
    have mem := smooth (Nat.mem_primeFactors.mpr ⟨jp,dv,by omega⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have mem := tab ⟨m,by omega⟩ mp lo onlySmall no27
  change m ∈ ({19,23,29,31,47,59,71,79,89,127} : Finset ℕ) at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,513,by decide⟩
  · exact ⟨10,1035,by decide⟩
  · exact ⟨8,261,by decide⟩
  · exact ⟨12,4185,by decide⟩
  · exact ⟨11,2115,by decide⟩
  · exact ⟨9,531,by decide⟩
  · exact ⟨10,1065,by decide⟩
  · exact ⟨11,2133,by decide⟩
  · exact ⟨8,267,by decide⟩
  · exact ⟨14,17145,by decide⟩

/-- The least prime supplies five. Its removal exhausts that factor. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d m v c : ℕ, 163 ≤ d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → 163 ≤ q ∧ q%3=1) →
    (m,v,c) ∈ ({(19,9,513), (29,8,261), (59,9,531), (79,11,2133), (89,8,267)} : Finset (ℕ × ℕ × ℕ)) →
    ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ m < r ∧ 2^v*(r+1) < c*r ∧
      r ∉ ({5,7,11,17,67,83,331,661} : Finset ℕ)) →
    (∃! t : ℕ, t ∈ S ∧ m ∣ t+1) → (∀ r ∈ S, ¬5 ∣ r+1) →
    (∑ r ∈ S, (r+1).factorization 3) + (m+1).factorization 3 ≤ 2 →
    (2^d+1)*(∏ r ∈ S, (r+1)) = 2^(d-v)*c*(∏ r ∈ S, r) → d ≤ L

/-- The least prime has a five-free successor. Its supplier and the supplier of five both survive. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d m v c : ℕ, 163 ≤ d → Odd d →
    (∀ q : ℕ, q.Prime → q ∣ d → 163 ≤ q ∧ q%3=1) →
    (m,v,c) ∈ ({(23,10,1035), (31,12,4185), (47,11,2115), (71,10,1065), (127,14,17145)} : Finset (ℕ × ℕ × ℕ)) →
    ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime ∧ m < r ∧ 2^v*(r+1) < c*r ∧
      r ∉ ({5,7,11,17,67,83,331,661} : Finset ℕ)) →
    (∃! t : ℕ, t ∈ S ∧ m ∣ t+1) → (∃! t : ℕ, t ∈ S ∧ 5 ∣ t+1) →
    (∑ r ∈ S, (r+1).factorization 3) + (m+1).factorization 3 ≤ 2 →
    (2^d+1)*(∏ r ∈ S, (r+1)) = 2^(d-v)*c*(∏ r ∈ S, r) → d ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro d lo odd rough R pr supplier budget bal
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  obtain ⟨r,hr,small⟩ := small_member lo base supplier budget bal
  let m := R.min' ⟨r,hr⟩
  have hm : m ∈ R := R.min'_mem _
  have least (i : ℕ) (hi : i∈R) : m ≤ i := R.min'_le i hi
  have m127 := (least r hr).trans small
  have m19 := (pr m hm).2.1
  obtain ⟨edge,uniq⟩ := support_edges lo base bal
  have smooth : (m+1).primeFactors ⊆ {2,3,5} := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have dv := Nat.dvd_of_mem_primeFactors hq
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! h
    have q3 : 3 < q := by have := qp.two_le; omega
    have mem := (Finset.mem_insert.mp (edge m hm q qp q3 dv)).resolve_left h.2.2
    have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qp (by omega)
      (pr m hm).1 (by omega) dv
    have := least q mem
    omega
  have no27 : ¬27 ∣ m+1 := by
    intro dv
    have cost := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mp
      (show 3^3 ∣ m+1 from dv)
    have one := Finset.single_le_sum (f:=fun t : ℕ => (t+1).factorization 3)
      (fun t _ => Nat.zero_le _) hm
    change 3 ≤ (m+1).factorization 3 at cost
    omega
  obtain ⟨v,c,vlo,vhi,mc,cert,shape⟩ := profiles (pr m hm).1 m19 m127 smooth no27
  let S := R.erase m
  have vd : v ≤ d := by omega
  have eqS : (2^d+1)*(∏ r ∈ S, (r+1)) = 2^(d-v)*c*(∏ r ∈ S, r) := by
    simpa [S,Finset.sdiff_singleton_eq_erase] using
      peel (Finset.singleton_subset_iff.mpr hm) vlo vd (c:=c) (by simpa using cert) bal
  have prS : ∀ r ∈ S, r.Prime ∧ m < r ∧ 2^v*(r+1) < c*r ∧
      r ∉ ({5,7,11,17,67,83,331,661} : Finset ℕ) := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact ⟨(pr i mem).1,lt_of_le_of_ne (least i mem) ne.symm,
      by simpa using price (Finset.singleton_subset_iff.mpr hi) vd eqS,(pr i mem).2.2⟩
  have supplyM : ∃! t : ℕ, t ∈ S ∧ m ∣ t+1 := by
    have dv : m ∣ (2^d+1)*(∏ r ∈ S, (r+1)) := by rw [eqS]; exact (mc.mul_left _).mul_right _
    have tail := ((pr m hm).1.dvd_mul.mp dv).resolve_left
      (no_small_source odd rough (pr m hm).1 m19 m127)
    obtain ⟨i,hi,di⟩ := ((pr m hm).1.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp tail
    exact ⟨i,⟨hi,di⟩,fun j hj => uniq m hm j (Finset.mem_erase.mp hj.1).2 i
      (Finset.mem_erase.mp hi).2 hj.2 di⟩
  have rem : (∑ r ∈ S, (r+1).factorization 3) + (m+1).factorization 3 ≤ 2 :=
    (Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) R hm).le.trans budget
  obtain ⟨t,ht,unique⟩ := supplier
  rcases shape with ⟨five,profile⟩ | ⟨no5,profile⟩
  · have spent : ∀ r ∈ S, ¬5 ∣ r+1 := by
      intro i hi dv
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      exact ne ((unique i ⟨mem,dv⟩).trans (unique m ⟨hm,five⟩).symm)
    exact (hA d m v c lo odd rough profile S prS supplyM spent rem eqS).trans (le_max_left _ _)
  · have left : ∃! i : ℕ, i ∈ S ∧ 5 ∣ i+1 := by
      refine ⟨t,⟨Finset.mem_erase.mpr ⟨?_,ht.1⟩,ht.2⟩,fun i hi =>
        unique i ⟨(Finset.mem_erase.mp hi.1).2,hi.2⟩⟩
      rintro rfl
      exact no5 ht.2
    exact (hB d m v c lo odd rough profile S prS supplyM left rem eqS).trans (le_max_right _ _)

end FiveAnchorPartition

open Finset
namespace FiveAnchor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1 (ledger_data right_depth)
namespace PathCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
    apply path_bound g (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
    have mult : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := prod_sdiff sub
    rw [←mult,mul_comm ((fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)



end PathCap
def prods : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | x :: xs, B => prods xs B ++ (if x ≤ B then (prods xs (B / x)).map (fun d => x * d) else [])

def upTo : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (n+1) :: upTo n

theorem prods_mem {s l : List ℕ} (h : s.Sublist l) :
    ∀ B, (∀ x ∈ s, 0 < x) → s.prod ≤ B → s.prod ∈ prods l B := by
  induction h with
  | slnil => intro B _ _; simp [prods]
  | cons x h ih =>
    intro B hp hB
    simp only [prods, List.mem_append]
    exact Or.inl (ih B hp hB)
  | cons_cons x h ih =>
    intro B hp hB
    rename_i s' l'
    have hx : 0 < x := hp x (by simp)
    have hs : ∀ y ∈ s', 0 < y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hpos : 0 < s'.prod := List.prod_pos hs
    rw [List.prod_cons] at hB ⊢
    have hxB : x ≤ B := le_trans (Nat.le_mul_of_pos_right x hpos) hB
    simp only [prods, List.mem_append, if_pos hxB, List.mem_map]
    right
    refine ⟨s'.prod, ih (B / x) hs ?_, rfl⟩
    exact (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hB)

theorem mem_upTo : ∀ n j : ℕ, j ≤ n → j ∈ upTo n := by
  intro n
  induction n with
  | zero => intro j hj; simp [upTo]; omega
  | succ n ih =>
    intro j hj
    simp only [upTo, List.mem_cons]
    rcases Nat.lt_or_ge j (n+1) with h | h
    · exact Or.inr (ih j (by omega))
    · exact Or.inl (by omega)

structure Hyp (T : Finset ℕ) : Prop where
  pr : ∀q∈T,q.Prime ∧ q≠2 ∧ q≠3
  dis : Disjoint T ({3,7,11,17,67,83,331,661}:Finset ℕ)
  cl : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→q∈T
  un : ∀ q ∈ T, ∀ r ∈ T, ∀ t ∈ T, q ∣ r+1 → q ∣ t+1 → r = t
  sq : ∀r∈T,∀q,q.Prime→q≠2→q≠3→q∣r+1→¬q^2∣r+1
  lo : 81/64-1/(2:ℚ)^65≤(∏q∈T,(((q:ℚ)+1)/q))
  hi : (∏q∈T,(((q:ℚ)+1)/q))≤81/64

structure Valid (T : Finset ℕ) (O : List ℕ) (b pn pd L : ℕ) : Prop where
  opn : ∀ c ∈ T, c ≤ L → (∀ r ∈ T, r ≤ L → ¬ c ∣ r+1) → c ∈ O
  bud : ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 ≤ b
  prd : ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) = (pn:ℚ)/pd

theorem split_odd (n : ℕ) (hn : n ≠ 0) :
    ∃ m, (3^(n.factorization 3) * m) * 2^(n.factorization 2) = n ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ m ∣ n := by
  have hu : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  refine ⟨ordCompl[3] (ordCompl[2] n), ?_, ?_, ?_, ?_⟩
  · have e1 := Nat.ordProj_mul_ordCompl_eq_self n 2
    have e2 := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] n) 3
    have hf : (ordCompl[2] n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_ordCompl]
      exact Finsupp.erase_ne (by norm_num)
    rw [← hf, e2, mul_comm]
    exact e1
  · intro h2
    exact Nat.not_dvd_ordCompl Nat.prime_two hn (dvd_trans h2 (Nat.ordCompl_dvd _ _))
  · exact Nat.not_dvd_ordCompl Nat.prime_three hu
  · exact dvd_trans (Nat.ordCompl_dvd _ _) (Nat.ordCompl_dvd _ _)

theorem inc_valid {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t : ℕ} (V : Valid T O b pn pd L)
    (ht : t ∈ T) (hL : L < t) (hmin : ∀ q ∈ T, L < q → t ≤ q) :
    Valid T (t :: O.filter (fun x => decide ((t+1) % x ≠ 0))) (b - (t+1).factorization 3)
      (pn*(t+1)) (pd*t) t := by
  have ht0 : t ≠ 0 := (H.pr t ht).1.ne_zero
  have e1 : T.filter (fun q => L < q) = insert t (T.filter (fun q => t < q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hLq⟩
      have := hmin q hq hLq
      rcases Nat.eq_or_lt_of_le this with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨hq, h⟩
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, hL⟩
      · exact ⟨hq, by omega⟩
  have e2 : T.filter (fun q => q ≤ t) = insert t (T.filter (fun q => q ≤ L)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqt⟩
      by_cases h : q = t
      · exact Or.inl h
      · right
        refine ⟨hq, ?_⟩
        by_contra hc
        have := hmin q hq (by omega)
        omega
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hq, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hct hno
    by_cases h : c = t
    · subst h; exact List.mem_cons_self
    · have hcL : c ≤ L := by
        by_contra hh
        have := hmin c hc (by omega)
        omega
      have hcO := V.opn c hc hcL (fun r hr hrL => hno r hr (by omega))
      have hnd : ¬ c ∣ t+1 := hno t ht le_rfl
      apply List.mem_cons_of_mem
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hcO, fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)⟩
  · have hb := V.bud
    rw [e1, Finset.sum_insert (by simp)] at hb
    omega
  · rw [e2, Finset.prod_insert (by simp only [Finset.mem_filter, not_and, not_le]; intro _; exact hL), V.prd]
    push_cast
    ring

theorem prod_ge {T : Finset ℕ} (H : Hyp T) (L : ℕ) :
    ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) ≤ ∏ q ∈ T, (((q:ℚ)+1)/q) := by
  have hpos : ∀ q ∈ T, (0:ℚ) ≤ ((q:ℚ)+1)/q := fun q _ => by positivity
  have hone : ∀ q ∈ T, (1:ℚ) ≤ ((q:ℚ)+1)/q := by
    intro q hq
    have : (0:ℚ) < q := by exact_mod_cast (H.pr q hq).1.pos
    rw [le_div_iff₀ this]; linarith
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q ≤ L)]
  have h1 : (1:ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q ≤ L), (((q:ℚ)+1)/q) := by
    have := Finset.prod_le_prod (s := T.filter (fun q : ℕ => ¬ q ≤ L)) (f := fun _ : ℕ => (1:ℚ))
      (g := fun q : ℕ => ((q:ℚ)+1)/q) (fun _ _ => zero_le_one)
      (fun q hq => hone q (Finset.mem_filter.mp hq).1)
    simpa using this
  have h0 : (0:ℚ) ≤ ∏ q ∈ T.filter (fun q => q ≤ L), (((q:ℚ)+1)/q) :=
    Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
  exact le_mul_of_one_le_right h0 h1




/-- A sum of positive charges below one controls the multiplicative path corrections. -/
theorem product_charge {ι : Type*} (S : Finset ι) (u : ι → ℚ)
    (hu : ∀ p ∈ S, 0 ≤ u p) (hs : ∑ p ∈ S,u p < 1) :
    ∏ p ∈ S, (1 + u p) ≤ 1 / (1 - ∑ p ∈ S, u p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h : 0 ≤ u p := hu p (mem_insert_self ..)
    have hrest : ∀ q ∈ S, 0 ≤ u q := fun q hq => hu q (mem_insert_of_mem hq)
    have hsum := sum_nonneg hrest
    rw [sum_insert hp] at hs ⊢
    rw [prod_insert hp]
    have hs' : (∑ q ∈ S,u q) < 1 := by linarith
    have h0 : 0 < 1 - (∑ q ∈ S, u q) := by linarith
    have h1 : 0 < 1 - (u p + ∑ q ∈ S, u q) := by linarith
    calc
      _ ≤ (1 + u p) * (1 / (1 - ∑ q ∈ S, u q)) := mul_le_mul_of_nonneg_left (ih hrest hs') (by linarith)
      _ ≤ _ := by
        rw [mul_one_div, div_le_div_iff₀ h0 h1]
        nlinarith [mul_nonneg h hsum, sq_nonneg (u p)]

/-- A common charge covers every path, with explicit corrections for the short paths. -/
theorem sum_charge {ι : Type*} [DecidableEq ι] (S candidates : Finset ι)
    (w : ι → ℚ) (base : ℚ) (N : ℕ) (count : S.card ≤ N) (base_nn : 0 ≤ base)
    (hbig : ∀ u ∈ S, u ∉ candidates → w u ≤ base)
    (hsmall : ∀ u ∈ candidates, base ≤ w u) :
    ∑ u ∈ S, w u ≤ N * base + ∑ u ∈ candidates, (w u - base) := by
  classical
  have hind (p : ι) (hp : p ∈ S) : w p ≤ base + (if p ∈ candidates then w p - base else 0) := by
    split_ifs with h
    · linarith
    · simpa using hbig p hp h
  have hrest : ∑ u ∈ S.filter (fun p => p ∈ candidates), (w u - base) ≤
      ∑ u ∈ candidates, (w u-base) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro u h; exact (mem_filter.mp h).2
    · intro u hu _; exact sub_nonneg.mpr (hsmall u hu)
  have hcount : (S.card:ℚ) * base ≤ (N:ℚ) * base :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast count) base_nn
  calc
    _ ≤ ∑ u ∈ S, (base + (if u ∈ candidates then w u - base else 0)) := sum_le_sum hind
    _ = (S.card:ℚ)*base + ∑ u ∈ S.filter (fun p => p ∈ candidates), (w u - base) := by
      rw [sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul]
      have eqs : S ∩ candidates = S.filter (fun p => p ∈ candidates) := by ext p; simp
      rw [eqs]
    _ ≤ _ := add_le_add hcount hrest

/-- The combination of the ordinary paths and the Mersenne paths cannot reach the required mass. -/
theorem combined_charge {pref target cap tail mers : ℚ} (hp : 0 ≤ pref) (ht : 0 < target)
    (hc : 0 ≤ cap) (hm : 0 ≤ mers) (hm1 : mers < 1)
    (hmB : tail ≤ 1 / (1-mers)) (hroom : cap+mers < 1-pref/target) :
    pref * ((1/(1-cap)) * tail) < target := by
  have hcomp : 0 ≤ pref/target := div_nonneg hp ht.le
  have h0 : 0 < 1-cap := by linarith
  have h1 : 0 < 1-mers := by linarith
  have hplus : pref/target < (1-cap)*(1-mers) := by nlinarith [mul_nonneg hc hm]
  have hnum : pref < target*((1-cap)*(1-mers)) := by
    simpa [mul_comm target] using (div_lt_iff₀ ht).mp hplus
  calc
    _ ≤ pref * ((1/(1-cap)) * (1/(1-mers))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmB (by positivity)) hp
    _ = pref / ((1-cap)*(1-mers)) := by simp [div_eq_mul_inv, mul_comm]
    _ < _ := (div_lt_iff₀ (mul_pos h0 h1)).mpr hnum




/-- For primes of the form 2^j-1 below 2^61-1 the possible exponents form a short list. -/
private def compositeDivisor : ℕ → ℕ
  | 4 => 3
  | 6 => 3
  | 8 => 3
  | 9 => 7
  | 10 => 3
  | 11 => 23
  | 12 => 3
  | 14 => 3
  | 15 => 7
  | 16 => 3
  | 18 => 3
  | 20 => 3
  | 21 => 7
  | 22 => 3
  | 23 => 47
  | 24 => 3
  | 25 => 31
  | 26 => 3
  | 27 => 7
  | 28 => 3
  | 29 => 233
  | 30 => 3
  | 32 => 3
  | 33 => 7
  | 34 => 3
  | 35 => 31
  | 36 => 3
  | 37 => 223
  | 38 => 3
  | 39 => 7
  | 40 => 3
  | 41 => 13367
  | 42 => 3
  | 43 => 431
  | 44 => 3
  | 45 => 7
  | 46 => 3
  | 47 => 2351
  | 48 => 3
  | 49 => 127
  | 50 => 3
  | 51 => 7
  | 52 => 3
  | 53 => 6361
  | 54 => 3
  | 55 => 23
  | 56 => 3
  | 57 => 7
  | 58 => 3
  | 59 => 179951
  | 60 => 3
  | _ => 1

private theorem short_table : ∀ e : Fin 61, let p := 2^e.val-1
    p ≤ 1 ∨ p ∈ ({3,7,31,127,8191,131071,524287,2147483647} : Finset ℕ) ∨
    (1 < compositeDivisor e ∧ compositeDivisor e < p ∧ p % compositeDivisor e = 0) := by
  decide +kernel

def mersenneLower (z : ℕ) : ℕ :=
  if z ≤ 31 then 31 else if z ≤ 127 then 127 else if z ≤ 8191 then 8191
  else if z ≤ 131071 then 131071 else if z ≤ 524287 then 524287
  else if z ≤ 2147483647 then 2147483647 else 2305843009213693951

theorem mersenneLower_ge (z : ℕ) : 31 ≤ mersenneLower z := by
  unfold mersenneLower
  split_ifs <;> omega

theorem mersenneLower_le {p e z : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7)
    (hpow : p+1 = 2^e) (hz : z ≤ p) : mersenneLower z ≤ p := by
  by_cases he : e < 61
  · have tab := short_table ⟨e,he⟩
    dsimp only at tab
    rw [← hpow, Nat.add_sub_cancel] at tab
    rcases tab with h | h | ⟨h,lt,md⟩
    · have := hp.two_le; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      unfold mersenneLower
      split_ifs <;> omega
    · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero md) with hh | hh <;> omega
  · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show 61 ≤ e by omega)
    rw [← hpow] at hl
    norm_num at hl
    unfold mersenneLower
    split_ifs <;> omega


/-- First exponent e with lo < w * 2^e - 1, when w is positive. -/
def windowExp (w lo : ℕ) : ℕ :=
  if lo+1 < w then 0 else ((lo+1)/w).log2+1

/-- Enumerate the successive values u*2^k-1 up to an inclusive upper cutoff. -/
def windowRay : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel+1, u, hi =>
    if u ≤ hi+1 then (u-1) :: windowRay fuel (2*u) hi else []


structure HotRow where
  w : ℕ
  first : ℕ
  last : ℕ
  keepCode : ℕ

/-- Six-bit digits store one more than each retained exponent. -/
def rowExps : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, code => if code=0 then [] else (code%64-1) :: rowExps f (code/64)

def HotRow.keep (r : HotRow) : List ℕ :=
  (rowExps 64 r.keepCode).map (fun e => r.w*2^e-1)

structure HotBlock where
  base : ℕ
  size : ℕ
  keyBits : ℕ
  lowBits : ℕ
  spanBits : ℕ
  width : ℕ
  blob : ℕ
  witnessBits : ℕ
  witnesses : ℕ

def HotBlock.raw (b : HotBlock) (i : ℕ) := (b.blob >>> (i*b.width)) % 2^b.width
def HotBlock.key (b : HotBlock) (i : ℕ) := b.base+b.raw i % 2^b.keyBits

def HotBlock.row (b : HotBlock) (i : ℕ) : HotRow :=
  let v := b.raw i
  let lo := (v >>> b.keyBits) % 2^b.lowBits
  let x := v >>> (b.keyBits+b.lowBits)
  ⟨b.base+v % 2^b.keyBits,lo,lo+x % 2^b.spanBits,x >>> b.spanBits⟩

def HotBlock.position (b : HotBlock) (w : ℕ) : ℕ → ℕ → ℕ
  | 0, idx => idx
  | fuel+1, idx =>
    let jump := idx+2^fuel
    if jump < b.size ∧ b.key jump ≤ w then b.position w fuel jump else b.position w fuel idx

inductive HotTree where
  | block (r : HotBlock)
  | fork (pivot : ℕ) (left right : HotTree)

private def f := HotTree.fork
private def b (start n a l t width data fb cert : ℕ) : HotTree := .block ⟨start,n,a,l,t,width,data,fb,cert⟩

def hotRows : HotTree :=
(f 7826977 (f 141639 (f 10033 (f 1835 (f 383 (f 79 (b 1 16 7 3 6 58 0xc531800002061421cc469448e28611a4f0000000000d2cba0000002461448e000000003c588ae2471851030872b0060e3081826c9e000000000146270000000d1c57596000000000185a48048f2c6143510e00001038810e62214cf34b24572049e34cc2071628080020512388b700 18 0x19c03dfba49c04930392c00350013c061f000ec0e590041c00530019c00470348401e7003c40067002fc01df1191400b501d5c00350019401af0f50c002f0131c19a30011c01a500314007f024bc01af0d0dc00df003a4002f) (f 229 (b 79 16 7 2 6 56 0x3af0000000b982b2e8000000000006e4000000000108e200000000a186de0000003081895c00000000c134ce000000012196cc01c61640612cbe0000000001893a000000000d32b000001c60811aa4a2681640a22c8e00000001228e8a0000000061088800002040814680 13 0x83021812405602f02780ec06a92f17a9a8450207103080a414e061b1c80d40860ad) (b 229 16 8 1 5 55 0xb2461440615f3000000001826e28000000000a8c10000000000857e000000000296f8000000000015d8000000000a4ba000000008121540000007924429800000000002cd8000000000659a00000000508f320000000002a61404d238a1838c20000002050938300000000408b00 9 0xda49248ec523b44a0c9e4730f4d6a49))) (f 947 (f 685 (b 383 16 9 2 5 44 0x1c3252c000714362fc00000003af800001021aec000000666e003c81c4dabe000f1436ab400000002aae00051021aa600000029aa40000006a268000000d6a6000001022a5891c61023a52000000a424a044d243d200 18 0x994003b00254003d86d7c006b0016443cf04b4405030016400c7000bc0059000ac006500224002b0011c002f000bc004f000ac0035000ac7507001fc0083002b4007f) (b 685 16 9 1 5 67 0x7560000000000003045bf8000000000000037a00000000000021aea00003892071436dcc00000000000064b880000000000002326000000000b1c25642000000000914364740000000000000f8c0000000000001471100000000e30a11a2000000002871834c35e61440e288184d850000000000000830100000000000020a00 11 0x350a613c8d84f4b21c42c86189e0bc1e829)) (f 1413 (b 947 16 9 1 5 56 0x103c0000000006107a800000000000ba400001c60c1734c00000000010b220000000161decc00000000c11eca0000000002a6c4000000000012b00000000000169c00000000022a9a000000000006960000000000169200000001824a2c92061438c25a0800000000e34a00 13 0x1e814f94a06501580d40d603d0ad80a4092035014838c0860e9014811c06a06d) (b 1413 16 9 1 5 44 0x13a200000000fa000000000b9a00058c1b398b1840c15a76000c9e1de6e0000226be4a00000075e3a00038c19a3000058a1b62c00000000a1a00000000e18000000396140000002160a00000018a0200000018e00 13 0xc206d111810c466043035cc9c2ba09701d81b40ce02b603814c0ca059)))) (f 4457 (f 2539 (b 1835 16 10 3 5 65 0x809334e00000000a20651998000000000a1b0cb000000000000de5ce00000000000652d100000000000046680000000000010cb14000000000000457400000000000002b779c61648c204e11d000000000002248a00000000000212446000000000000321d0000000002c3590a8000000000000082c000000000000c400 13 0xc4c0760d302181979f2c251e3825405e05307480f405e04302c80ec05e029) (f 2973 (b 2539 16 9 3 5 51 0x610876000000002bce100000000b79bf71a58a206e346000000000a6600000594326cb800000000298e000000000371800000000025b80000000188b6800000000016700000000612c40000000104584000000000d30000000382a9090000000042200 11 0x2907628c238530ce2b48cc09) (b 2973 16 11 1 6 41 0x16d000000007608030610faed22860a1be20007048de254e24266d80000041f6a40000002b40000000158d0000001aba800000015c80000001ab40000000d5700000012a78000013d0b000091c8800 11 0x2b05e0a424a0b2c2e85e8a574d646ed98c70ce0f44e86b12e27415b770a6a541784f))) (f 7285 (f 5515 (b 4457 16 11 1 5 33 0x1852e0c000102fd0000c57e002865bee000a854b01825aa400002346c000009f200020ccd000022248090d91100000287ea102443800018a0180000b00800062800 10 0xbc611947fc742b0f4c114c2b494291247f) (b 5515 16 11 1 5 40 0x6aee879a487ba74a18405aa5ec2860d6a4000001d39ec000000a9c6000000b996c22791795258e2869948000000993800000008f000020438e600000868e40000003884000000a87c0000000800 15 0x17f063a0d1e975ae2501d205ec01a80290056025c014817f00a600a40368035018e00ac08d8029)) (f 7933 (b 7285 16 10 1 4 37 0x3b41000008b930000007b096510365820000006b90000041530000000a94000e2bd2a000609270000004d37800000e8bc000000c46000000e21000386b0f8000043828000003400 11 0x155c2992505e20c3683d0861849e8e907a0f4a8871) (b 7933 16 11 3 5 36 0x188f1e000114f0e000334ce6000398ce268e2b0cb400000cc36000110c32000028c14010118bda000004bd4a18358b6c000596b6a000000b3e0161c0b2840c160902010238800 16 0x4f002f0071002900530a970f25003b02570047004f004f02e3834105fb0043))))) (f 40063 (f 19423 (f 11887 (b 10033 16 11 2 5 33 0x79802877bbc80004ad5c00015e52000026d80306536b000009b3d8508cd9c0000067b0000033d00028d9bc00002bd8000015c00000ba1f80066d09c08114800 15 0x8fda010c01580590116019c1ad80610052092c021852f036e052c896a36b039e00d40178049) (f 15359 (b 11887 16 12 1 5 59 0xe30a11fb1c000000d202775f000000003046eb4000000000001d5a00000000049f9040000000002071b8000000000a4e1d000000000117c3600000000000b760000000000006c2000000000046d4f000000000001a84a2471030814e2c400000000003404000000006050807000000006089000 13 0x1058ea407a11501e80a405e51b08c80ac05e049027c3cc39e0b5) (b 15359 16 12 2 5 48 0x10121bfe00000e1a9bc4000a1a455bbc00001a4b3b708a058a1bdb6202e8962e1a8000000c211a6600000020da5e0000004a39ae00000063186000000e1a184c00000e11584a0000006793fe00000035d0f80000004210e0000000031000 20 0xf1000470017b0072700c83000e500029012b5000970003d000fb000350002b0002b003710006d888610491f01c4f00565000e9000b504115000590003b003710018d))) (f 29357 (f 23619 (b 19423 16 12 2 5 35 0x62bed8000017d900019ef9800000ddba00002da000004173f800000d1d00000998000031b2f80000465e8007bca100102212588182424080012d46700608c81b000211000 14 0xac071bd2c03b00a406d019c07f00d40b500a407f010c0ad18bc1a5) (b 23619 16 13 2 5 37 0x1b07000002d780000616bbc00000b5dc00011daeb0000c6d6300000cab1000046a3ba0303651dc40e2aa8d78000a844fc03c3aa0b600c22105a0000048288001064134000202000 15 0x358047007a02d401d8761008603c40339a6909620c4c01e80e33ece00bc452809dad06025c08d83590092090404e80c7)) (f 34963 (b 29357 16 13 2 5 35 0xea6bc8002d15770000493a902043254e000e74a980001494a0000312800000024e0e304548c0113628f400028d1c20000222e60012844ec0000286480001100f000342000 12 0x950611fd02f02b0b304fb110b304705906589b02f2f913d0e31b718528d0f1029) (b 34963 16 13 2 5 30 0x1eccc8044b2b4408ac9b0004325e00133e70005af9600049d98001270cb0de9b81c3c263400008c9000022e401e08b3800021d650988428001a000 13 0x65d82b423606b10e8d6c2ba09d071e23c67602b0d280d42de02f01d80a4266061)))) (f 73483 (f 46831 (b 40063 16 13 2 5 36 0x5d4aba66000213a1e00041399200000370600003b6f80005236f001431b5400000233c0014322f8e00002cf8400000ae3ab1c34a37c0002823600000a234800008a240000022000 13 0x3bcc9819c2ba1a3014831c39e03d0358b5c05636d02483c4086f6b1fd91140a604f) (f 60069 (b 46831 16 14 2 5 37 0xb8c648819dc60800000dd98000a66e6c00000b6bb000109b50800011d960000426cae0008436500002392420162b090e0000e9479000005a38900000909d80000882fc0000b4000 17 0x1552025f0017810fc011601850083819fc00da00290060e66ec006a015d00148018400a60035011180274005200e5) (b 60069 16 14 3 6 39 0x30730e87c000011cc70000d4396f00038c6ca8000000d880000a39a250070c5334400010466860000889ab4000031350ac60cd22ac00000a837400000885f8001c6408680000b204d0000044000 14 0x11d14501c4107095c0b30c0444f01c410d01c4101106d381fa8406104541df00a4035))) (f 95377 (f 87405 (b 73483 16 14 3 5 32 0x314765600007652c11a60f490d260e6021e60b200225a7c018a56f200a05314609652c6018951f4000051b800c25150000440f4000240ec000440e6010e4000 13 0x3d08d81fc0dbee3015a29405226b1dc813c07a02b) (b 87405 16 13 1 4 40 0x2fe92000c13be76000019fd3e000002fa92d2040ef890000001b7c20000003762000015adc40000022db20000006b6c000000ab4c000000ab120000036b0e000611629a000008200a0000006000 12 0xa31eb071b6560d0490ad2815950671750b544317b11b03b0590fb097)) (f 120317 (b 95377 16 15 1 4 30 0x16f84f0003e09660937130042dc42008f6008033d758000f5b39436d65000335888005d4ee000b4f42458d2ba00074aa000c8a6e02ae27d802c8000 10 0xe552c4311c53ecc3527519) (b 120317 16 15 1 5 44 0x7cce60000061cc620000001cc36c2850d8aa02020611599e2000000395a4000000289f400048e889ea000004889a000000518958000594a864000000658402000000483f2000000282780000316800200048ac8000 17 0x3130033804dc007a22ed0023cf03401a6004f002980a54011601253b3480164013a003b01058011c008601070027801b4005e015d00d780274008e028700f3800ec273e039700368014c02960071)))))) (f 1048447 (f 376763 (f 235073 (f 174805 (b 141639 16 16 1 5 45 0x1c0c10070c2360598000002ead480000211429a00000099d7b00018234e968000001e70040000003169e03048768a6b0001c33c5210000010a246c000031f11d4000004888e444b2437c46e805921b6157000000810000 18 0x13ac002b00c4c002f000f402bd001666927039ac315d0ae34002b006ec04cd0019c006529c3c0047) (f 189281 (b 174805 16 14 2 4 30 0x261db7000376c00021d4500006eec0005ba300026dc4002db5f000261fa0009873304c9b6800015a88021455e40c914f00004004000500080004000 12 0x2f1913010ef0970a3061a4903d02f) (b 189281 16 16 2 5 34 0x6cb580005b21200a56be780017af9c00116b560029d1c860007468780399169ed11d457f8003105c058f04127001890480000741158010d045450c940e7800010000 14 0x2f03c403b793c1b7014c05907cc03d022de3d1bc413901c41c97a8403b01c638301641c9012413901b4043))) (f 292367 (f 245719 (b 235073 16 14 1 4 28 0xa12e99201a698e00668f8004e8f603ce89e03be868000e23e022623a0015fc4010d65400155900024cea004cb820024b78610c01c0004000 10 0x1c5d316435464bf31c5934f2b) (b 245719 16 16 1 5 57 0x248a16db1a00000000d66a0a000000000435030000000018ba7fa0000000006ce6f000000003164a6000000000231a90000000000784dc000000b057a004491408182b480a000000000124014000000e29f0fa800000000088014000000000340098000001a4c6003800000061090000 15 0x19c0d788f9008e74240b38449021e0d1c030803ddfa6020c023944d00520be4044804f36d6090412585290a1601ac46d81df01d2019c01e810d007607dc0388071)) (f 349529 (b 292367 16 16 2 5 33 0x6118c4da0006590a0065ac754000561ec0002b0ba0083549c00032a4a4085d522200092899000253118001a91c18235065000d282c30061400d80e7a001c03990000 15 0xac42e80891ba600ec0418a9301a6012402186a3e8d6020c02c8119) (b 349529 16 15 1 4 30 0x716f8a98007e29a000b89a8004df66000b74b0036db1aa1a31918000b8a40016b298001aca440cab279c26ac0e00022be10228ac402ea2b000058000 12 0x4703b02903d1df02b8830290490356bb1371eb0d302931304f06d)))) (f 587901 (f 476039 (b 376763 16 17 1 5 40 0x2a383b40000077040000023702e00021b6bc80000036b280081136420a265ca40420000463ffc01813e3a640000262ed05081222c540004aa20160004260fe200018a0fae00000203280000220000 16 0x3b0049049300c50101006b003d0cbb071f006100e9075100b307eb03fbae9b00350071024100c70137038b0137002b064700a7002b003b0043003b) (f 507901 (b 476039 16 15 1 5 31 0x19bf838044771e0000ee1e0114db5800017874029af0780015e0c0001b774000967f00032c9e0031581e00c4a47400d34855021a5078000400e00058000 16 0x470fbb02abd0212335013d003500b5002903a900830053002f00f10209025100df0eef003d) (b 507901 16 17 3 5 36 0x9338760004d385a000b3372e000532c42696c32c20000732c06006732bce004d30ffe00012e4c200042d9d200072c96400002c95400c52c8f6305924002e29b23fc0000c20000 15 0xad01c600ec9b68095007a3eec062802f1e8600a40a584b1015a217c0518029027a010e8d0803b0052163c024802b0b4e00a40218053))) (f 762889 (f 721779 (b 587901 16 18 1 5 40 0x32e0a50000035c80e000315c7ba00002dc7b6000005b29e000025b236000055077e030455077a000414f30401028ce73400062cc3e200004cc364000024b764000744b6de00002c97968103340000 15 0x2480491d6e00ac09b84eb06570ebc04e80d3010600d405980bf) (b 721779 16 16 1 5 33 0x2863ce450000e70c0000f37e5222d9ba40003cdb600006313800130a9801d16c740003b58628265ac280002c6dc0017615a614daf36183340220021e00bc00810000 13 0xfe035032820c526029024d4dc093ec1021873c0920c1)) (f 935861 (b 762889 16 18 1 5 53 0x3517b000000005a7c8000000001d3cf0000000026958c0000000522dfb00000021916e50000091908b6ac0000000945076000000236281a00000000b10fd800000064886f000000022c388e0000144261a0a0000164a906fda279a4870836d40000206540000 12 0x8b92f0d350904f0359e305902b0611758dd6f13a902906724116f10f9d902b) (b 935861 16 17 1 5 33 0x11cbe6008acdb28062def2804aab79401cf5aa5000dacf28072d3e2400029a46b261340e00008fdc8093c26580006116e0089086f0002837e8001c09f0000a0000 16 0x377004701190035007f0751004300599cbb01b70557036d002b0089015b005906d3002b006500490035))))) (f 2886451 (f 1572663 (f 1175807 (b 1048447 16 17 1 5 40 0x4903bbf1400164abeede40e1b3eed40001a3a08000042ba0760000139ff40266d39f9600000b65f000021b341000021f1298000123123800001b123000000b11da00000b119a03066e007e91c15e0000 18 0x43004041e01004dc01cf137840649001640061dd77c83510034c0b9b0298c00290ae8c00c5) (f 1444673 (b 1175807 16 19 1 5 41 0x160b8000011705bf00001982d5800001c16160142260af8000107056e000105720dc00003b8f64030485078000029e839728609539cc4000039ce14000024d3c000001669c080000d016000000480000 12 0x2f1070c5cf785302913906b18d161) (b 1444673 16 17 1 5 40 0x74bf3be000317e4be00002fdd3e000017adec00a20f34b60005bed4bc000006d38e00004ad1b88a014ad15c000316be1c00022ab68a000002b66000c11656bc0003a626be00000e26a601239e0000 13 0x20062f9023813ca1602f0b096b41e2f591b88a4c8d320d017840407a11b))) (f 2255081 (f 1941503 (b 1572663 16 19 1 4 40 0x5d9f8c00002d9f3e00005d788a00086d609800002d5fde00009d5d9800004d18a400053cb1ee00005cb1a000009cabea00020c9a3200006c98c400034c8e8a00004c7578c282a800c60000d80000 12 0xfb0437cf1010491f34697130490532ddcc702f0a3c11) (b 1941503 16 19 1 5 40 0xedc8f4e00089c8e6809917c844000009c836e00013a5efe000cba1e840009495e00000c89580000127860000284485ff2e286985fa00014885e9400004855800000184a82001d2838000000580000 15 0x10c1f2802f021e038c017803da73e01c409e804f018200f401e8047046600ac01580c1005e01640158107)) (f 2498555 (b 2255081 16 18 2 5 42 0x31aedbd80000f7aa7800022dea6080000a78e700000295e838000049790a0002ad5d259840cb574940002915cf3a04090548d600000d51908030494d714000109355c000002429f400000d09fa8000e740000 14 0x95e0ef00ac02b04e53d50194f7f059c043049622b80cc0831ab4175) (b 2498555 16 19 1 5 35 0x19c5e8000338318000e466200e59e00000073bd88001677adb0654ef0e00059de0401ab3b008021663e18064cb002008795ec6039923c5c01062b538022c0d12286580000 13 0xa40a606708781642de03d03f9d465a2035)))) (f 3932155 (f 3079627 (b 2886451 16 18 1 4 39 0x2ce09402045928b0000d6fa5b00000db2a8f243eb5c0c0008b663300a12ac4590000057c9e0000497198000112e318000122c6600014c04c20000780880000ad010d80000e015501033c0000 13 0x2b7933177829c0c228dc5681ac0da03d02c967c7fa425) (f 3747829 (b 3079627 16 20 1 4 41 0xcf5d40000267ae40000c73cfac000019e608000798811771816c408b0080aa2016400009100a4000758705b000344368d00000a17ff0000070a0380002784fdd0000041cc500009a0c5580000b00000 17 0x71d218c02ba002f01e3800d4005e0f59029385af400e2116300238073400ce007f) (b 3747829 16 18 1 4 39 0x3d9fd8000a9b33980000f5f0540c13e8d16000abd18340008b8bb78001f7176e0001bd900601c35b1fb800003635280000ec69900000cec68000059d6fc0000f17df00008e161100001c0000 15 0x17e01c409e80bf020e361c015ce19))) (f 5972011 (f 4997059 (b 3932155 16 21 1 5 38 0x9c07ca00106bfd025889aee60801a6bb8c40148adbc1003baa80000006a9fff8010aa248c0000a17070001a846b280988fff9001121ffe6001383e01000060de1e00e6800008001600000 15 0x1cd009e0184021809d005e00a4027803b1b9a176fc92cf6d00560394141829314ae019c7b38029) (b 4997059 16 20 1 4 29 0x9f651712f520e8037c07009bdec424deb553be706808723150b53c02e2e9dffa4dcef6e19e57b884b13b3c0789c5c00c11fba22068f40500000 18 0xfb03c34021d03fec033b000f4006b0022e2dc5000ac003b0bb04006b03ac402e3)) (f 6290681 (b 5972011 16 19 3 5 37 0x8e66e6600a4326d600669903780010c1ade00065fe6e0006ce830809515bf4cc214abfd4020e4ece9000526fed0000124b6c001891062001846e6f50ce217f10001900c00024480000 13 0xf0087046521e719480d4ca60c5b9183bcfc20671fa8dc40b20b501e822407615b) (b 6290681 16 21 1 5 50 0xbdb5588000000f6830491c6992d60c18000001757f2c0000108d5d7200000423439f6000000bcb1b38000000b262f80000004c98a91448e13723d2a000004ac8e920000000f23a0a0000004c8dae800000131d27800000e7800bd0000001200000 15 0x30803d261a028c01584430092919c0158089050600d40278059059e019401e862fde2e013c0598067018a041c01580e3))))))) (f 250514167 (f 37602813 (f 18122417 (f 11545697 (f 8126431 (b 7826977 16 19 1 4 40 0x24c91a000002c8de000009c85d600046b996001826a91de00069a91a200001891d0000278905a0204688c2400008879dc00005874e00000386dde0000484060000a980bf48182e806f60000480000 13 0x2c84e409e03518289ac1be7b5029856fdba48b0148545b0202f01a80bc06a757) (f 9994219 (b 8126431 16 21 1 4 42 0xa1449ef76080000f398a600c22ce2078050cf3822600005cd0080000132c22e00001bd89480000ae4b7600004b2e6e000006cb98000004b2d97000002c961200004b243600000ac8aba00000b225a1840b600000 14 0x28490824097374c02b0a9412500a409500bc151025c80f) (b 9994219 16 21 1 5 36 0xf232e2074a7800c001677f82001677b06032277874012676014003275e94011275b16024274814000a63f96c13657fc600222b734001e27612001a27610073e085e6000e00000 15 0xd5580fb180e034c02c810f00da00d402c82a51c2e01840a5d04501c600a404b803b14fe0fd401d80b3))) (f 14970437 (f 12058531 (b 11545697 16 19 2 5 36 0xb0d8fcd9a0090fb39e01d0ed21e029ceb88202e0eb4000088e6320c216e0c560006df3700088b477e01d72e398000681370000a8113c000e810f400c280b14000680078000280000 19 0x4be03614001e8023bf3fce026a40014800650030a0130403f5803d1000921ac8c00cc8003b) (b 12058531 16 22 1 4 37 0xb5d2da0089ae3ca8001d71d3d24547fffa001e3fd2500871d69880aa8e90b800447425c000232d35001519617009b87f49c003c3b790002e0ffce0009022f7800b80008c001c00000 13 0x21c2457ba0295498f2c96203d01d9a747e20590358eb433225f1f2aaac07a0e306389942c26fd)) (f 15727861 (b 14970437 16 20 1 4 28 0x9b497a09b3fbe09a7be801a50fc49691a607690fe6368a480b686880762de68b0fe3c030fc6c010517e41051040500cdef50003c0300000 13 0xe7a71c18a0a301e841effe0bf) (b 15727861 16 22 1 5 38 0x118d2c2800161758c000984837800ad002eaa091380a300244802ec0021200b20002c8028c02911fdda800747f30202111fca28003c40308000b0f6db00004002e80003000b78003400000 17 0x296486f4449760043169d806dc005e83ed0041800ed86fe4d2901258022c00e30c5b045f800bc005601d302ca80184008e00d3)))) (f 24162997 (f 19961353 (b 18122417 16 21 2 4 38 0x16f032980013b33920010acaf49e2faa655a0042a97c1204eca5c4a001ca41d1803ea8fd4e008895e308003a5754e000295afa0001a40b320008900a7800021d0100000801b9002a200000 16 0xb301a5002994e7003d0029006b2029062b02e7013d006d00f1) (f 22373941 (b 19961353 16 22 1 4 31 0x42c996b00b3da5480e7afd3074f29f4049e3ff00d3c6be82e784fb014efffa4399cbfcd32da560365b0fb044b5ffe0196bf915325a569124201803400000 11 0xd436dcb053d2c1a82bfa63c43f89d) (b 22373941 16 21 1 4 34 0x1ea6618007a8e34008e967200cf899c8047e2662821b89914000e2219800386e5c023dee33010f7332e000db64f80131818800bc3e44000b0f2dcc26abc83800e00000 18 0x1c4f1554402590110c003ba5224035f000ac92030563c005904dec003b00164010d))) (f 31428867 (f 25161727 (b 24162997 16 20 1 4 34 0x15f935280d9e0b4a812f78558019d4c8c003f035280cdbfcca0006fedc801574d1c0055d03f81593ce6a0004d34b0005325cc0004bef780010652c000418f3800100000 14 0x8e4265c85c5db019c0a7011c035) (b 25161727 16 23 1 4 31 0x1dbecffc0777844826eeab001db069003b0a3180f583f5816b078b53d60e5a0bac1a000b54d2e01663bf500c98fc20d931f5817241bb016396e207800000 15 0x925048201b41599345007a010c617803b009e00d7981803b1e8e00ac9e180c5)) (f 33288097 (b 31428867 16 21 3 5 58 0x1cc1baf800000000306ea0000000018c1b9f000000004303f7e000000015323bf0000000002c8e7e00000001ca1bbf000000003286ec081c60c138a0608000000007a06ee200000000481ba78000000092068ec0000007d4803bf000000084200efa00000a2188029e800000001200000 22 0x470001fc000590002540148d0005bc0006d0004340003d00174626fb70154f40005900028c00c9d0002b400119) (b 33288097 16 23 1 5 51 0x183a0ec0000422fc61700000035c08180000006b80f5e00000096ffc640000002c64d50000000d85ed90000002ad2dba0000005553dc0000000e9bd67b081035535d420163869a6459800001a7081eac000004a0fe178000001c007b00000004800000 15 0x10a3015a037c03fe011018a06ec0278191054a172c0c6803d))))) (f 90183757 (f 59884059 (f 44745179 (b 37602813 16 23 3 5 41 0x508676733500023081810000982b8180004c1460a811a5d1cda71102e8955800016c0cc80004adfdd6000051948f000128be070033100ae040208801200000d4008f9016a20018080351000bd40210800000 21 0xd6000c7c526d8001840259a000ef0001d808144001a6023dd08ca98000bc0007600097) (f 48758783 (b 44745179 16 22 2 4 37 0x1be9ee4000df43828064fa19480037d0ca2001ba9370032ad49842064e27c38001713de8010b85c050005bd6fa8008dc7ef80016e338800030ff78000185f880008abdd54003400000 13 0x470159604e3e0e949280f40a70c102180ac09210f) (b 48758783 16 24 3 4 36 0x121a9ba06009a8c49815917ff9e00917c80203c15fffe18915fe82221152816879151c2223115081802112000000111fe8407107ff7402107e85202906e00003106c88a021000000 14 0xd403b01c49f750ec17b08ec04900ac15b2e6c053019d1fbafac0df))) (f 71691527 (f 63831577 (b 59884059 16 22 1 4 36 0x1ee31e4001ee30e4001ee100ca11ed7ddcc126d50ee001ecede4001e9690200369432e0146225e20035a3db6000da1f9a01259f89a00158ad02010d003180004ff266022400000 15 0xd4bff9e01008e018405fa43d12b2041e8fb85d500a600ad5f3885f) (b 63831577 16 23 1 5 51 0x5ef9c200000007d9ff080000017b35f40000004f64928001012763ffcc000001aa805a000000154f05500050c89200de00000072326d40000012440718000001c51ef7490304d820166000010f040260000042e05c5980038a640aa160000003800000 17 0x3ce2221244b80be4007a006d006980124015b095b0027801c4005e015d)) (f 81244115 (b 71691527 16 24 1 4 33 0x32c8e03a03646cde80b043854417c9afc64be3bbd015ef02488af7687115364cf6599ae17c3b4d70a608a6b6e60753410bc029810bb024884a60024424d801000000 19 0x8e003c401acd5a83006ee001c400728002b0252e000f40f448003d) (b 81244115 16 23 1 4 38 0x2a3f753d0002fda8fa0002a13e20025a84f3c000ea04c3206ba7500c002a9a40900019e087e01b6614030024984f40001660a1780039808ae0006413e4004a8bd02c0002004838057800000 15 0x2480b5355ac8d409c8373005e42bc317807f005200bc024810dac2a00a401781b1)))) (f 125707793 (f 96755709 (b 90183757 16 23 2 4 32 0x12dfe4bcc8d7e7b004d7e6fc0cd727b206d6e31c0ad24df646d1958204d0898412d046f400b937d008a1d5e402a1d3ae0ca18dac04a148be0b00411402800000 13 0x1d2035029812436f645029897c09215b09c90b7bb614b) (f 100662501 (b 96755709 16 22 1 4 31 0x87f6c004f5ed6003f7d8c031c776ea405ed3fc40fd7000a27acc2403739f4403dea04805a7ac101adb83b01599d1455973e8c0d2cae08021eee302400000 17 0x27800ec005204c70027802740a4f23d9005f8052eed720059015283094256a00950a7380124006a5f63) (b 100662501 16 25 1 4 39 0x116ef310c009dd80c68087baffb0017f67d31a0026cf6798000d6008c0001abe2cd00d357a9540326aef108002d0e339000f9a613f0003346ca200064c03ac003c8ddc9013300012a4092000000 12 0x1bb9439714e1a9f0e37cd02f0614c106d0c502b))) (f 167770835 (f 147831027 (b 125707793 16 25 3 4 41 0x1a8b9b80194d38127000e64caf5002031bb2b40019864141001e42abb480044e3b0e4065241d5f000091feb0800008fcf428118443b1d8089220d7ee0011103e7c00008766ca3088403835c0322000000 10 0x945676c42b2778f20c6b0a461) (b 147831027 16 25 1 4 40 0x1a32fd70e60ab2e420e001b104532000f0ff7ec00070ff720809b0f9090019b0045360006c0a8be010abecebe0006b4dd1400162e428e001a28bb08000e0045c400c6004566000e00430c0006000000 16 0x1250a7500ef0047018d0047009d0035055d00470551f5510061003508bd)) (f 199621133 (b 167770835 16 25 1 3 33 0xfdfff8f3de7fe4b006fbfedc6f7003826bb8019205dc00c31aee006111f6e53aa37b6fdfe00cc45421be07be3c0303354c0381695700aac3d282c00069476000000 16 0x41b013703ad0043006d90530035009d065b00710119002b00530043) (b 199621133 16 26 1 4 34 0x1c20d9681f06053407bc6e8c81ec9d6f20197ba6c10e52eb520b06810c9b419fff067067fef0241905f80504811d01411a1b6870390b4acc0a03b66300811d824000000 16 0x830551359b002f00490047010100350053de7d002b00e900b5)))))) (f 3220676611 (f 802668511 (f 401208331 (f 286733001 (b 250514167 16 26 1 4 40 0x1626c630e2c62292cc002c9175080444906d08c144516d680014516d2c014c4f750800244f6d6a010c48f594000c10bda601a40e74a600240e50f000040dbd2a01440c34ee00240017e80004000000 15 0x33c43f1f6a00ac0338035018e08ec030b73f) (f 357963233 (b 286733001 16 26 1 5 42 0x7ba30cc80026e7d9160121b9e74e8063ee4c3380005b903560001ea8cabe0007aa30d598266a8c308000935e3798002cd78bb6010d35cb4d0000cd6b606c11b306b2d8002cc1a53600c930479c00214000000 16 0x7f006b24cbb3e301330047015b002b00290029177b0035005902cf03a903290139) (b 357963233 16 26 3 4 37 0x3349156b001884964a163d0543c085b67a54062d4f39404161ba878d0b0dc83c06586e41c002b7f53b0095b7904028adb503c0256c98f20226de90f0112d4ab40009634568004000000 15 0xca09a402c803d060a013c4148067008e2764014c3bd))) (f 641917057 (f 511595011 (b 401208331 16 27 2 4 36 0x8e920bf200e86064014e141bfa04e0ffcf804e0fc3c406e0b8bbe04dee066c04dadebf40cd760a4e0cca494b400c89077806c87e75608815fff4068154a74ce813ac04cd0000000 18 0x145c003d0025c00b3000a4a6d50022402f50309400890025ef4fd) (b 511595011 16 27 1 4 35 0x5f28d43c0fe50c899a6bcd4bf06d51a74601a61e0f40b1612f680609cab101beaade64174b0d643a60677d21c40d4ff0088095fe8f0ff5bf8821fe79f82c00d422008000000 15 0xa61c060c21f012e23e401d8043)) (f 764602537 (b 641917057 16 27 3 4 37 0x147a28999013d08b76019e842fa084e89081c09b408edf00373241e829b9370f800c67cf9c884de85654926d46a003927a173c2093d0b200047d85f001235f7361091591861908000000 15 0xd4099833504d200bc017806b01d200a4035f7f9) (b 764602537 16 26 1 4 35 0xa9c7dfedc0d8f83d580f167f5c00605116454c07117c0780bfe30ceb688a40046cff88018ca23300918e5968d2168bab00c2d0074238596e2c6309c5d500613803d00c000000 15 0x13593c300e3ad0401e8053)))) (f 1576769489 (f 1039980547 (b 802668511 16 28 2 4 44 0x19e2230420005d283844c22dd1d6480032ac2770200009c1c3e940005c1c22240009c1366fc0025be2cba00021be2c6a20089bd834f00111a44917a0009958357c0019943e0600019028281400d9026282201950000000 16 0x59f003500890047002f0107edf10ce302d733b9004f014b017b030500df01f30071) (f 1325397457 (b 1039980547 16 29 1 4 37 0x5880803f02c184eda025efc4a5802f7a76ba05743a8d001ba18d4d83d37c4fd80a9646ce0ab36a93dc00992ac1f80cc8f369c2620306dc4d10083ff02800c1f98140007fbc0e0000000 16 0x30bf02b38105428300d3026b0035025f01df) (b 1325397457 16 28 1 4 37 0x2e5eee280571fff8b90f8fff20805c7f49ac43e39f91534707196b8878389b8c07c0f022e00d43fcca10e71ea8b00b23dda201191ed9680487ec29703c3b616c00a1d00065570000000 16 0x2e3011b0029007100ef8fad0029fdc93623))) (f 2291065477 (f 2002778441 (b 1576769489 16 29 1 4 44 0x796451cce33f881681e0003783a7e0010b77b97500003752420800074cd09b2001b43e8b2e02222043814000e20436ae00221ff602e00121c436d0000a1b4563e000a1a6682e008e004392e0006004378800020000000 17 0x17800a707b207450015805fc307602b300458037c00b2008b) (b 2002778441 16 29 1 5 40 0x1312d54f604e8a006b684289feeb641e89bc6b811e899c6ba01249fe596002497f73800a497c63603a493f87a00a2a006b600229fc79200228fefda00e28fe6b601a28dc9c020a01824b60160000000 14 0x5990645e705d4043022c029a0c40f13094053012402f)) (f 2684203009 (b 2291065477 16 29 3 4 40 0xa837679d92483751195a013740ff84033733e350243627ffec063571195a033568061c243264dd9c05b07d15fc0226f31c800026e6d5c0072638197231262aac78042110adf231202ab93e0120000000 17 0x10ade0071dcfb804f405ae00290015af63d448602ab) (b 2684203009 16 29 3 4 45 0x9fae218760b8fd293ff80007e046ec00093f022c2e0009f2d1c1a000cf950577808e77f2fffc00437022dfe0101b7154b00014ccc7c9f0004606ea6c4005b0348c74000155ab493019c80091ff80024003ffa400420000000 18 0x115635d691d9001840a7500124d84d0bb0c0067019fc06f1019fc021d002b40061001840119))))) (f 25764487183 (f 6441656321 (f 4585755263 (b 3220676611 16 31 1 4 39 0x9a2bae4f4134468f0b32dffdf00107b7f85ff40f6fefbff802dfc243f905a03f2e069b3e85ffc0167b9630002cf7284781d9ee42130bafd85ffc435f6cb20002b407a6002523e52fe2580000000 18 0xf55daf000f467e5ba9c4002f003140049001b40115) (f 5368666715 (b 4585755263 16 30 1 3 37 0x3720694501b8eac6582dc709b7406c284ec20f61162e907b0622ad05d5558c002eaa0970006fa2f6f10139a9648819b2dab3004c2ed5b64661265953922775c8b591387b015c0000000 17 0xbcfa800ac02eaf65301288be0c00fe06cd) (b 5368666715 16 30 2 4 40 0x45ffefe5aa067feea4e4027f007446227ebde6468a7e90a5a2027e905dea207e849126017cbfe152027cb05e44016fbfe806016e00a5a2036dca6ba4046dc9eec0006c9a456803662091800140000000 14 0xa4047019e14900f4a1f))) (f 15766925453 (f 10214583481 (b 6441656321 16 32 2 4 47 0x29b7c523cfc0336f7907ff0004dedb6d8b0009bd0bb48c00035256fd8003268ad6768000abffdffff00057ffbc002005affe7c0040085c024a00000cb3e59240001667c3df7ec14abbe8d814066400307ff00068005ebfe000100000000 20 0x16f008e10002f0007f0002f00107000290002b004eb005b311407f4c5700029000b30065b006830006d0003d) (b 10214583481 16 33 1 4 47 0x2661d6bac8001cb63cb64000596c5a6b4000a9edd952a003538d09164000a3c194d2b05b405d70f4010e7ac9d344001cf556ae8c0029e1544e9800f3c158fa9000249ec8c2cc2dc3e43069000587aa70b180030b8cae65000200000000 19 0x6bc491780029c13ba003a40032820ff07802000a400868003d)) (f 19263898083 (b 15766925453 16 32 1 4 41 0x2e7f3e7b5017292ff6d1d79494e2bc65ca1f019004de137dfb01ef01125d00b779064680598a5327a03aa0387be01cd04f5e52ae67eba0280333f3df940191d38c4700c8e245bf00e269f7ee80500000000 14 0x28210e3c0890404295937c03d) (b 19263898083 16 33 2 4 41 0x1bb4296794cdda0d12f856c7037c284346ea5b5e099d65970f08ceb079cc8566c4927bc231d1842229d82da9b2704c15b4bc2055076e9c4002838fee9e0941c5ff1000a0816ac1058e70091400200000000 18 0x137473801401250011fa9d9000d4187d)))) (f 100931731409 (f 49095278591 (b 25764487183 16 35 3 4 57 0x18d6821588290103932ae0aaec8000117fbb265e400018bfdd8f7f4000005fe5fa04e000012fb03009880000170a0255f400000ad009fff60000054d465834000342a2be81f1a881c9511f4e66800008a000b2012000044e0041c1a00023267bd6a7c0000290001c102400014800000000 14 0xda3b9fc02904f415d010c0590dcc1d3025c06b) (f 66562754689 (b 49095278591 16 35 1 4 49 0x34e0857c05100070429e40880038204f7148000bd1a7e0020025e77d4c00000ef3bea4ff804379df520c5825bcefa580400056c7aec310012246c60000011122570050007877278d4200143b65ad6100020c1cdc05800102362ffd4004800000000 19 0x376000ac001484e53000560d63401cbc88bf) (b 66562754689 16 36 1 4 44 0x8b8008af77e07800888f500575d29f77e077478656fe0168844e7840147c82f4800143fe517ce41389eb030001258b99ef6091c9f3217407197a1f8c21d08084f77e0508082f7800707fc4b7e2170007a0f82cf000000000 15 0x4f012a2164a46802b006ba00c02c802b))) (f 308023786463 (f 189214501633 (b 100931731409 16 36 3 4 46 0x87fffffff8019ffefae8d0027ffac101f821ec0479b5c446aaa8e7e082187fef802e8861ffa800ca6987efe002e4861fbd001401987eee00b04a5bf0000038346fa922fae0e5bea46c0d0016789839326657790611a019000000000 20 0xb633ba3fd0f5b70119b02501009d9001850003d) (b 189214501633 16 37 2 4 47 0x70711ad51006cfbf5f55000d9f7ebea7f01b3efd3d5620067df9faa840ac3a7bf52f1967d77cab2f44a387d6e8e204470cc05840048bc1a05480111366629840121a7e373dc01417bb0ba2c0280055e58e005000a6ad4400a000000000 16 0x5e6905abcac9032900a3)) (f 798617313979 (b 308023786463 16 39 1 3 45 0x2ec23039a95031c3d1e71ea38e0a6d2e005b84217c73c0da222732920ad0f15d190815f73b8f984198484604220cb2423221106550da395c0928f4f7b080088349a042a943a31890d506171d345190109968507a418000000000 20 0x3b8cdef0003d0004f5e23500239000fb) (f 8794951649443 (b 798617313979 16 43 1 4 50 0xbc163acb371a5d38ccb2dd4422be7dac9551059460db25d4416517f3ab97a05935ee72f1640246ffe25759818860e00dd4e021e069543bd0085fffce00060616a7988b91848573088b9068e11819cb7b20084605eee186060f7fa2f7d1a280000000000 13 0x6bc08e04f015c5140ca03d93e80a5352089) (b 8794951649443 6 47 2 3 52 0x6f3ffc406ff5e0f3ffacc7175e0880039bff866b03e5c007f75ae80004287f75c4800000000000 12 0x11b03dfb3923)))))))))

def HotTree.lookup : HotTree → ℕ → Option HotRow
  | .fork p left right, w => if w<p then left.lookup w else right.lookup w
  | .block b, w =>
    let i := b.position w 4 0
    let r := b.row i
    if i<b.size ∧ r.w=w then some r else none

def HotRow.covers (r : HotRow) (lo hi : ℕ) : Bool :=
  (decide (r.first ≤ 1) || decide (r.w*2^(r.first-1) ≤ lo+1)) &&
    decide (hi+1 < r.w*2^(r.last+1))

def hotAdmissibleRay (keep : ℕ → Bool) (w lo hi : ℕ) : List ℕ :=
  let cold := fun _ : Unit =>
    let u := w * 2^(windowExp w lo)
    (windowRay ((hi+1).log2+1) u hi).filter (fun t => decide (lo < t) && keep t)
  match hotRows.lookup w with
  | some row =>
    if row.covers lo hi then row.keep.filter (fun t => decide (lo < t) && decide (t ≤ hi) && keep t)
    else cold ()
  | none => cold ()

def windowCands (keep : ℕ → Bool) (O : List ℕ) (b lo hi : ℕ) : List (ℕ × ℕ × ℕ) :=
  (prods O ((hi+1)/2)).flatMap fun m =>
    (upTo b).flatMap fun j =>
      let w := 3^j*m
      if hi+1 < 2*w then []
      else (hotAdmissibleRay keep w lo hi).map fun t => (t,j,m)


def tinyFactor (n : ℕ) : ℕ :=
  if n%3=0 then 3 else if n%5=0 then 5 else if n%7=0 then 7 else if n%11=0 then 11
  else if n%13=0 then 13 else if n%17=0 then 17 else if n%19=0 then 19
  else if n%23=0 then 23 else if n%29=0 then 29 else if n%31=0 then 31
  else if n%37=0 then 37 else 0

def properFactor (n d : ℕ) : Bool := decide (1<d ∧ d<n ∧ n%d=0)

theorem not_properFactor_of_prime {n d : ℕ} (h : n.Prime) : properFactor n d = false := by
  simp only [properFactor, decide_eq_false_iff_not]
  rintro ⟨h1,h2,hd⟩
  rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def auditExponents (r : HotRow) (keep : List ℕ) (width : ℕ) : List ℕ → ℕ → Option ℕ
  | [], hints => some hints
  | e::es, hints =>
    let n := r.w*2^e-1
    if keep.contains e || properFactor n (tinyFactor n) then auditExponents r keep width es hints
    else if properFactor n (hints%2^width) then auditExponents r keep width es (hints>>>width) else none

def HotRow.sound (r : HotRow) : Prop :=
  ∀ e, r.first ≤ e → e ≤ r.last → (r.w*2^e-1).Prime → r.w*2^e-1 ∈ r.keep

theorem good_exponents {r : HotRow} {keep : List ℕ} {width : ℕ} {es : List ℕ} {hints rem : ℕ}
    (good : auditExponents r keep width es hints = some rem) {e : ℕ} (he : e∈es)
    (hp : (r.w*2^e-1).Prime) : e∈keep := by
  induction es generalizing hints with
  | nil => simp at he
  | cons k ks ih =>
    simp only [auditExponents] at good
    rcases List.mem_cons.mp he with eq | hk
    · subst k
      simp only [not_properFactor_of_prime hp, Bool.or_false, Bool.false_eq_true, if_false] at good
      split at good
      · rename_i hh; exact List.contains_iff_mem.mp hh
      · contradiction
    · split at good
      · exact ih good hk
      · split at good
        · exact ih good hk
        · contradiction

def auditBlockRows (b : HotBlock) : List ℕ → ℕ → Option ℕ
  | [], hints => some hints
  | i::is, hints => do
    let r := b.row i
    let next ← auditExponents r (rowExps 64 r.keepCode) b.witnessBits
        (List.range' r.first (r.last+1-r.first)) hints
    auditBlockRows b is next

theorem auditBlockRows_sound {b : HotBlock} {is : List ℕ} {hints rem : ℕ}
    (good : auditBlockRows b is hints=some rem) {i : ℕ} (hi : i∈is) : (b.row i).sound := by
  induction is generalizing hints with
  | nil => simp at hi
  | cons k ks ih =>
    let r := b.row k
    cases eq : auditExponents r (rowExps 64 r.keepCode) b.witnessBits
      (List.range' r.first (r.last+1-r.first)) hints with
    | none =>
      change (auditExponents r _ _ _ hints).bind _ = some rem at good
      rw [eq] at good
      contradiction
    | some z =>
      rcases List.mem_cons.mp hi with hik | hiks
      · subst i
        intro e hl hu hp
        have hpow : e ∈ List.range' r.first (r.last+1-r.first) := by
          rw [List.mem_range'_1]
          change r.first≤e at hl; change e≤r.last at hu; omega
        exact List.mem_map.mpr ⟨e,good_exponents eq hpow hp,rfl⟩
      · change (auditExponents r _ _ _ hints).bind _ = some rem at good
        rw [eq] at good
        exact ih good hiks

def HotTree.valid : HotTree → Bool
  | .block b => (auditBlockRows b (List.range b.size) b.witnesses).isSome
  | .fork _ l r => l.valid && r.valid

theorem HotTree.lookup_sound {tree : HotTree} (good : tree.valid=true) {w : ℕ} {r : HotRow}
    (hit : tree.lookup w = some r) : r.w=w ∧ r.sound := by
  induction tree with
  | fork p l u hl hu =>
    simp only [HotTree.valid, Bool.and_eq_true] at good
    simp only [HotTree.lookup] at hit
    split at hit
    · exact hl good.1 hit
    · exact hu good.2 hit
  | block b =>
    simp only [HotTree.lookup] at hit
    split at hit
    · rename_i hb
      have hr := Option.some.inj hit
      subst r
      have ⟨z,hz⟩ := Option.isSome_iff_exists.mp good
      exact ⟨hb.2,auditBlockRows_sound hz (List.mem_range.mpr hb.1)⟩
    · contradiction

theorem HotRow.bounds_of_covers {r : HotRow} {lo hi : ℕ} (h : r.covers lo hi=true)
    {e t : ℕ} (he : 0<e) (htlo : lo<t) (hthi : t≤hi) (eq : r.w*2^e=t+1) :
    r.first≤e ∧ e≤r.last := by
  simp only [HotRow.covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  constructor
  · rcases h.1 with a|b
    · omega
    · by_contra! hh
      have hd := Nat.mul_le_mul_left r.w (Nat.pow_le_pow_right (by decide : 0<2)
        (show e ≤ r.first-1 by omega))
      omega
  · by_contra! hh
    have hd := Nat.mul_le_mul_left r.w (Nat.pow_le_pow_right (by decide : 0<2)
      (show r.last+1≤e by omega))
    omega


def HotTree.left : HotTree → HotTree
  | .fork _ l _ => l
  | t => t
def HotTree.right : HotTree → HotTree
  | .fork _ _ r => r
  | t => t
theorem valid_join (t : HotTree) (l : t.left.valid=true) (r : t.right.valid=true) : t.valid=true := by
  cases t with
  | block b => exact l
  | fork _ u v => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩
private theorem rowc0 : hotRows.left.left.left.left.left.left.valid=true := by decide +kernel
private theorem rowc1 : hotRows.left.left.left.left.left.right.valid=true := by decide +kernel
private theorem rowc2 : hotRows.left.left.left.left.right.left.valid=true := by decide +kernel
private theorem rowc3 : hotRows.left.left.left.left.right.right.valid=true := by decide +kernel
private theorem rowc4 : hotRows.left.left.left.right.left.left.valid=true := by decide +kernel
private theorem rowc5 : hotRows.left.left.left.right.left.right.valid=true := by decide +kernel
private theorem rowc6 : hotRows.left.left.left.right.right.left.valid=true := by decide +kernel
private theorem rowc7 : hotRows.left.left.left.right.right.right.valid=true := by decide +kernel
private theorem rowc8 : hotRows.left.left.right.left.left.left.valid=true := by decide +kernel
private theorem rowc9 : hotRows.left.left.right.left.left.right.valid=true := by decide +kernel
private theorem rowc10 : hotRows.left.left.right.left.right.left.valid=true := by decide +kernel
private theorem rowc11 : hotRows.left.left.right.left.right.right.valid=true := by decide +kernel
private theorem rowc12 : hotRows.left.left.right.right.left.left.valid=true := by decide +kernel
private theorem rowc13 : hotRows.left.left.right.right.left.right.valid=true := by decide +kernel
private theorem rowc14 : hotRows.left.left.right.right.right.left.valid=true := by decide +kernel
private theorem rowc15 : hotRows.left.left.right.right.right.right.valid=true := by decide +kernel
private theorem rowc16 : hotRows.left.right.left.left.left.left.valid=true := by decide +kernel
private theorem rowc17 : hotRows.left.right.left.left.left.right.valid=true := by decide +kernel
private theorem rowc18 : hotRows.left.right.left.left.right.left.valid=true := by decide +kernel
private theorem rowc19 : hotRows.left.right.left.left.right.right.valid=true := by decide +kernel
private theorem rowc20 : hotRows.left.right.left.right.left.left.valid=true := by decide +kernel
private theorem rowc21 : hotRows.left.right.left.right.left.right.valid=true := by decide +kernel
private theorem rowc22 : hotRows.left.right.left.right.right.left.valid=true := by decide +kernel
private theorem rowc23 : hotRows.left.right.left.right.right.right.valid=true := by decide +kernel
private theorem rowc24 : hotRows.left.right.right.left.left.left.valid=true := by decide +kernel
private theorem rowc25 : hotRows.left.right.right.left.left.right.valid=true := by decide +kernel
private theorem rowc26 : hotRows.left.right.right.left.right.left.valid=true := by decide +kernel
private theorem rowc27 : hotRows.left.right.right.left.right.right.valid=true := by decide +kernel
private theorem rowc28 : hotRows.left.right.right.right.left.left.valid=true := by decide +kernel
private theorem rowc29 : hotRows.left.right.right.right.left.right.valid=true := by decide +kernel
private theorem rowc30 : hotRows.left.right.right.right.right.left.valid=true := by decide +kernel
private theorem rowc31 : hotRows.left.right.right.right.right.right.valid=true := by decide +kernel
private theorem rowc32 : hotRows.right.left.left.left.left.left.valid=true := by decide +kernel
private theorem rowc33 : hotRows.right.left.left.left.left.right.valid=true := by decide +kernel
private theorem rowc34 : hotRows.right.left.left.left.right.left.valid=true := by decide +kernel
private theorem rowc35 : hotRows.right.left.left.left.right.right.valid=true := by decide +kernel
private theorem rowc36 : hotRows.right.left.left.right.left.left.valid=true := by decide +kernel
private theorem rowc37 : hotRows.right.left.left.right.left.right.valid=true := by decide +kernel
private theorem rowc38 : hotRows.right.left.left.right.right.left.valid=true := by decide +kernel
private theorem rowc39 : hotRows.right.left.left.right.right.right.valid=true := by decide +kernel
private theorem rowc40 : hotRows.right.left.right.left.left.left.valid=true := by decide +kernel
private theorem rowc41 : hotRows.right.left.right.left.left.right.valid=true := by decide +kernel
private theorem rowc42 : hotRows.right.left.right.left.right.left.valid=true := by decide +kernel
private theorem rowc43 : hotRows.right.left.right.left.right.right.valid=true := by decide +kernel
private theorem rowc44 : hotRows.right.left.right.right.left.left.valid=true := by decide +kernel
private theorem rowc45 : hotRows.right.left.right.right.left.right.valid=true := by decide +kernel
private theorem rowc46 : hotRows.right.left.right.right.right.left.valid=true := by decide +kernel
private theorem rowc47 : hotRows.right.left.right.right.right.right.valid=true := by decide +kernel
private theorem rowc48 : hotRows.right.right.left.left.left.left.valid=true := by decide +kernel
private theorem rowc49 : hotRows.right.right.left.left.left.right.valid=true := by decide +kernel
private theorem rowc50 : hotRows.right.right.left.left.right.left.valid=true := by decide +kernel
private theorem rowc51 : hotRows.right.right.left.left.right.right.valid=true := by decide +kernel
private theorem rowc52 : hotRows.right.right.left.right.left.left.valid=true := by decide +kernel
private theorem rowc53 : hotRows.right.right.left.right.left.right.valid=true := by decide +kernel
private theorem rowc54 : hotRows.right.right.left.right.right.left.valid=true := by decide +kernel
private theorem rowc55 : hotRows.right.right.left.right.right.right.valid=true := by decide +kernel
private theorem rowc56 : hotRows.right.right.right.left.left.left.valid=true := by decide +kernel
private theorem rowc57 : hotRows.right.right.right.left.left.right.valid=true := by decide +kernel
private theorem rowc58 : hotRows.right.right.right.left.right.left.valid=true := by decide +kernel
private theorem rowc59 : hotRows.right.right.right.left.right.right.valid=true := by decide +kernel
private theorem rowc60 : hotRows.right.right.right.right.left.left.valid=true := by decide +kernel
private theorem rowc61 : hotRows.right.right.right.right.left.right.valid=true := by decide +kernel
private theorem rowc62 : hotRows.right.right.right.right.right.left.valid=true := by decide +kernel
private theorem rowc63 : hotRows.right.right.right.right.right.right.valid=true := by decide +kernel
theorem all_hot_rows_valid : hotRows.valid=true := (valid_join _ (valid_join _ (valid_join _ (valid_join _ (valid_join _ (valid_join _ rowc0 rowc1) (valid_join _ rowc2 rowc3)) (valid_join _ (valid_join _ rowc4 rowc5) (valid_join _ rowc6 rowc7))) (valid_join _ (valid_join _ (valid_join _ rowc8 rowc9) (valid_join _ rowc10 rowc11)) (valid_join _ (valid_join _ rowc12 rowc13) (valid_join _ rowc14 rowc15)))) (valid_join _ (valid_join _ (valid_join _ (valid_join _ rowc16 rowc17) (valid_join _ rowc18 rowc19)) (valid_join _ (valid_join _ rowc20 rowc21) (valid_join _ rowc22 rowc23))) (valid_join _ (valid_join _ (valid_join _ rowc24 rowc25) (valid_join _ rowc26 rowc27)) (valid_join _ (valid_join _ rowc28 rowc29) (valid_join _ rowc30 rowc31))))) (valid_join _ (valid_join _ (valid_join _ (valid_join _ (valid_join _ rowc32 rowc33) (valid_join _ rowc34 rowc35)) (valid_join _ (valid_join _ rowc36 rowc37) (valid_join _ rowc38 rowc39))) (valid_join _ (valid_join _ (valid_join _ rowc40 rowc41) (valid_join _ rowc42 rowc43)) (valid_join _ (valid_join _ rowc44 rowc45) (valid_join _ rowc46 rowc47)))) (valid_join _ (valid_join _ (valid_join _ (valid_join _ rowc48 rowc49) (valid_join _ rowc50 rowc51)) (valid_join _ (valid_join _ rowc52 rowc53) (valid_join _ rowc54 rowc55))) (valid_join _ (valid_join _ (valid_join _ rowc56 rowc57) (valid_join _ rowc58 rowc59)) (valid_join _ (valid_join _ rowc60 rowc61) (valid_join _ rowc62 rowc63))))))


theorem windowRay_mem {e u t hi fuel : ℕ} (he : e < fuel) (ht : t≤hi)
    (hw : u*2^e=t+1) : t ∈ windowRay fuel u hi := by
  induction fuel generalizing e u with
  | zero => omega
  | succ fuel ih =>
    have hu : u ≤ hi+1 := by
      have h := Nat.le_mul_of_pos_right u (show 0 < 2^e by positivity)
      omega
    simp only [windowRay, if_pos hu, List.mem_cons]
    cases e with
    | zero => left; simp only [pow_zero, mul_one] at hw; omega
    | succ e =>
      right
      apply ih (e := e) (by omega)
      rw [← hw, pow_succ]
      ring

theorem hotRay_prime_mem (full : hotRows.valid=true) {keep : ℕ → Bool} {lo hi w e t : ℕ}
    (ht : t.Prime) (hw : 0<w) (hepos : 0<e) (eq : w*2^e=t+1) (hlo : lo<t)
    (hhi : t≤hi) (admitted : keep t=true) : t ∈ hotAdmissibleRay keep w lo hi := by
  let k := windowExp w lo
  have hk : k≤e := by
    dsimp [k,windowExp]
    split
    · omega
    · rename_i h
      have hd := Nat.div_pos (Nat.le_of_not_gt h) hw
      have hpow : (lo+1)/w<2^e := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm,eq]; omega)
      have := (Nat.log2_lt hd.ne').mpr hpow
      omega
  have hp2 : 2^e≤hi+1 := by
    have hh := Nat.le_mul_of_pos_left (2^e) hw
    omega
  have hlog := (Nat.le_log2 (n:=hi+1) (by omega)).mpr hp2
  have cold := windowRay_mem (e:=e-k) (fuel:=(hi+1).log2+1)
    (u:=w*2^k) (by omega) hhi (by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hk,eq])
  have coldok : t ∈ (windowRay ((hi+1).log2+1) (w*2^k) hi).filter
      (fun x => decide (lo<x) && keep x) := List.mem_filter.mpr ⟨cold,by simp [hlo,admitted]⟩
  unfold hotAdmissibleRay
  cases hit : hotRows.lookup w with
  | none => exact coldok
  | some r =>
    simp only
    split
    · rename_i hcov
      obtain ⟨hr,valid⟩ := HotTree.lookup_sound full hit
      have eqa : r.w*2^e=t+1 := by rwa [hr]
      obtain ⟨low,high⟩ := HotRow.bounds_of_covers hcov hepos hlo hhi eqa
      have et : r.w*2^e-1=t := by omega
      have mem := valid e low high (et ▸ ht)
      rw [et] at mem
      exact List.mem_filter.mpr ⟨mem,by simp [hlo,hhi,admitted]⟩
    · exact coldok

theorem windowCands_mem (full : hotRows.valid=true) {keep : ℕ → Bool} {O : List ℕ}
    {m b e j lo hi t : ℕ} (hm : m ∈ prods O ((hi+1)/2)) (hj : j≤b) (hpos : 0 < m)
    (htlo : lo<t) (hthi : t≤hi) (he : (3^j*m)*2^e=t+1) (hp : keep t=true)
    (ht : t.Prime) (hepos : 0<e) : (t,j,m) ∈ windowCands keep O b lo hi := by
  let w := 3^j*m
  have hw : 0<w := by dsimp [w]; positivity
  have he' : w*2^e=t+1 := he
  have h2pow : 2≤2^e := le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h2w := Nat.mul_le_mul_left w h2pow
  have hmax : ¬hi+1<2*w := by rw [mul_comm]; omega
  have hmem := hotRay_prime_mem full ht hw hepos he' htlo hthi hp
  apply List.mem_flatMap.mpr
  refine ⟨m,hm,List.mem_flatMap.mpr ⟨j,mem_upTo b j hj,?_⟩⟩
  change (t,j,m) ∈ (if hi+1<2*w then [] else (hotAdmissibleRay keep w lo hi).map _)
  rw [if_neg hmax]
  exact List.mem_map.mpr ⟨t,hmem,rfl⟩
/-- A candidate with its exact ternary cost and its full squarefree open-root product. -/
structure WindowRecord (O : List ℕ) (t m : ℕ) : Prop where
  eqn : (3^(t+1).factorization 3*m)*2^(t+1).factorization 2=t+1
  coprime_two : ¬ 2 ∣ m
  coprime_three : ¬ 3 ∣ m
  dvd : m ∣ t+1
  squarefree : Squarefree m
  roots : ∀ q ∈ m.primeFactors, q ∈ O

/-- All nonbinary, nonternary factors have been exposed below L. This applies to both
the least remaining element and the heads of the forest remainder theorem. -/
theorem mem_window_of_support (full : hotRows.valid=true) {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t∈T) (hL : L<t) (htlo : lo<t) (hthi : t≤hi)
    (hsupport : ∀ q, q.Prime → q≠2 → q≠3 → q∣t+1 → q≤L) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  classical
  obtain ⟨m, hm, m2, m3, mdvd⟩ := split_odd (t+1) (by omega)
  have hjb := (Finset.single_le_sum (f := fun q => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨ht, hL⟩)).trans V.bud
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos mdvd (by omega)
  have hsf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxm : x ∣ m := dvd_trans (Dvd.intro x rfl) hxx
    have hx2 : x ≠ 2 := by rintro rfl; exact m2 hxm
    have hx3 : x ≠ 3 := by rintro rfl; exact m3 hxm
    exact H.sq t ht x hx hx2 hx3 (dvd_trans hxm mdvd) (by rw [pow_two]; exact dvd_trans hxx mdvd)
  have hO : ∀ q ∈ m.primeFactors, q ∈ O := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by rintro rfl; exact m2 hqm
    have hq3 : q ≠ 3 := by rintro rfl; exact m3 hqm
    have hqt := hqm.trans mdvd
    have hqT := H.cl t ht q hqp hq2 hq3 hqt
    refine V.opn q hqT (hsupport q hqp hq2 hq3 hqt) ?_
    intro r hr hrL hdiv
    have := H.un q hqT t ht r hr hqt hdiv
    omega
  let s := O.dedup.filter (fun x => decide (x ∈ m.primeFactors))
  have hsub : s.Sublist O := List.Sublist.trans List.filter_sublist (List.dedup_sublist O)
  have hnd : s.Nodup := (List.nodup_dedup O).filter _
  have hsf' : s.toFinset = m.primeFactors := by
    ext x
    simp only [s, List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hO x h, h⟩⟩
  have hprod : s.prod = m := by
    have h1 := List.prod_toFinset (fun x : ℕ => x) hnd
    simp only [List.map_id'] at h1
    rw [← h1, hsf']
    exact Nat.prod_primeFactors_of_squarefree hsf
  have ht2 : 2 ∣ t+1 := Nat.dvd_of_mod_eq_zero (by
    have := (H.pr t ht).1.eq_two_or_odd.resolve_left (H.pr t ht).2.1
    omega)
  have he := Nat.prime_two.factorization_pos_of_dvd (by omega : t+1≠0) ht2
  have hp2 : 2 ≤ 2^(t+1).factorization 2 := le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h2m : 2*m≤t+1 := by
    rw [←hm,mul_comm 2 m]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity)) hp2
  have hmem : m ∈ prods O ((hi+1)/2) := by
    rw [← hprod]
    refine prods_mem hsub _ ?_ ?_
    · intro x hx
      have : x ∈ s.toFinset := List.mem_toFinset.mpr hx
      rw [hsf'] at this
      exact (Nat.prime_of_mem_primeFactors this).pos
    · rw [hprod]
      have := Nat.le_of_dvd (by omega) mdvd
      omega
  exact ⟨m, ⟨hm,m2,m3,mdvd,hsf,hO⟩, windowCands_mem full hmem hjb hm0 htlo hthi hm hp (H.pr t ht).1 he⟩

theorem mem_window_of_head (full : hotRows.valid=true) {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t ∈ T \ T.filter (fun q => q≤L)) (htlo : lo<t) (hthi : t≤hi)
    (hsupport : ∀ q, q.Prime → q≠2 → q∣t+1 → q∈insert 3 (T.filter fun q => q≤L)) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  obtain ⟨htT,htK⟩ := Finset.mem_sdiff.mp ht
  have hL : L<t := by
    by_contra! h
    exact htK (Finset.mem_filter.mpr ⟨htT,h⟩)
  apply mem_window_of_support full H V hp htT hL htlo hthi
  intro q hq hq2 hq3 hd
  exact (Finset.mem_filter.mp ((Finset.mem_insert.mp (hsupport q hq hq2 hd)).resolve_left hq3)).2

theorem mem_window_of_least (full : hotRows.valid=true) {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L t lo hi : ℕ}
    (V : Valid T O b pn pd L) {keep : ℕ → Bool} (hp : keep t=true)
    (ht : t∈T) (hL : L<t) (htlo : lo<t) (hthi : t≤hi)
    (hmin : ∀ q∈T, L<q → t≤q) :
    ∃ m, WindowRecord O t m ∧ (t,(t+1).factorization 3,m) ∈ windowCands keep O b lo hi := by
  apply mem_window_of_support full H V hp ht hL htlo hthi
  intro q hq hq2 hq3 hd
  by_contra! h
  have hl := hmin q (H.cl t ht q hq hq2 hq3 hd) h
  have qt := Nat.le_of_dvd (show 0<t+1 by omega) hd
  have hoq := hq.eq_two_or_odd.resolve_left hq2
  have hot := (H.pr t ht).1.eq_two_or_odd.resolve_left (H.pr t ht).2.1
  have hqt : q=t := by omega
  subst q
  have := Nat.dvd_sub hd (dvd_refl t)
  simp only [Nat.add_sub_cancel_left] at this
  have := Nat.le_of_dvd (by decide : 0<1) this
  have := hq.two_le
  omega

/-- Among primes above 3, the prime divisors of the stored product are exactly the
prime divisors of t+1; no factor of the candidate can be hidden from its charge. -/
theorem WindowRecord.mem_primeFactors_iff {O : List ℕ} {t m q : ℕ}
    (r : WindowRecord O t m) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    q ∈ m.primeFactors ↔ q ∣ t+1 := by
  constructor
  · exact fun hm => (Nat.dvd_of_mem_primeFactors hm).trans r.dvd
  · intro hd
    have hm : m ≠ 0 := (Nat.pos_of_dvd_of_pos r.dvd (by omega)).ne'
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, hm⟩
    rw [←r.eqn] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have h3 := hq.dvd_of_dvd_pow h
        exact (hq3 (((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hq.ne_one)).elim
      · exact h
    · have h2 := hq.dvd_of_dvd_pow h
      exact (hq2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hq.ne_one)).elim

/-- Every head has a positive charge from its exact ternary exponent or a
nontrivial open-root divisor. -/
theorem WindowRecord.charged_of_head {T : Finset ℕ} {O : List ℕ} {t m L : ℕ}
    (r : WindowRecord O t m) (H : Hyp T)
    (hex : ∃ q ∈ insert 3 (T.filter fun q => q≤L), q ∣ t+1) :
    0 < (t+1).factorization 3 ∨ 1 < m := by
  obtain ⟨q, hq, hd⟩ := hex
  rcases Finset.mem_insert.mp hq with rfl | hle
  · exact Or.inl (Nat.prime_three.factorization_pos_of_dvd (by omega) hd)
  · obtain ⟨hqT, _⟩ := Finset.mem_filter.mp hle
    obtain ⟨hp, h2, h3⟩ := H.pr q hqT
    have hmem := (r.mem_primeFactors_iff hp h2 h3).mpr hd
    have hqle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos r.dvd (by omega)) (Nat.dvd_of_mem_primeFactors hmem)
    exact Or.inr (lt_of_lt_of_le hp.one_lt hqle)


theorem forest_split {T : Finset ℕ} (H : Hyp T) {O : List ℕ} {b pn pd L : ℕ}
    (V : Valid T O b pn pd L) :
    ∃ Hs M : Finset ℕ,
      Hs ⊆ T \ T.filter (fun q => q ≤ L) ∧ M ⊆ T \ T.filter (fun q => q ≤ L) ∧
      (∀ p ∈ Hs, (∃ q∈insert 3 (T.filter (fun q => q ≤ L)),q∣p+1) ∧
        ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 (T.filter (fun q => q ≤ L))) ∧
      (∀ p ∈ M, ∃ e : ℕ,p+1=2^e) ∧ Hs.card ≤ O.length+b ∧
      (∏ q ∈ T, (((q:ℚ)+1)/q)) ≤ (pn:ℚ)/pd *
        ((∏ p ∈ Hs, (((p:ℚ)+1)/(p-1))) * ∏ p ∈ M, (((p:ℚ)+1)/(p-1))) := by
  classical
  obtain ⟨Hs, M, hH, hM, hHp, hMp, hHu, hHo, hle⟩ :=
    PathCap.multi_remainder (Q := T) (K := T.filter (fun q => q ≤ L)) (Finset.filter_subset _ _) H.pr H.cl H.un
  beta_reduce at hle
  rw [V.prd] at hle
  have hbig : ∀ p ∈ T \ T.filter (fun q => q ≤ L), L+1 ≤ p ∧ p ∈ T := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hp
    exact ⟨hp.2 hp.1, hp.1⟩
  have hcard : Hs.card ≤ O.length + b := by
    have hsplit : Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card +
        (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
      calc Hs.card ≤ (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) ∪
            Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card := by
            apply Finset.card_le_card
            intro p hp
            by_cases h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hA : (Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ O.length := by
      let f : ℕ → ℕ := fun p => if h : ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1 then h.choose else 0
      have hf : ∀ p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
          f p ∈ T.filter (fun q => q ≤ L) ∧ f p ∣ p+1 := by
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [f, dif_pos h]
        exact h.choose_spec
      calc _ ≤ O.toFinset.card := by
            apply Finset.card_le_card_of_injOn f
            · intro p hp
              have hp' : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              obtain ⟨hK, hd⟩ := hf p hp'
              have hpH := (Finset.mem_filter.mp hp').1
              have hK' := Finset.mem_filter.mp hK
              have := List.mem_toFinset.mpr (V.opn (f p) hK'.1 hK'.2 (fun r hr hrL =>
                hHo p hpH (f p) hK hd r (Finset.mem_filter.mpr ⟨hr, hrL⟩)))
              simpa using this
            · intro p hp p' hp' he
              have hp1 : p ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp
              have hp2 : p' ∈ Hs.filter (fun p => ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1) := by
                simpa using hp'
              obtain ⟨hK, hd⟩ := hf p hp1
              obtain ⟨hK', hd'⟩ := hf p' hp2
              rw [← he] at hd'
              exact hHu p (Finset.mem_filter.mp hp1).1 p' (Finset.mem_filter.mp hp2).1 (f p) hK hd hd'
        _ ≤ O.length := List.toFinset_card_le O
    have hB : (Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1)).card ≤ b := by
      calc _ = ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1), 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ p ∈ Hs.filter (fun p => ¬ ∃ q ∈ T.filter (fun q => q ≤ L), q ∣ p+1),
              (p+1).factorization 3 := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hpH, hno⟩ := Finset.mem_filter.mp hp
            obtain ⟨⟨q, hq, hqd⟩, _⟩ := hHp p hpH
            rw [Finset.mem_insert] at hq
            rcases hq with rfl | hq
            · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) hqd
            · exact absurd ⟨q, hq, hqd⟩ hno
        _ ≤ ∑ q ∈ T.filter (fun q => L < q), (q+1).factorization 3 := by
            apply Finset.sum_le_sum_of_subset
            intro p hp
            obtain ⟨h1, h2⟩ := hbig p (hH (Finset.mem_filter.mp hp).1)
            exact Finset.mem_filter.mpr ⟨h2, by omega⟩
        _ ≤ b := V.bud
    omega
  exact ⟨Hs,M,hH,hM,hHp,hMp,hcard,hle⟩

/-- The possible Mersenne heads are separated by doubling. -/
theorem mersenne_product {T : Finset ℕ} (H : Hyp T) (M : Finset ℕ) (z : ℕ)
    (sub : M ⊆ T) (hz : ∀ p ∈ M, z ≤ p) (hp : ∀ p ∈ M, ∃ e : ℕ, p+1=2^e) :
    (∏ p ∈ M, (((p:ℚ)+1)/(p-1))) ≤
      1 / (1 - 4 / ((mersenneLower z:ℚ) - 1)) := by
  let m := mersenneLower z
  have hm : 31 ≤ m := mersenneLower_ge z
  have hl (p : ℕ) (h : p ∈ M) : m ≤ p := by
    obtain ⟨e,he⟩ := hp p h
    exact mersenneLower_le (H.pr p (sub h)).1 (H.pr p (sub h)).2.2
      (fun hh => Finset.disjoint_left.mp H.dis (sub h) (by simp [hh])) he (hz p h)
  have sep (p : ℕ) (h : p ∈ M) (q : ℕ) (hq : q ∈ M) (hlt : p<q) : 2*p+1≤q := by
    obtain ⟨e,he⟩ := hp p h
    obtain ⟨e',he'⟩ := hp q hq
    have hpow : 2^e < 2^e' := by omega
    have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1≤e' by omega)
    rw [pow_succ] at hu
    omega
  have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound M.card M m rfl (by omega) hl sep
  apply ht.trans
  change ((m:ℚ)+1)/(m-3) ≤ 1/(1-4/((m:ℚ)-1))
  have hmm : (31:ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < (m:ℚ)-1 := by linarith
  have h3 : 0 < (m:ℚ)-3 := by linarith
  have hd : 0 < 1-4/((m:ℚ)-1) := by
    rw [sub_pos, div_lt_one h1]; linarith
  rw [div_le_div_iff₀ h3 hd]
  field_simp [h1.ne']
  nlinarith

/-- The numerator accumulator and denominator accumulator are kept unreduced. -/
structure AdaptiveState where
  roots : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  level : ℕ
  deriving Inhabited, Repr, DecidableEq

def adaptiveDen : ℕ := 2^65
def adaptiveHi : ℕ := 81 * 2^59
def adaptiveLo : ℕ := adaptiveHi-1
def ceilRatio (a b : ℕ) : ℕ := (a+b-1)/b

/-- Adding y contributes (y+1)/y. The target upper endpoint therefore forces y≥lb. -/
def adaptiveLower (s : AdaptiveState) : ℕ :=
  max (s.level+1) (ceilRatio (adaptiveDen*s.num) (adaptiveHi*s.den-adaptiveDen*s.num))

def adaptiveHorizon (s : AdaptiveState) (lb : ℕ) : ℕ :=
  let a := adaptiveLo*s.den
  max lb (10*(s.roots.length+s.budget+1)*a/(a-adaptiveDen*s.num)+20)

/-- A power of two, 256 times the next power of two strictly above H+1. -/
def adaptiveScale (H : ℕ) : ℕ := 2^((H+1).log2+9)

def adaptiveInsert {α : Type} (key : α → ℕ) (v : α) : List α → List α
  | [] => [v]
  | x::xs => if key v ≤ key x then v::x::xs else x::adaptiveInsert key v xs

def adaptiveSort {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x::xs => adaptiveInsert key x (adaptiveSort key xs)

def adaptiveCandList (keep : ℕ → Bool) (s : AdaptiveState) (lb H : ℕ) : List (ℕ × ℕ × ℕ) :=
  adaptiveSort (fun q => q.1) (windowCands keep s.roots s.budget (lb-1) H)

theorem adaptiveInsert_perm {α : Type} (key : α → ℕ) (v : α) (xs : List α) :
    (adaptiveInsert key v xs).Perm (v::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [adaptiveInsert]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap _ _ _)

theorem adaptiveSort_perm {α : Type} (key : α → ℕ) (xs : List α) :
    (adaptiveSort key xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (adaptiveInsert_perm key x _).trans (ih.cons x)

theorem mem_adaptiveCandList_iff {keep : ℕ → Bool} {s : AdaptiveState} {lb H : ℕ}
    {q : ℕ × ℕ × ℕ} :
    q ∈ adaptiveCandList keep s lb H ↔ q ∈ windowCands keep s.roots s.budget (lb-1) H :=
  (adaptiveSort_perm _ _).mem_iff

def adaptiveCost (scale base : ℕ) (q : ℕ × ℕ × ℕ) : ℕ :=
  if q.2.1 = 0 ∧ q.2.2 = 1 then 0 else ceilRatio (2*scale) (q.1-1) - base

def adaptiveChild (s : AdaptiveState) (q : ℕ × ℕ × ℕ) : AdaptiveState :=
  ⟨adaptiveSort id (q.1 :: s.roots.filter (fun x => decide ((q.1+1) % x ≠ 0))),
    s.budget-q.2.1, s.num*(q.1+1), s.den*q.1, q.1⟩

/-- Quantities computed once for the chosen arity. -/
structure AdaptiveWindow where
  lb : ℕ
  horizon : ℕ
  scale : ℕ
  base : ℕ
  cand : List (ℕ × ℕ × ℕ)
  pre : List (ℕ × ℕ × ℕ)
  rest : List (ℕ × ℕ × ℕ)
  z : ℕ
  mers : ℕ
  total : ℕ

def adaptiveData (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ) : AdaptiveWindow :=
  let lb := adaptiveLower s
  let H := adaptiveHorizon s lb
  let Q := adaptiveScale H
  let base := ceilRatio (2*Q) (H-1)
  let cs := adaptiveCandList keep s lb H
  let pre := cs.take arity
  let rest := cs.drop arity
  let z := (pre.getLast?.map (fun q => q.1+1)).getD lb
  ⟨lb,H,Q,base,cs,pre,rest,z,ceilRatio (4*Q) (mersenneLower z-1),
    (rest.map (adaptiveCost Q base)).sum⟩

def AdaptivePass (s : AdaptiveState) (arity : ℕ) (w : AdaptiveWindow) : Prop :=
  let a := adaptiveLo*s.den
  let v := adaptiveDen*s.num
  0 < s.den ∧ v < a ∧ w.pre.length = arity ∧ w.z ≤ w.horizon+1 ∧
    w.pre.all (fun q => decide (q.1 < w.z)) = true ∧
    w.rest.all (fun q => decide (w.z ≤ q.1)) = true ∧
    ((s.roots.length+s.budget)*w.base+w.total+w.mers)*a < (a-v)*w.scale

instance (s : AdaptiveState) (arity : ℕ) (w : AdaptiveWindow) : Decidable (AdaptivePass s arity w) := by
  unfold AdaptivePass
  infer_instance

/-- Supplied arities are accepted only when all arithmetic and both sides of the cutoff hold. -/
def adaptiveStep (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ) : Option (List AdaptiveState) :=
  let w := adaptiveData keep s arity
  if AdaptivePass s arity w then some (w.pre.map (adaptiveChild s)) else none

theorem adaptiveStep_some_iff (keep : ℕ → Bool) (s : AdaptiveState) (arity : ℕ)
    (kids : List AdaptiveState) :
    adaptiveStep keep s arity = some kids ↔
      let w := adaptiveData keep s arity
      AdaptivePass s arity w ∧ w.pre.map (adaptiveChild s) = kids := by
  by_cases h : AdaptivePass s arity (adaptiveData keep s arity) <;> simp [adaptiveStep, h]

/-- Check a finite preorder segment with all its children. Each arity is represented by five bits. -/
def adaptiveTreeCheck (keep : ℕ → Bool) : ℕ → ℕ → List AdaptiveState → Bool
  | 0, tags, todo => todo.isEmpty && decide (tags=0)
  | _+1, _, [] => false
  | steps+1, tags, s::ss =>
    match adaptiveStep keep s (tags % 32) with
    | none => false
    | some children => adaptiveTreeCheck keep steps (tags / 32) (children++ss)

theorem ceilRatio_le {a b c : ℕ} (hb : 0 < b) : ceilRatio a b ≤ c ↔ a ≤ c*b := by
  rw [ceilRatio, Nat.div_le_iff_le_mul hb]
  omega

theorem ceilRatio_covers (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ ceilRatio a b * b :=
  (ceilRatio_le hb).mp le_rfl

/-- The high endpoint forces a lower bound on each subsequent factor. -/
theorem lower_for_each {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState)
    (V : Valid T s.roots s.budget s.num s.den s.level)
    (pos : 0 < s.den) (gap : adaptiveDen*s.num < adaptiveLo*s.den)
    {p : ℕ} (hp : p ∈ T) (hl : s.level < p) : adaptiveLower s ≤ p := by
  classical
  have denpos : (0:ℚ)<s.den := by exact_mod_cast pos
  have ppos : (0:ℚ)<p := by exact_mod_cast (H.pr p hp).1.pos
  let K := T.filter (fun q => q ≤ s.level)
  have hk : p ∉ K := by simp [K,hl.not_ge]
  have small : insert p K ⊆ T := insert_subset hp (filter_subset _ _)
  have hprod : ∏ x ∈ insert p K, (((x:ℚ)+1)/x) ≤ ∏ x ∈ T, (((x:ℚ)+1)/x) := by
    apply prod_le_prod_of_subset_of_one_le small (fun x _ => by positivity)
    intro q hq _
    rw [one_le_div (by exact_mod_cast (H.pr q hq).1.pos)]
    linarith
  have hle := hprod.trans H.hi
  rw [prod_insert hk, show (∏ x ∈ K, (((x:ℚ)+1)/x)) = (s.num:ℚ)/s.den from V.prd] at hle
  have raw : adaptiveDen*s.num*(p+1) ≤ adaptiveHi*s.den*p := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos ppos denpos) (by norm_num)] at hle
    unfold adaptiveDen adaptiveHi
    exact_mod_cast (show (2^65:ℚ)*s.num*(p+1) ≤ (81*2^59:ℚ)*s.den*p by
      nlinarith only [hle])
  have gpos : 0 < adaptiveHi*s.den-adaptiveDen*s.num := by
    have hhi : adaptiveLo ≤ adaptiveHi := Nat.sub_le _ _
    have := Nat.mul_le_mul_right s.den hhi
    omega
  apply max_le (by omega)
  apply (ceilRatio_le gpos).mpr
  rw [Nat.mul_sub, Nat.mul_comm p (adaptiveHi * s.den), Nat.mul_comm p (adaptiveDen*s.num)]
  rw [Nat.mul_add, Nat.mul_one] at raw
  omega

theorem rounded_le {n d Q : ℕ} (hd : 1 < d) (hQ : 0 < Q) :
    (n:ℚ)/((d:ℚ)-1) ≤ (ceilRatio (n*Q) (d-1):ℚ)/Q := by
  have hr : (0:ℚ) < (d:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hd)
  have hn := ceilRatio_covers (n*Q) (show 0<d-1 by omega)
  have hcast : ((n:ℚ)*Q) ≤ (ceilRatio (n*Q) (d-1):ℚ) * (((d-1:ℕ):ℚ)) := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
  exact (div_le_div_iff₀ hr (by exact_mod_cast hQ)).mpr hcast

theorem integer_room {a v Q c m : ℕ} (ha : 0 < a) (hq : 0 < Q) (hv : v ≤ a)
    (h : (c+m)*a < (a-v)*Q) :
    (c:ℚ)/Q + (m:ℚ)/Q < 1 - (v:ℚ)/a := by
  have ia : (0:ℚ) < a := by exact_mod_cast ha
  have iq : (0:ℚ) < Q := by exact_mod_cast hq
  have hn : ((c:ℚ)+m)*a < (((a-v:ℕ):ℚ))*Q := by exact_mod_cast h
  rw [Nat.cast_sub hv] at hn
  rw [← add_div, show (1:ℚ) - v / a = (a-v)/a by field_simp]
  exact (div_lt_div_iff₀ iq ia).mpr hn


/-- A head pays the base price once. Every excess is witnessed by a record with
that head as its key. Repeated records are harmless in the upper bound. -/
theorem sum_head_prices {α : Type*} (heads : Finset ℕ) (records : List α)
    (key : α → ℕ) (cost : α → ℕ) (price : ℕ → ℕ) (base : ℕ)
    (covered : ∀ p ∈ heads, price p ≤ base ∨
      ∃ r ∈ records, key r = p ∧ price p ≤ base + cost r) :
    ∑ p ∈ heads, price p ≤ heads.card * base + (records.map cost).sum := by
  classical
  let row (rs : List α) (p : ℕ) := (rs.map fun r => if key r = p then cost r else 0).sum
  have one (p : ℕ) (hp : p ∈ heads) : price p ≤ base + row records p := by
    rcases covered p hp with small | ⟨r, hr, hk, h⟩
    · omega
    · have mem : cost r ∈ records.map (fun x => if key x = p then cost x else 0) :=
        List.mem_map.mpr ⟨r, hr, by simp [hk]⟩
      exact h.trans (Nat.add_le_add_left (List.le_sum_of_mem mem) base)
  have each_record : ∀ rs : List α, ∑ p ∈ heads, row rs p ≤ (rs.map cost).sum := by
    intro rs
    induction rs with
    | nil => simp [row]
    | cons r rs ih =>
      change (∑ p ∈ heads, ((if key r = p then cost r else 0) + row rs p)) ≤ cost r + (rs.map cost).sum
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      exact Nat.add_le_add (by split <;> omega) ih
  calc ∑ p ∈ heads, price p ≤ ∑ p ∈ heads, (base + row records p) := Finset.sum_le_sum one
       _ = heads.card * base + ∑ p ∈ heads, row records p := by simp [Finset.sum_add_distrib]
       _ ≤ heads.card * base + (records.map cost).sum := Nat.add_le_add_left (each_record records) _

/-- Integer surcharge accounting for the non-Mersenne heads in an adaptive state. -/
theorem sum_adaptive_prices (heads : Finset ℕ) (records : List (ℕ × ℕ × ℕ))
    (Q base : ℕ) (covered : ∀ p ∈ heads, base < ceilRatio (2*Q) (p-1) →
      ∃ r ∈ records, r.1 = p ∧ (0 < r.2.1 ∨ r.2.2 ≠ 1)) :
    ∑ p ∈ heads, ceilRatio (2*Q) (p-1) ≤ heads.card * base + (records.map (adaptiveCost Q base)).sum := by
  apply sum_head_prices heads records Prod.fst (adaptiveCost Q base) (fun p => ceilRatio (2*Q) (p-1)) base
  intro p hp
  by_cases small : ceilRatio (2*Q) (p-1) ≤ base
  · exact Or.inl small
  · obtain ⟨r, hr, hk, hn⟩ := covered p hp (by omega)
    refine Or.inr ⟨r, hr, hk, ?_⟩
    have nontrivial : ¬ (r.2.1 = 0 ∧ r.2.2 = 1) := by omega
    simp only [adaptiveCost, if_neg nontrivial, hk]
    omega

theorem head_prices_bound {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) (k : ℕ)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true)
    (V : Valid T s.roots s.budget s.num s.den s.level) (lev : 1 ≤ s.level)
    (pass : AdaptivePass s k (adaptiveData keep s k))
    (hz : ∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p)
    (heads : Finset ℕ) (headSub : heads ⊆ T \ T.filter (fun q => q ≤ s.level))
    (info : ∀ p ∈ heads, (∃ q∈insert 3 (T.filter (fun q => q ≤ s.level)),q∣p+1) ∧
      ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 (T.filter (fun q => q ≤ s.level))) :
    let w := adaptiveData keep s k
    ∑ p ∈ heads, ceilRatio (2*w.scale) (p-1) ≤ heads.card*w.base+w.total := by
  classical
  let w := adaptiveData keep s k
  obtain ⟨hd, gap, _, _, preCut, _, _⟩ := pass
  change w.pre.all _ = true at preCut
  have lb0 : s.level+1 ≤ w.lb := le_max_left _ _
  have lbH : w.lb ≤ w.horizon := le_max_left _ _
  have beyond {p : ℕ} (hp : p ∈ T \ T.filter (fun q => q ≤ s.level)) :
      p ∈ T ∧ s.level < p := by
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem, lt_of_not_ge (fun le => out (Finset.mem_filter.mpr ⟨mem,le⟩))⟩
  apply sum_adaptive_prices heads w.rest w.scale w.base
  intro p hp costly
  obtain ⟨pt, pl⟩ := beyond (headSub hp)
  have lower : w.lb ≤ p := lower_for_each H s V hd gap pt pl
  have upper : p ≤ w.horizon := by
    by_contra! outside
    have bound := ceilRatio_covers (2*w.scale) (show 0 < w.horizon-1 by omega)
    have denle : w.horizon-1 ≤ p-1 := by omega
    have bd : 2*w.scale ≤ w.base*(p-1) :=
      bound.trans (Nat.mul_le_mul_left w.base denle)
    exact (not_le_of_gt costly) ((ceilRatio_le (by omega)).mpr bd)
  obtain ⟨m, cert, mem⟩ := mem_window_of_head all_hot_rows_valid H V (good p pt) (headSub hp)
    (show w.lb-1<p by omega) upper (info p hp).2
  let r := (p,(p+1).factorization 3,m)
  have mc : r ∈ w.cand := mem_adaptiveCandList_iff.mpr mem
  have parts : w.pre ++ w.rest = w.cand := List.take_append_drop _ _
  rw [← parts, List.mem_append] at mc
  have outsidePre : r ∉ w.pre := by
    intro hin
    have cut := (List.all_eq_true.mp preCut) r hin
    have after := hz p pt pl
    change decide (p<w.z) = true at cut
    exact (not_lt_of_ge after) (of_decide_eq_true cut)
  refine ⟨r,mc.resolve_left outsidePre,rfl,?_⟩
  rcases cert.charged_of_head H (info p hp).1 with j | mpos
  · exact Or.inl j
  · exact Or.inr (by change m ≠ 1; omega)

theorem charge_sum_bound (heads : Finset ℕ) {Q c : ℕ} (scalePos : 0<Q)
    (pr : ∀ p∈heads,1<p) (capNat : ∑ p ∈ heads, ceilRatio (2*Q) (p-1) ≤ c) :
    (∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1)) ≤ (c:ℚ)/Q := by
  calc
    _ ≤ ∑ p ∈ heads, (ceilRatio (2*Q) (p-1):ℚ)/Q :=
      Finset.sum_le_sum (fun p hp => rounded_le (n := 2) (pr p hp) scalePos)
    _ = ((∑ p ∈ heads, ceilRatio (2*Q) (p-1):ℕ):ℚ)/Q := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast capNat) (by exact_mod_cast scalePos.le)

theorem ordinary_charge_bound (heads : Finset ℕ) (cap : ℚ)
    (hhead : ∀ p ∈ heads, (0:ℚ)<(p:ℚ)-1)
    (charge : ∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1) ≤ cap) (cap1 : cap<1) :
    (∏ p ∈ heads, (((p:ℚ)+1)/(p-1))) ≤ 1/(1-cap) := by
  calc
    _ = ∏ p ∈ heads, (1+(2:ℚ)/((p:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      field_simp [(hhead p hp).ne'] <;> ring
    _ ≤ _ := product_charge heads _ (fun p hp => div_nonneg (by norm_num) (hhead p hp).le)
      (charge.trans_lt cap1)
    _ ≤ _ := one_div_le_one_div_of_le (sub_pos.mpr cap1) (sub_le_sub_left charge _)

theorem forest_product_closes {heads : Finset ℕ} {pref target tail : ℚ}
    {z Q c m a v : ℕ} (hQ : 0<Q) (gap : v<a) (room : (c+m)*a<(a-v)*Q)
    (hhead : ∀ p∈heads, (0:ℚ)<(p:ℚ)-1)
    (charge : (∑ p ∈ heads, (2:ℚ)/((p:ℚ)-1)) ≤ (c:ℚ)/Q)
    (mround : (4:ℚ)/((mersenneLower z:ℚ)-1) ≤ (m:ℚ)/Q)
    (mBound : tail ≤ 1/(1-4/((mersenneLower z:ℚ)-1)))
    (hp : 0≤pref) (ht : 0<target) (htail : 0≤tail)
    (hrel : pref/target = (v:ℚ)/a) :
    pref*((∏ p ∈ heads, (((p:ℚ)+1)/(p-1)))*tail) < target := by
  have combined := integer_room (show 0<a by omega) hQ gap.le room
  have cap0 : (0:ℚ) ≤ (c:ℚ)/Q := by positivity
  have m0 : (0:ℚ) ≤ (m:ℚ)/Q := by positivity
  have rel0 : (0:ℚ) ≤ (v:ℚ)/a := by positivity
  have cap1 : (c:ℚ)/Q < 1 := by linarith only [combined,m0,rel0]
  have m1 : (m:ℚ)/Q < 1 := by linarith only [combined,cap0,rel0]
  have ordinary := ordinary_charge_bound heads _ hhead charge cap1
  have mt : tail ≤ 1/(1-(m:ℚ)/Q) :=
    mBound.trans (one_div_le_one_div_of_le (sub_pos.mpr m1) (sub_le_sub_left mround _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ordinary htail) hp).trans_lt
    (combined_charge hp ht cap0 m0 m1 mt (by rwa [hrel]))

theorem adaptive_ratio (n d : ℕ) :
    ((n:ℚ)/d)/((adaptiveLo:ℚ)/adaptiveDen) =
      ((adaptiveDen*n:ℕ):ℚ)/((adaptiveLo*d:ℕ):ℚ) := by
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem terminal_exclusion {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) (k : ℕ)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true)
    (V : Valid T s.roots s.budget s.num s.den s.level) (lev : 1 ≤ s.level)
    (pass : AdaptivePass s k (adaptiveData keep s k))
    (hz : ∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p) : False := by
  classical
  let w := adaptiveData keep s k
  let a := adaptiveLo*s.den
  let v := adaptiveDen*s.num
  let c := (s.roots.length+s.budget)*w.base+w.total
  have ready := pass
  obtain ⟨hd, gap, _, _, preCut, _, room⟩ := ready
  change 0 < s.den at hd
  change v < a at gap
  change w.pre.all _ = true at preCut
  change (c+w.mers)*a < (a-v)*w.scale at room
  have scalePos : 0 < w.scale := Nat.pow_pos (by decide : 0<2)
  have lb0 : s.level+1 ≤ w.lb := le_max_left _ _
  have lbH : w.lb ≤ w.horizon := le_max_left _ _
  obtain ⟨heads, M, headSub, mSub, info, mersP, card, prodBound⟩ := forest_split H V
  have beyond {p : ℕ} (hp : p ∈ T \ T.filter (fun q => q ≤ s.level)) :
      p ∈ T ∧ s.level < p := by
    obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hp
    exact ⟨mem, lt_of_not_ge (fun le => out (Finset.mem_filter.mpr ⟨mem,le⟩))⟩
  have prices := head_prices_bound H s k good V lev pass hz heads headSub info
  have capNat : ∑ p ∈ heads, ceilRatio (2*w.scale) (p-1) ≤ c :=
    prices.trans (Nat.add_le_add_right (Nat.mul_le_mul_right w.base card) _)
  have charge := charge_sum_bound heads scalePos
    (fun p hp => (H.pr p (beyond (headSub hp)).1).1.one_lt) capNat
  have mround : (4:ℚ)/((mersenneLower w.z:ℚ)-1) ≤ (w.mers:ℚ)/w.scale :=
    rounded_le (n := 4) (d := mersenneLower w.z) ((by decide : 1<31).trans_le (mersenneLower_ge w.z)) scalePos
  have hhead (p : ℕ) (hp : p ∈ heads) : (0:ℚ)<(p:ℚ)-1 :=
    sub_pos.mpr (by exact_mod_cast (H.pr p (beyond (headSub hp)).1).1.one_lt)
  have mersBound := mersenne_product H M w.z (fun _ hp => (beyond (mSub hp)).1)
    (fun p hp => hz p (beyond (mSub hp)).1 (beyond (mSub hp)).2) mersP
  have tail0 : (0:ℚ) ≤ ∏ p ∈ M, (((p:ℚ)+1)/(p-1)) := by
    apply Finset.prod_nonneg
    intro p hp
    apply div_nonneg (by positivity)
    have := (H.pr p (beyond (mSub hp)).1).1.one_lt
    exact sub_nonneg.mpr (by exact_mod_cast this.le)
  have targetPos : (0:ℚ)<(adaptiveLo:ℚ)/adaptiveDen := by norm_num [adaptiveLo,adaptiveHi,adaptiveDen]
  have contrad := prodBound.trans_lt (forest_product_closes scalePos gap room hhead charge mround
    mersBound (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) targetPos tail0 (adaptive_ratio _ _))
  have target : (adaptiveLo:ℚ)/adaptiveDen = 81/64-1/(2:ℚ)^65 := by
    norm_num [adaptiveLo,adaptiveDen,adaptiveHi]
  rw [target] at contrad
  exact (not_lt_of_ge H.lo) contrad

/-- A realizable state retains a positive cutoff and all three arithmetic invariants. -/
def AdaptiveReal (T : Finset ℕ) (s : AdaptiveState) : Prop :=
  1 ≤ s.level ∧ Valid T s.roots s.budget s.num s.den s.level

/-- The terminal calculation excludes a state in which every remaining prime lies past z. -/
def AdaptiveTerminal : Prop :=
  ∀ {T : Finset ℕ}, Hyp T → ∀ s : AdaptiveState, ∀ k : ℕ, ∀ {keep : ℕ → Bool},
  (∀ p∈T, keep p=true) → Valid T s.roots s.budget s.num s.den s.level → 1 ≤ s.level →
  AdaptivePass s k (adaptiveData keep s k) →
  (∀ p∈T, s.level<p → (adaptiveData keep s k).z ≤ p) → False

theorem adaptiveChild_valid {T : Finset ℕ} (H : Hyp T) (s : AdaptiveState) {t m : ℕ}
    (V : Valid T s.roots s.budget s.num s.den s.level) (ht : t ∈ T) (hl : s.level < t)
    (least : ∀ q ∈ T, s.level < q → t ≤ q) :
    AdaptiveReal T (adaptiveChild s (t,(t+1).factorization 3,m)) := by
  obtain ⟨opn,bud,prd⟩ := inc_valid H V ht hl least
  refine ⟨by change 1 ≤ t; omega, ?_, bud, prd⟩
  intro c hc hct free
  exact (adaptiveSort_perm id _).mem_iff.mpr (opn c hc hct free)

theorem adaptiveStep_realizes_child (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) {s : AdaptiveState} {k : ℕ}
    {kids : List AdaptiveState} (checked : adaptiveStep keep s k = some kids)
    (real : AdaptiveReal T s) : ∃ c ∈ kids, AdaptiveReal T c := by
  classical
  let w := adaptiveData keep s k
  obtain ⟨pass,generated⟩ := (adaptiveStep_some_iff keep s k kids).mp checked
  change AdaptivePass s k w at pass
  change w.pre.map (adaptiveChild s) = kids at generated
  obtain ⟨lev, V⟩ := real
  by_contra bad
  apply terminal H s k good V lev pass
  intro y hy hly
  by_contra! early
  let remaining := T.filter (s.level < ·)
  have hn : remaining.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy,hly⟩⟩
  let t := remaining.min' hn
  obtain ⟨ht,hl⟩ := Finset.mem_filter.mp (remaining.min'_mem hn)
  change t ∈ T at ht
  change s.level < t at hl
  have least (q : ℕ) (hq : q∈T) (hLq : s.level<q) : t≤q :=
    remaining.min'_le q (Finset.mem_filter.mpr ⟨hq,hLq⟩)
  have htz : t < w.z := lt_of_le_of_lt (least y hy hly) early
  have ⟨positive,gap,_,zbound,_,rest,_⟩ := pass
  have lo := lower_for_each H s V positive gap ht hl
  change w.lb ≤ t at lo
  have loPos : 0<w.lb := by
    change 0 < max (s.level+1) _
    exact lt_of_lt_of_le (by omega : 0 < s.level+1) (le_max_left _ _)
  obtain ⟨m, _, hr⟩ := mem_window_of_least all_hot_rows_valid H V (good t ht) ht hl (by omega : w.lb-1<t)
    (by omega : t≤w.horizon) least
  let recd := (t,(t+1).factorization 3,m)
  have allMem : recd ∈ w.cand := mem_adaptiveCandList_iff.mpr hr
  have inParts : recd ∈ w.pre ++ w.rest := by
    change recd ∈ w.cand.take k ++ w.cand.drop k
    simpa using allMem
  have inPre : recd ∈ w.pre := (List.mem_append.mp inParts).resolve_right (fun h => by
    have r := List.all_eq_true.mp rest recd h
    exact (Nat.not_le.mpr htz) (of_decide_eq_true r))
  exact bad ⟨adaptiveChild s recd, generated ▸ List.mem_map.mpr ⟨recd,inPre,rfl⟩,
    adaptiveChild_valid H s V ht hl least⟩

/-- A completed preorder replay excludes every realizable node on its input stack. -/
theorem adaptiveTreeCheck_sound (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) (steps tags : ℕ) (todo : List AdaptiveState)
    (checked : adaptiveTreeCheck keep steps tags todo = true) : ∀ s ∈ todo, ¬ AdaptiveReal T s := by
  induction steps generalizing tags todo with
  | zero =>
    simp only [adaptiveTreeCheck, Bool.and_eq_true, List.isEmpty_iff] at checked
    simp [checked.1]
  | succ n ih =>
    cases todo with
    | nil => simp
    | cons s ss =>
      simp only [adaptiveTreeCheck] at checked
      split at checked
      · contradiction
      next kids hs =>
        have discard := ih _ _ checked
        intro v hv hvReal
        rcases List.mem_cons.mp hv with eq | hss
        · subst v
          obtain ⟨c, hc, cr⟩ := adaptiveStep_realizes_child terminal H good hs hvReal
          exact discard c (List.mem_append_left _ hc) cr
        · exact discard v (List.mem_append_right _ hss) hvReal


private theorem anchor_balance {d m v c : ℕ} {S : Finset ℕ} (dlo : 163≤d)
    (vL : 6≤v) (vU : v≤d) (m5 : 5 < m) (lg : ∀r∈S,m < r)
    (cert : c*6*(m+1)=2^(v-6)*81*5*m)
    (bal : (2^d+1)*(∏r∈S,(r+1))=2^(d-v)*c*(∏r∈S,r)) :
    (2^d+1)*(∏r∈insert 5 (insert m S),(r+1)) =
      2^(d-6)*3^4*(∏r∈insert 5 (insert m S),r) := by
  have mn : m∉S := fun hm => (Nat.lt_irrefl _) (lg m hm)
  have fn : 5∉insert m S := fun h => by
    rcases Finset.mem_insert.mp h with e|h
    · omega
    · have := lg 5 h; omega
  rw [Finset.prod_insert fn, Finset.prod_insert mn, Finset.prod_insert fn, Finset.prod_insert mn]
  have split : 2^(d-v)*2^(v-6)=(2:ℕ)^(d-6) := by rw [←pow_add]; congr 1 <;> omega
  calc _ = 6*(m+1)*((2^d+1)*(∏r∈S,(r+1))) := by ring
       _ = (2^(d-v))*(c*6*(m+1))*(∏r∈S,r) := by rw [bal]; ring
       _ = (2^(d-v)*2^(v-6))*81*5*m*(∏r∈S,r) := by rw [cert]; ring
       _ = _ := by rw [split]; ring

private theorem anchor_window {d : ℕ} {T : Finset ℕ} (dlo : 163≤d)
    (pr : ∀r∈T,r.Prime ∧ 3<r)
    (bal : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) :
    81/64-1/(2:ℚ)^65 ≤ ∏r∈T,(((r:ℚ)+1)/r) ∧
    (∏r∈T,(((r:ℚ)+1)/r)) ≤ 81/64 := by
  let X : ℚ := 2^d
  let A : ℚ := ∏r∈T,(((r:ℚ)+1)/r)
  have zero : (∏r∈T,(r:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => by exact_mod_cast (pr r hr).1.ne_zero
  have eq := congrArg (fun x : ℕ => (x:ℚ)) bal
  push_cast at eq
  have power : (2:ℚ)^(d-6)*64 = 2^d := by
    calc _ = (2:ℚ)^((d-6)+6) :=by rw [pow_add]; norm_num
         _ = _ := by congr 1 <;> omega
  have form : A*(X+1)=81/64*X := by
    dsimp only [A,X]; rw [Finset.prod_div_distrib]
    field_simp
    linear_combination 64*eq + 81*(∏r∈T,(r:ℚ))*power
  have xl : (2:ℚ)^163≤X := pow_le_pow_right₀ (by norm_num) dlo
  have xp : 0<X+1 := by dsimp [X]; positivity
  have ratio : A=(81/64*X)/(X+1) := (eq_div_iff xp.ne').mpr form
  change _ ≤ A ∧ A ≤ _
  rw [ratio]
  constructor
  · apply (le_div_iff₀ xp).mpr; norm_num at xl ⊢; linarith
  · apply (div_le_iff₀ xp).mpr; linarith

private theorem anchor_hyp {d : ℕ} {T : Finset ℕ} (dlo : 163≤d)
    (pr : ∀r∈T,r.Prime ∧ 3<r)
    (dis : Disjoint T ({3,7,11,17,67,83,331,661}:Finset ℕ))
    (bal : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) : Hyp T := by
  obtain ⟨_,edge,unique,_⟩ := ledger_data (by positivity) pr bal
  obtain ⟨lo,hi⟩ := anchor_window dlo pr bal
  refine ⟨fun r hr=>⟨(pr r hr).1,by have := (pr r hr).2; omega,by have := (pr r hr).2; omega⟩,
    dis,fun r hr q qp q2 q3 dv=>edge r hr q qp (by have := qp.two_le; omega) dv,unique,?_,lo,hi⟩
  intro r hr q qp q2 q3 _ sq
  have v := (qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp sq
  change 2 ≤ (r+1).factorization q at v
  have e := congrArg (fun k : ℕ => k.factorization q) bal
  change ((2^d+1)*(∏r∈T,(r+1))).factorization q = _ at e
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r)),
    Finsupp.add_apply,Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r)] at e
  rw [right_depth T pr] at e
  simp only [q2,q3,if_false,zero_add] at e
  have one := Finset.single_le_sum (f:=fun s : ℕ => (s+1).factorization q)
    (fun _ _ => Nat.zero_le _) hr
  simp only [Nat.succ_eq_add_one] at e
  split at e <;> omega

def anchorStart2 (m : ℕ) : AdaptiveState :=
  ⟨[5,m],2-(m+1).factorization 3,6*(m+1),5*m,m⟩

private theorem anchor_root {m : ℕ} {S : Finset ℕ} (m5 : 5 < m) (lg : ∀r∈S,m < r)
    (b : (∑r∈S,(r+1).factorization 3)+(m+1).factorization 3≤2) :
    AdaptiveReal (insert 5 (insert m S)) (anchorStart2 m) := by
  let T := insert 5 (insert m S)
  have lo : T.filter (fun q => q ≤ m) = {5,m} := by
    ext q
    simp only [T,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|h),le⟩ <;> first | simp | (have := lg _ h; omega)
    · rintro (rfl|rfl) <;> simp_all <;> omega
  have hi : T.filter (fun q => m < q)=S := by
    ext q
    simp only [T,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨(rfl|rfl|h),gt⟩ <;> first | omega | exact h
    · intro h; exact ⟨Or.inr (Or.inr h),lg q h⟩
  change 1 ≤ m ∧ Valid T [5,m] (2-(m+1).factorization 3) (6*(m+1)) (5*m) m
  refine ⟨by omega,?_,?_,?_⟩
  · intro c hc le _
    have mem : c∈({5,m}:Finset ℕ) := lo ▸ (Finset.mem_filter.mpr ⟨hc,le⟩ : c∈T.filter (fun q => q ≤ m))
    rcases Finset.mem_insert.mp mem with rfl|e
    · simp
    · simp_all
  · rw [hi];omega
  · rw [lo,Finset.prod_pair (show 5 ≠ m by omega)]
    push_cast
    field_simp
    <;> ring

/-- Consume exactly steps preorder arities in base 32. The pending DFS stack is retained. -/
def replayChunk (keep : ℕ → Bool) : ℕ → ℕ → List AdaptiveState → Option (List AdaptiveState)
  | 0, tags, todo => if tags = 0 then some todo else none
  | _+1, _, [] => none
  | steps+1, tags, s::ss =>
    match adaptiveStep keep s (tags % 32) with
    | none => none
    | some children => replayChunk keep steps (tags / 32) (children++ss)
/-- A checked partial preorder traversal transports any realizable initial node to
some realizable entry on its residual stack. -/
theorem replayChunk_sound (terminal : AdaptiveTerminal) {T : Finset ℕ} (H : Hyp T)
    {keep : ℕ → Bool} (good : ∀ p∈T, keep p=true) {steps tags : ℕ} {todo residual : List AdaptiveState}
    (checked : replayChunk keep steps tags todo = some residual)
    (alive : ∃ s ∈ todo, AdaptiveReal T s) : ∃ v ∈ residual, AdaptiveReal T v := by
  induction steps generalizing tags todo with
  | zero =>
    simp only [replayChunk] at checked
    split at checked
    · exact Option.some.inj checked ▸ alive
    · contradiction
  | succ n ih =>
    cases todo with
    | nil => simp [replayChunk] at checked
    | cons s ss =>
      simp only [replayChunk] at checked
      split at checked
      · contradiction
      next kids hs =>
        apply ih checked
        obtain ⟨v, hv, vr⟩ := alive
        rcases List.mem_cons.mp hv with eq | hss
        · subst v
          obtain ⟨c,hc,cr⟩ := adaptiveStep_realizes_child terminal H good hs vr
          exact ⟨c,List.mem_append_left _ hc,cr⟩
        · exact ⟨v,List.mem_append_right _ hss,vr⟩

def boundaryPrime (i : ℕ) : ℕ :=
  let row := i / 32
  let word : ℕ := (if row < 5 then (if row < 2 then (if row < 1 then 0x1e7000005cf9000002e7f000003bff000002c0f00000047f000000f7f00000467f000004fff00003ffdf000003ffd000000bf500000004700000003d0000008f90000005fb0000009fd0000004ff00000079f0000000b300000005900000016700000004f0000000ef00001ffff00000007f0000001df0000000bf00007ffff0000017ff00000017f000001fff else 0x5ffb00002ffe70000016c300000160700003dfff0000013ff00000022d00001efdf00001d5ff000003a1f00000003b00000002f00000f7ff0000022250000002e700000444b0000017e9000000b6f0000bbfff0000233ff000013fff000000277000003cf70000005f300000009d000001df9000001d9f0000ffffd0000004490000002cf00000277f0000bffff) else (if row < 3 then 0x11900002f95f0000079ff000017e870000efcff000079edf003fffdff0000002f9000011d83000023dcb000079fff000005b0f000003bd707fffffff0000fff7f0001efdff00013ffff00003bff30000bf47f000009fdf00005ffb70000017cb0000467ff000002fd100001607f00000b03f0000013f90003fffdf0000023b1000001ec100000116f000000b1b else (if row < 4 then 0x3a1b907fffe7ff0001dff9f0001ffefd000017eff0000027af00000008900000177700004760f0000072cb0000003df000005fa1000009fc700000260b000009aff00003bfff001fffef700000089f0000005bf00000016f0000000e50000002ef0000005cf00003cf7f000ffffdf0002ffff900005b7ff0000173ff000027feb000119fff00007ffbd000000233 else 0x173e30000467ef000077fa50000743870000f7e7f00000f7e7000001efd0000001c90009fc7ff000016fff000044d1f000009ebf00000721900000044f00000039700000139f000023b1b00001d9ff0000003b300005fa1f0000b6e7f000bf47ff01fffeff70000077d5000047c5f000003cdf0000023e30001dd7ff0000775ff000055559001ffe7ff0000b9f17))) else (if row < 7 then (if row < 6 then 0x3ad00007bffd00004761d000023b0f000277fff000008ec700002f9ff005fa1fff0efcfffff0723a22ff05b1c5b7f02fffe7f30088aa893005b73fff0047bafff000b6e4e30009fdfff00023dd7f004fe3ff70023e1cff0017ebdff00000bf5f0000077ad000002ce1000000eef0002cc3ff0001dffff0000aaab30000392ff0bbf72fff09ff680170000077f9 else 0x7bffdf0002efdcb0000bff5f000077f9f0000444b300003bfcf00002225f005cf8b7f0013ff5af000757fff00009fff700008cffb0f7ef7fff07ffbc001000467ffb04ffd7aff04d7afd2f03fffdedf027ffeb4b000f7eff70000581ff00004ffc300003a1c300016c1cb0000b9edf00002e7b7000b7dfff00ed7b43f002dfe7eb000b7ffa300002e921000000eb7) else (if row < 8 then 0x17e87f00003bea900000b6ef000777a150000bf43d00003bf39000013fbd0f3dfffff0e47445ff0bf47ffff03bba8b7f016dcffff013fbf60101115512700f3dffff00eeea2df0077e2611003cf52450002db939008f873fb00008f8730000047c300000982f0000016d300007777f0beffdc2f0009ffff70005fffed0003bffe1119f14fff003dffef7000f7ffbd else (if row < 9 then 0x2e6ff00000eb3f000002e6f000001169000000b9b00004760bffff7ffffbe5760d415c3221d41017fff3ff017ff3e7f00b9ff3ff00767cfff0013bf607000277ec100013bf61000f7f45f0007bffc100011fbff00004c87f00001398700001321f0001631e70000be7ff00001cab300001631f00000ecbf0000b6fe700005b7f300003bedf02dbfffff01e7ffa47 else 0x23330000009c7000000755000000139))))
  (word >>> ((i % 32) * 36)) % 68719476736

def boundaryCharge (p : ℕ) : ℕ :=
  if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0
def boundaryLevel (s : AdaptiveState) : ℕ → ℕ → List AdaptiveState × ℕ
  | 0,code => ([],code)
  | fuel+1,code =>
    let x := code%1024
    let p := boundaryPrime (x/2)
    let y := adaptiveChild s (p,boundaryCharge p,1)
    if x%2=1 then ([y],code/1024) else
      let (rest,tail) := boundaryLevel s fuel (code/1024)
      (y::rest,tail)
def unpackBoundary : ℕ → ℕ → List AdaptiveState → List AdaptiveState
  | 0,_,todo => todo
  | _+1,_,[] => []
  | fuel+1,code,s::ss =>
    if code=0 then s::ss else
      let (layer,tail) := boundaryLevel s 32 code
      unpackBoundary fuel tail (layer++ss)

namespace Second
def ban : List ℕ := [3,7,11,17,67,83,331,661]
def keepPrime (p : ℕ) : Bool := ban.all (fun q => decide (q ≠ p))
theorem keepPrime_mem {T : Finset ℕ} (H : Hyp T) {p : ℕ} (hp : p∈T) : keepPrime p=true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  rintro rfl
  exact Finset.disjoint_left.mp H.dis hp (by simpa [ban] using hq)

namespace Anchor23
private def root : AdaptiveState := ⟨[5,23],1,144,115,23⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 := unpackBoundary 64 0x18961cdf6148801cc201d2a0b12b0b00e15d284982e0a8a63d02f298f4000dd140da07124488b00280202c0236010358083c80c [root]
private def stack2 := unpackBoundary 64 0xf3d80f3d92c03cf64b05615d284982e0a82f298f4000dd140da07124488b00280202c0236010358083c80c [root]
private def stack3 := unpackBoundary 64 0x18b4b80701cc201c2c0b40e004012508a2541e07c5007cdc140da374503681c02c0236010358083c80c [root]
private def stack4 := unpackBoundary 64 0x10045e0a4214c5310080b008d8040d6 [root]
private def stack5 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 90 0x210040200c4218001088200800008c4538001000221940000400000030002008840080010884000820008400000010022188c00044009d48 stack0 = some stack1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked1 : replayChunk keepPrime 90 0x43000210040110c0100440000011002311c01004200840008440084420002108823100200040008860084210040110020080010800120c00 stack1 = some stack2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked2 : replayChunk keepPrime 90 0x4630884208c4220021084010040000401080210040110800104630880108440004430040000000084210002110020080011000100021 stack2 = some stack3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked3 : replayChunk keepPrime 90 0x2208422000000840108841100211800008421088211040008841000001000008420084200800108020004010840100021080001000110c62 stack3 = some stack4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked4 : replayChunk keepPrime 14 0x220040000421 stack4 = some stack5 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart2 23)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart2 23= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  have h2 := advance checked1 h1
  have h3 := advance checked2 h2
  have h4 := advance checked3 h3
  have h5 := advance checked4 h4
  simpa [P,stack5] using h5
end Anchor23

namespace Anchor31
private def root : AdaptiveState := ⟨[5,31],2,192,155,31⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 := unpackBoundary 64 0x225911213616937168061045a638062489c01c922718c1600e03c6e238564d08c0b83d0b8300e036001320c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack2 := unpackBoundary 64 0x16cc51005a0193a4e09665994248e064859038701b88e1588c0f02e0c02a0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack3 := unpackBoundary 64 0x284a12789f1205a16c0631440168064e93825859038701b88e1588c0f02e0c02a0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack4 := unpackBoundary 64 0x6859e6719a37d99224893e0a02849e288a30193c4f42c3180e1640e1c06e238562303c0b8300f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack5 := unpackBoundary 64 0x24c2c2707c1600e1c059038701b88e1588c0f02e0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack6 := unpackBoundary 64 0x69ca5294fc691a33ecc43ecc4120a31005a018072482c2707c1600e24c2c2707c1600e1c059038701b88e1588c0f02e0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack7 := unpackBoundary 64 0xa16a4060b0072482c2707c160930b09c1f05803859038701b88e1588c0f02e0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack8 := unpackBoundary 64 0xa1120fb12040314481005a1045a0185b018c201c920b0930b09c1f05803859038701b88e1588c0f02e0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack9 := unpackBoundary 64 0x5b6ac060b0070b00e3fcc60386e4f8561640e1c06e238562303c0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack10 := unpackBoundary 64 0x1b12c9af6b09f1209f1205a4005b40006404060b0070b0c6038ff3180e1b93e1640e1c06e238562303c0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack11 := unpackBoundary 64 0x3fcc61640e1c06e238562303c0f42e0c0380d8000c4600e06c0e836190000107a1e0740c80b00814040080600c05812098241a868 [root]
private def stack12 := unpackBoundary 64 0x1c076e09625db66d00e6cc0e32066500a819d402a0301802a0c4600e86400031180381b03a0d864000041e8781d00b00814040080600c05812098241a868 [root]
private def stack13 := unpackBoundary 64 0x1c55114251542291c3409c06fdbd121bb1680616c061d8671f8673887e2a02e38c7e2a02e0a8a90b8000c4600e06c0e836190000100b00814040080600c05812098241a868 [root]
private def stack14 := unpackBoundary 64 0xf1bc56198673887e38c7e2a02e0a8a90b8000c4600e06c0e836190000100b00814040080600c05812098241a868 [root]
private def stack15 := unpackBoundary 64 0x41520062a90632904380072a90632904381460381d0d0461103e02802050100200b00814040080600c0581209824 [root]
private def stack16 := unpackBoundary 64 0x1cd291cb724887194c52908278cd5314a4209e121092784001841520062a8072a90632904381460381d0d0461103e02802050100200b00814040080600c0581209824 [root]
private def stack17 := unpackBoundary 64 0x701cb47380f1fc7f14801010010114e0154e1701a07434118440f80a008140400b00814040080600c0581209824 [root]
private def stack18 := unpackBoundary 64 0x701d0e03c567482f430e4428a7540e4000047407408823068200703e07434118440f80a0080b00814040080600c0581209824 [root]
private def stack19 := unpackBoundary 64 0x54d531f87f0a82b4302f0a90c298a73900029d503900001023068200703e07434118440f80a0080b00814040080600c0581209824 [root]
private def stack20 := unpackBoundary 64 0x1137655b2c95b2c95856556339573392e105d6018072d00e03d5439d107505214c000108a0044c01028078050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack21 := unpackBoundary 64 0x7f14853000040044c01028078050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack22 := unpackBoundary 64 0xcf33d1445560455605795f331da574a22d840268062dc40268062d0990a85214c90000011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack23 := unpackBoundary 64 0x3e4492895d120a22d8b71009a018990a85214c90000011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack24 := unpackBoundary 64 0x5bdf15b9ee7b0a45b16a2956c5a9ea5a1127a5e6791e278166591622c96777964588b27710226d16018963400e2642a14c90000011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack25 := unpackBoundary 64 0x2dc40268062589b45806258d02642a14c90000011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack26 := unpackBoundary 64 0xb71009b458062642a14c90000011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack27 := unpackBoundary 64 0x417dc072d0072d1187d4ac038b87c80f2e098264e814853240011300417801130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack28 := unpackBoundary 64 0x72d02c2647e0a85214c000044c01001130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack29 := unpackBoundary 64 0x7e48801cd0038991f82a14c000044c01001130040a0050a05c0781a07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack30 := unpackBoundary 64 0x1557e8e70a8010048a0148a0a05c014281701e07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack31 := unpackBoundary 64 0x3f56980912805705c4b2224cc7f8481040601caa460ca7f0ac038ad038b8398bb4409000404178010105e2280522828014281701e07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack32 := unpackBoundary 64 0xab3280f2b40e2e0bb4409000404178010105e2280522828014281701e07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack33 := unpackBoundary 64 0x4910406104062a8ad038b82e8e82ece80a82b24001004041780522828014281701e07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack34 := unpackBoundary 64 0x1240782406258072591881a042b00e2b40e2e0ba2ece80a82b24001004041780522828014281701e07c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack35 := unpackBoundary 64 0x4d0105e0142807c220682008c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack36 := unpackBoundary 64 0x4901c074390f340d1038e70a82b1490a42c000048a07c1f0881f0881a08c1a0801c07434118440f80a0080b00814040080600c0581209824 [root]
private def stack37 := unpackBoundary 64 0x84c40840071d97203a0e3220c19a0a00484128042083220050348343a91a18c541c8020204e0300b00814040080600c05812 [root]
private def stack38 := unpackBoundary 64 0x1dc071d97200484128042083220050348343a91a18c541c8020204e0300b00814040080600c05812 [root]
private def stack39 := unpackBoundary 64 0x21f8708886c0601c7603a191d80e85a151982a10c00004841280420832200503483418c541c8020204e0300b00814040080600c05812 [root]
private def stack40 := unpackBoundary 64 0x430044a010012104a010820c880140d218c541c8020204e0300b00814040080600c05812 [root]
private def stack41 := unpackBoundary 64 0x3c0f471340f442218004c8432180012804250320048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack42 := unpackBoundary 64 0x37e25226235dca0880070b11e0b51e0380f1c11c5d03d10886000432180012804250320048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack43 := unpackBoundary 64 0x5dca101c07308070b02d4780f1c11c5d03d10886000432180012804250320048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack44 := unpackBoundary 64 0x8ce318b8a5294fc8b62a8a226224cc3e048124a21040601cee0b07c2f0ef0b07c2f00e1dc7c2f00e320ae198af198ec0a83a1083b1080010c860004a010940048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack45 := unpackBoundary 64 0xcd1040601cc201cee0b0ef0b07c2f00e1dc7c2f00e320ae198af198ec0a83a1083b1080010c860004a010940048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack46 := unpackBoundary 64 0x701e340b0760b476038771f0bc038c82b8af198ec0a83a1083b1080010c860004a010940048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack47 := unpackBoundary 64 0x2bc663b02a0e83b1080010c860004a010940048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack48 := unpackBoundary 64 0xdf408cf2200701d7c01d7c5e97b1d8775e179038670a82b1082b0e84221843218000048412804208322005018c541c8020204e0300b00814040080600c05812 [root]
private def stack49 := unpackBoundary 64 0x2d8fc0f8f23b001218e1808d97e0cd80348343a97e1886315072008081380b00814040080600c05812 [root]
private def stack50 := unpackBoundary 64 0x43000010c833080eb468621500218c541c8020200b00814040080600c05812 [root]
private def stack51 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 90 0x2418002020c000021104010840008843400200002110800000200042218421104220000100400084221084000421104640042008920081ed stack0 = some stack1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked1 : replayChunk keepPrime 90 0x110001105a0080020800100463600000042008020000021100108020004010042108000004010040100422004a000421104000800108020 stack1 = some stack2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked2 : replayChunk keepPrime 90 0x20008631002100021080200042200021000430000110403000020042100421080001800210c0121460004000840108c60004221000100840 stack2 = some stack3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked3 : replayChunk keepPrime 90 0x810840418000080200884211001004000884200021100211802109800004000000018021000020002110cc00842100421000010800000442 stack3 = some stack4 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked4 : replayChunk keepPrime 90 0xe00800100420080021044300021100200002200000004420844008021084000842008020080220884318c600802108400080400002008801 stack4 = some stack5 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked5 : replayChunk keepPrime 90 0x20004421844000001100010882110001004000884200021004211002010c6008022000223002000420084000840100023190c008000108c7 stack5 = some stack6 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked6 : replayChunk keepPrime 90 0x23300011002000022000200040110c400044400400100221002100421004200044000c401802008020084220042110001000211042000420 stack6 = some stack7 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked7 : replayChunk keepPrime 90 0x4320c01004211100108420004200800108422104400082100422188010840000021084421000100400004411084008021004200044120c01 stack7 = some stack8 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked8 : replayChunk keepPrime 90 0x108420004400848300020080030002100001290860000100460004410000100421088400044008000000221800100020080010042200021 stack8 = some stack9 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked9 : replayChunk keepPrime 90 0x4211000084200042208400084011088400001190010004008845000200842200401004210002008420084021080100420080410804210c60 stack9 = some stack10 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked10 : replayChunk keepPrime 90 0x108001104030000008842000010880100401000211000108020000210884218c00084000840000402100010046300000008220042310000 stack10 = some stack11 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked11 : replayChunk keepPrime 90 0x20004a4000200802100c0000442200280040000422004010002310d000044008440008e00040100000008000084008400080001084008400 stack11 = some stack12 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked12 : replayChunk keepPrime 90 0x600040320c22010600004208ca51800008001000020082108443004240040108443004200000000020080210002000420004211000000020 stack12 = some stack13 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked13 : replayChunk keepPrime 90 0x100460004211100000400080010000010422100010842000021004010004210c43200200840008864010400800100440004000040000020 stack13 = some stack14 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked14 : replayChunk keepPrime 90 0x9004000856a00001104210002100c220042108c000000000000000000040500400084000042250001000020042008001104211002000020 stack14 = some stack15 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked15 : replayChunk keepPrime 90 0x10802011027000400004211c800002008421100010044208c0108c000840008400084200044318000004400840100400108421886018020 stack15 = some stack16 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked16 : replayChunk keepPrime 90 0x1088610802010c43004a00040008800088000840000000000002000008442004c0000200000100022000001800100400004030842200002 stack16 = some stack17 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked17 : replayChunk keepPrime 90 0x221802100001000210002108443004800842000403110a800001084423002008400004410884110400084010802008420080010884000020 stack17 = some stack18 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked18 : replayChunk keepPrime 90 0x221080108001000200040110862108a300401088200800010840004200044000022084431002100001104010044310460004200002108001 stack18 = some stack19 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked19 : replayChunk keepPrime 90 0x21100210042220c600042000801000030880118c83004011000000401088012080009064214a40000000001000c000001000011080100001 stack19 = some stack20 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked20 : replayChunk keepPrime 90 0x1000010880000021104400000208463188000084008c6008401080010800000001108220880118c01004001040008420000400000108020 stack20 = some stack21 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked21 : replayChunk keepPrime 90 0x2210c00004211002300421298000044111860004000002200421188452000008420004200840000021004010906218c01000000044200462 stack21 = some stack22 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked22 : replayChunk keepPrime 90 0x22000220000200c40000400042008400110000004229800000010046300421000211040000041000200080218c0000880000400004008001 stack22 = some stack23 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked23 : replayChunk keepPrime 90 0x108000890008002424010002110020084240042100422120c00000108440004000002008c0000040000221040000021100001088520001 stack23 = some stack24 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked24 : replayChunk keepPrime 90 0xa000000000000180000421108000000200022000020002110002100200802008001004230000000403000010002000440004211008500420 stack24 = some stack25 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked25 : replayChunk keepPrime 90 0x8801200010882000000180000800100400080000842210c80000200842100401088430002208020004010002000420004430108211c01 stack25 = some stack26 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked26 : replayChunk keepPrime 90 0x200800008401080210042210c621000000441088a5000210040010c00080200842008021108010804318c8300002000200842008c4300000 stack26 = some stack27 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked27 : replayChunk keepPrime 90 0x641000108001104000802100420080010844000401000210844110c010800008842200010800110001008010842320020004410000108840 stack27 = some stack28 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked28 : replayChunk keepPrime 90 0x100001080200800120024180010800110001004010040218c60000210844219060080210040008842100210800010020100210044410021 stack28 = some stack29 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked29 : replayChunk keepPrime 90 0x42210c4100022000011080110823200010042100420080220802108001088000042110000004400080110c0101060000211040008402 stack29 = some stack30 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked30 : replayChunk keepPrime 90 0x10800110c000888200003190010800008002080010802000442184630042500022400000002010000084411100101401008c31900008001 stack30 = some stack31 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked31 : replayChunk keepPrime 90 0x4100020084000044208800084220002100021100221800000442004600802008400000211000108000008420000200460094010940100000 stack31 = some stack32 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked32 : replayChunk keepPrime 90 0x100462004000044008461100210002108802314620000110021000211044008c000844108c40000010840108c6008001088400802000400 stack32 = some stack33 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked33 : replayChunk keepPrime 90 0x2100020000200800100002100230002108801084800042108445000222802000442000211004038000004010040128020080c80000018001 stack33 = some stack34 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked34 : replayChunk keepPrime 90 0x6000021000200002210801000200842118862104410040008422000010882000040004001882000040008200002008801080210040000060 stack34 = some stack35 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked35 : replayChunk keepPrime 90 0x21108400802008001108400040108420084010802100020008421006208800084200840200041080201908318c4208800004000802108423 stack35 = some stack36 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked36 : replayChunk keepPrime 90 0x8013152c38000088400000000021084040042000400008000000110000084211086220020084000044200420080010800100400 stack36 = some stack37 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked37 : replayChunk keepPrime 90 0x20000000000500000080200140000000008000844008021084c4200023000100000008410044318001100010084000000000020042428000 stack37 = some stack38 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked38 : replayChunk keepPrime 90 0x6218000008400006300000100231186018020080200802008801004010080000420080011080008421004600944200001109200002110021 stack38 = some stack39 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked39 : replayChunk keepPrime 90 0x20004420002108822000431002000400004420884218860000200042008020080010084218001004211000000422000210800200405 stack39 = some stack40 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked40 : replayChunk keepPrime 90 0x882200421004200042108020084210002218c41110000800110c000040000400004421800100002114800000008c01080a83802100420 stack40 = some stack41 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked41 : replayChunk keepPrime 90 0x210802200001000211108300401084010080000c2208800004220806000021100210842000021108010880100042110840002100ca000401 stack41 = some stack42 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked42 : replayChunk keepPrime 90 0x20004210884110800088010040000400088411084200400080010802310421080200004000401100000802218c6200400088441080000440 stack42 = some stack43 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked43 : replayChunk keepPrime 90 0x22080000802108840180010840310c84004600000110c650004131cc00000108023114000042200021088400840008400084220042008020 stack43 = some stack44 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked44 : replayChunk keepPrime 90 0x8021004001042000801004420040008844200021880300421080210042008020000000844008020008420040100042110010900000000 stack44 = some stack45 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked45 : replayChunk keepPrime 90 0x1084200802100400084420040010023108400842200401004010002210820108410006420c0008021100000042200460080210840008800 stack45 = some stack46 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked46 : replayChunk keepPrime 90 0x108001008010002008442000200800100022188010846400420084000042108842100210042008001100010002110c62000200040100860 stack46 = some stack47 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked47 : replayChunk keepPrime 90 0x2082218840004011000110c621100108020080000800000822100210846300420000010844210862000200000000401080010046009801 stack47 = some stack48 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked48 : replayChunk keepPrime 90 0x2008400004210884210845005000002000401180010042008401004210800108864000011080000400080220000108401080200040100001 stack48 = some stack49 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked49 : replayChunk keepPrime 90 0x10002210c000802110002184601940000021000010002200020080210886318000080210042000022108221880100400004201800110400 stack49 = some stack50 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked50 : replayChunk keepPrime 82 0x10000000000000001400008000000008040381600042110400080000000220001000001002118021004200802000442 stack50 = some stack51 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart2 31)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart2 31= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  have h2 := advance checked1 h1
  have h3 := advance checked2 h2
  have h4 := advance checked3 h3
  have h5 := advance checked4 h4
  have h6 := advance checked5 h5
  have h7 := advance checked6 h6
  have h8 := advance checked7 h7
  have h9 := advance checked8 h8
  have h10 := advance checked9 h9
  have h11 := advance checked10 h10
  have h12 := advance checked11 h11
  have h13 := advance checked12 h12
  have h14 := advance checked13 h13
  have h15 := advance checked14 h14
  have h16 := advance checked15 h15
  have h17 := advance checked16 h16
  have h18 := advance checked17 h17
  have h19 := advance checked18 h18
  have h20 := advance checked19 h19
  have h21 := advance checked20 h20
  have h22 := advance checked21 h21
  have h23 := advance checked22 h22
  have h24 := advance checked23 h23
  have h25 := advance checked24 h24
  have h26 := advance checked25 h25
  have h27 := advance checked26 h26
  have h28 := advance checked27 h27
  have h29 := advance checked28 h28
  have h30 := advance checked29 h29
  have h31 := advance checked30 h30
  have h32 := advance checked31 h31
  have h33 := advance checked32 h32
  have h34 := advance checked33 h33
  have h35 := advance checked34 h34
  have h36 := advance checked35 h35
  have h37 := advance checked36 h36
  have h38 := advance checked37 h37
  have h39 := advance checked38 h38
  have h40 := advance checked39 h39
  have h41 := advance checked40 h40
  have h42 := advance checked41 h41
  have h43 := advance checked42 h42
  have h44 := advance checked43 h43
  have h45 := advance checked44 h44
  have h46 := advance checked45 h45
  have h47 := advance checked46 h46
  have h48 := advance checked47 h47
  have h49 := advance checked48 h48
  have h50 := advance checked49 h49
  have h51 := advance checked50 h50
  simpa [P,stack51] using h51
end Anchor31

namespace Anchor47
private def root : AdaptiveState := ⟨[5,47],1,288,235,47⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 := unpackBoundary 64 0x101247000043c0053c24490c502c0d42c4d43000290055300022f808138bf0204e0300903012 [root]
private def stack2 := unpackBoundary 64 0x124492889a26c0601c2c6082d6080e244000045e0045e3c1203c5200a021354b1350c000855300022f808138bf0204e0300903012 [root]
private def stack3 := unpackBoundary 64 0x2c4d430055300022f808138bf0204e0300903012 [root]
private def stack4 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 90 0x4400000084420802108022180210802008ca008420084010040210ca0084000040000422004010004100001104400842218863104e620024 stack0 = some stack1 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked1 : replayChunk keepPrime 90 0x884300c6310021000210084208c830840008021000210000110001088200840110020080000000308c220000210800004010004318c22 stack1 = some stack2 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked2 : replayChunk keepPrime 90 0x840000400080200042000042108431082008001088010842110801000010844200420000211080100022000010800110c420000108420 stack2 = some stack3 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem checked3 : replayChunk keepPrime 25 0x30000008001200000002000040 stack3 = some stack4 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart2 47)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart2 47= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  have h2 := advance checked1 h1
  have h3 := advance checked2 h2
  have h4 := advance checked3 h3
  simpa [P,stack4] using h4
end Anchor47

namespace Anchor71
private def root : AdaptiveState := ⟨[5,71],0,432,355,71⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 6 0x8422 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart2 71)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart2 71= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor71

namespace Anchor127
private def root : AdaptiveState := ⟨[5,127],2,768,635,127⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 1 0x0 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart2 127)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart2 127= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor127
theorem anchor_elim {d m v c : ℕ} {S : Finset ℕ} (dlo : 163≤d)
    (prof : (m,v,c) ∈ ({(23,10,1035),(31,12,4185),(47,11,2115),(71,10,1065),(127,14,17145)} :
      Finset (ℕ × ℕ × ℕ)))
    (pr : ∀r∈S,r.Prime ∧ m < r ∧ 2^v*(r+1)<c*r ∧ r∉({5,7,11,17,67,83,331,661}:Finset ℕ))
    (b : (∑r∈S,(r+1).factorization 3)+(m+1).factorization 3≤2)
    (bal : (2^d+1)*(∏r∈S,(r+1))=2^(d-v)*c*(∏r∈S,r)) : False := by
  have mn : m.Prime ∧ 5 < m ∧ ¬5∣m+1 ∧ m∉({3,7,11,17,67,83,331,661}:Finset ℕ) ∧
      6≤v ∧ v≤163 ∧ c*6*(m+1)=2^(v-6)*81*5*m := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at prof
    rcases prof with h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> decide
  let T : Finset ℕ := insert 5 (insert m S)
  have lg := fun r hr => (pr r hr).2.1
  have tpr : ∀r∈T,r.Prime ∧ 3<r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · decide
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ⟨mn.1,by have := mn.2.1; omega⟩
    exact ⟨(pr r hr).1,by have := lg r hr; have := mn.2.1; omega⟩
  have dis : Disjoint T ({3,7,11,17,67,83,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro r hr banned
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact (by decide : 5∉({3,7,11,17,67,83,331,661}:Finset ℕ)) banned
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact mn.2.2.2.1 banned
    · have g := lg r hr
      have x := mn.2.1
      have hb := (pr r hr).2.2.2
      simp only [Finset.mem_insert,Finset.mem_singleton] at banned hb
      rcases banned with h|h <;> first | omega | exact hb (Or.inr h)
  have full := anchor_balance dlo mn.2.2.2.2.1 (mn.2.2.2.2.2.1.trans dlo) mn.2.1 lg mn.2.2.2.2.2.2 bal
  have h : Hyp T := anchor_hyp dlo tpr dis full
  have ini := anchor_root mn.2.1 lg b
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at prof
  rcases prof with h1|h1|h1|h1|h1 <;> obtain ⟨rfl,rfl,rfl⟩ := h1
  · exact Anchor23.excludes h ini
  · exact Anchor31.excludes h ini
  · exact Anchor47.excludes h ini
  · exact Anchor71.excludes h ini
  · exact Anchor127.excludes h ini


end Second
namespace First
def anchorStart (m : ℕ) : AdaptiveState :=
  ⟨[m],2-(m+1).factorization 3,6*(m+1),5*m,m⟩

private theorem anchor_root {m : ℕ} {S : Finset ℕ} (m5 : 5 < m) (lg : ∀r∈S,m < r)
    (spent : 5∣m+1) (b : (∑r∈S,(r+1).factorization 3)+(m+1).factorization 3≤2) :
    AdaptiveReal (insert 5 (insert m S)) (anchorStart m) := by
  let T := insert 5 (insert m S)
  have lo : T.filter (fun q => q ≤ m) = {5,m} := by
    ext q
    simp only [T,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|h),le⟩ <;> first | simp | (have := lg _ h; omega)
    · rintro (rfl|rfl) <;> simp_all <;> omega
  have hi : T.filter (fun q => m < q)=S := by
    ext q
    simp only [T,Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨(rfl|rfl|h),gt⟩ <;> first | omega | exact h
    · intro h; exact ⟨Or.inr (Or.inr h),lg q h⟩
  change 1 ≤ m ∧ Valid T [m] (2-(m+1).factorization 3) (6*(m+1)) (5*m) m
  refine ⟨by omega,?_,?_,?_⟩
  · intro c hc le free
    have mem : c∈({5,m}:Finset ℕ) := lo ▸ (Finset.mem_filter.mpr ⟨hc,le⟩ : c∈T.filter (fun q => q ≤ m))
    rcases Finset.mem_insert.mp mem with rfl|e
    · exact False.elim (free m (by simp [T]) (by omega) spent)
    · simp_all
  · rw [hi];omega
  · rw [lo,Finset.prod_pair (show 5 ≠ m by omega)]
    push_cast
    field_simp
    <;> ring

def ban : List ℕ := [3,7,11,17,67,83,331,661]
def keepPrime (p : ℕ) : Bool := ban.all (fun q => decide (q ≠ p))
theorem keepPrime_mem {T : Finset ℕ} (H : Hyp T) {p : ℕ} (hp : p∈T) : keepPrime p=true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  rintro rfl
  exact Finset.disjoint_left.mp H.dis hp (by simpa [ban] using hq)

namespace Anchor19
private def root : AdaptiveState := ⟨[19],2,120,95,19⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 81 0x8440008000000210c000002110020080000042010c0118882080000880100001004011044008c01000031100109066 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart 19)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart 19= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor19

namespace Anchor29
private def root : AdaptiveState := ⟨[29],1,180,145,29⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 8 0x83 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart 29)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart 29= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor29

namespace Anchor59
private def root : AdaptiveState := ⟨[59],1,360,295,59⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 2 0x1 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart 59)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart 59= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor59

namespace Anchor79
private def root : AdaptiveState := ⟨[79],2,480,395,79⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 4 0x421 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart 79)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart 79= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor79

namespace Anchor89
private def root : AdaptiveState := ⟨[89],0,540,445,89⟩
private def stack0 := unpackBoundary 64 0x0 [root]
private def stack1 : List AdaptiveState := []
set_option maxRecDepth 10000 in
private theorem checked0 : replayChunk keepPrime 1 0x0 stack0 = some stack1 := by decide +kernel
theorem excludes {T : Finset ℕ} (H : Hyp T) (initial : AdaptiveReal T (anchorStart 89)) : False := by
  let P (todo : List AdaptiveState) := ∃ s ∈ todo, AdaptiveReal T s
  have advance {steps tags : ℕ} {a b : List AdaptiveState}
      (ok : replayChunk keepPrime steps tags a = some b) (alive : P a) : P b :=
    replayChunk_sound (@terminal_exclusion) H (fun _ hp => keepPrime_mem H hp) ok alive
  have ini : anchorStart 89= root := by decide +kernel
  have h0 : P stack0 := ⟨_, List.mem_cons_self, ini ▸ initial⟩
  have h1 := advance checked0 h0
  simpa [P,stack1] using h1
end Anchor89

theorem anchor_elim {d m v c : ℕ} {S : Finset ℕ} (dlo : 163≤d)
    (prof : (m,v,c) ∈ ({(19,9,513),(29,8,261),(59,9,531),(79,11,2133),(89,8,267)} :
      Finset (ℕ × ℕ × ℕ)))
    (pr : ∀r∈S,r.Prime ∧ m < r ∧ 2^v*(r+1)<c*r ∧ r∉({5,7,11,17,67,83,331,661}:Finset ℕ))
    (b : (∑r∈S,(r+1).factorization 3)+(m+1).factorization 3≤2)
    (bal : (2^d+1)*(∏r∈S,(r+1))=2^(d-v)*c*(∏r∈S,r)) : False := by
  have mn : m.Prime ∧ 5 < m ∧ 5∣m+1 ∧ m∉({3,7,11,17,67,83,331,661}:Finset ℕ) ∧
      6≤v ∧ v≤163 ∧ c*6*(m+1)=2^(v-6)*81*5*m := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at prof
    rcases prof with h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> decide
  let T : Finset ℕ := insert 5 (insert m S)
  have lg := fun r hr => (pr r hr).2.1
  have tpr : ∀r∈T,r.Prime ∧ 3<r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · decide
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ⟨mn.1,by have := mn.2.1; omega⟩
    exact ⟨(pr r hr).1,by have := lg r hr; have := mn.2.1; omega⟩
  have dis : Disjoint T ({3,7,11,17,67,83,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro r hr banned
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact (by decide : 5∉({3,7,11,17,67,83,331,661}:Finset ℕ)) banned
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact mn.2.2.2.1 banned
    · have g := lg r hr
      have x := mn.2.1
      have hb := (pr r hr).2.2.2
      simp only [Finset.mem_insert,Finset.mem_singleton] at banned hb
      rcases banned with h|h <;> first | omega | exact hb (Or.inr h)
  have full := anchor_balance dlo mn.2.2.2.2.1 (mn.2.2.2.2.2.1.trans dlo) mn.2.1 lg mn.2.2.2.2.2.2 bal
  have h : Hyp T := anchor_hyp dlo tpr dis full
  have ini := anchor_root mn.2.1 lg mn.2.2.1 b
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at prof
  rcases prof with h1|h1|h1|h1|h1 <;> obtain ⟨rfl,rfl,rfl⟩ := h1
  · exact Anchor19.excludes h ini
  · exact Anchor29.excludes h ini
  · exact Anchor59.excludes h ini
  · exact Anchor79.excludes h ini
  · exact Anchor89.excludes h ini


end First
end FiveAnchor

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1.H1 := by
  apply FiveAnchorPartition.main
  · refine ⟨163, ?_⟩
    intro d m v c hd _ _ prof S pr _ _ budget bal
    exact False.elim (FiveAnchor.First.anchor_elim hd prof pr budget bal)
  · refine ⟨163, ?_⟩
    intro d m v c hd _ _ prof S pr _ _ budget bal
    exact False.elim (FiveAnchor.Second.anchor_elim hd prof pr budget bal)
