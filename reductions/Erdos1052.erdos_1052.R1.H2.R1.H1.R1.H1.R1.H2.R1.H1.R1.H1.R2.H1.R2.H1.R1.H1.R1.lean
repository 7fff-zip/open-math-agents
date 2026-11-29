import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1

/-! A reciprocal bound and exact balances after removing the least prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1_H1_R1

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

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1_H1_R1
