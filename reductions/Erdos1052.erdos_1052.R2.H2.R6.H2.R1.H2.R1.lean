import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1

/-! For a fixed core, bound the number of prime chains by counting leaves and
single-child vertices that do not continue a chain. The balance equation
then gives an exponent bound from the gap between products of boundedly
many chain contributions and their limiting ratio. -/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1

-- The gap and chain decomposition below follow the bounded-chains reduction
-- by yuka30240 and its adaptation in the exponent-five branch.
open Filter

/-- Bounded products from a family that is finite above every threshold greater than one
have a uniform gap below any given rational value. -/
private lemma family_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1 < c → ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W)
    (k : ℕ) (r : ℚ) :
    ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k → (∀ x ∈ T, V x ∧ 1 ≤ x) →
      T.prod < r → T.prod ≤ b := by
  classical
  have prod_bounds (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≤ c) :
      1 ≤ T.prod ∧ T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨hl,hu⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hl,
        mul_le_mul ha.2 hu (by linarith) (by linarith [ha.1,ha.2])⟩
  have prod_one (T : Multiset ℚ) (h : ∀ x ∈ T, 1 ≤ x) : 1 ≤ T.prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  induction k generalizing r with
  | zero =>
    refine ⟨if 1 < r then 1 else r-1, by split <;> linarith, ?_⟩
    intro T h _ hp
    have := Multiset.card_eq_zero.mp (by omega : T.card = 0)
    subst T
    simpa using (show (1:ℚ) ≤ (if 1 < r then 1 else r-1) by simp_all)
  | succ k ih =>
    by_cases hr : 1 < r
    · have hlim : Tendsto (fun m : ℕ => (1 + (m : ℚ)⁻¹)^(k+1)) atTop (nhds (1:ℚ)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℚ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      let c := 1 + ((max N 1 : ℕ) : ℚ)⁻¹
      have hc : 1 < c := by
        have : (0:ℚ) < ((max N 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr this]
      have hcr : c^(k+1) < r := hN _ (le_max_left _ _)
      obtain ⟨W,hW⟩ := finiteAbove c hc
      choose b hb hbound using fun x : ℚ => ih (r/x)
      let bounds := insert (c^(k+1)) ((W.filter (c ≤ ·)).image (fun x => b x * x))
      have hbase : c^(k+1) ∈ bounds := Finset.mem_insert_self _ _
      have hn : bounds.Nonempty := ⟨_,hbase⟩
      refine ⟨bounds.max' hn, ?_, ?_⟩
      · rcases Finset.mem_insert.mp (bounds.max'_mem hn) with he | he
        · rwa [he]
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
          have hcx := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact (lt_div_iff₀ (by linarith)).mp (hb x)
      · intro T hcard hV hp
        by_cases h : ∃ x ∈ T, c ≤ x
        · obtain ⟨x,hx,hcx⟩ := h
          have hx0 : 0 < x := by linarith
          have ht := Multiset.cons_erase hx
          have he : (T.erase x).prod * x = T.prod := by
            rw [mul_comm, ← Multiset.prod_cons, ht]
          have hlo : (T.erase x).prod < r/x := (lt_div_iff₀ hx0).mpr (he ▸ hp)
          have h' := hbound x (T.erase x) (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) hlo
          have hmem : b x * x ∈ bounds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hW x (hV x hx).1 hcx,hcx⟩))
          exact he ▸ (mul_le_mul_of_nonneg_right h' hx0.le).trans (Finset.le_max' _ _ hmem)
        · have hh := (prod_bounds T c (fun x hx =>
            ⟨(hV x hx).2, le_of_not_ge (fun hcx => h ⟨x,hx,hcx⟩)⟩)).2
          exact (hh.trans (pow_le_pow_right₀ hc.le hcard)).trans (Finset.le_max' _ _ hbase)
    · refine ⟨r-1, by linarith, ?_⟩
      intro T _ hV hp
      have h1 := prod_one T (fun x hx => (hV x hx).2)
      linarith

/-- A chain starting at u and ending after j doublings contributes this telescoping ratio. -/
private lemma block_bounds (u j : ℕ) (hu : 2 ≤ u) :
    let x := (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)
    1 ≤ x ∧ x ≤ 1 + 2/((u:ℚ)-1) := by
  have h : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpow : 1 ≤ (2:ℚ)^j := one_le_pow₀ (by norm_num)
  have hsub : 0 < (u:ℚ)-1 := by linarith
  have hden : 0 < (2:ℚ)^j * ((u:ℚ)-1) + 1 := by positivity
  dsimp only
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden, add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
        le_div_iff₀ (by linarith)]
    ring_nf
    linarith

private lemma block_gap (k : ℕ) (r : ℚ) : ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k →
    (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
      x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)) →
    T.prod < r → T.prod ≤ b := by
  classical
  let V := fun x : ℚ => ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
    x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)
  have finiteAbove (c : ℚ) (hc : 1 < c) : ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + 2/(c-1))
    let I := Finset.range N
    refine ⟨(I ×ˢ I).image (fun v : ℕ × ℕ => (2:ℚ)^v.2 * (v.1+1) /
      ((2:ℚ)^v.2 * ((v.1:ℚ)-1)+1)), ?_⟩
    rintro x ⟨u,j,hu,hj,rfl⟩ hx
    have hb := hx.trans (block_bounds u j hu).2
    have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
    have hprod : (c-1) * ((u:ℚ)-1) ≤ 2 := (le_div_iff₀ (by linarith)).mp (by linarith)
    have hle : (u:ℚ)-1 ≤ 2/(c-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hprod])
    have huN : u < N := by exact_mod_cast (by linarith : (u:ℚ) < N)
    exact Finset.mem_image.mpr ⟨(u,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr huN, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  obtain ⟨b,hb,h⟩ := family_gap V finiteAbove k r
  refine ⟨b,hb,fun T hcard hV => h T hcard (fun x hx => ⟨hV x hx, ?_⟩)⟩
  obtain ⟨u,j,hu,_,rfl⟩ := hV x hx
  exact (block_bounds u j hu).1

/-- The product over a consecutive chain p, 2p-1, 4p-3, ... telescopes. -/
private lemma chain_product (u j : ℕ) (hu : 2 ≤ u) :
    ∏ i ∈ Finset.range (j+1), (1 + (((2^i*(u-1)+1 : ℕ) : ℚ))⁻¹) =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1) := by
  have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < (u:ℚ)-1 := by linarith
  have positive (i : ℕ) : 0 < (2:ℚ)^i * ((u:ℚ)-1) + 1 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
    Nat.cast_ofNat, Nat.cast_one]
  induction j with
  | zero => simp; field_simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(positive j).ne', (positive (j+1)).ne']
    ring

/-- Every finite set of odd primes splits into maximal consecutive chains.
Fermat's little theorem forces the first composite term by index p-1 in a
chain starting at p. -/
private lemma prime_blocks (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ T : Multiset ℚ,
      T.card ≤ (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ∧
      (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
        (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) ∧
      T.prod = ∏ q ∈ P, (1 + (q:ℚ)⁻¹) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      exact ⟨0, by simp, by simp, by simp⟩
    let p := P.min' h
    have hpP : p ∈ P := P.min'_mem h
    obtain ⟨hpp,hp2⟩ := hP p hpP
    have hp : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
    let c (i : ℕ) := 2^i*(p-1)+1
    have hzero : c 0 = p := by dsimp [c]; omega
    have hsucc (i : ℕ) : c (i+1)+1 = 2*c i := by dsimp [c]; rw [pow_succ]; ring
    have hmono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
      have h1 : 1 < c i := by
        dsimp [c]; have := Nat.one_le_two_pow (n := i)
        have h := Nat.le_mul_of_pos_left (p-1) (by omega : 0 < 2^i)
        omega
      have := hsucc i
      omega)
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hpp
      ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2))
    have hmod : c (p-1) ≡ p [MOD p] := by
      simpa [c,Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hfermat.mul_right (p-1)).add_right 1
    have hd : p ∣ c (p-1) := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    have hmiss : c (p-1) ∉ P := by
      intro hx
      have hlt : p < c (p-1) := by simpa only [hzero] using hmono (by omega : 0 < p-1)
      rcases (Nat.dvd_prime (hP _ hx).1).mp hd with h | h <;> omega
    have ex : ∃ i, c i ∉ P := ⟨p-1,hmiss⟩
    let m := Nat.find ex
    have hm : c m ∉ P := Nat.find_spec ex
    have hmpos : 0 < m := by
      by_contra! h0
      exact hm (by simpa [show m=0 by omega,hzero] using hpP)
    let j := m-1
    have hmj : m = j+1 := by dsimp [j]; omega
    have hjp : j ≤ p := by
      have hmle : m ≤ p-1 := Nat.find_min' ex hmiss
      omega
    have hin (i : ℕ) (hi : i < j+1) : c i ∈ P := by
      by_contra hout
      have hmle : m ≤ i := Nat.find_min' ex hout
      omega
    let C := (Finset.range (j+1)).image c
    have hC : C ⊆ P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hin i (Finset.mem_range.mp hi)
    have hpc : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hzero⟩
    let R := P \ C
    have hRP : R ⊂ P := Finset.ssubset_iff_of_subset (show R ⊆ P from Finset.sdiff_subset) |>.mpr
      ⟨p, hpP, fun hx => (Finset.mem_sdiff.mp hx).2 hpc⟩
    obtain ⟨T,hcard,hvalues,hprod⟩ := ih R hRP (fun q hq => hP q (Finset.mem_sdiff.mp hq).1)
    let B := P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpP, by
      intro r hr
      have hle : p ≤ r := Finset.min'_le P r hr
      omega⟩
    have hsub : R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r) ⊆ B.erase p := by
      intro q hq
      obtain ⟨hqR,hnone⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp hqR
      refine Finset.mem_erase.mpr ⟨fun he => hqC (he ▸ hpc), Finset.mem_filter.mpr ⟨hqP, ?_⟩⟩
      intro r hrP hrq
      by_cases hrC : r ∈ C
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrC
        have hi' := Finset.mem_range.mp hi
        have hq' : q = c (i+1) := by have := hsucc i; omega
        by_cases hh : i+1 < j+1
        · exact hqC (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr hh, hq'.symm⟩)
        · exact hm (by simpa only [show m=i+1 by omega, ← hq'] using hqP)
      · exact hnone r (Finset.mem_sdiff.mpr ⟨hrP,hrC⟩) hrq
    let w := (2:ℚ)^j * (p+1) / ((2:ℚ)^j * ((p:ℚ)-1)+1)
    refine ⟨w ::ₘ T, ?_, ?_, ?_⟩
    · have hb := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpB] at hb
      change (w ::ₘ T).card ≤ B.card
      rw [Multiset.card_cons]
      have := Finset.card_pos.mpr ⟨p,hpB⟩
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨p,j,hpp.two_le,hjp,rfl⟩
      · exact hvalues x hx
    · have hpr : ∏ q ∈ C, (1 + (q:ℚ)⁻¹) = w := by
        rw [Finset.prod_image (fun a _ b _ hh => hmono.injective hh)]
        exact chain_product p j hpp.two_le
      rw [Multiset.prod_cons,hprod,← hpr,mul_comm]
      exact Finset.prod_sdiff hC


open Finset

private lemma prime_sq_not_dvd_balance_prod {a c u r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hp : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ¬ r ^ 2 ∣ u * (∏ p ∈ S, (1 + p)) := by
  intro hd
  rw [hbal, show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at hd
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((hr.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_left 2).pow_right (a + 1)
  have hdiv1 : r ^ 2 ∣ c * ∏ p ∈ S, p := hcop2.dvd_of_dvd_mul_left hd
  have hdiv2 : r ^ 2 ∣ ∏ p ∈ S, p := ((hr.coprime_iff_not_dvd.mpr hrc).pow_left 2).dvd_of_dvd_mul_left hdiv1
  have hS0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hpS => (hp p hpS).ne_zero
  have hval : 2 ≤ (∏ p ∈ S, p).factorization r :=
    (hr.pow_dvd_iff_le_factorization hS0).mp hdiv2
  have hprod : (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply]]
    exact Finset.sum_ite_eq' S r _
  rw [hprod] at hval
  split_ifs at hval <;> omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => (S.filter (fun r => r ∣ p+1)).card = 0)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => (S.filter (fun r => r ∣ p+1)).card = 1 ∧
        ∀ r ∈ S, p+1 ≠ 2*r)).card ≤ K

lemma chain_count {S : Finset ℕ}
    (uniq : ∀ r ∈ S, ∀ p ∈ S, ∀ q ∈ S, r ∣ p+1 → r ∣ q+1 → p=q) :
    let C := fun p : ℕ => S.filter (fun r => r ∣ p+1)
    let R := S.filter (fun p => ∀ r ∈ S, p+1 ≠ 2*r)
    R.card ≤ 2 * (S.filter (fun p => (C p).card = 0)).card +
      (S.filter (fun p => (C p).card = 1 ∧ ∀ r ∈ S, p+1 ≠ 2*r)).card := by
  classical
  intro C R
  let Z := S.filter (fun p => (C p).card = 0)
  let U := S.filter (fun p => (C p).card = 1 ∧ ∀ r ∈ S, p+1 ≠ 2*r)
  have dis : (S : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hr'
    exact ne (uniq r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hr').2)
  have sub : S.biUnion C ⊆ S := by
    intro r hr
    obtain ⟨q, _, h⟩ := mem_biUnion.mp hr
    exact (mem_filter.mp h).1
  have edges := card_le_card sub
  rw [card_biUnion dis] at edges
  have point (p : ℕ) (hp : p ∈ S) :
      1 + (if p ∈ R then 1 else 0) ≤ (C p).card +
        (if p ∈ Z then 1 else 0)*2 + (if p ∈ U then 1 else 0) := by
    by_cases hz : (C p).card = 0
    · have hz' : p ∈ Z := mem_filter.mpr ⟨hp,hz⟩
      rw [if_pos hz']
      split_ifs <;> omega
    by_cases hr : p ∈ R
    · rw [if_pos hr]
      by_cases h1 : (C p).card = 1
      · have hu : p ∈ U := mem_filter.mpr ⟨hp,h1,(mem_filter.mp hr).2⟩
        rw [if_pos hu]
        omega
      · omega
    · rw [if_neg hr]
      omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one,
    sum_boole, Nat.cast_id] at total
  have back (A : Finset ℕ) (h : A ⊆ S) : S.filter (fun p => p ∈ A) = A := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun hp => h hp))
  rw [back R (filter_subset _ _), back Z (filter_subset _ _), back U (filter_subset _ _)] at total
  change R.card ≤ 2 * Z.card + U.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1.H2 := by
  intro hL hU c hc powerful h3 mass
  obtain ⟨L, leaves⟩ := hL c hc powerful h3 mass
  obtain ⟨U, unary⟩ := hU c hc powerful h3 mass
  let v := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let t : ℚ := 2 * c / v
  have vc : 0 < v := Finset.prod_pos fun _ _ => by positivity
  have vq : (0 : ℚ) < v := by exact_mod_cast vc
  obtain ⟨d, hd, gap⟩ := block_gap (2*L+U) t
  obtain ⟨M, hM⟩ := exists_nat_gt (d / (t-d))
  apply (Set.finite_Iio M).subset
  rintro a ⟨ha, S, hcard, hsub, hp, E⟩
  have hpr (p : ℕ) (h : p ∈ S) := (hp p h).1
  have hn2 (p : ℕ) (h : p ∈ S) : p ≠ 2 := by
    have := (Finset.mem_Icc.mp (hsub h)).1
    omega
  have uniq : ∀ r ∈ S, ∀ p ∈ S, ∀ q ∈ S, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hq q ht' hd hd'
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hq
      · rw [Finset.mem_singleton.mp hx]; exact ht'
    have hdiv := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) S (fun x => 1 + x) hsub
    rw [Finset.prod_pair hne] at hdiv
    have hmul : r ^ 2 ∣ (1 + p) * (1 + q) := by
      rw [sq]
      exact mul_dvd_mul (by simpa only [Nat.add_comm 1] using hd)
        (by simpa only [Nat.add_comm 1] using hd')
    have hrc : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
    exact prime_sq_not_dvd_balance_prod (hpr r hr) (hn2 r hr) hrc hpr E
      ((hmul.trans hdiv).mul_left _)
  have roots := chain_count uniq
  have small := leaves a S ha hcard hsub hp E
  have single := unary a S ha hcard hsub hp E
  obtain ⟨T, hT, values, prodT⟩ := prime_blocks S (fun p h => ⟨hpr p h, hn2 p h⟩)
  have hK := hT.trans (roots.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 small) single))
  have e : ((2^a+1)*v) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] using E
  have ratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' (fun p h => (hpr p h).pos) e
  simp only [one_div, ← prodT] at ratio
  have cq : (0 : ℚ) < c := by exact_mod_cast hc.pos
  have powpos : (0 : ℚ) < 2^a := by positivity
  have bal : ((2:ℚ)^a+1)*T.prod = t*2^a := by
    dsimp only [t]
    field_simp at ratio ⊢
    linarith
  have pos : 0 < T.prod := prodT ▸ Finset.prod_pos (fun p h => by positivity)
  have less : T.prod < t := by
    by_contra! hh
    nlinarith only [bal, pos, mul_nonneg powpos.le (sub_nonneg.mpr hh)]
  have bound := gap T hK values less
  have powle : (2:ℚ)^a ≤ d/(t-d) := by
    apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
    nlinarith only [bal, mul_le_mul_of_nonneg_left bound (show 0 ≤ (2:ℚ)^a+1 by positivity)]
  have ltM : (2:ℕ)^a < M := by exact_mod_cast powle.trans_lt hM
  exact (Nat.lt_two_pow_self (n := a)).trans ltM

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1
