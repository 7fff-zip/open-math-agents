import OMAStatements.S_oeis_a294112

/-!
The family follows Wang and Sun, Theorem 1.4, using the practical-number
construction of Melfi. For x = 3 raised to 35 times a power of 3,
the legs are 2(x² − 1) and 4x, and the hypotenuse is 2(x² + 1).
The proof certifies the two large base cases by explicit divisor chains.
Each inductive step appends two disjoint groups of divisors; the
cyclotomic factorization and size inequalities are checked in Lean.
The divisor coverage helpers are adapted from the A373617.R1.H1 proof.
-/
namespace A294112

/-- Every integer up to a certified span can be made from distinct divisors. -/
def Covers (d span : ℕ) : Prop := ∀ m ≤ span, ∃ t : Finset ℕ, (∀ x ∈ t, x ∣ d) ∧ ∑ x ∈ t, x = m

/-- A cofactor that does not divide the base makes a disjoint second copy of every certified divisor.
The two spans overlap exactly when the radix is at most the old span plus one. -/
theorem covers_extend {d s q : ℕ} (hd : Covers d s) (hq : 1 < q) (hb : q ≤ s+1)
    (fresh : ¬ q ∣ d) : Covers (d*q) ((q+1)*s) := by
  intro m hm
  let b := min s (m/q)
  let a := m - q*b
  have hqpos : 0 < q := by omega
  have hbm : q*b ≤ m := calc
    q*b ≤ q*(m/q) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ m := Nat.mul_div_le m q
  have hab : a + q*b = m := Nat.sub_add_cancel hbm
  have ha : a ≤ s := by
    by_cases h : m/q ≤ s
    · have hmod : m%q < q := Nat.mod_lt _ hqpos
      have hsum := Nat.mod_add_div m q
      dsimp [a,b]; rw [min_eq_right h]; omega
    · have hx : b = s := min_eq_left (by omega)
      rw [hx] at hab
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  obtain ⟨A,hA,sumA⟩ := hd a ha
  obtain ⟨B,hB,sumB⟩ := hd b (min_le_left _ _)
  let f : ℕ ↪ ℕ := ⟨fun v => q*v, fun _ _ hh => Nat.eq_of_mul_eq_mul_left hqpos hh⟩
  have dis : Disjoint A (B.map f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx'
    have hqd : q ∣ d := (dvd_mul_right q v).trans (hA _ hx)
    exact fresh hqd
  refine ⟨A ∪ B.map f, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (hA v hv).trans (dvd_mul_right d q)
    · obtain ⟨v,hmem,rfl⟩ := Finset.mem_map.mp hv
      change q*v ∣ d*q
      rw [Nat.mul_comm d q]
      exact Nat.mul_dvd_mul_left q (hB v hmem)
  · rw [Finset.sum_union dis,Finset.sum_map]
    change (∑ v ∈ A, v) + (∑ v ∈ B, q*v) = m
    rw [← Finset.mul_sum,sumA,sumB,hab]

/-- Descending distinct divisors, with no gap in their attainable subset sums. -/
def coinsOK (d : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x ∣ d ∧ x ≤ xs.sum + 1) && xs.all (fun y => decide (y < x)) && coinsOK d xs

theorem coins_make {d : ℕ} {xs : List ℕ} (ok : coinsOK d xs = true) :
    ∀ m ≤ xs.sum, ∃ t : Finset ℕ, (∀ v ∈ t, v ∈ xs ∧ v ∣ d) ∧ ∑ v ∈ t, v = m := by
  induction xs with
  | nil =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst m
    exact ⟨∅, by simp, by simp⟩
  | cons x xs ih =>
    simp only [coinsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hxd,hgap⟩,hsmall⟩,hxs⟩ := ok
    intro m hm
    simp only [List.sum_cons] at hm
    by_cases h : m ≤ xs.sum
    · obtain ⟨t, ht,hs⟩ := ih hxs m h
      exact ⟨t, fun v hv => ⟨List.mem_cons_of_mem _ (ht v hv).1, (ht v hv).2⟩, hs⟩
    · obtain ⟨t,ht,hs⟩ := ih hxs (m-x) (by omega)
      have hx : x ∉ t := fun hx => (Nat.lt_irrefl _) (hsmall _ (ht x hx).1)
      refine ⟨insert x t, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨List.mem_cons_self,hxd⟩
        · exact ⟨List.mem_cons_of_mem _ (ht v hv).1,(ht v hv).2⟩
      · rw [Finset.sum_insert hx,hs]; omega

theorem covers_of_coins {d : ℕ} {ds : List ℕ} (ok : coinsOK d ds = true) : Covers d ds.sum := by
  intro m hm
  obtain ⟨t,ht,hs⟩ := coins_make ok m hm
  exact ⟨t,fun v hv => (ht v hv).2,hs⟩

theorem covers_mul {d q : ℕ} (h : Covers d d) (hq : 1 < q) (hbound : q ≤ d + 1)
    (hfresh : ¬ q ∣ d) : Covers (d * q) (d * q) := by
  intro k hk
  apply covers_extend h hq hbound hfresh k
  calc
    k ≤ d * q := hk
    _ ≤ (q + 1) * d := by rw [Nat.mul_comm d q]; exact Nat.mul_le_mul_right _ (by omega)

theorem base_minus : Covers (2 * (3^70 - 1)) (2 * (3^70 - 1)) := by
  have seed : Covers 1936 1936 := by
    have h := covers_of_coins (d := 1936) (ds := [1936, 968, 484, 242, 176, 121, 88, 44, 22, 16, 11, 8, 4, 2, 1]) (by decide)
    intro k hk
    exact h k (le_trans hk (by decide))
  have c1 : Covers 118096 118096 :=
    covers_mul (d := 1936) (q := 61) seed (by decide) (by decide) (by decide)
  have c2 : Covers 8384816 8384816 :=
    covers_mul (d := 118096) (q := 71) c1 (by decide) (by decide) (by decide)
  have c3 : Covers 4586494352 4586494352 :=
    covers_mul (d := 8384816) (q := 547) c2 (by decide) (by decide) (by decide)
  have c4 : Covers 5013038326736 5013038326736 :=
    covers_mul (d := 4586494352) (q := 1093) c3 (by decide) (by decide) (by decide)
  have c5 : Covers 13355220522546585520816 13355220522546585520816 :=
    covers_mul (d := 5013038326736) (q := 2664097031) c4 (by decide) (by decide) (by decide)
  have c6 : Covers 5006311009986483202631143972171696 5006311009986483202631143972171696 :=
    covers_mul (d := 13355220522546585520816) (q := 374857981681) c5 (by decide) (by decide) (by decide)
  exact c6

theorem base_plus : Covers (2 * (3^70 + 1)) (2 * (3^70 + 1)) := by
  have seed : Covers 100 100 := by
    have h := covers_of_coins (d := 100) (ds := [100, 50, 25, 20, 10, 5, 4, 2, 1]) (by decide)
    intro k hk
    exact h k (le_trans hk (by decide))
  have c1 : Covers 2900 2900 :=
    covers_mul (d := 100) (q := 29) seed (by decide) (by decide) (by decide)
  have c2 : Covers 3424900 3424900 :=
    covers_mul (d := 2900) (q := 1181) c1 (by decide) (by decide) (by decide)
  have c3 : Covers 56486875700 56486875700 :=
    covers_mul (d := 3424900) (q := 16493) c2 (by decide) (by decide) (by decide)
  have c4 : Covers 1615352981404747700 1615352981404747700 :=
    covers_mul (d := 56486875700) (q := 28596961) c3 (by decide) (by decide) (by decide)
  have c5 : Covers 53047644304671218258529700 53047644304671218258529700 :=
    covers_mul (d := 1615352981404747700) (q := 32839661) c4 (by decide) (by decide) (by decide)
  have c6 : Covers 5006311009986483202631143972171700 5006311009986483202631143972171700 :=
    covers_mul (d := 53047644304671218258529700) (q := 94373861) c5 (by decide) (by decide) (by decide)
  exact c6

end A294112

namespace A294112

open Finset

private def Represents (s : Finset ℕ) (d : ℕ) : Prop :=
  ∃ t : Finset ℕ, t ⊆ s ∧ ∑ i ∈ t, i = d

/-- If all sums up to each member are attainable, the entire span is attainable. -/
private theorem sum_complete (s : Finset ℕ)
    (h : ∀ x ∈ s, ∀ k ≤ x, Represents s k) :
    ∀ k ≤ ∑ i ∈ s, i, Represents s k := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro k hk
    by_cases hs : s.Nonempty
    · let x := s.max' hs
      have hx : x ∈ s := max'_mem _ _
      let rest := s.erase x
      have hr : rest ⊂ s := erase_ssubset hx
      have hlt (y : ℕ) (hy : y ∈ rest) : y < x := by
        obtain ⟨hne, hmem⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (le_max' s y hmem) hne
      have below (m : ℕ) (hm : m < x) : Represents rest m := by
        obtain ⟨t, ht, hsum⟩ := h x hx m hm.le
        have hno : x ∉ t := by
          intro hxt
          have hle := single_le_sum (f := fun p : ℕ => p) (fun _ _ => Nat.zero_le _) hxt
          omega
        exact ⟨t, fun y hy => mem_erase.mpr ⟨fun he => hno (he ▸ hy), ht hy⟩, hsum⟩
      have complete := ih rest hr (fun y hy m hm => below m (hm.trans_lt (hlt y hy)))
      have hxle : x ≤ (∑ i ∈ rest, i) + 1 := by
        by_contra! hbad
        obtain ⟨t, ht, he⟩ := below _ hbad
        have hle : (∑ i ∈ t, i) ≤ ∑ i ∈ rest, i := sum_le_sum_of_subset ht
        omega
      have hsum : (∑ i ∈ s, i) = x + ∑ i ∈ rest, i := (add_sum_erase _ _ hx).symm
      by_cases hk' : k ≤ ∑ i ∈ rest, i
      · obtain ⟨t, ht, he⟩ := complete k hk'
        exact ⟨t, ht.trans hr.subset, he⟩
      · obtain ⟨t, ht, he⟩ := complete (k-x) (by omega)
        have hno : x ∉ t := fun hz => (mem_erase.mp (ht hz)).1 rfl
        exact ⟨insert x t, insert_subset hx (ht.trans hr.subset), by rw [sum_insert hno, he]; omega⟩
    · rw [not_nonempty_iff_eq_empty] at hs
      subst s
      simp only [sum_empty, Nat.le_zero] at hk
      subst k
      exact ⟨∅, empty_subset _, sum_empty⟩

theorem practical_of_covers {d : ℕ} (hd : 0 < d) (hcover : Covers d d) :
    OMA.S_oeis_a294112.Practical d := by
  refine ⟨hd, sum_complete d.divisors ?_⟩
  intro v hv k hk
  have hvd := (Nat.mem_divisors.mp hv).1
  obtain ⟨t, ht, hs⟩ := hcover k (hk.trans (Nat.le_of_dvd hd hvd))
  exact ⟨t, fun i hi => Nat.mem_divisors.mpr ⟨ht i hi, hd.ne'⟩, hs⟩

theorem four_times_three (n : ℕ) : Covers (4 * 3^n) (4 * 3^n) := by
  have small := covers_of_coins (d := 4) (ds := [4,2,1]) (by decide)
  induction n with
  | zero =>
    norm_num only [pow_zero, mul_one]
    intro k hk
    exact small k (le_trans hk (by decide))
  | succ n ih =>
    let q := 3^(n+1)
    have hq : 0 < q := pow_pos (by decide) _
    have hlarge : q ≤ 4*3^n := by unfold q; rw [pow_succ, Nat.mul_comm (3^n) 3]; omega
    have hno : ¬ q ∣ 4*3^n := by
      unfold q
      rw [pow_succ, Nat.mul_comm 4]
      intro he
      exact (by decide : ¬ 3 ∣ 4) (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) _) he)
    change Covers (4*q) (4*q)
    intro k hk
    have ha : k % q ≤ 4*3^n := (Nat.mod_lt k hq).le.trans hlarge
    have hb : k / q ≤ 4 := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hk)
    obtain ⟨A,hA,sA⟩ := ih _ ha
    obtain ⟨B,hB,sB⟩ := small _ (hb.trans (by decide))
    let f : ℕ ↪ ℕ := ⟨fun v => q*v, fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h⟩
    have hdis : Disjoint A (B.map f) := by
      apply disjoint_left.mpr
      intro x hx hmap
      obtain ⟨y, _, rfl⟩ := mem_map.mp hmap
      exact hno ((dvd_mul_right q y).trans (hA _ hx))
    refine ⟨A ∪ B.map f, ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · apply (hA x hx).trans
        unfold q
        rw [pow_succ, ← Nat.mul_assoc]
        exact dvd_mul_right _ _
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        change q*y ∣ 4*q
        rw [Nat.mul_comm 4]
        exact Nat.mul_dvd_mul_left q (hB _ hy)
    · rw [sum_union hdis, sum_map]
      change (∑ x ∈ A, x) + (∑ y ∈ B, q*y) = k
      rw [← mul_sum, sA, sB]
      exact Nat.mod_add_div _ _

end A294112

namespace A294112

open Finset

theorem covers_two_factors {d a b : ℕ} (hcover : Covers d d)
    (ha : 1 < a) (hab : a < b) (haBound : a ≤ d+1) (hbBound : b ≤ d*a+1)
    (hcop : Nat.Coprime d (a*b)) : Covers (d*a*b) (d*a*b) := by
  have hcopa := hcop.coprime_dvd_right (dvd_mul_right a b)
  have hcopb := hcop.coprime_dvd_right (dvd_mul_left b a)
  have haFresh : ¬ a ∣ d := by
    intro haDiv
    have hdvd := Nat.dvd_gcd haDiv (dvd_refl a)
    rw [hcopa.gcd_eq_one] at hdvd
    have := Nat.dvd_one.mp hdvd
    omega
  have hbFresh : ¬ b ∣ d*a := by
    intro hbDiv
    have hbDivA := hcopb.symm.dvd_of_dvd_mul_left hbDiv
    have hle := Nat.le_of_dvd (by omega : 0 < a) hbDivA
    omega
  exact covers_mul (covers_mul hcover ha haBound haFresh) (by omega) hbBound hbFresh

private theorem coprime_of_remainder_three {m n u : ℕ} (h3 : ¬ 3 ∣ m)
    (hrem : n = m*u+3) (hodd : Odd n) : Nat.Coprime (2*m) n := by
  by_contra h
  obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rcases hp.dvd_mul.mp hpd with htwo | hm
  · have h := (Nat.dvd_prime Nat.prime_two).mp htwo
    rcases h with hpone | rfl
    · exact hp.ne_one hpone
    · exact hodd.not_two_dvd_nat hpn
  · have hpthree : p ∣ 3 := by
      have hsub := Nat.dvd_sub hpn (hm.mul_right u)
      simpa [hrem] using hsub
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hpthree with hpone | rfl
    · exact hp.ne_one hpone
    · exact h3 hm

theorem coprime_minus {y : ℕ} (hy : 3 ≤ y) (h3 : 3 ∣ y) :
    Nat.Coprime (2*(y-1)) (y^2+y+1) := by
  apply coprime_of_remainder_three (u := y+2)
  · intro h
    have h' := Nat.dvd_sub h3 h
    have he : y-(y-1)=1 := by omega
    rw [he] at h'
    exact (by decide : ¬ 3 ∣ 1) h'
  · zify [show 1 ≤ y by omega]
    ring
  · rw [pow_two, ← Nat.mul_add_one]
    exact (Nat.even_mul_succ_self y).add_one

theorem coprime_plus {y : ℕ} (hy : 3 ≤ y) (h3 : 3 ∣ y) :
    Nat.Coprime (2*(y+1)) (y^2-y+1) := by
  have hy2 : 2 ≤ y := by omega
  have hsquare : y ≤ y^2 := by nlinarith [Nat.mul_le_mul_left y (show 1 ≤ y by omega)]
  apply coprime_of_remainder_three (u := y-2)
  · intro h
    have he : y+1-y=1 := by omega
    have h' := Nat.dvd_sub h h3
    rw [he] at h'
    exact (by decide : ¬ 3 ∣ 1) h'
  · zify [hy2, hsquare]
    ring
  · have hprod : y^2-y = y*(y-1) := by rw [Nat.mul_sub_left_distrib, pow_two, mul_one]
    rw [hprod]
    apply Even.add_one
    rw [mul_comm]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ y)] using Nat.even_mul_succ_self (y-1)

end A294112

namespace A294112

private def evaluate (u : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + u * evaluate u as

private theorem leading_one (u : ℤ) (cs : List ℤ) :
    evaluate u (cs ++ [1]) = evaluate u cs + u ^ cs.length := by
  induction cs with
  | nil => simp [evaluate]
  | cons a cs ih =>
    simp only [List.cons_append, List.length_cons, evaluate, ih, pow_succ]
    ring

/-- Bound the total contribution of all the coefficients below the leading term. -/
private theorem lower_terms_bound (u : ℤ) (hu : 9 ≤ u) (cs : List ℤ)
    (hc : ∀ c ∈ cs, |c| ≤ 2) : 4 * |evaluate u cs| + 1 ≤ u ^ cs.length := by
  induction cs with
  | nil => simp [evaluate]
  | cons c cs ih =>
    have ht := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hch := hc c (List.mem_cons_self (a := c) (l := cs))
    have hu0 : 0 ≤ u := by omega
    have ha := abs_add_le c (u * evaluate u cs)
    rw [abs_mul, abs_of_nonneg hu0] at ha
    simp only [List.length_cons, evaluate, pow_succ]
    have hm := mul_le_mul_of_nonneg_left (show 4 * |evaluate u cs| ≤ u^cs.length - 1 by omega) hu0
    nlinarith

private theorem monic_bounds (u : ℤ) (hu : 9 ≤ u) (cs : List ℤ) (hc : ∀ c ∈ cs, |c| ≤ 2) :
    u ^ cs.length ≤ 2 * evaluate u (cs ++ [1]) ∧ evaluate u (cs ++ [1]) ≤ 2 * u ^ cs.length := by
  rw [leading_one]
  have h := lower_terms_bound u hu cs hc
  have hp : 0 ≤ u ^ cs.length := pow_nonneg (by omega) _
  constructor <;> linarith [neg_abs_le (evaluate u cs), le_abs_self (evaluate u cs)]

private def smallerTail : List ℤ :=
  [1,1,0,-1,-1,-1,0,0,0,0,1,1,1,0,0,0,0,-1,-1,-1,0,1]

private def largerTail : List ℤ :=
  [1,-1,1,0,0,1,-1,2,-1,1,0,0,1,-1,1,-1,1,-1,0,0,-1,0,-1,0,
    -1,0,-1,0,-1,0,0,-1,1,-1,1,-1,1,0,0,1,-1,2,-1,1,0,0,1,-1]

private theorem smaller_coeff (c : ℤ) (hc : c ∈ smallerTail) : |c| ≤ 2 := by
  have hall : smallerTail.all (fun c => decide (|c| ≤ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

private theorem larger_coeff (c : ℤ) (hc : c ∈ largerTail) : |c| ≤ 2 := by
  have hall : largerTail.all (fun c => decide (|c| ≤ 2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

private theorem product_eq (u : ℤ) :
    evaluate u (smallerTail ++ [1]) * evaluate u (largerTail ++ [1]) = u^70 - u^35 + 1 := by
  simp only [smallerTail, largerTail, evaluate, List.cons_append, List.nil_append]
  ring

set_option maxRecDepth 2048 in
theorem plus_factors (u : ℕ) (hu : 9 ≤ u) :
    ∃ a b : ℕ, a*b = u^70 - u^35 + 1 ∧
      u^22 ≤ 2*a ∧ a ≤ 2*u^22 ∧ u^48 ≤ 2*b ∧ b ≤ 2*u^48 := by
  let ai := evaluate (u : ℤ) (smallerTail ++ [1])
  let bi := evaluate (u : ℤ) (largerTail ++ [1])
  have hu' : (9 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
  have ha := monic_bounds (u : ℤ) hu' smallerTail smaller_coeff
  have hb := monic_bounds (u : ℤ) hu' largerTail larger_coeff
  change (u : ℤ)^22 ≤ 2*ai ∧ ai ≤ 2*(u : ℤ)^22 at ha
  change (u : ℤ)^48 ≤ 2*bi ∧ bi ≤ 2*(u : ℤ)^48 at hb
  have hai : 0 ≤ ai := by linarith [pow_nonneg (show (0 : ℤ) ≤ u by positivity) 22, ha.1]
  have hbi : 0 ≤ bi := by linarith [pow_nonneg (show (0 : ℤ) ≤ u by positivity) 48, hb.1]
  have hp := product_eq (u : ℤ)
  change ai*bi = (u : ℤ)^70 - (u : ℤ)^35 + 1 at hp
  have hle : u^35 ≤ u^70 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨ai.toNat, bi.toNat, ?_, ?_, ?_, ?_, ?_⟩
  · zify [hle]
    rw [Int.toNat_of_nonneg hai, Int.toNat_of_nonneg hbi]
    exact hp
  · exact_mod_cast (show (u : ℤ)^22 ≤ 2*(ai.toNat : ℤ) by rw [Int.toNat_of_nonneg hai]; exact ha.1)
  · exact_mod_cast (show (ai.toNat : ℤ) ≤ 2*(u : ℤ)^22 by rw [Int.toNat_of_nonneg hai]; exact ha.2)
  · exact_mod_cast (show (u : ℤ)^48 ≤ 2*(bi.toNat : ℤ) by rw [Int.toNat_of_nonneg hbi]; exact hb.1)
  · exact_mod_cast (show (bi.toNat : ℤ) ≤ 2*(u : ℤ)^48 by rw [Int.toNat_of_nonneg hbi]; exact hb.2)

end A294112

namespace A294112

theorem minus_step (x : ℕ) (hx : 3 ≤ x) (h3 : 3 ∣ x)
    (hcover : Covers (2*(x^2-1)) (2*(x^2-1))) :
    Covers (2*((x^3)^2-1)) (2*((x^3)^2-1)) := by
  let y := x^2
  let a := y-x+1
  let b := y+x+1
  have hxy : x + 1 ≤ y := by
    dsimp [y]
    nlinarith [Nat.mul_le_mul_left x hx]
  have hy : 3 ≤ y := by omega
  have hya : 1 < a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a,b]; omega
  have haBound : a ≤ 2*(y-1)+1 := by dsimp [a]; omega
  have hbBound : b ≤ 2*(y-1)*a+1 := by
    have hby : b ≤ 2*y := by dsimp [b]; omega
    have hd : y ≤ 2*(y-1) := by omega
    calc
      b ≤ 2*y := hby
      _ ≤ 2*(2*(y-1)) := by omega
      _ ≤ 2*(y-1)*a := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by omega
  have hdvd : 3 ∣ y := h3.trans (dvd_pow_self _ (by decide))
  have hprod : a*b = y^2+y+1 := by
    dsimp [a,b,y] at *
    zify [show x ≤ x^2 by omega]
    ring
  have hcop : Nat.Coprime (2*(y-1)) (a*b) := by rw [hprod]; exact coprime_minus hy hdvd
  have hstep := covers_two_factors hcover hya hab haBound hbBound hcop
  have heq : 2*(y-1)*a*b = 2*((x^3)^2-1) := by
    rw [mul_assoc, hprod]
    have hpos : 1 ≤ (x^3)^2 := Nat.succ_le_of_lt (by positivity)
    zify [show 1 ≤ y by omega, hpos]
    dsimp [y]
    ring
  rwa [heq] at hstep

theorem plus_step (u : ℕ) (hu : 9 ≤ u) (h3 : 3 ∣ u)
    (hcover : Covers (2*(u^35+1)) (2*(u^35+1))) :
    Covers (2*((u^3)^35+1)) (2*((u^3)^35+1)) := by
  let y := u^35
  have hp {k : ℕ} (hk : 0 < k) : 9 ≤ u^k := by
    have hmono : u^1 ≤ u^k := Nat.pow_le_pow_right (by omega) hk
    simpa only [pow_one] using hu.trans (by simpa only [pow_one] using hmono)
  have hy : 3 ≤ y := (by decide : 3 ≤ 9).trans (hp (by decide))
  have h3y : 3 ∣ y := h3.trans (dvd_pow_self _ (by decide))
  obtain ⟨a,b,hprod,ha₁,ha₂,hb₁,hb₂⟩ := plus_factors u hu
  have hu70 : u^70 = y^2 := by rw [show 70 = 35*2 by decide, pow_mul]
  have hprod' : a*b = y^2-y+1 := by rw [hprod, hu70]
  have ha : 1 < a := by have h := hp (k := 22) (by decide); omega
  have hab : a < b := by
    have hbig : 9 * u^22 ≤ u^48 := by
      rw [show (48 : ℕ) = 26+22 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (hp (by decide))
    have hpos : 0 < u^22 := by positivity
    omega
  have haBound : a ≤ 2*(y+1)+1 := by
    have hle : u^22 ≤ y := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hbBound : b ≤ 2*(y+1)*a+1 := by
    calc
      b ≤ 2*u^48 := hb₂
      _ ≤ u^57 := by
        rw [show (57 : ℕ) = 9+48 by decide, pow_add]
        exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 9).trans (hp (by decide)))
      _ = y*u^22 := by rw [show 57 = 35+22 by decide, pow_add]
      _ ≤ y*(2*a) := Nat.mul_le_mul_left _ ha₁
      _ ≤ 2*(y+1)*a+1 := by
        rw [show y*(2*a) = (2*y)*a by ring]
        exact (Nat.mul_le_mul_right a (show 2*y ≤ 2*(y+1) by omega)).trans (Nat.le_succ _)
  have hcop : Nat.Coprime (2*(y+1)) (a*b) := by rw [hprod']; exact coprime_plus hy h3y
  have hstep := covers_two_factors hcover ha hab haBound hbBound hcop
  have heq : 2*(y+1)*a*b = 2*((u^3)^35+1) := by
    rw [mul_assoc, hprod']
    have hy2 : y ≤ y^2 := by nlinarith [Nat.mul_le_mul_left y (show 1 ≤ y by omega)]
    rw [show (u^3)^35 = y^3 by dsimp [y]; rw [← pow_mul, ← pow_mul]]
    zify [hy2]
    ring
  rwa [heq] at hstep

end A294112

namespace A294112

open OMA.S_oeis_a294112 (Practical T)

private def tripleBase (k : ℕ) : ℕ := 3^(3^k)

private def parameter (k : ℕ) : ℕ := (tripleBase k)^35

private theorem base_ge (k : ℕ) : 3 ≤ tripleBase k := by
  change 3 ≤ 3^(3^k)
  have hpow : (3 : ℕ)^1 ≤ 3^(3^k) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (by positivity))
  simpa only [pow_one] using hpow

private theorem base_three_dvd (k : ℕ) : 3 ∣ tripleBase k :=
  dvd_pow_self _ (by positivity)

private theorem base_succ (k : ℕ) : tripleBase (k+1) = (tripleBase k)^3 := by
  unfold tripleBase
  rw [pow_succ (3 : ℕ) k, pow_mul]

private theorem parameter_ge (k : ℕ) : 3 ≤ parameter k :=
  (base_ge k).trans (by
    change tripleBase k ≤ (tripleBase k)^35
    have hpos : 0 < tripleBase k := by have := base_ge k; omega
    have hpow : (tripleBase k)^1 ≤ (tripleBase k)^35 :=
      Nat.pow_le_pow_right hpos (by decide)
    simpa only [pow_one] using hpow)

private theorem minus_covers (k : ℕ) :
    Covers (2*((parameter k)^2-1)) (2*((parameter k)^2-1)) := by
  induction k with
  | zero =>
    simpa only [parameter, tripleBase, pow_zero, pow_one, ← pow_mul] using base_minus
  | succ k ih =>
    have hk3 : 3 ∣ parameter k := (base_three_dvd k).trans (dvd_pow_self _ (by decide))
    have heq : parameter (k+1) = (parameter k)^3 := by
      unfold parameter
      rw [base_succ, ← pow_mul, ← pow_mul]
    rw [heq]
    exact minus_step _ (parameter_ge k) hk3 ih

private theorem plus_covers_base (k : ℕ) :
    Covers (2*(((tripleBase k)^2)^35+1)) (2*(((tripleBase k)^2)^35+1)) := by
  induction k with
  | zero =>
    simpa only [tripleBase, pow_zero, pow_one, ← pow_mul] using base_plus
  | succ k ih =>
    have hb : 9 ≤ (tripleBase k)^2 := by nlinarith [base_ge k]
    have hk3 : 3 ∣ (tripleBase k)^2 := (base_three_dvd k).trans (dvd_pow_self _ (by decide))
    have heq : (tripleBase (k+1))^2 = ((tripleBase k)^2)^3 := by
      rw [base_succ, ← pow_mul, ← pow_mul]
    rw [heq]
    exact plus_step _ hb hk3 ih

private theorem plus_covers (k : ℕ) :
    Covers (2*((parameter k)^2+1)) (2*((parameter k)^2+1)) := by
  unfold parameter
  rw [← pow_mul, show (35*2 : ℕ) = 2*35 by decide, pow_mul]
  exact plus_covers_base k

private theorem practical_middle (k : ℕ) : Practical (4*parameter k) := by
  have hc : Covers (4*parameter k) (4*parameter k) := by
    simpa only [parameter, tripleBase, ← pow_mul] using four_times_three ((3^k)*35)
  exact practical_of_covers (by have := parameter_ge k; omega) hc

private theorem pythagorean (x : ℕ) (hx : 1 ≤ x) :
    (2*(x^2+1))^2 = (2*(x^2-1))^2 + (4*x)^2 := by
  have hx2 : 1 ≤ x^2 := Nat.succ_le_of_lt (by positivity)
  zify [hx2]
  ring

private theorem triple_gcd (x : ℕ) (ho : Odd x) :
    Nat.gcd (Nat.gcd (2*(x^2-1)) (4*x)) (2*(x^2+1)) = 4 := by
  let a := 2*(x^2-1)
  let b := 4*x
  let c := 2*(x^2+1)
  change Nat.gcd (Nat.gcd a b) c = 4
  obtain ⟨m, hm⟩ := ho.pow (n := 2)
  have h4a : 4 ∣ a := ⟨m, by dsimp [a]; omega⟩
  have h4b : 4 ∣ b := dvd_mul_right _ _
  have h4c : 4 ∣ c := ⟨m+1, by dsimp [c]; omega⟩
  have hdiff : c-a=4 := by dsimp [a,c]; omega
  have hga := (Nat.gcd_dvd_left (Nat.gcd a b) c).trans (Nat.gcd_dvd_left a b)
  have hgc := Nat.gcd_dvd_right (Nat.gcd a b) c
  have hgd := Nat.dvd_sub hgc hga
  rw [hdiff] at hgd
  exact Nat.dvd_antisymm hgd (Nat.dvd_gcd (Nat.dvd_gcd h4a h4b) h4c)

private theorem member (k : ℕ) : T (2*((parameter k)^2+1)) := by
  let x := parameter k
  have hge : 3 ≤ x := parameter_ge k
  have hsquare : 9 ≤ x^2 := by nlinarith
  have hodd : Odd x := by
    unfold x parameter tripleBase
    exact ((by decide : Odd (3 : ℕ)).pow).pow
  exact ⟨practical_of_covers (by positivity) (plus_covers k),
    2*(x^2-1), 4*x, practical_of_covers (by omega) (minus_covers k),
    practical_middle k, pythagorean x (by omega), triple_gcd x hodd⟩

theorem infinitely_many : Set.Infinite {z : ℕ | T z} := by
  let f (k : ℕ) := 2*((parameter k)^2+1)
  have hbase : StrictMono tripleBase := fun _ _ h =>
    pow_lt_pow_right₀ (by decide) (pow_lt_pow_right₀ (by decide) h)
  have hparam : StrictMono parameter := fun _ _ h =>
    Nat.pow_lt_pow_left (hbase h) (by decide)
  have hmono : StrictMono f := by
    intro i j hij
    have hp : (parameter i)^2 < (parameter j)^2 := Nat.pow_lt_pow_left (hparam hij) (by decide)
    dsimp [f]
    omega
  apply (Set.infinite_range_of_injective hmono.injective).mono
  rintro z ⟨k, rfl⟩
  exact member k

end A294112

theorem OMA.solution : type_of% @OMA.S_oeis_a294112.main := A294112.infinitely_many
