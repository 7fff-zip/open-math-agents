import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5

/-!
For fixed odd core c, count the primes p in S by the odd prime factors of p+1.
A given odd prime q can occur for at most v_q(c) + 1 such primes p. If q is
two modulo three and occurs at all, it divides c or belongs to S. The parent
reduction bounds the number of members of S that are two modulo three.

This leaves successors with no odd prime factor and successors whose odd
prime factors are all one modulo three. A bound on the first count and on
the least factor in the second case bounds the size of S. The exact product
identity with entries drawn from S together with the entry 2^a then bounds a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1

/-- Bound the number of Mersenne primes among the simple odd components. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      (S.filter (fun p => ((1 + p).primeFactors.erase 2) = ∅)).card ≤ A

/-- For a successor with nonempty odd prime support entirely in the class
one modulo three, bound its smallest odd prime factor uniformly in the core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      ∀ p ∈ S, let T := (1 + p).primeFactors.erase 2
               T.Nonempty → (∀ q ∈ T, q % 3 = 1) → ∃ q ∈ T, q ≤ A

section CountingLemmas

-- The bounded-length product proof and core factorization are from
-- the merged R2.H2.R2.H1.R1.H1.R1 reduction.
/-- The relative excess of the shifted product is controlled by its smallest entry. -/
private theorem product_estimate (m : ℕ) (X : List ℕ)
    (hm : ∀ x ∈ X, m ≤ x) (positive : ∀ x ∈ X, 0 < x) :
    m * (X.map (fun x => 1 + x)).prod ≤ (m + 3 ^ X.length) * X.prod := by
  induction X with
  | nil => simp
  | cons y Y ih =>
    have hy : m ≤ y := hm y (by simp)
    have yp : 0 < y := positive y (by simp)
    have rest := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    let V := 3 ^ Y.length
    have vp : 0 < V := by dsimp [V]; positivity
    have error : m + V ≤ 2 * V * y := calc
      m + V ≤ y + V := Nat.add_le_add_right hy V
      _ ≤ V*y + V*y := Nat.add_le_add (Nat.le_mul_of_pos_left y vp) (Nat.le_mul_of_pos_right V yp)
      _ = 2 * V * y := by ring
    have factor : (1+y) * (m+V) ≤ (m+3*V)*y := by nlinarith only [error]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change m * ((1+y) * (Y.map (fun x => 1+x)).prod) ≤ (m+V*3)*(y*Y.prod)
    calc
      _ = (1+y) * (m * (Y.map (fun x => 1+x)).prod) := by ring
      _ ≤ (1+y) * ((m+V)*Y.prod) := Nat.mul_le_mul_left _ rest
      _ = ((1+y)*(m+V))*Y.prod := by ring
      _ ≤ ((m+3*V)*y)*Y.prod := Nat.mul_le_mul_right _ factor
      _ = _ := by ring

private theorem product_le_shift (X : List ℕ) :
    X.prod ≤ (X.map (fun x => 1+x)).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

private theorem minimum_bound {P Q m : ℕ} {X : List ℕ}
    (hP : 0 < P) (mem : m ∈ X) (least : ∀ x ∈ X, m ≤ x)
    (positive : ∀ x ∈ X, 0 < x)
    (balance : P * (X.map (fun x => 1+x)).prod = Q * X.prod) :
    m ≤ P * 3 ^ X.length := by
  have denom : 0 < X.prod := List.prod_pos positive
  have strict : X.prod < (X.map (fun x => 1+x)).prod := by
    cases X with
    | nil => simp at mem
    | cons y Y =>
      have rest : 0 < Y.prod := List.prod_pos (fun x hx => positive x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.prod_cons]
      exact (Nat.mul_lt_mul_of_pos_right (show y < 1+y by omega) rest).trans_le
        (Nat.mul_le_mul_left _ (product_le_shift Y))
  have ratio : P < Q := by
    by_contra! h
    have lo := Nat.mul_lt_mul_of_pos_left strict hP
    have hi := Nat.mul_le_mul_right X.prod h
    omega
  have estimate := product_estimate m X least positive
  have cancel : m * Q ≤ P * (m + 3 ^ X.length) := by
    apply Nat.le_of_mul_le_mul_right _ denom
    calc
      (m*Q)*X.prod = m*(Q*X.prod) := by ring
      _ = P*(m*(X.map (fun x => 1+x)).prod) := by rw [← balance]; ring
      _ ≤ P*((m + 3 ^ X.length)*X.prod) := Nat.mul_le_mul_left P estimate
      _ = (P * (m + 3 ^ X.length))*X.prod := by ring
  have comparison := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt ratio)).trans cancel
  nlinarith only [comparison]

/-- The bound can be chosen uniformly for all numerators P ≤ A and all Q. -/
private theorem bounded_length (K A : ℕ) : ∃ M : ℕ,
    ∀ P Q : ℕ, 0 < P → P ≤ A → ∀ X : List ℕ, X.length ≤ K →
    (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
    ∀ x ∈ X, x ≤ M := by
  induction K generalizing A with
  | zero =>
    refine ⟨0, ?_⟩
    intro P Q hP hA X len pos bal x hx
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hx
  | succ K ih =>
    let L := A * 3 ^ (K+1)
    obtain ⟨M, peel⟩ := ih (A*(1+L))
    refine ⟨max L M, ?_⟩
    intro P Q hP hA X len pos bal x hx
    obtain ⟨m, hm, least⟩ := X.toFinset.exists_min_image id ⟨x, List.mem_toFinset.mpr hx⟩
    have member := List.mem_toFinset.mp hm
    have small : m ≤ L := (minimum_bound hP member
      (fun t ht => least t (List.mem_toFinset.mpr ht)) pos bal).trans
      (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide : 0 < 3) len))
    let Y := X.erase m
    have perm : X.Perm (m :: Y) := List.perm_cons_erase member
    have remLen : Y.length ≤ K := by
      have h := perm.length_eq
      simp only [List.length_cons] at h
      omega
    have remPos : ∀ y ∈ Y, 0 < y :=
      fun y hy => pos y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    have remBal : (P*(1+m)) * (Y.map (fun t => 1+t)).prod = (Q*m)*Y.prod := by
      have hp := (perm.map (fun t => 1+t)).prod_eq
      have hq := perm.prod_eq
      rw [hp,hq] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      simpa only [Nat.mul_assoc] using bal
    rcases List.mem_cons.mp (perm.mem_iff.mp hx) with eq | tail
    · exact eq ▸ small.trans (Nat.le_max_left L M)
    · exact (peel _ _ (Nat.mul_pos hP (by omega)) (Nat.mul_le_mul hA (by omega))
        Y remLen remPos remBal x tail).trans (Nat.le_max_right L M)

/-- Removing the power of two leaves exactly the factors of the fixed odd core. -/
private theorem split_core_sum {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hne : ¬ 2 ∣ c := by obtain ⟨t, ht⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hne (Nat.dvd_of_mem_primeFactors h)
  have h2pow : 2 ^ a ≠ 0 := (Nat.two_pow_pos a).ne'
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2pow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    exact Finset.singleton_union ..
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hne, Nat.add_zero]
  rw [hs, Finset.prod_insert hout, h2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun he => hout (he ▸ hq)
  rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, Nat.zero_add]

-- The successor valuation argument is adapted from @tsik2011-dev.
/-- Valuation of a product of distinct primes. -/
private theorem support_val {S : Finset ℕ} (hp : ∀ r ∈ S, r.Prime) (g : ℕ) :
    (∏ r ∈ S, r).factorization g = if g ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun r hr => (hp r hr).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun r hr => by rw [(hp r hr).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S g _

/-- Total g-adic valuation available on the right-hand side of the unitary balance. -/
private theorem rhs_odd_val {c a g : ℕ} {S : Finset ℕ} (hc : 0 < c) (hp : ∀ r ∈ S, r.Prime)
    (h2 : g ≠ 2) :
    ((2 * (2 ^ a * c)) * ∏ r ∈ S, r).factorization g =
      c.factorization g + (if g ∈ S then 1 else 0) := by
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  rw [Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2, support_val hp]
  simp only [zero_add]

/-- Each odd prime divides 1 + r for at most c.factorization g + 1 primes r in S. -/
private theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1 + r)).card ≤ c.factorization g + (if g ∈ S then 1 else 0) := by
  have hn : ∀ p : ℕ, 1 + p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    rhs_odd_val hc hp h2] at hd
  have hsum : (S.filter (fun r => g ∣ 1 + r)).card ≤ ∑ r ∈ S, (1 + r).factorization g := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro r _
    split_ifs with h
    · exact hg.factorization_pos_of_dvd (hn r) h
    · exact Nat.zero_le _
  exact hsum.trans hd

end CountingLemmas

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5.H1 := by
  classical
  intro mersenne leastFactor c hc powerful
  obtain ⟨L, hL⟩ := mersenne c hc powerful
  obtain ⟨B, hB⟩ := leastFactor c hc powerful
  let N := max 3 B + 1
  let K := L + (N + c.primeFactors.card + c.factorization 3) * (c + 1)
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  obtain ⟨A, bound⟩ := bounded_length (K + 1) C
  refine ⟨A, ?_⟩
  intro a S b u ha size interval primes balance odd layers
  have hp : ∀ p ∈ S, p.Prime := fun p h => (primes p h).1
  let M := S.filter (fun p => (1 + p).primeFactors.erase 2 = ∅)
  have smallM : M.card ≤ L := hL a S ha size interval primes balance odd layers
  have smallFactor := hB a S ha size interval primes balance odd layers
  let R := S.filter (fun q => q % 3 = 2)
  have budget := FixedCoreBudget.residue_budget odd hc.pos.ne' hp
    (FixedCoreBudget.seed_dvd_u odd.pos hc) balance (show R ⊆ S from Finset.filter_subset ..)
    (fun q h => (Finset.mem_filter.mp h).2)
  have smallR : R.card ≤ c.factorization 3 := by split_ifs at budget <;> omega
  let P := ((Finset.range N ∪ c.primeFactors) ∪ R).filter (fun q => q.Prime ∧ q ≠ 2)
  let F := fun q : ℕ => S.filter (fun p => q ∣ 1 + p)
  have cap (q : ℕ) (hq : q ∈ P) : (F q).card ≤ c + 1 := by
    obtain ⟨_, prime, ne⟩ := Finset.mem_filter.mp hq
    have cost := shift_budget hc.pos hp balance prime ne
    have v : c.factorization q ≤ c := Nat.factorization_le_of_le_pow
      (c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left prime.two_le c))
    change (F q).card ≤ c.factorization q + (if q ∈ S then 1 else 0) at cost
    split_ifs at cost <;> omega
  have cover : S ⊆ M ∪ P.biUnion F := by
    intro p hm
    let T := (1 + p).primeFactors.erase 2
    by_cases empty : T = ∅
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, empty⟩)
    have chooseFactor : ∃ q ∈ T, q < N ∨ q ∈ c.primeFactors ∨ q ∈ R := by
      by_cases good : ∀ q ∈ T, q % 3 = 1
      · obtain ⟨q, hq, le⟩ := smallFactor p hm (Finset.nonempty_iff_ne_empty.mpr empty) good
        exact ⟨q, hq, Or.inl (by dsimp [N]; omega)⟩
      push Not at good
      obtain ⟨q, hq, bad⟩ := good
      obtain ⟨ne, hfac⟩ := Finset.mem_erase.mp hq
      have prime := Nat.prime_of_mem_primeFactors hfac
      have divides := Nat.dvd_of_mem_primeFactors hfac
      refine ⟨q, hq, ?_⟩
      by_cases three : 3 ∣ q
      · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp three
        exact Or.inl (by dsimp [N]; omega)
      by_cases core : q ∈ c.primeFactors
      · exact Or.inr (Or.inl core)
      have zero : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun d => core (Nat.mem_primeFactors.mpr ⟨prime, d, hc.pos.ne'⟩))
      have member : q ∈ S := by
        by_contra outside
        have cost := shift_budget hc.pos hp balance prime ne
        rw [zero, if_neg outside] at cost
        have pos := Finset.card_pos.mpr (show (F q).Nonempty from
          ⟨p, Finset.mem_filter.mpr ⟨hm, divides⟩⟩)
        change 0 < (S.filter (fun r => q ∣ 1 + r)).card at pos
        omega
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨member, by omega⟩))
    obtain ⟨q, hq, whereq⟩ := chooseFactor
    obtain ⟨ne, hfac⟩ := Finset.mem_erase.mp hq
    have pool : q ∈ P := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, Nat.prime_of_mem_primeFactors hfac, ne⟩
      simpa only [Finset.mem_union, Finset.mem_range, or_assoc] using whereq
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨q, pool, Finset.mem_filter.mpr ⟨hm, Nat.dvd_of_mem_primeFactors hfac⟩⟩)
  have poolSize : P.card ≤ N + c.primeFactors.card + c.factorization 3 := by
    calc P.card ≤ ((Finset.range N ∪ c.primeFactors) ∪ R).card := Finset.card_filter_le ..
         _ ≤ (Finset.range N ∪ c.primeFactors).card + R.card := Finset.card_union_le ..
         _ ≤ _ := by
           have h := Finset.card_union_le (Finset.range N) c.primeFactors
           rw [Finset.card_range] at h
           omega
  have count : S.card ≤ K := calc
    S.card ≤ (M ∪ P.biUnion F).card := Finset.card_le_card cover
    _ ≤ M.card + (P.biUnion F).card := Finset.card_union_le ..
    _ ≤ L + P.card * (c + 1) := Nat.add_le_add smallM (P.card_biUnion_le_card_mul F _ cap)
    _ ≤ K := Nat.add_le_add_left (Nat.mul_le_mul_right _ poolSize) _
  let X := 2 ^ a :: S.toList
  have len : X.length ≤ K + 1 := by simpa [X] using count
  have positive : ∀ x ∈ X, 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact h ▸ Nat.two_pow_pos a
    · exact (hp x (Finset.mem_toList.mp h)).pos
  have eqn : C * (X.map (fun x => 1 + x)).prod = (2 * c) * X.prod := by
    dsimp only [u, b] at balance
    rw [split_core_sum odd.pos hc] at balance
    dsimp only [X, C]
    simp only [List.map_cons, List.prod_cons, Finset.prod_map_toList, Finset.prod_toList]
    convert balance using 1 <;> ac_rfl
  have posC : 0 < C := Finset.prod_pos (fun q _ => by positivity)
  exact a.lt_two_pow_self.le.trans (bound C (2*c) posC le_rfl X len positive eqn
    (2 ^ a) (List.mem_cons_self ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1
