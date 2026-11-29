import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1

/-!
Each larger sibling at a fork starts a subtree disjoint from the later
forks of the chain. Consequently each exceptional fork can be charged to
a different terminal prime. There are at most T+1 terminals below or at
a chosen cutoff T. A terminal whose shift is not a power of two spends
one of the bounded odd prime supplies of c.

Deleting these forks leaves two subsequences. In one, a larger sibling
is itself a Mersenne prime. In the other, every larger sibling strictly
descends to a large Mersenne prime. In both, all terminal primes below
all larger siblings exceed the cutoff and are Mersenne primes.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R1

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2 (unique_parent fibre_mem path_le)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq)

private abbrev Reach (E : ℕ → ℕ → Prop) := Relation.ReflTransGen E

private lemma path_bound {E : ℕ → ℕ → Prop} (down : ∀ {x y}, E x y → y < x)
    {x y : ℕ} (p : Reach E x y) : y ≤ x := by
  induction p with
  | refl => rfl
  | tail _ step ih => exact (down step).le.trans ih

/-- Two different children of a vertex have disjoint descendant sets. -/
private lemma separate {E : ℕ → ℕ → Prop} (down : ∀ {x y}, E x y → y < x)
    (uniq : ∀ {x y z}, E x z → E y z → x = y)
    {q r s : ℕ} (oner : E q r) (ones : E q s) (ne : r ≠ s)
    {t : ℕ} (left : Reach E s t) : ¬Reach E r t := by
  induction left with
  | refl =>
    intro right
    rcases right.cases_tail with eq | ⟨v,walk,last⟩
    · exact ne eq.symm
    · have eq := uniq last ones
      have := path_bound down walk
      have := down oner
      omega
  | @tail x y walk last ih =>
    intro right
    rcases right.cases_tail with eq | ⟨v,rwalk,rlast⟩
    · subst y
      have eq := uniq last oner
      have := path_bound down walk
      have := down ones
      omega
    · exact ih (uniq rlast last ▸ rwalk)

private abbrev Step (E : ℕ → ℕ → Prop) (e f : ℕ × ℕ) :=
  E e.1 e.2 ∧ Reach E e.2 f.1 ∧ f.2 ^ 2 ≤ e.2

private instance (E : ℕ → ℕ → Prop) : Trans (Step E) (Step E) (Step E) where
  trans h k := ⟨h.1, (h.2.1.tail k.1).trans k.2.1, by
    have a := h.2.2
    have b := k.2.2
    exact b.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans a)⟩

private abbrev Graph (S : Finset ℕ) (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ 1+x

private lemma terminal_exists {S : Finset ℕ} (down : ∀ {x y}, Graph S x y → y < x)
    (s : ℕ) (hs : s ∈ S) :
    ∃ t ∈ S, Reach (Graph S) s t ∧ ∀ y, ¬Graph S t y := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases ex : ∃ y, Graph S s y
    · obtain ⟨y, hy⟩ := ex
      obtain ⟨t, ht, walk, stop⟩ := ih y (down hy) hy.2.1
      exact ⟨t, ht, walk.head hy, stop⟩
    · exact ⟨s, hs, .refl, fun y h => ex ⟨y,h⟩⟩

/-- Non-Mersenne leaves must use an odd prime of the fixed core. -/
private lemma bad_leaves {c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (prime : ∀ x ∈ S, x.Prime) (apart : ∀ x ∈ S, ¬x ∣ c)
    (supply : (∏ x ∈ S, ordCompl[2] (1+x)) ∣ c * ∏ x ∈ S, x) :
    (S.filter (fun t => (∀ y, ¬Graph S t y) ∧ ordCompl[2] (1+t) ≠ 1)).card ≤
      ∑ p ∈ c.primeFactors, c.factorization p := by
  classical
  let D (t : ℕ) := ordCompl[2] (1+t)
  have positive (t : ℕ) : D t ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+t ≠ 0)).ne'
  let rows (p : ℕ) := S.filter (fun t => p ∣ D t)
  apply (Finset.card_le_card (t := c.primeFactors.biUnion rows) ?_).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  · intro t ht
    obtain ⟨ht, stop, hd⟩ := Finset.mem_filter.mp ht
    let p := (D t).minFac
    have pp : p.Prime := Nat.minFac_prime hd
    have pd : p ∣ D t := Nat.minFac_dvd _
    have pshift := pd.trans (Nat.ordCompl_dvd (1+t) 2)
    have pnS : p ∉ S := fun hp => stop p ⟨ht,hp,pshift⟩
    have dp : p ∣ c * ∏ x ∈ S, x :=
      (pd.trans (Finset.dvd_prod_of_mem D ht)).trans supply
    have pc : p ∣ c := (pp.dvd_mul.mp dp).resolve_right (by
      intro hp
      obtain ⟨z,hz,hpz⟩ := (pp.prime.dvd_finsetProd_iff _).mp hp
      have eq := ((prime z hz).dvd_iff_eq pp.ne_one).mp hpz
      exact pnS (eq ▸ hz))
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨pp,pc,hc⟩,
      Finset.mem_filter.mpr ⟨ht,pd⟩⟩
  · intro p hp
    have h := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc prime
      (d := D) (fun t _ => positive t) supply (Nat.prime_of_mem_primeFactors hp)
    have hnot : p ∉ S := fun hs => apart p hs (Nat.dvd_of_mem_primeFactors hp)
    simpa only [if_neg hnot, Nat.add_zero] using h

/-- A leaf reachable below a larger sibling of the marked child. -/
private def SideLeaf (S : Finset ℕ) (e : ℕ × ℕ) (t : ℕ) : Prop :=
  t ∈ S ∧ (∀ y, ¬Graph S t y) ∧
    ∃ s, Graph S e.1 s ∧ e.2 < s ∧ Reach (Graph S) s t

/-- Every such leaf is a Mersenne prime above the chosen cutoff. -/
private def LargeLeaves (S : Finset ℕ) (T : ℕ) (e : ℕ × ℕ) : Prop :=
  ∀ t, SideLeaf S e t → T < t ∧ ordCompl[2] (1+t) = 1

private lemma split_length {α : Type*} (P : α → Bool) (l : List α) :
    l.length = (l.filter P).length + (l.filter (fun x => !(P x))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : P x <;> simp [h, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Bound chains with a larger Mersenne sibling at each fork. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B T : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, (e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
          (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
          2 * e.2 * (e.2 + 2) ≤ 1 + e.1) ∧ (∀ s, edge e.1 s → e.2 < s →
            ∀ t ∈ S, Relation.ReflTransGen edge s t → (∀ y, ¬edge t y) →
              T < t ∧ ordCompl[2] (1+t) = 1) ∧
          (∃ s, edge e.1 s ∧ e.2 < s ∧ ordCompl[2] (1+s) = 1)) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        l.length ≤ B

/-- Bound chains where every larger sibling strictly descends to a large Mersenne prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B T : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ),
        (∀ e ∈ l, (e ∈ high ∧ Odd ((1 + e.1).factorization 2) ∧ e.1 % 3 = 1 ∧
          (∀ w ∈ insert 3 (c.primeFactors.erase 2), ¬ w ∣ 1 + e.1) ∧
          2 * e.2 * (e.2 + 2) ≤ 1 + e.1) ∧ (∀ s, edge e.1 s → e.2 < s →
            ∀ t ∈ S, Relation.ReflTransGen edge s t → (∀ y, ¬edge t y) →
              T < t ∧ ordCompl[2] (1+t) = 1) ∧
          (∀ s, edge e.1 s → e.2 < s → ∃ t, Relation.ReflTransGen edge s t ∧ t < s ∧
            T < t ∧ ordCompl[2] (1+t) = 1)) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        l.length ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ c hc hpow
  obtain ⟨A,T₁,hA⟩ := h₁ c hc hpow
  obtain ⟨B,T₂,hB⟩ := h₂ c hc hpow
  let T := max T₁ T₂
  let C := ∑ p ∈ c.primeFactors, c.factorization p
  refine ⟨T + 1 + C + A + B, ?_⟩
  intro a S b u children smaller marked high edge ha hfour hsub hp hbal l hel hch
  have lo (x) (hx : x ∈ S) : 2 < x := (Finset.mem_Icc.mp (hsub hx)).1
  have prime (x) (hx : x ∈ S) := (hp x hx).1
  have down {x y : ℕ} (h : Graph S x y) : y < x := by
    have le := path_le lo prime (Relation.ReflTransGen.single h)
    have ne : y ≠ x := by
      rintro rfl
      exact (prime y h.1).not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr h.2.2)
    omega
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
  have uniq {x y z : ℕ} (h : Graph S x z) (k : Graph S y z) : x = y :=
    unique_parent hb lo hp hbal h.2.1 h.1 k.1 h.2.2 k.2.2
  have self (e : ℕ × ℕ) (he : e ∈ l) : Graph S e.1 e.2 := by
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp (hel e he).1
    obtain ⟨hq,hr⟩ := fibre_mem (F := smaller) hm
    obtain ⟨hchild,_⟩ := Finset.mem_filter.mp hr
    exact ⟨hq,Finset.mem_filter.mp hchild⟩
  have chain : l.IsChain (Step (Graph S)) :=
    hch.imp_of_mem_imp fun e _ he _ h => ⟨self e he,h⟩
  let good (e : ℕ × ℕ) := LargeLeaves S T e
  let bad (e : ℕ × ℕ) : Bool := decide (¬good e)
  let dirty := l.filter bad
  let leaf (e : ℕ × ℕ) := Classical.epsilon (fun t =>
    SideLeaf S e t ∧ ¬(T < t ∧ ordCompl[2] (1+t) = 1))
  have witness (e) (he : e ∈ dirty) : SideLeaf S e (leaf e) ∧
      ¬(T < leaf e ∧ ordCompl[2] (1+leaf e) = 1) := by
    have h : ¬good e := of_decide_eq_true (List.mem_filter.mp he).2
    change ¬∀ t, SideLeaf S e t → _ at h
    push Not at h
    apply Classical.epsilon_spec (p := fun t => SideLeaf S e t ∧ ¬(T < t ∧ ordCompl[2] (1+t) = 1))
    obtain ⟨t, ht, hf⟩ := h
    exact ⟨t, ht, by simpa only [not_and] using hf⟩
  have nd : (dirty.map leaf).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.isChain_iff_pairwise.mp (chain.sublist (List.filter_sublist (p := bad)))).imp_of_mem
    intro e f he hf h eq
    obtain ⟨_, _, s, hs, hlt, walk⟩ := (witness e he).1
    obtain ⟨_, _, v, hv, _, rest⟩ := (witness f hf).1
    rw [← eq] at rest
    exact separate down uniq h.1 hs hlt.ne walk ((h.2.1.tail hv).trans rest)
  let nonM := S.filter (fun t => (∀ y, ¬Graph S t y) ∧ ordCompl[2] (1+t) ≠ 1)
  have supply := odd_balance_eq (by omega : 0 < a) hc
    (fun x hx => ⟨prime x hx, by have := lo x hx; omega⟩) hbal
  have ncard : nonM.card ≤ C := bad_leaves hc.pos.ne' prime
    (fun x hx d => (hp x hx).2 (dvd_mul_of_dvd_right d _))
    (supply ▸ dvd_mul_left _ _)
  have count : dirty.length ≤ T + 1 + C := by
    have incl : (dirty.map leaf).toFinset ⊆ Finset.Iic T ∪ nonM := by
      intro t ht
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      obtain ⟨⟨hs,stop,_⟩,exc⟩ := witness e he
      apply Finset.mem_union.mpr
      by_cases small : leaf e ≤ T
      · exact Or.inl (Finset.mem_Iic.mpr small)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hs,stop,fun h => exc ⟨by omega,h⟩⟩)
    have n := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    rw [List.toFinset_card_of_nodup nd, List.length_map, Nat.card_Iic] at n
    omega
  let clean := l.filter (fun e => !(bad e))
  have props (e) (he : e ∈ clean) : good e := by
    have h := (List.mem_filter.mp he).2
    simpa [bad] using h
  let direct (e : ℕ × ℕ) : Bool := decide (∃ s, Graph S e.1 s ∧ e.2 < s ∧ ∀ y, ¬Graph S s y)
  have cchain : clean.IsChain (Step (Graph S)) := chain.sublist List.filter_sublist
  have give (t : List (ℕ × ℕ)) (hs : t.Sublist clean) :
      t.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2^2 ≤ e.2) :=
    (cchain.sublist hs).imp_of_mem_imp fun _ _ _ _ h => h.2
  have first : (clean.filter direct).length ≤ A := by
    apply hA a S ha hfour hsub hp hbal _ _ (give _ List.filter_sublist)
    intro e he
    obtain ⟨hc',hd⟩ := List.mem_filter.mp he
    obtain ⟨s,hs,hlt,stop⟩ := of_decide_eq_true hd
    have hh := props e hc' s ⟨hs.2.1, stop, s,hs,hlt,.refl⟩
    exact ⟨hel e (List.mem_filter.mp hc').1, fun v hv hl t ht hw hstop => by
      have h := props e hc' t ⟨ht,hstop,v,hv,hl,hw⟩
      exact ⟨lt_of_le_of_lt (le_max_left _ _) h.1,h.2⟩,
      s,hs,hlt,hh.2⟩
  have second : (clean.filter (fun e => !(direct e))).length ≤ B := by
    apply hB a S ha hfour hsub hp hbal _ _ (give _ List.filter_sublist)
    intro e he
    obtain ⟨hc',hd⟩ := List.mem_filter.mp he
    refine ⟨hel e (List.mem_filter.mp hc').1, fun v hv hl t ht hw hstop => by
      have h := props e hc' t ⟨ht,hstop,v,hv,hl,hw⟩
      exact ⟨lt_of_le_of_lt (le_max_right _ _) h.1,h.2⟩, ?_⟩
    intro s hs hlt
    have ex : ∃ y, Graph S s y := by
      by_contra noChild
      have stop (y : ℕ) : ¬Graph S s y := fun h => noChild ⟨y,h⟩
      have hd' : direct e = true := decide_eq_true ⟨s, hs, hlt, stop⟩
      simp [hd'] at hd
    obtain ⟨y,hy⟩ := ex
    obtain ⟨t,ht,walk,stop⟩ := terminal_exists down y hy.2.1
    have walk' : Reach (Graph S) s t := Relation.ReflTransGen.head (r := Graph S) hy walk
    have ht' := props e hc' t ⟨ht,stop,s,hs,hlt,walk'⟩
    exact ⟨t,walk',lt_of_le_of_lt (path_bound down walk) (down hy),
      lt_of_le_of_lt (le_max_right _ _) ht'.1,ht'.2⟩
  have totals : l.length = dirty.length + clean.length := split_length bad l
  have parts := split_length direct clean
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R1
