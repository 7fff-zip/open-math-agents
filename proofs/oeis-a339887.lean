import OMAStatements.S_oeis_a339887

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a339887

namespace A339887Proof

/-! ## Section 1: Prime indexing helpers -/

noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nthPrime_inj {i j : ℕ} (h : nthPrime i = nthPrime j) : i = j :=
  nthPrime_strictMono.injective h

lemma primeCounting_nthPrime (i : ℕ) : (nthPrime i).primeCounting = i + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos (nthPrime_prime i)]
  rw [nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i]

lemma primeCounting_pos_of_prime {p : ℕ} (hp : p.Prime) : 1 ≤ p.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos hp]
  omega

lemma nthPrime_primeCounting_sub_one {p : ℕ} (hp : p.Prime) :
    nthPrime (p.primeCounting - 1) = p := by
  have hpc : p.primeCounting = Nat.count Nat.Prime p + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, if_pos hp]
  rw [hpc, Nat.add_sub_cancel]
  exact Nat.nth_count hp

lemma prime_ne_mul_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p ≠ q * r := by
  intro h
  have hnp : ¬ (q * r).Prime := Nat.not_prime_mul hq.ne_one hr.ne_one
  exact hnp (h ▸ hp)

lemma nthPrime_mul_inj {i j a b : ℕ} (hij : i < j) (hab : a < b)
    (heq : nthPrime i * nthPrime j = nthPrime a * nthPrime b) : i = a ∧ j = b := by
  have hi : (nthPrime i).Prime := nthPrime_prime i
  have ha : (nthPrime a).Prime := nthPrime_prime a
  have hb : (nthPrime b).Prime := nthPrime_prime b
  have hdvd : nthPrime i ∣ nthPrime a * nthPrime b := heq ▸ dvd_mul_right _ _
  have hia : i = a ∨ i = b := by
    rcases hi.dvd_mul.mp hdvd with h1 | h2
    · left; exact nthPrime_inj ((Nat.prime_dvd_prime_iff_eq hi ha).mp h1)
    · right; exact nthPrime_inj ((Nat.prime_dvd_prime_iff_eq hi hb).mp h2)
  have hdvd2 : nthPrime a ∣ nthPrime i * nthPrime j := heq.symm ▸ dvd_mul_right _ _
  have hai : a = i ∨ a = j := by
    rcases ha.dvd_mul.mp hdvd2 with h1 | h2
    · left; exact nthPrime_inj ((Nat.prime_dvd_prime_iff_eq ha hi).mp h1)
    · right; exact nthPrime_inj ((Nat.prime_dvd_prime_iff_eq ha (nthPrime_prime j)).mp h2)
  have hia_eq : i = a := by omega
  subst hia_eq
  have hjb : nthPrime j = nthPrime b := Nat.eq_of_mul_eq_mul_left hi.pos heq
  exact ⟨rfl, nthPrime_inj hjb⟩

lemma count_map_primeCounting (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (i : ℕ) :
    (l.map Nat.primeCounting).count (i + 1) = l.count (nthPrime i) := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hl q (by simp [hq])
    simp only [List.map_cons, List.count_cons, ih ht]
    congr 1
    by_cases h : p = nthPrime i
    · subst h; simp [primeCounting_nthPrime]
    · have hne : p.primeCounting ≠ i + 1 := by
        intro hpc
        apply h
        have := nthPrime_primeCounting_sub_one hp
        rw [hpc, Nat.add_sub_cancel] at this
        exact this.symm
      simp [beq_iff_eq, h, hne]

lemma prod_nthPrime_pow_count (M : ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, p.Prime ∧ p.primeCounting ≤ M) :
    (∏ i : Fin M, (nthPrime i.val) ^ (l.count (nthPrime i.val))) = l.prod := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have ⟨hp, hpm⟩ := hl p (by simp)
    have ht : ∀ q ∈ t, q.Prime ∧ q.primeCounting ≤ M := fun q hq => hl q (by simp [hq])
    have hp_pos : 1 ≤ p.primeCounting := primeCounting_pos_of_prime hp
    let k : Fin M := ⟨p.primeCounting - 1, by omega⟩
    have hk : nthPrime k.val = p := nthPrime_primeCounting_sub_one hp
    have hcount : ∀ i : Fin M,
        (p :: t).count (nthPrime i.val) = t.count (nthPrime i.val) + if i = k then 1 else 0 := by
      intro i
      rw [List.count_cons]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · have hne : p ≠ nthPrime i.val := by
          intro heq
          apply hik
          exact Fin.ext (nthPrime_inj (heq.symm.trans hk.symm))
        simp [beq_iff_eq, hne, hik]
    calc
      (∏ i : Fin M, (nthPrime i.val) ^ ((p :: t).count (nthPrime i.val)))
          = ∏ i : Fin M, ((nthPrime i.val) ^ (t.count (nthPrime i.val)) *
              (nthPrime i.val) ^ (if i = k then 1 else 0)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hcount i, pow_add]
      _ = (∏ i : Fin M, (nthPrime i.val) ^ (t.count (nthPrime i.val))) *
            (∏ i : Fin M, (nthPrime i.val) ^ (if i = k then 1 else 0)) :=
            Finset.prod_mul_distrib
      _ = t.prod * nthPrime k.val := by
            rw [ih ht]
            congr 1
            rw [Finset.prod_eq_single k]
            · simp
            · intro i _ hik; simp [hik]
            · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
      _ = (p :: t).prod := by rw [hk, List.prod_cons, mul_comm]

lemma factorization_prod_nthPrime_pow (M : ℕ) (f : Fin M → ℕ) (k : Fin M) :
    (∏ i : Fin M, (nthPrime i.val) ^ (f i)).factorization (nthPrime k.val) = f k := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin M)), (nthPrime i.val) ^ (f i) ≠ 0 := by
    intro i _
    exact pow_ne_zero _ (nthPrime_prime i.val).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single k]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (nthPrime_prime k.val).factorization_self, mul_one]
  · intro i _ hik
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hne' : nthPrime i.val ≠ nthPrime k.val := fun h => hik (Fin.ext (nthPrime_inj h))
    rw [Nat.Prime.factorization (nthPrime_prime i.val), Finsupp.single_apply, if_neg hne', mul_zero]
  · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs

/-! ## Section 2: Bijection between factorizations and symmetric matrices -/

def IsSymMat (M : ℕ) (c : Fin M → ℕ) (A : Fin M → Fin M → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j : Fin M, A i j = c i)

noncomputable def matToMultiset (M : ℕ) (A : Fin M → Fin M → ℕ) : Multiset ℕ :=
  (∑ i : Fin M, Multiset.replicate (A i i) (nthPrime i.val)) +
  (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
    Multiset.replicate (A p.1 p.2) (nthPrime p.1.val * nthPrime p.2.val))

noncomputable def multisetToMat (M : ℕ) (m : Multiset ℕ) (i j : Fin M) : ℕ :=
  if i = j then m.count (nthPrime i.val)
  else m.count (nthPrime i.val * nthPrime j.val)

lemma multisetToMat_symm (M : ℕ) (m : Multiset ℕ) (i j : Fin M) :
    multisetToMat M m i j = multisetToMat M m j i := by
  unfold multisetToMat
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

lemma count_matToMultiset_prime (M : ℕ) (A : Fin M → Fin M → ℕ) (k : Fin M) :
    (matToMultiset M A).count (nthPrime k.val) = A k k := by
  unfold matToMultiset
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum']
  have h1 : (∑ i : Fin M, (Multiset.replicate (A i i) (nthPrime i.val)).count (nthPrime k.val)) = A k k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [Multiset.count_replicate]
      have hne : nthPrime i.val ≠ nthPrime k.val := fun h => hik (Fin.ext (nthPrime_inj h))
      simp [hne]
    · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
      (Multiset.replicate (A p.1 p.2) (nthPrime p.1.val * nthPrime p.2.val)).count (nthPrime k.val)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Multiset.count_replicate]
    have hne : nthPrime p.1.val * nthPrime p.2.val ≠ nthPrime k.val :=
      (prime_ne_mul_primes (nthPrime_prime k.val) (nthPrime_prime p.1.val) (nthPrime_prime p.2.val)).symm
    simp [hne]
  rw [h1, h2, add_zero]

lemma count_matToMultiset_mul (M : ℕ) (A : Fin M → Fin M → ℕ) {i j : Fin M} (hij : i < j) :
    (matToMultiset M A).count (nthPrime i.val * nthPrime j.val) = A i j := by
  unfold matToMultiset
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum']
  have h1 : (∑ k : Fin M, (Multiset.replicate (A k k) (nthPrime k.val)).count
      (nthPrime i.val * nthPrime j.val)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Multiset.count_replicate]
    have hne : nthPrime k.val ≠ nthPrime i.val * nthPrime j.val :=
      prime_ne_mul_primes (nthPrime_prime k.val) (nthPrime_prime i.val) (nthPrime_prime j.val)
    simp [hne]
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
      (Multiset.replicate (A p.1 p.2) (nthPrime p.1.val * nthPrime p.2.val)).count
        (nthPrime i.val * nthPrime j.val)) = A i j := by
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p hp hne
      rw [Multiset.count_replicate]
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hmul_ne : nthPrime p.1.val * nthPrime p.2.val ≠ nthPrime i.val * nthPrime j.val := by
        intro heq
        have ⟨h1', h2'⟩ := nthPrime_mul_inj hp_lt hij heq
        apply hne
        exact Prod.ext (Fin.ext h1') (Fin.ext h2')
      simp [hmul_ne]
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hmem
  rw [h1, h2, zero_add]

lemma multisetToMat_matToMultiset (M : ℕ) (A : Fin M → Fin M → ℕ) (hsym : ∀ i j, A i j = A j i) :
    multisetToMat M (matToMultiset M A) = A := by
  funext i j
  unfold multisetToMat
  by_cases h : i = j
  · subst h; simp [count_matToMultiset_prime]
  · simp only [if_neg h]
    rcases lt_or_gt_of_ne h with hij | hji
    · exact count_matToMultiset_mul M A hij
    · rw [mul_comm, count_matToMultiset_mul M A hji, hsym]

lemma mem_matToMultiset_valid (M : ℕ) (A : Fin M → Fin M → ℕ) {x : ℕ}
    (hx : x ∈ matToMultiset M A) :
    Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q := by
  unfold matToMultiset at hx
  rcases Multiset.mem_add.mp hx with h1 | h2
  · rw [Multiset.mem_sum] at h1
    rcases h1 with ⟨i, _, hi⟩
    rw [Multiset.mem_replicate] at hi
    left; exact hi.2 ▸ nthPrime_prime i.val
  · rw [Multiset.mem_sum] at h2
    rcases h2 with ⟨p, hp, hxp⟩
    rw [Multiset.mem_replicate] at hxp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    right
    refine ⟨nthPrime p.1.val, nthPrime p.2.val, nthPrime_prime _, nthPrime_prime _, ?_, hxp.2⟩
    exact ne_of_lt (nthPrime_strictMono hlt)

lemma prod_matToMultiset (M : ℕ) (A : Fin M → Fin M → ℕ) (hsym : ∀ i j, A i j = A j i) :
    (matToMultiset M A).prod = ∏ i : Fin M, (nthPrime i.val) ^ (∑ j : Fin M, A i j) := by
  unfold matToMultiset
  rw [Multiset.prod_add, Multiset.prod_sum, Multiset.prod_sum]
  simp only [Multiset.prod_replicate]
  have hsplit :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (nthPrime p.1.val * nthPrime p.2.val) ^ (A p.1 p.2)) =
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (nthPrime p.1.val) ^ (A p.1 p.2)) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (nthPrime p.2.val) ^ (A p.1 p.2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => mul_pow _ _ _
  have hpart1 :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (nthPrime p.1.val) ^ (A p.1 p.2)) =
      ∏ i : Fin M, (nthPrime i.val) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j), A i j) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
  have hpart2 :
      (∏ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 < p.2),
        (nthPrime p.2.val) ^ (A p.1 p.2)) =
      ∏ i : Fin M, (nthPrime i.val) ^ (∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i), A i j) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => hsym j i
  rw [hsplit, hpart1, hpart2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  have htri : ∑ j : Fin M, A i j =
      (∑ j : Fin M, if j = i then A i j else 0) +
      ((∑ j : Fin M, if i < j then A i j else 0) +
       (∑ j : Fin M, if j < i then A i j else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | heq | hgt
    · have h1 : ¬ (j = i) := ne_of_lt hlt
      have h2 : ¬ (i < j) := not_lt_of_gt hlt
      simp [hlt, h1, h2]
    · subst heq
      simp
    · have h1 : ¬ (j = i) := ne_of_gt hgt
      have h2 : ¬ (j < i) := not_lt_of_gt hgt
      simp [hgt, h1, h2]
  rw [htri, Finset.sum_ite_eq' Finset.univ i (fun j => A i j)]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_filter]

lemma matToMultiset_multisetToMat {n : ℕ} (hn : 1 ≤ n) {m : Multiset ℕ}
    (hvalid : ∀ x ∈ m, Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q)
    (hprod : m.prod = n) :
    matToMultiset n.primeCounting (multisetToMat n.primeCounting m) = m := by
  set M := n.primeCounting
  ext x
  by_cases h1 : ∃ i : Fin M, x = nthPrime i.val
  · rcases h1 with ⟨i, rfl⟩
    rw [count_matToMultiset_prime]
    simp [multisetToMat]
  · by_cases h2 : ∃ i j : Fin M, i < j ∧ x = nthPrime i.val * nthPrime j.val
    · rcases h2 with ⟨i, j, hij, rfl⟩
      rw [count_matToMultiset_mul M _ hij]
      have hne : i ≠ j := ne_of_lt hij
      simp [multisetToMat, hne]
    · have hleft : (matToMultiset M (multisetToMat M m)).count x = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        unfold matToMultiset at hmem
        rcases Multiset.mem_add.mp hmem with ha | hb
        · rw [Multiset.mem_sum] at ha
          rcases ha with ⟨i, _, hi⟩
          rw [Multiset.mem_replicate] at hi
          exact h1 ⟨i, hi.2⟩
        · rw [Multiset.mem_sum] at hb
          rcases hb with ⟨p, hp, hxp⟩
          rw [Multiset.mem_replicate] at hxp
          exact h2 ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hxp.2⟩
      have hright : m.count x = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have hdvd : x ∣ n := hprod ▸ Multiset.dvd_prod hmem
        rcases hvalid x hmem with hxprime | ⟨p, q, hp, hq, hpq, hxeq⟩
        · have hle : x ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hpc_le : x.primeCounting ≤ M := Nat.monotone_primeCounting hle
          have hpc_pos : 1 ≤ x.primeCounting := primeCounting_pos_of_prime hxprime
          exact h1 ⟨⟨x.primeCounting - 1, by omega⟩, (nthPrime_primeCounting_sub_one hxprime).symm⟩
        · have hpdvd : p ∣ n := dvd_trans (hxeq ▸ dvd_mul_right p q) hdvd
          have hqdvd : q ∣ n := dvd_trans (hxeq ▸ dvd_mul_left q p) hdvd
          have hp_le : p.primeCounting ≤ M := Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hpdvd)
          have hq_le : q.primeCounting ≤ M := Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hqdvd)
          have hp_pos : 1 ≤ p.primeCounting := primeCounting_pos_of_prime hp
          have hq_pos : 1 ≤ q.primeCounting := primeCounting_pos_of_prime hq
          let i : Fin M := ⟨p.primeCounting - 1, by omega⟩
          let j : Fin M := ⟨q.primeCounting - 1, by omega⟩
          have hi : nthPrime i.val = p := nthPrime_primeCounting_sub_one hp
          have hj : nthPrime j.val = q := nthPrime_primeCounting_sub_one hq
          have hij_ne : i ≠ j := by
            intro heq; apply hpq; rw [← hi, ← hj, heq]
          rcases lt_or_gt_of_ne hij_ne with hij | hji
          · exact h2 ⟨i, j, hij, by rw [hi, hj, hxeq]⟩
          · exact h2 ⟨j, i, hji, by rw [hi, hj, hxeq, mul_comm]⟩
      rw [hleft, hright]

noncomputable def primeCountVec (n : ℕ) (i : Fin n.primeCounting) : ℕ :=
  (↑(n.primeFactorsList.map Nat.primeCounting) : Multiset ℕ).count (i.val + 1)

lemma prod_nthPrime_pow_primeCountVec {n : ℕ} (hn : 1 ≤ n) :
    (∏ i : Fin n.primeCounting, (nthPrime i.val) ^ (primeCountVec n i)) = n := by
  have hl : ∀ p ∈ n.primeFactorsList, p.Prime ∧ p.primeCounting ≤ n.primeCounting := by
    intro p hp
    have hmem := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact ⟨hmem.1, Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hmem.2)⟩
  have hpc : ∀ i : Fin n.primeCounting, primeCountVec n i = n.primeFactorsList.count (nthPrime i.val) := by
    intro i
    unfold primeCountVec
    rw [Multiset.coe_count]
    exact count_map_primeCounting n.primeFactorsList (fun p hp => (hl p hp).1) i.val
  simp_rw [hpc]
  rw [prod_nthPrime_pow_count n.primeCounting n.primeFactorsList hl]
  exact Nat.prod_primeFactorsList (by omega)

noncomputable def factorEquivSymMat {n : ℕ} (hn : 1 ≤ n) :
    {m : Multiset ℕ //
      (∀ x ∈ m, Nat.Prime x ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p * q) ∧ m.prod = n} ≃
    {A : Fin n.primeCounting → Fin n.primeCounting → ℕ //
      IsSymMat n.primeCounting (primeCountVec n) A} where
  toFun m := ⟨multisetToMat n.primeCounting m.1, by
    refine ⟨multisetToMat_symm _ _, fun k => ?_⟩
    have hprod_eq : (∏ i : Fin n.primeCounting,
        (nthPrime i.val) ^ (∑ j : Fin n.primeCounting, multisetToMat n.primeCounting m.1 i j)) =
        ∏ i : Fin n.primeCounting, (nthPrime i.val) ^ (primeCountVec n i) := by
      rw [← prod_matToMultiset _ _ (multisetToMat_symm _ _),
          matToMultiset_multisetToMat hn m.2.1 m.2.2, m.2.2, prod_nthPrime_pow_primeCountVec hn]
    have hfac := congrArg (fun x => x.factorization (nthPrime k.val)) hprod_eq
    simpa only [factorization_prod_nthPrime_pow] using hfac⟩
  invFun A := ⟨matToMultiset n.primeCounting A.1, by
    refine ⟨fun x hx => mem_matToMultiset_valid _ _ hx, ?_⟩
    rw [prod_matToMultiset _ _ A.2.1]
    simp_rw [A.2.2]
    exact prod_nthPrime_pow_primeCountVec hn⟩
  left_inv m := Subtype.ext (matToMultiset_multisetToMat hn m.2.1 m.2.2)
  right_inv A := Subtype.ext (multisetToMat_matToMultiset _ _ A.2.1)

/-! ## Section 3: Fomin growth diagram local rules and symmetric RSK bijection -/

def Interlaces (μ lam : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, lam r ≤ μ r ∧ μ (r + 1) ≤ lam r

def fominFwd (lam μ ν : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => max (μ 0) (ν 0) + a
  | r + 1 => max (μ (r + 1)) (ν (r + 1)) + min (μ r) (ν r) - lam r

def fominBwdP (μ ν γ : ℕ → ℕ) : ℕ → ℕ :=
  fun r => min (μ r) (ν r) + max (μ (r + 1)) (ν (r + 1)) - γ (r + 1)

def fominBwdA (μ ν γ : ℕ → ℕ) : ℕ :=
  γ 0 - max (μ 0) (ν 0)

lemma fominFwd_comm (lam μ ν : ℕ → ℕ) (a : ℕ) :
    fominFwd lam μ ν a = fominFwd lam ν μ a := by
  funext r; cases r <;> simp [fominFwd, max_comm, min_comm]

lemma fominBwdP_comm (μ ν γ : ℕ → ℕ) :
    fominBwdP μ ν γ = fominBwdP ν μ γ := by
  funext r; simp [fominBwdP, max_comm, min_comm]

lemma fominBwdA_comm (μ ν γ : ℕ → ℕ) :
    fominBwdA μ ν γ = fominBwdA ν μ γ := by
  simp [fominBwdA, max_comm]

lemma fominFwd_interlaces_left {lam μ ν : ℕ → ℕ}
    (hμ : Interlaces μ lam) (hν : Interlaces ν lam) (a : ℕ) :
    Interlaces (fominFwd lam μ ν a) μ := by
  intro r
  constructor
  · cases r with
    | zero => simp [fominFwd]; omega
    | succ r =>
      have h1 := (hμ r).1
      have h2 := (hν r).1
      simp only [fominFwd]
      omega
  · have h1 := (hμ r).2
    have h2 := (hν r).2
    have h3 := (hμ r).1
    have h4 := (hν r).1
    simp only [fominFwd]
    omega

lemma fominFwd_interlaces_right {lam μ ν : ℕ → ℕ}
    (hμ : Interlaces μ lam) (hν : Interlaces ν lam) (a : ℕ) :
    Interlaces (fominFwd lam μ ν a) ν := by
  rw [fominFwd_comm]
  exact fominFwd_interlaces_left hν hμ a

lemma fominBwdP_interlaces_left {μ ν γ : ℕ → ℕ}
    (hμ : Interlaces γ μ) (hν : Interlaces γ ν) :
    Interlaces μ (fominBwdP μ ν γ) := by
  intro r
  have hμr := hμ r
  have hνr := hν r
  have hμs := hμ (r + 1)
  have hνs := hν (r + 1)
  simp only [fominBwdP]
  omega

lemma fominBwdP_interlaces_right {μ ν γ : ℕ → ℕ}
    (hμ : Interlaces γ μ) (hν : Interlaces γ ν) :
    Interlaces ν (fominBwdP μ ν γ) := by
  rw [fominBwdP_comm]
  exact fominBwdP_interlaces_left hν hμ

lemma fominBwdP_fominFwd {lam μ ν : ℕ → ℕ}
    (hμ : Interlaces μ lam) (hν : Interlaces ν lam) (a : ℕ) :
    fominBwdP μ ν (fominFwd lam μ ν a) = lam := by
  funext r
  have h1 := (hμ r).1
  have h2 := (hν r).1
  simp only [fominBwdP, fominFwd]
  omega

lemma fominBwdA_fominFwd (lam μ ν : ℕ → ℕ) (a : ℕ) :
    fominBwdA μ ν (fominFwd lam μ ν a) = a := by
  simp [fominBwdA, fominFwd]

lemma fominFwd_fominBwd {μ ν γ : ℕ → ℕ}
    (hμ : Interlaces γ μ) (hν : Interlaces γ ν) :
    fominFwd (fominBwdP μ ν γ) μ ν (fominBwdA μ ν γ) = γ := by
  funext r
  cases r with
  | zero =>
    have h1 := (hμ 0).1
    have h2 := (hν 0).1
    simp only [fominFwd, fominBwdA]
    omega
  | succ r =>
    have h1 := (hμ r).2
    have h2 := (hν r).2
    have h3 := (hμ (r + 1)).1
    have h4 := (hν (r + 1)).1
    simp only [fominFwd, fominBwdP]
    omega

lemma fominFwd_sum_general {lam μ ν : ℕ → ℕ}
    (hμ : Interlaces μ lam) (hν : Interlaces ν lam) (a N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), fominFwd lam μ ν a r) + (∑ r ∈ Finset.range N, lam r) =
      (∑ r ∈ Finset.range N, μ r) + (∑ r ∈ Finset.range N, ν r) + max (μ N) (ν N) + a := by
  induction N with
  | zero => simp [fominFwd]
  | succ N ih =>
    rw [Finset.sum_range_succ (fominFwd lam μ ν a), Finset.sum_range_succ lam,
        Finset.sum_range_succ μ, Finset.sum_range_succ ν]
    have h1 := (hμ N).1
    have h2 := (hν N).1
    have hf : fominFwd lam μ ν a (N + 1) = max (μ (N + 1)) (ν (N + 1)) + min (μ N) (ν N) - lam N := rfl
    omega

lemma interlaces_zero_left {lam : ℕ → ℕ} (h : Interlaces (fun _ => 0) lam) :
    lam = fun _ => 0 := by
  funext r
  have h0 : lam r ≤ 0 := (h r).1
  omega

lemma interlaces_support {μ lam : ℕ → ℕ} (h : Interlaces μ lam) {k : ℕ}
    (hlam : ∀ r, k ≤ r → lam r = 0) : ∀ r, k + 1 ≤ r → μ r = 0 := by
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    have := (h r).2
    have := hlam r (by omega)
    omega

lemma interlaces_antitone {μ lam : ℕ → ℕ} (h : Interlaces μ lam) : Antitone μ := by
  refine antitone_nat_of_succ_le fun r => ?_
  have := h r
  omega

def fwdGrid (A : ℕ → ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ)
  | 0, _ => fun _ => 0
  | _, 0 => fun _ => 0
  | i + 1, j + 1 => fominFwd (fwdGrid A i j) (fwdGrid A (i + 1) j) (fwdGrid A i (j + 1)) (A i j)

@[simp] lemma fwdGrid_zero_left (A : ℕ → ℕ → ℕ) (j : ℕ) :
    fwdGrid A 0 j = fun _ => 0 := by simp [fwdGrid]

@[simp] lemma fwdGrid_zero_right (A : ℕ → ℕ → ℕ) (i : ℕ) :
    fwdGrid A i 0 = fun _ => 0 := by cases i <;> simp [fwdGrid]

@[simp] lemma fwdGrid_succ_succ (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    fwdGrid A (i + 1) (j + 1) =
      fominFwd (fwdGrid A i j) (fwdGrid A (i + 1) j) (fwdGrid A i (j + 1)) (A i j) := by
  simp [fwdGrid]

lemma fwdGrid_symm {A : ℕ → ℕ → ℕ} (hsym : ∀ i j, A i j = A j i) (i j : ℕ) :
    fwdGrid A i j = fwdGrid A j i := by
  induction i generalizing j with
  | zero => simp
  | succ i ihi =>
    induction j with
    | zero => simp
    | succ j ihj =>
      simp only [fwdGrid_succ_succ]
      rw [ihi j, ihi (j + 1), ihj, hsym i j, fominFwd_comm]

lemma fwdGrid_interlaces (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    Interlaces (fwdGrid A (i + 1) j) (fwdGrid A i j) ∧
    Interlaces (fwdGrid A i (j + 1)) (fwdGrid A i j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      constructor <;> (intro r; simp)
    | succ j ihj =>
      constructor
      · rw [fwdGrid_succ_succ]
        exact fominFwd_interlaces_right ihj.1 ihj.2 (A 0 j)
      · intro r; simp
  | succ i ihi =>
    induction j with
    | zero =>
      constructor
      · intro r; simp
      · rw [fwdGrid_succ_succ]
        exact fominFwd_interlaces_left (ihi 0).1 (ihi 0).2 (A i 0)
    | succ j ihj =>
      constructor
      · rw [fwdGrid_succ_succ]
        exact fominFwd_interlaces_right ihj.1 ihj.2 (A (i + 1) j)
      · rw [fwdGrid_succ_succ]
        exact fominFwd_interlaces_left (ihi (j + 1)).1 (ihi (j + 1)).2 (A i (j + 1))

lemma fwdGrid_support_left (A : ℕ → ℕ → ℕ) (i j r : ℕ) (hr : i ≤ r) :
    fwdGrid A i j r = 0 := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    exact interlaces_support (fwdGrid_interlaces A i j).1 ih r hr

lemma fwdGrid_row_sum (A : ℕ → ℕ → ℕ) (M i j : ℕ) (hi : i < M) (hj : j ≤ M) :
    (∑ r ∈ Finset.range M, fwdGrid A (i + 1) j r) =
      (∑ r ∈ Finset.range M, fwdGrid A i j r) + (∑ k ∈ Finset.range j, A i k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := fominFwd_sum_general (fwdGrid_interlaces A i j).1 (fwdGrid_interlaces A i j).2 (A i j) M
    have h0 : fwdGrid A (i + 1) (j + 1) M = 0 := fwdGrid_support_left A (i + 1) (j + 1) M (by omega)
    have h1 : fwdGrid A (i + 1) j M = 0 := fwdGrid_support_left A (i + 1) j M (by omega)
    have h2 : fwdGrid A i (j + 1) M = 0 := fwdGrid_support_left A i (j + 1) M (by omega)
    rw [Finset.sum_range_succ (fominFwd _ _ _ _)] at hstep
    simp only [← fwdGrid_succ_succ] at hstep
    rw [h0, h1, h2] at hstep
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    omega

def bwdGrid (M : ℕ) (Q : ℕ → (ℕ → ℕ)) : ℕ → ℕ → (ℕ → ℕ)
  | 0, v => Q (M - v)
  | u + 1, 0 => Q (M - (u + 1))
  | u + 1, v + 1 => fominBwdP (bwdGrid M Q u (v + 1)) (bwdGrid M Q (u + 1) v) (bwdGrid M Q u v)

@[simp] lemma bwdGrid_edge_left (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (v : ℕ) :
    bwdGrid M Q 0 v = Q (M - v) := by simp [bwdGrid]

@[simp] lemma bwdGrid_edge_right (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u : ℕ) :
    bwdGrid M Q u 0 = Q (M - u) := by cases u <;> simp [bwdGrid]

@[simp] lemma bwdGrid_succ_succ (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u v : ℕ) :
    bwdGrid M Q (u + 1) (v + 1) =
      fominBwdP (bwdGrid M Q u (v + 1)) (bwdGrid M Q (u + 1) v) (bwdGrid M Q u v) := by
  simp [bwdGrid]

lemma bwdGrid_symm (M : ℕ) (Q : ℕ → (ℕ → ℕ)) (u v : ℕ) :
    bwdGrid M Q u v = bwdGrid M Q v u := by
  induction u generalizing v with
  | zero => simp
  | succ u ihu =>
    induction v with
    | zero => simp
    | succ v ihv =>
      simp only [bwdGrid_succ_succ]
      rw [ihu (v + 1), ihv, ihu v, fominBwdP_comm]

lemma bwdGrid_interlaces (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ : ∀ k < M, Interlaces (Q (k + 1)) (Q k)) (u v : ℕ) :
    (u < M → v ≤ M → Interlaces (bwdGrid M Q u v) (bwdGrid M Q (u + 1) v)) ∧
    (u ≤ M → v < M → Interlaces (bwdGrid M Q u v) (bwdGrid M Q u (v + 1))) := by
  induction u generalizing v with
  | zero =>
    induction v with
    | zero =>
      constructor
      · intro hu _; simp only [bwdGrid_edge_right, Nat.sub_zero]
        simpa [Nat.sub_add_cancel hu] using hQ (M - 1) (by omega)
      · intro _ hv; simp only [bwdGrid_edge_left, Nat.sub_zero]
        simpa [Nat.sub_add_cancel hv] using hQ (M - 1) (by omega)
    | succ v ihv =>
      constructor
      · intro hu hv
        rw [bwdGrid_succ_succ M Q 0 v]
        have h1 : Interlaces (bwdGrid M Q 0 v) (bwdGrid M Q 0 (v + 1)) := ihv.2 (by omega) (by omega)
        have h2 : Interlaces (bwdGrid M Q 0 v) (bwdGrid M Q 1 v) := ihv.1 hu (by omega)
        exact fominBwdP_interlaces_left h1 h2
      · intro _ hv
        simp only [bwdGrid_edge_left]
        have hsub : M - (v + 1) = M - (v + 2) + 1 := by omega
        rw [hsub]
        exact hQ (M - (v + 2)) (by omega)
  | succ u ihu =>
    induction v with
    | zero =>
      constructor
      · intro hu _
        simp only [bwdGrid_edge_right]
        have hsub : M - (u + 1) = M - (u + 2) + 1 := by omega
        rw [hsub]
        exact hQ (M - (u + 2)) (by omega)
      · intro hu hv
        rw [bwdGrid_succ_succ M Q u 0]
        have h1 := (ihu 0).1 (by omega) (by omega)
        have h2 := (ihu 0).2 (by omega) hv
        exact fominBwdP_interlaces_right h2 h1
    | succ v ihv =>
      constructor
      · intro hu hv
        rw [bwdGrid_succ_succ M Q (u + 1) v]
        have h2 : Interlaces (bwdGrid M Q (u + 1) v) (bwdGrid M Q (u + 1) (v + 1)) :=
          ihv.2 (by omega) (by omega)
        have h1' : Interlaces (bwdGrid M Q (u + 1) v) (bwdGrid M Q (u + 2) v) := ihv.1 hu (by omega)
        exact fominBwdP_interlaces_left h2 h1'
      · intro hu hv
        rw [bwdGrid_succ_succ M Q u (v + 1)]
        have h1 : Interlaces (bwdGrid M Q u (v + 1)) (bwdGrid M Q (u + 1) (v + 1)) :=
          (ihu (v + 1)).1 (by omega) (by omega)
        have h2' : Interlaces (bwdGrid M Q u (v + 1)) (bwdGrid M Q u (v + 2)) :=
          (ihu (v + 1)).2 (by omega) hv
        exact fominBwdP_interlaces_right h2' h1

lemma bwdGrid_zero_bottom (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ0 : Q 0 = fun _ => 0) (hQ : ∀ k < M, Interlaces (Q (k + 1)) (Q k))
    (v : ℕ) (hv : v ≤ M) : bwdGrid M Q M v = fun _ => 0 := by
  induction v with
  | zero => cases M <;> simp [hQ0]
  | succ v ih =>
    have hprev : bwdGrid M Q M v = fun _ => 0 := ih (by omega)
    have hint : Interlaces (bwdGrid M Q M v) (bwdGrid M Q M (v + 1)) :=
      (bwdGrid_interlaces M Q hQ M v).2 le_rfl (by omega)
    rw [hprev] at hint
    exact interlaces_zero_left hint

lemma bwdGrid_zero_right (M : ℕ) (Q : ℕ → (ℕ → ℕ))
    (hQ0 : Q 0 = fun _ => 0) (hQ : ∀ k < M, Interlaces (Q (k + 1)) (Q k))
    (u : ℕ) (hu : u ≤ M) : bwdGrid M Q u M = fun _ => 0 := by
  rw [bwdGrid_symm]
  exact bwdGrid_zero_bottom M Q hQ0 hQ u hu

def IsChain (M : ℕ) (c : Fin M → ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : Prop :=
  Q 0 = (fun _ => 0) ∧
  (∀ k : Fin M, Interlaces (Q k.succ) (Q k.castSucc)) ∧
  (∀ k : Fin M, (∑ r ∈ Finset.range M, Q k.succ r) = (∑ r ∈ Finset.range M, Q k.castSucc r) + c k)

def extA (M : ℕ) (A : Fin M → Fin M → ℕ) (i j : ℕ) : ℕ :=
  if h : i < M ∧ j < M then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

def extQ (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (k : ℕ) : ℕ → ℕ :=
  if h : k ≤ M then Q ⟨k, Nat.lt_succ_of_le h⟩ else fun _ => 0

def matToChain (M : ℕ) (A : Fin M → Fin M → ℕ) : Fin (M + 1) → (ℕ → ℕ) :=
  fun k => fwdGrid (extA M A) k.val M

def chainToMat (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (i j : Fin M) : ℕ :=
  fominBwdA
    (bwdGrid M (extQ M Q) (M - 1 - i.val) (M - j.val))
    (bwdGrid M (extQ M Q) (M - i.val) (M - 1 - j.val))
    (bwdGrid M (extQ M Q) (M - 1 - i.val) (M - 1 - j.val))

lemma extQ_interlaces {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) : ∀ k < M, Interlaces (extQ M Q (k + 1)) (extQ M Q k) := by
  intro k hk
  have hk1 : k + 1 ≤ M := hk
  have hk0 : k ≤ M := by omega
  simp only [extQ, dif_pos hk1, dif_pos hk0]
  exact hQ.2.1 ⟨k, hk⟩

lemma extQ_zero {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) : extQ M Q 0 = fun _ => 0 := by
  simp only [extQ, dif_pos (Nat.zero_le M)]
  exact hQ.1

lemma fwdGrid_of_chainToMat {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) :
    fwdGrid (extA M (chainToMat M Q)) i j = bwdGrid M (extQ M Q) (M - i) (M - j) := by
  induction i generalizing j with
  | zero =>
    simp only [fwdGrid_zero_left, Nat.sub_zero]
    exact (bwdGrid_zero_bottom M (extQ M Q) (extQ_zero hQ) (extQ_interlaces hQ) (M - j) (Nat.sub_le M j)).symm
  | succ i ihi =>
    induction j with
    | zero =>
      simp only [fwdGrid_zero_right, Nat.sub_zero]
      exact (bwdGrid_zero_right M (extQ M Q) (extQ_zero hQ) (extQ_interlaces hQ) (M - (i + 1)) (Nat.sub_le M _)).symm
    | succ j ihj =>
      rw [fwdGrid_succ_succ]
      rw [ihi j (by omega) (by omega), ihi (j + 1) (by omega) hj, ihj (by omega)]
      set u := M - 1 - i
      set v := M - 1 - j
      have hu1 : M - i = u + 1 := by omega
      have hv1 : M - j = v + 1 := by omega
      have hu0 : M - (i + 1) = u := by omega
      have hv0 : M - (j + 1) = v := by omega
      have hexta : extA M (chainToMat M Q) i j =
          fominBwdA (bwdGrid M (extQ M Q) u (v + 1)) (bwdGrid M (extQ M Q) (u + 1) v)
            (bwdGrid M (extQ M Q) u v) := by
        have hij : i < M ∧ j < M := ⟨by omega, by omega⟩
        simp only [extA, dif_pos hij, chainToMat, hu1, hv1]
        rfl
      rw [hu1, hv1, hu0, hv0, hexta, bwdGrid_succ_succ]
      have h1 : Interlaces (bwdGrid M (extQ M Q) u v) (bwdGrid M (extQ M Q) u (v + 1)) :=
        (bwdGrid_interlaces M (extQ M Q) (extQ_interlaces hQ) u v).2 (by omega) (by omega)
      have h2 : Interlaces (bwdGrid M (extQ M Q) u v) (bwdGrid M (extQ M Q) (u + 1) v) :=
        (bwdGrid_interlaces M (extQ M Q) (extQ_interlaces hQ) u v).1 (by omega) (by omega)
      exact fominFwd_fominBwd h1 h2

lemma bwdGrid_of_matToChain {M : ℕ} {c : Fin M → ℕ} {A : Fin M → Fin M → ℕ}
    (hA : IsSymMat M c A) (u v : ℕ) (hu : u ≤ M) (hv : v ≤ M) :
    bwdGrid M (extQ M (matToChain M A)) u v = fwdGrid (extA M A) (M - u) (M - v) := by
  have hsym_ext : ∀ i j, extA M A i j = extA M A j i := by
    intro i j
    unfold extA
    by_cases h : i < M ∧ j < M
    · have h' : j < M ∧ i < M := ⟨h.2, h.1⟩
      simp only [dif_pos h, dif_pos h']
      exact hA.1 ⟨i, h.1⟩ ⟨j, h.2⟩
    · have h' : ¬ (j < M ∧ i < M) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
      simp [h, h']
  induction u generalizing v with
  | zero =>
    simp only [bwdGrid_edge_left, Nat.sub_zero, extQ, dif_pos (Nat.sub_le M v), matToChain]
    exact fwdGrid_symm hsym_ext (M - v) M
  | succ u ihu =>
    induction v with
    | zero =>
      simp only [bwdGrid_edge_right, Nat.sub_zero, extQ, dif_pos (Nat.sub_le M (u + 1)), matToChain]
    | succ v ihv =>
      rw [bwdGrid_succ_succ]
      rw [ihu (v + 1) (by omega) hv, ihv (by omega), ihu v (by omega) (by omega)]
      set i := M - (u + 1)
      set j := M - (v + 1)
      have hi1 : M - u = i + 1 := by omega
      have hj1 : M - v = j + 1 := by omega
      rw [hi1, hj1, fwdGrid_succ_succ]
      exact fominBwdP_fominFwd (fwdGrid_interlaces (extA M A) i j).1
        (fwdGrid_interlaces (extA M A) i j).2 (extA M A i j)

def symMatEquivChain (M : ℕ) (c : Fin M → ℕ) :
    {A : Fin M → Fin M → ℕ // IsSymMat M c A} ≃
    {Q : Fin (M + 1) → (ℕ → ℕ) // IsChain M c Q} where
  toFun A := ⟨matToChain M A.1, by
    refine ⟨?_, ?_, ?_⟩
    · simp [matToChain]
    · intro k
      exact (fwdGrid_interlaces (extA M A.1) k.val M).1
    · intro k
      have hrow := fwdGrid_row_sum (extA M A.1) M k.val M k.isLt le_rfl
      have hsum : (∑ j ∈ Finset.range M, extA M A.1 k.val j) = c k := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => extA M A.1 k.val j) M]
        have : ∀ j : Fin M, extA M A.1 k.val j.val = A.1 k j := fun j => by
          simp [extA, k.isLt, j.isLt]
        simp_rw [this]
        exact A.2.2 k
      simpa only [matToChain, Fin.val_succ, Fin.val_castSucc, hsum] using hrow⟩
  invFun Q := ⟨chainToMat M Q.1, by
    refine ⟨fun i j => ?_, fun k => ?_⟩
    · simp only [chainToMat]
      rw [bwdGrid_symm M (extQ M Q.1) (M - 1 - i.val) (M - j.val),
          bwdGrid_symm M (extQ M Q.1) (M - i.val) (M - 1 - j.val),
          bwdGrid_symm M (extQ M Q.1) (M - 1 - i.val) (M - 1 - j.val),
          fominBwdA_comm]
    · have hrow := fwdGrid_row_sum (extA M (chainToMat M Q.1)) M k.val M k.isLt le_rfl
      have h1 : fwdGrid (extA M (chainToMat M Q.1)) (k.val + 1) M = Q.1 k.succ := by
        rw [fwdGrid_of_chainToMat Q.2 (k.val + 1) M (by omega) le_rfl, Nat.sub_self,
            bwdGrid_edge_right, Nat.sub_sub_self (by omega)]
        simp only [extQ, dif_pos (show k.val + 1 ≤ M by omega)]
        rfl
      have h2 : fwdGrid (extA M (chainToMat M Q.1)) k.val M = Q.1 k.castSucc := by
        rw [fwdGrid_of_chainToMat Q.2 k.val M (by omega) le_rfl, Nat.sub_self,
            bwdGrid_edge_right, Nat.sub_sub_self (by omega)]
        simp only [extQ, dif_pos (show k.val ≤ M by omega)]
        rfl
      rw [h1, h2, Q.2.2.2 k] at hrow
      have hsum : (∑ j ∈ Finset.range M, extA M (chainToMat M Q.1) k.val j) =
          ∑ j : Fin M, chainToMat M Q.1 k j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => extA M (chainToMat M Q.1) k.val j) M]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [extA, k.isLt, j.isLt]
      omega⟩
  left_inv A := by
    apply Subtype.ext
    funext i j
    simp only [chainToMat]
    rw [bwdGrid_of_matToChain A.2 (M - 1 - i.val) (M - j.val) (by omega) (by omega),
        bwdGrid_of_matToChain A.2 (M - i.val) (M - 1 - j.val) (by omega) (by omega),
        bwdGrid_of_matToChain A.2 (M - 1 - i.val) (M - 1 - j.val) (by omega) (by omega)]
    have hi1 : M - (M - 1 - i.val) = i.val + 1 := by omega
    have hj1 : M - (M - 1 - j.val) = j.val + 1 := by omega
    have hi0 : M - (M - i.val) = i.val := by omega
    have hj0 : M - (M - j.val) = j.val := by omega
    rw [hi1, hj1, hi0, hj0, fwdGrid_succ_succ, fominBwdA_fominFwd]
    simp [extA, i.isLt, j.isLt]
  right_inv Q := by
    apply Subtype.ext
    funext k
    simp only [matToChain]
    rw [fwdGrid_of_chainToMat Q.2 k.val M (Nat.le_of_lt_succ k.isLt) le_rfl, Nat.sub_self,
        bwdGrid_edge_right, Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt)]
    simp only [extQ, dif_pos (Nat.le_of_lt_succ k.isLt)]

/-! ## Section 4: Bijection between interlacing chains and SSYTs -/

lemma sorted_getD_le_iff {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) {j k : ℕ} (hj : j < l.length) :
    l.getD j 0 ≤ k ↔ j < (l.filter (fun x => decide (x ≤ k))).length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hak : a ≤ k
    · simp only [List.filter_cons, decide_eq_true hak, ↓reduceIte, List.length_cons]
      cases j with
      | zero => simp [hak]
      | succ j =>
        simp only [List.getD_cons_succ, List.length_cons] at hj ⊢
        rw [ih hl.2 (by omega)]
        omega
    · have hnil : (a :: t).filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hak
        · have := hl.1 x hxt
          omega
      rw [hnil]
      simp only [List.length_nil, Nat.not_lt_zero, iff_false]
      cases j with
      | zero => simpa using hak
      | succ j =>
        simp only [List.getD_cons_succ, List.length_cons] at hj ⊢
        have hmem : t.getD j 0 ∈ t := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp
        have := hl.1 _ hmem
        omega

lemma sorted_eq_of_count_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hc : ∀ x, l₁.count x = l₂.count x) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have := hc b
      simp at this
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have := hc a
      simp at this
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha_mem : a ∈ b :: t₂ := by
        rw [← List.count_pos_iff, ← hc a]
        simp
      have hb_mem : b ∈ a :: t₁ := by
        rw [← List.count_pos_iff, hc b]
        simp
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ht
        · exact le_rfl
        · exact h₂.1 a ht
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | ht
        · exact le_rfl
        · exact h₁.1 b ht
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      have := hc x
      simp only [List.count_cons] at this
      omega

def rowPrefix (q : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => rowPrefix q m ++ List.replicate (q (m + 1) - q m) (m + 1)

lemma rowPrefix_length {q : ℕ → ℕ} (hq0 : q 0 = 0) (m : ℕ)
    (hmono : ∀ k < m, q k ≤ q (k + 1)) :
    (rowPrefix q m).length = q m := by
  induction m with
  | zero => simp [rowPrefix, hq0]
  | succ m ih =>
    simp only [rowPrefix, List.length_append, List.length_replicate]
    rw [ih (fun k hk => hmono k (by omega))]
    have := hmono m (Nat.lt_succ_self m)
    omega

lemma rowPrefix_mem {q : ℕ → ℕ} (m : ℕ) {x : ℕ} (hx : x ∈ rowPrefix q m) :
    1 ≤ x ∧ x ≤ m := by
  induction m with
  | zero => simp [rowPrefix] at hx
  | succ m ih =>
    simp only [rowPrefix, List.mem_append, List.mem_replicate] at hx
    rcases hx with h1 | ⟨_, rfl⟩
    · have := ih h1; omega
    · omega

lemma rowPrefix_pairwise {q : ℕ → ℕ} (m : ℕ) :
    (rowPrefix q m).Pairwise (· ≤ ·) := by
  induction m with
  | zero => simp [rowPrefix]
  | succ m ih =>
    simp only [rowPrefix, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb => ?_⟩
    have ha' := rowPrefix_mem m ha
    rw [List.mem_replicate] at hb
    omega

lemma rowPrefix_filter_length {q : ℕ → ℕ} (hq0 : q 0 = 0) (m : ℕ)
    (hmono : ∀ k < m, q k ≤ q (k + 1)) (k : ℕ) :
    ((rowPrefix q m).filter (fun x => decide (x ≤ k))).length = q (min k m) := by
  induction m with
  | zero => simp [rowPrefix, hq0]
  | succ m ih =>
    simp only [rowPrefix, List.filter_append, List.length_append]
    rw [ih (fun j hj => hmono j (by omega))]
    by_cases hkm : m + 1 ≤ k
    · have hfilt : (List.replicate (q (m + 1) - q m) (m + 1)).filter (fun x => decide (x ≤ k)) =
          List.replicate (q (m + 1) - q m) (m + 1) := by
        rw [List.filter_eq_self]
        intro x hx
        rw [List.mem_replicate] at hx
        simp [hx.2, hkm]
      rw [hfilt, List.length_replicate, min_eq_right (by omega), min_eq_right hkm]
      have := hmono m (Nat.lt_succ_self m)
      omega
    · have hfilt : (List.replicate (q (m + 1) - q m) (m + 1)).filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_replicate] at hx
        simp [hx.2, hkm]
      rw [hfilt, List.length_nil, add_zero, min_eq_left (by omega), min_eq_left (by omega)]

lemma rowPrefix_count {q : ℕ → ℕ} (m k : ℕ) :
    (rowPrefix q m).count (k + 1) = if k < m then q (k + 1) - q k else 0 := by
  induction m with
  | zero => simp [rowPrefix]
  | succ m ih =>
    simp only [rowPrefix, List.count_append, List.count_replicate, ih]
    by_cases hkm : k = m
    · subst hkm; simp
    · by_cases hlt : k < m
      · have hlt' : k < m + 1 := by omega
        simp [hlt, hlt', Ne.symm hkm]
      · have hlt' : ¬ (k < m + 1) := by omega
        simp [hlt, hlt', Ne.symm hkm]

lemma downward_closed_range {S : Finset ℕ}
    (hdown : ∀ a b, b ∈ S → a < b → a ∈ S) (r : ℕ) :
    r < S.card ↔ r ∈ S := by
  have hEq : S = Finset.range S.card := by
    by_contra hne
    have hcard : S.card = (Finset.range S.card).card := by simp
    have hnot : ¬ (S ⊆ Finset.range S.card) := by
      intro hsub'
      exact hne (Finset.eq_of_subset_of_card_le hsub' (by simp))
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨x, hxS, hxnot⟩
    rw [Finset.mem_range] at hxnot
    have hrange_sub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hdown y x hxS hlt
      · exact hxS
    have hle := Finset.card_le_card hrange_sub
    rw [Finset.card_range] at hle
    omega
  conv_rhs => rw [hEq, Finset.mem_range]

lemma chain_support {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (k : Fin (M + 1)) (r : ℕ) (hr : k.val ≤ r) : Q k r = 0 := by
  rcases k with ⟨k, hk⟩
  induction k generalizing r with
  | zero =>
    have := congrFun hQ.1 r
    exact this
  | succ k ih =>
    exact interlaces_support (hQ.2.1 ⟨k, by omega⟩) (fun r' hr' => ih r' (by omega) hr') r hr

lemma chain_mono {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (r : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    extQ M Q a r ≤ extQ M Q b r := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) ((extQ_interlaces hQ b (by omega) r).1)

lemma chain_last_antitone {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) : Antitone (Q (Fin.last M)) := by
  cases M with
  | zero =>
    have h0 : Q (Fin.last 0) = fun _ => 0 := hQ.1
    rw [h0]; exact antitone_const
  | succ M =>
    exact interlaces_antitone (hQ.2.1 ⟨M, Nat.lt_succ_self M⟩)

def chainRow (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) (r : ℕ) : List ℕ :=
  rowPrefix (fun k => extQ M Q k r) M

def chainLen (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : ℕ :=
  ((Finset.range M).filter (fun r => 0 < Q (Fin.last M) r)).card

def chainToSSYT (M : ℕ) (Q : Fin (M + 1) → (ℕ → ℕ)) : List (List ℕ) :=
  (List.range (chainLen M Q)).map (chainRow M Q)

def ssytToChain (M : ℕ) (T : List (List ℕ)) : Fin (M + 1) → (ℕ → ℕ) :=
  fun k r => ((T.getD r []).filter (fun x => decide (x ≤ k.val))).length

lemma chainLen_iff {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (r : ℕ) :
    r < chainLen M Q ↔ 0 < Q (Fin.last M) r := by
  set S := (Finset.range M).filter (fun r => 0 < Q (Fin.last M) r)
  have hdown : ∀ a b, b ∈ S → a < b → a ∈ S := by
    intro a b hb hab
    rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨by omega, lt_of_lt_of_le hb.2 (chain_last_antitone hQ (le_of_lt hab))⟩
  have hiff := downward_closed_range hdown r
  change r < S.card ↔ 0 < Q (Fin.last M) r
  rw [hiff, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hpos
    refine ⟨?_, hpos⟩
    by_contra hge
    have hzero := chain_support hQ (Fin.last M) r (by simp; omega)
    omega

lemma chainRow_length {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (r : ℕ) :
    (chainRow M Q r).length = Q (Fin.last M) r := by
  unfold chainRow
  have h0 : extQ M Q 0 r = 0 := congrFun (extQ_zero hQ) r
  have hm : ∀ k < M, extQ M Q k r ≤ extQ M Q (k + 1) r := fun k hk =>
    (extQ_interlaces hQ k hk r).1
  rw [rowPrefix_length h0 M hm]
  simp [extQ, Fin.last]

lemma chainToSSYT_getD {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) (r : ℕ) :
    (chainToSSYT M Q).getD r [] = chainRow M Q r := by
  unfold chainToSSYT
  by_cases hr : r < chainLen M Q
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hr])]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none]
    have hzero : Q (Fin.last M) r = 0 := by
      have := (chainLen_iff hQ r).not.mp hr
      omega
    have hlen : (chainRow M Q r).length = 0 := by rw [chainRow_length hQ r, hzero]
    exact (List.eq_nil_of_length_eq_zero hlen).symm

lemma chainToSSYT_isSSYT {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) : IsSSYT (chainToSSYT M Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [chainToSSYT, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨r, hr, rfl⟩
    intro hnil
    have hlen := chainRow_length hQ r
    rw [hnil, List.length_nil] at hlen
    have hpos := (chainLen_iff hQ r).mp hr
    omega
  · unfold chainToSSYT
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b _ _ hab
    rw [chainRow_length hQ a, chainRow_length hQ b]
    exact chain_last_antitone hQ (le_of_lt hab)
  · intro row hrow
    simp only [chainToSSYT, List.mem_map] at hrow
    rcases hrow with ⟨r, _, rfl⟩
    exact rowPrefix_pairwise M
  · intro i j hi hj
    rw [chainToSSYT_getD hQ (i + 1)] at hj ⊢
    rw [chainToSSYT_getD hQ i]
    have h0_i : extQ M Q 0 i = 0 := congrFun (extQ_zero hQ) i
    have h0_i1 : extQ M Q 0 (i + 1) = 0 := congrFun (extQ_zero hQ) (i + 1)
    have hm_i : ∀ k < M, extQ M Q k i ≤ extQ M Q (k + 1) i := fun k hk => (extQ_interlaces hQ k hk i).1
    have hm_i1 : ∀ k < M, extQ M Q k (i + 1) ≤ extQ M Q (k + 1) (i + 1) := fun k hk => (extQ_interlaces hQ k hk (i + 1)).1
    set v := (chainRow M Q (i + 1)).getD j 0
    have hv_mem : v ∈ chainRow M Q (i + 1) := by
      change (chainRow M Q (i + 1)).getD j 0 ∈ chainRow M Q (i + 1)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simp
    have hv_bounds : 1 ≤ v ∧ v ≤ M := rowPrefix_mem M hv_mem
    have hj_lt_v : j < extQ M Q v (i + 1) := by
      have h1 := (sorted_getD_le_iff (rowPrefix_pairwise M) hj).mp (le_refl v)
      rw [rowPrefix_filter_length h0_i1 M hm_i1 v] at h1
      rwa [min_eq_left hv_bounds.2] at h1
    have hint : extQ M Q v (i + 1) ≤ extQ M Q (v - 1) i := by
      have hv_eq : v = (v - 1) + 1 := by omega
      have h := (extQ_interlaces hQ (v - 1) (by omega) i).2
      rwa [← hv_eq] at h
    have hj_lt_prev : j < extQ M Q (v - 1) i := lt_of_lt_of_le hj_lt_v hint
    have hj_i : j < (chainRow M Q i).length := by
      rw [chainRow_length hQ i]
      rw [chainRow_length hQ (i + 1)] at hj
      exact lt_of_lt_of_le hj (chain_last_antitone hQ (Nat.le_succ i))
    have hup_le : (chainRow M Q i).getD j 0 ≤ v - 1 := by
      unfold chainRow
      rw [sorted_getD_le_iff (rowPrefix_pairwise M) hj_i,
          rowPrefix_filter_length h0_i M hm_i (v - 1), min_eq_left (by omega)]
      exact hj_lt_prev
    omega

lemma ssytToChain_chainToSSYT {M : ℕ} {c : Fin M → ℕ} {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M c Q) : ssytToChain M (chainToSSYT M Q) = Q := by
  funext k r
  simp only [ssytToChain, chainToSSYT_getD hQ r]
  have h0 : extQ M Q 0 r = 0 := congrFun (extQ_zero hQ) r
  have hm : ∀ j < M, extQ M Q j r ≤ extQ M Q (j + 1) r := fun j hj => (extQ_interlaces hQ j hj r).1
  rw [show ((chainRow M Q r).filter (fun x => decide (x ≤ k.val))).length = extQ M Q (min k.val M) r from
    rowPrefix_filter_length h0 M hm k.val]
  have hk_le : k.val ≤ M := Nat.le_of_lt_succ k.isLt
  rw [min_eq_left hk_le]
  simp [extQ, hk_le]

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

lemma list_filter_le_succ_length (l : List ℕ) (k : ℕ) :
    (l.filter (fun x => decide (x ≤ k + 1))).length =
      (l.filter (fun x => decide (x ≤ k))).length + l.count (k + 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases h1 : a ≤ k
    · have h2 : a ≤ k + 1 := by omega
      have h3 : ¬ (a = k + 1) := by omega
      simp [h1, h2, beq_iff_eq, h3, ih]; omega
    · by_cases h2 : a = k + 1
      · subst h2; simp [h1, ih]; omega
      · have h3 : ¬ (a ≤ k + 1) := by omega
        simp [h1, h3, beq_iff_eq, h2, ih]

lemma list_flatten_count (L : List (List ℕ)) (x : ℕ) :
    L.flatten.count x = (L.map (fun r => r.count x)).sum := by
  induction L with
  | nil => simp
  | cons r t ih => simp [List.count_append, ih]

lemma chainToSSYT_flatten {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {Q : Fin (M + 1) → (ℕ → ℕ)}
    (hQ : IsChain M (fun k => μ.count (k.val + 1)) Q) :
    (↑(chainToSSYT M Q).flatten : Multiset ℕ) = μ := by
  ext x
  rw [Multiset.coe_count, list_flatten_count]
  have hsum_rows : ((chainToSSYT M Q).map (fun r => r.count x)).sum =
      ∑ r ∈ Finset.range M, (chainRow M Q r).count x := by
    unfold chainToSSYT
    rw [List.map_map]
    change ((List.range (chainLen M Q)).map (fun r => (chainRow M Q r).count x)).sum = _
    rw [list_sum_map_range]
    have hL_le : chainLen M Q ≤ M := by
      unfold chainLen
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    rw [← Finset.sum_subset (Finset.range_mono hL_le)]
    intro r hr hnot
    rw [Finset.mem_range] at hr hnot
    have hzero : Q (Fin.last M) r = 0 := by
      have := (chainLen_iff hQ r).not.mp hnot
      omega
    have hnil : chainRow M Q r = [] := List.eq_nil_of_length_eq_zero (by rw [chainRow_length hQ r, hzero])
    simp [hnil]
  rw [hsum_rows]
  by_cases hx : 1 ≤ x ∧ x ≤ M
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < M ∧ x = k + 1 := ⟨x - 1, by omega, by omega⟩
    have hcnt : ∀ r, (chainRow M Q r).count (k + 1) = Q ⟨k + 1, by omega⟩ r - Q ⟨k, by omega⟩ r := by
      intro r
      unfold chainRow
      rw [rowPrefix_count M k, if_pos hk]
      simp [extQ, show k + 1 ≤ M by omega, show k ≤ M by omega]
    simp_rw [hcnt]
    have hle : ∀ r ∈ Finset.range M, Q ⟨k, by omega⟩ r ≤ Q ⟨k + 1, by omega⟩ r := fun r _ =>
      (hQ.2.1 ⟨k, hk⟩ r).1
    have hadd : (∑ r ∈ Finset.range M, (Q ⟨k + 1, by omega⟩ r - Q ⟨k, by omega⟩ r)) +
        (∑ r ∈ Finset.range M, Q ⟨k, by omega⟩ r) =
        ∑ r ∈ Finset.range M, Q ⟨k + 1, by omega⟩ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hle r hr)
    have hsum_eq := hQ.2.2 ⟨k, hk⟩
    change (∑ r ∈ Finset.range M, Q ⟨k + 1, by omega⟩ r) =
      (∑ r ∈ Finset.range M, Q ⟨k, by omega⟩ r) + μ.count (k + 1) at hsum_eq
    omega
  · have hleft : (∑ r ∈ Finset.range M, (chainRow M Q r).count x) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [List.count_eq_zero]
      intro hmem
      exact hx (rowPrefix_mem M hmem)
    have hright : μ.count x = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hx (hμ x hmem)
    rw [hleft, hright]

lemma ssyt_row_length_antitone {T : List (List ℕ)} (hT : IsSSYT T) {i j : ℕ} (hij : i ≤ j) :
    (T.getD j []).length ≤ (T.getD i []).length := by
  by_cases hj : j < T.length
  · have hi : i < T.length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hT.2.1 i j hi hj hlt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

lemma ssyt_row_pairwise {T : List (List ℕ)} (hT : IsSSYT T) (r : ℕ) :
    (T.getD r []).Pairwise (· ≤ ·) := by
  by_cases hr : r < T.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    simp only [Option.getD_some]
    exact hT.2.2.1 _ (List.getElem_mem hr)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

lemma ssyt_mem_row_mem_flatten {T : List (List ℕ)} {r x : ℕ} (hx : x ∈ T.getD r []) :
    x ∈ T.flatten := by
  by_cases hr : r < T.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] at hx
    simp only [Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨T[r], List.getElem_mem hr, hx⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hx
    simp at hx

lemma ssytToChain_mem {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {T : List (List ℕ)} (hT : IsSSYT T) (hflat : (↑T.flatten : Multiset ℕ) = μ) :
    IsChain M (fun k => μ.count (k.val + 1)) (ssytToChain M T) := by
  have hmem_bounds : ∀ r x, x ∈ T.getD r [] → 1 ≤ x ∧ x ≤ M := by
    intro r x hx
    have hf : x ∈ (↑T.flatten : Multiset ℕ) := Multiset.mem_coe.mpr (ssyt_mem_row_mem_flatten hx)
    rw [hflat] at hf
    exact hμ x hf
  have hQ0 : ssytToChain M T 0 = fun _ => 0 := by
    funext r
    simp only [ssytToChain, Fin.val_zero]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    have := (hmem_bounds r x hx).1
    simp; omega
  have hInt : ∀ k : Fin M, Interlaces (ssytToChain M T k.succ) (ssytToChain M T k.castSucc) := by
    intro k r
    constructor
    · simp only [ssytToChain, Fin.val_succ, Fin.val_castSucc]
      rw [list_filter_le_succ_length]
      omega
    · simp only [ssytToChain, Fin.val_succ, Fin.val_castSucc]
      by_contra hlt
      push Not at hlt
      set j := ((T.getD r []).filter (fun x => decide (x ≤ k.val))).length
      have hj_lt : j < ((T.getD (r + 1) []).filter (fun x => decide (x ≤ k.val + 1))).length := hlt
      have hj_len1 : j < (T.getD (r + 1) []).length :=
        lt_of_lt_of_le hj_lt (List.length_filter_le _ _)
      have hr1 : r + 1 < T.length := by
        by_contra hge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hj_len1
        simp at hj_len1
      have hj_len0 : j < (T.getD r []).length :=
        lt_of_lt_of_le hj_len1 (ssyt_row_length_antitone hT (Nat.le_succ r))
      have hdown : (T.getD (r + 1) []).getD j 0 ≤ k.val + 1 :=
        (sorted_getD_le_iff (ssyt_row_pairwise hT (r + 1)) hj_len1).mpr hj_lt
      have hcol := hT.2.2.2 r j hr1 hj_len1
      have hup : (T.getD r []).getD j 0 ≤ k.val := by omega
      have hcontra := (sorted_getD_le_iff (ssyt_row_pairwise hT r) hj_len0).mp hup
      exact lt_irrefl j hcontra
  have hTlen : T.length ≤ M := by
    by_contra hgt
    have hM_lt : M < T.length := by omega
    have hne : T.getD M [] ≠ [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hM_lt]
      simp only [Option.getD_some]
      exact hT.1 _ (List.getElem_mem hM_lt)
    have hfilt_eq : (T.getD M []).filter (fun x => decide (x ≤ M)) = T.getD M [] := by
      rw [List.filter_eq_self]
      intro x hx
      simp [(hmem_bounds M x hx).2]
    have hpos : 0 < ssytToChain M T (Fin.last M) M := by
      simp only [ssytToChain, Fin.val_last, hfilt_eq]
      exact List.length_pos_of_ne_nil hne
    have hzero : ssytToChain M T (Fin.last M) M = 0 := by
      have hsup : ∀ (k : ℕ) (hk : k ≤ M) (r : ℕ), k ≤ r → ssytToChain M T ⟨k, Nat.lt_succ_of_le hk⟩ r = 0 := by
        intro k
        induction k with
        | zero => intro _ r _; exact congrFun hQ0 r
        | succ k ih =>
          intro hk r hr
          exact interlaces_support (hInt ⟨k, by omega⟩) (fun r' hr' => ih (by omega) r' hr') r hr
      exact hsup M le_rfl M le_rfl
    omega
  refine ⟨hQ0, hInt, fun k => ?_⟩
  have hrow_diff : ∀ r, ssytToChain M T k.succ r = ssytToChain M T k.castSucc r + (T.getD r []).count (k.val + 1) := by
    intro r
    simp only [ssytToChain, Fin.val_succ, Fin.val_castSucc]
    exact list_filter_le_succ_length _ _
  simp_rw [hrow_diff, Finset.sum_add_distrib]
  congr 1
  have hflat_cnt : μ.count (k.val + 1) = (T.map (fun r => r.count (k.val + 1))).sum := by
    rw [← hflat, Multiset.coe_count, list_flatten_count]
  rw [hflat_cnt]
  have hmap_sum : (T.map (fun r => r.count (k.val + 1))).sum =
      ∑ r ∈ Finset.range T.length, (T.getD r []).count (k.val + 1) := by
    rw [← list_sum_map_range]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi1)]
      simp
  rw [hmap_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hTlen) fun r _ hr => ?_
  rw [Finset.mem_range] at hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  simp

lemma chainToSSYT_ssytToChain {M : ℕ} {μ : Multiset ℕ}
    (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M)
    {T : List (List ℕ)} (hT : IsSSYT T) (hflat : (↑T.flatten : Multiset ℕ) = μ) :
    chainToSSYT M (ssytToChain M T) = T := by
  have hchain := ssytToChain_mem hμ hT hflat
  have hmem_bounds : ∀ r x, x ∈ T.getD r [] → 1 ≤ x ∧ x ≤ M := by
    intro r x hx
    have hf : x ∈ (↑T.flatten : Multiset ℕ) := Multiset.mem_coe.mpr (ssyt_mem_row_mem_flatten hx)
    rw [hflat] at hf
    exact hμ x hf
  have hlast : ∀ r, ssytToChain M T (Fin.last M) r = (T.getD r []).length := by
    intro r
    simp only [ssytToChain, Fin.val_last]
    have hfilt : (T.getD r []).filter (fun x => decide (x ≤ M)) = T.getD r [] := by
      rw [List.filter_eq_self]
      intro x hx
      simp [(hmem_bounds r x hx).2]
    rw [hfilt]
  have hlen : chainLen M (ssytToChain M T) = T.length := by
    have hiff : ∀ r, r < chainLen M (ssytToChain M T) ↔ r < T.length := by
      intro r
      rw [chainLen_iff hchain r, hlast r]
      constructor
      · intro hpos
        by_contra hge
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hpos
        simp at hpos
      · intro hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        simp only [Option.getD_some]
        exact List.length_pos_of_ne_nil (hT.1 _ (List.getElem_mem hr))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (lt_irrefl _ ((hiff _).mpr h1))
    · exact (lt_irrefl _ ((hiff _).mp h2))
  apply List.ext_getElem
  · simp [chainToSSYT, hlen]
  · intro r hr1 hr2
    have hrow_eq : (chainToSSYT M (ssytToChain M T))[r] = chainRow M (ssytToChain M T) r := by
      simp [chainToSSYT]
    rw [hrow_eq]
    have hgetD : T[r] = T.getD r [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2]; simp
    rw [hgetD]
    apply sorted_eq_of_count_eq (rowPrefix_pairwise M) (ssyt_row_pairwise hT r)
    intro x
    by_cases hx : 1 ≤ x ∧ x ≤ M
    · obtain ⟨k, hk, rfl⟩ : ∃ k, k < M ∧ x = k + 1 := ⟨x - 1, by omega, by omega⟩
      rw [rowPrefix_count M k, if_pos hk]
      simp only [extQ, dif_pos (show k + 1 ≤ M by omega), dif_pos (show k ≤ M by omega)]
      have hdiff : ssytToChain M T ⟨k + 1, by omega⟩ r =
          ssytToChain M T ⟨k, by omega⟩ r + (T.getD r []).count (k + 1) := by
        simp only [ssytToChain]
        exact list_filter_le_succ_length _ _
      omega
    · have hl : (rowPrefix (fun k => extQ M (ssytToChain M T) k r) M).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact hx (rowPrefix_mem M hmem)
      have hr' : (T.getD r []).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact hx (hmem_bounds r x hmem)
      rw [hl, hr']

def chainEquivSSYT {M : ℕ} {μ : Multiset ℕ} (hμ : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ M) :
    {Q : Fin (M + 1) → (ℕ → ℕ) // IsChain M (fun k => μ.count (k.val + 1)) Q} ≃
    {T : List (List ℕ) // IsSSYT T ∧ (↑T.flatten : Multiset ℕ) = μ} where
  toFun Q := ⟨chainToSSYT M Q.1, chainToSSYT_isSSYT Q.2, chainToSSYT_flatten hμ Q.2⟩
  invFun T := ⟨ssytToChain M T.1, ssytToChain_mem hμ T.2.1 T.2.2⟩
  left_inv Q := Subtype.ext (ssytToChain_chainToSSYT Q.2)
  right_inv T := Subtype.ext (chainToSSYT_ssytToChain hμ T.2.1 T.2.2)

/-! ## Section 5: Main theorem -/

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a339887 n = a323437 n := by
  intro n hn
  unfold a339887 a323437
  rw [Set.ncard_def, Set.ncard_def]
  have hμ : ∀ x ∈ (↑(n.primeFactorsList.map Nat.primeCounting) : Multiset ℕ),
      1 ≤ x ∧ x ≤ n.primeCounting := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hmem := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact ⟨primeCounting_pos_of_prime hmem.1,
           Nat.monotone_primeCounting (Nat.le_of_dvd (by omega) hmem.2)⟩
  have e1 := factorEquivSymMat hn
  have e2 := symMatEquivChain n.primeCounting (primeCountVec n)
  have e3 := chainEquivSSYT hμ
  exact Nat.card_congr (e1.trans (e2.trans e3))

end A339887Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a339887.main :=
  A339887Proof.main_proof
