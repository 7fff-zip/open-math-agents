import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

/-!
Choose one simple seed prime for each distinct least odd factor of a shift.
For labels i < j, minimality rules out i dividing the shift labelled j.
Color the pair according to whether j divides the shift labelled i. An ordered
Ramsey argument produces either private factors or a triangular array of
divisibilities. In the latter case both the suffix products of the labels and
the prefix counts constrain the unitary balance equation.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2 (least_odd_shift_factor shift_capacity)

/-- Each selected least odd factor divides just its own shift among the selected shifts. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (Q : Finset ℕ) (p : ℕ → ℕ),
    Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q ∈ Q, p q ∈ n.primeFactors ∧ 3 < p q ∧ n.factorization (p q) = 1 ∧
      p q ∣ 1 + 2 ^ n.factorization 2 ∧ (ordCompl[2] (p q + 1)).minFac = q) →
    (∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → ¬ q ∣ p r + 1) → Q.card ≤ A

/-- Each shift contains the entire suffix product. Each selected prime must absorb
the entire prefix into its valuation, in addition to any contribution from the seed. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (n : ℕ) (Q : Finset ℕ) (p : ℕ → ℕ),
    Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q ∈ Q, p q ∈ n.primeFactors ∧ 3 < p q ∧ n.factorization (p q) = 1 ∧
      p q ∣ 1 + 2 ^ n.factorization 2 ∧ (ordCompl[2] (p q + 1)).minFac = q) →
    (∀ q ∈ Q, (∏ r ∈ Q.filter (q ≤ ·), r) ∣ p q + 1 ∧
      (1 + 2 ^ n.factorization 2).factorization q + (Q.filter (· ≤ q)).card ≤
        n.factorization q) → Q.card ≤ B

lemma extend_family {R : ℕ → ℕ → Prop} {S U : Finset ℕ} {x k : ℕ}
    (hx : x ∈ S) (hU : U ⊆ S) (hk : k ≤ U.card)
    (hfirst : ∀ j ∈ U, x < j ∧ R x j)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i < j → R i j) :
    ∃ T ⊆ S, k + 1 ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → R i j := by
  have hxU : x ∉ U := fun h => (lt_irrefl x) (hfirst x h).1
  refine ⟨insert x U, Finset.insert_subset hx hU, by simpa [hxU] using hk, ?_⟩
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with hi' | hi'
  · subst i
    rcases Finset.mem_insert.mp hj with hj' | hj'
    · omega
    · exact (hfirst j hj').2
  · rcases Finset.mem_insert.mp hj with hj' | hj'
    · subst j
      exact (lt_asymm hij (hfirst i hi').1).elim
    · exact hpair i hi' j hj' hij

/-- A finite ordered Ramsey bound, with the least element used as the pivot. -/
private lemma ordered_ramsey (R : ℕ → ℕ → Prop) (a b : ℕ) (S : Finset ℕ)
    (h : 2 ^ (a + b) ≤ S.card) :
    (∃ T ⊆ S, a ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → R i j) ∨
    (∃ T ⊆ S, b ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → ¬ R i j) := by
  classical
  cases a with
  | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
  | succ a =>
    cases b with
    | zero => exact Or.inr ⟨∅, by simp, by simp, by simp⟩
    | succ b =>
      have hne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)
      let x := S.min' hne
      have hx : x ∈ S := S.min'_mem hne
      let E := S.erase x
      let L := E.filter (R x)
      let M := E.filter (fun j => ¬ R x j)
      have hpart : L.card + M.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (s := E) (R x)).trans (Finset.card_erase_of_mem hx)
      have hgt {j} (hj : j ∈ E) : x < j := by
        obtain ⟨hne', hS⟩ := Finset.mem_erase.mp hj
        exact lt_of_le_of_ne (S.min'_le j hS) hne'.symm
      have hLS : L ⊆ S := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
      have hMS : M ⊆ S := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
      by_cases hL : 2 ^ (a + (b + 1)) ≤ L.card
      · rcases ordered_ramsey R a (b + 1) L hL with ⟨U, hu, hk, hR⟩ | ⟨U, hu, hk, hR⟩
        · exact Or.inl (extend_family hx (hu.trans hLS) hk (fun j hj =>
            let he := Finset.mem_filter.mp (hu hj)
            ⟨hgt he.1, he.2⟩) hR)
        · exact Or.inr ⟨U, hu.trans hLS, hk, hR⟩
      · have hM : 2 ^ (a + 1 + b) ≤ M.card := by
          rw [show a + 1 + b = a + (b + 1) by omega]
          rw [show a.succ + b.succ = (a + (b + 1)) + 1 by omega, pow_succ] at h
          omega
        rcases ordered_ramsey R (a + 1) b M hM with ⟨U, hu, hk, hR⟩ | ⟨U, hu, hk, hR⟩
        · exact Or.inl ⟨U, hu.trans hMS, hk, hR⟩
        · exact Or.inr (extend_family (R := fun i j => ¬ R i j) hx (hu.trans hMS) hk (fun j hj =>
            let he := Finset.mem_filter.mp (hu hj)
            ⟨hgt he.1, he.2⟩) hR)
termination_by a + b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨2 ^ ((B + 1) + (A + 1)), fun n hn ha => ?_⟩
  let S := (n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1 ∧
    t ∣ 1 + 2 ^ n.factorization 2)).erase 3
  let f := fun t : ℕ => (ordCompl[2] (t + 1)).minFac
  let Q := S.image f
  change Q.card ≤ _
  by_contra! hlarge
  have hex (q) (hq : q ∈ Q) : ∃ t ∈ S, f t = q := Finset.mem_image.mp hq
  let p := fun q => if hq : q ∈ Q then (hex q hq).choose else 0
  have hp (q) (hq : q ∈ Q) : p q ∈ S ∧ f (p q) = q := by
    simpa only [p, dif_pos hq] using (hex q hq).choose_spec
  have spec (q) (hq : q ∈ Q) : p q ∈ n.primeFactors ∧ 3 < p q ∧
      n.factorization (p q) = 1 ∧ p q ∣ 1 + 2 ^ n.factorization 2 ∧ f (p q) = q := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hp q hq).1
    obtain ⟨hnp, htwo, hv, hd⟩ := Finset.mem_filter.mp hmem
    have := (Nat.prime_of_mem_primeFactors hnp).two_le
    exact ⟨hnp, by omega, hv, hd, (hp q hq).2⟩
  have factor (q) (hq : q ∈ Q) : q.Prime ∧ q ≠ 2 ∧ q ∣ 1 + p q := by
    obtain ⟨hm, hgt, _, hd, heq⟩ := spec q hq
    have h := least_odd_shift_factor (Nat.prime_of_mem_primeFactors hm) hgt hd
    change (f (p q)).Prime ∧ f (p q) ≠ 2 ∧ f (p q) ∣ 1 + p q at h
    rwa [heq] at h
  rcases ordered_ramsey (fun i j => j ∣ p i + 1) (B + 1) (A + 1) Q hlarge.le with
    ⟨T, hT, hcard, hdense⟩ | ⟨T, hT, hcard, hsparse⟩
  · have hdiv {i j} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≤ j) : j ∣ p i + 1 := by
      rcases hij.eq_or_lt with rfl | hlt
      · simpa only [Nat.add_comm 1] using (factor i (hT hi)).2.2
      · exact hdense i hi j hj hlt
    have bound := hB n T p hn ha (fun q hq => spec q (hT hq)) (by
      intro q hq
      constructor
      · apply Finset.prod_primes_dvd
        · intro r hr
          exact (factor r (hT (Finset.mem_filter.mp hr).1)).1.prime
        · intro r hr
          exact hdiv hq (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2
      · let U := T.filter (· ≤ q)
        have hinj : Set.InjOn p U := by
          intro i hi j hj heq
          have hi' := (hp i (hT (Finset.mem_filter.mp hi).1)).2
          have hj' := (hp j (hT (Finset.mem_filter.mp hj).1)).2
          exact hi'.symm.trans ((congrArg f heq).trans hj')
        have hval := shift_capacity hn ha (factor q (hT hq)).1 (factor q (hT hq)).2.1
          (F := U.image p) (by
            intro t ht
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨hiT, hiq⟩ := Finset.mem_filter.mp hi
            obtain ⟨hm, hgt, hv, _⟩ := spec i (hT hiT)
            exact ⟨hm, by omega, hv, by simpa only [Nat.add_comm 1] using hdiv hiT hq hiq⟩)
        rwa [Finset.card_image_of_injOn hinj] at hval)
    omega
  · have bound := hA n T p hn ha (fun q hq => spec q (hT hq)) (by
      intro q hq r hr hne hd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨hqprime, hqodd, _⟩ := factor q (hT hq)
        have htwo : ¬ 2 ∣ q := fun h => hqodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqprime).mp h).symm
        have hle := Nat.minFac_le_of_dvd hqprime.two_le (Nat.dvd_ordCompl_of_dvd_not_dvd hd htwo)
        exact (not_le_of_gt hlt) ((hp r (hT hr)).2 ▸ hle)
      · exact hsparse r hr q hq hgt hd)
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R1
