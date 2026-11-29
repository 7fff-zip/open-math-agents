import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R1

/-!
A counted prime q has a companion r with r mod 3 different from one, and
they are the two odd prime factors of the same shift 1 + s. The balance
gives r a unique such shift. Its other odd prime factor is then q, so
distinct counted primes have distinct companions. Apart from 3 itself,
each companion consumes a factor of 3 in the product of all shifts.
-/

namespace FiniteSupply

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3

/-- Each shifted prime divisible by r consumes one copy of r on the right of the balance. -/
private theorem shiftBound {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ q ∈ S, q.Prime) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (S.filter (fun q => r ∣ 1 + q)).card ≤ c.factorization r + 1 := by
  have rhs : (∏ q ∈ S, (1 + q)) ∣ 2 * (2 ^ a * c) * (∏ q ∈ S, q) :=
    bal ▸ dvd_mul_left _ _
  have b := demand_budget (c := 2 * (2 ^ a * c)) (by positivity) hp
    (fun q _ => by omega : ∀ q ∈ S, 1 + q ≠ 0) rhs hr
  have htwo : (2 : ℕ).factorization r = 0 := by
    simp [Nat.prime_two.factorization, Ne.symm hr2]
  rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, htwo] at b
  simp only [smul_zero, zero_add] at b
  split_ifs at b <;> omega

theorem unique {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c) (_hu : 0 < u)
    (hp : ∀ q ∈ S, q.Prime) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬r ∣ c)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q))
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hdx : r ∣ 1 + x) (hdy : r ∣ 1 + y) : x = y := by
  have bound := shiftBound hc hp hr hr2 bal
  rw [Nat.factorization_eq_zero_of_not_dvd hrc] at bound
  exact Finset.card_le_one.mp bound x (Finset.mem_filter.mpr ⟨hx, hdx⟩)
    y (Finset.mem_filter.mpr ⟨hy, hdy⟩)

theorem badBound {c a u : ℕ} {S : Finset ℕ} (hc : 0 < c) (_hu : 0 < u)
    (hp : ∀ q ∈ S, q.Prime)
    (bal : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (S.filter (fun q => q % 3 ≠ 1)).card ≤ c.factorization 3 + 2 := by
  have sub : (S.filter (fun q => q % 3 ≠ 1)) ⊆ (S.filter (fun q => 3 ∣ 1 + q)) ∪ {3} := by
    intro q hq
    obtain ⟨hm, hres⟩ := Finset.mem_filter.mp hq
    by_cases h : 3 ∣ q
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (((hp q hm).dvd_iff_eq (by decide)).mp h))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have three := shiftBound hc hp Nat.prime_three (by decide) bal
  simp only [Finset.card_singleton] at size
  omega

end FiniteSupply

private theorem card_le_companions {S A : Finset ℕ} (hA : A ⊆ S)
    (prime : ∀ p ∈ S, p.Prime) (away : ∀ p ∈ S, p ≠ 2)
    (unique : ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, r ∣ 1 + s → r ∣ 1 + t → s = t)
    (witness : ∀ q ∈ A, ∃ r ∈ S, r % 3 ≠ 1 ∧ r ≠ q ∧
      ∃ s ∈ S, ∃ j : ℕ, 1 + s = 2 ^ j * r * q) :
    A.card ≤ (S.filter (fun r => r % 3 ≠ 1)).card := by
  classical
  let B := S.filter (fun r => r % 3 ≠ 1)
  have data (q : A) : ∃ r : B, ∃ s ∈ S, ∃ j : ℕ,
      (r : ℕ) ≠ (q : ℕ) ∧ 1 + s = 2 ^ j * (r : ℕ) * (q : ℕ) := by
    obtain ⟨r, hr, hr3, hrq, s, hs, j, h⟩ := witness q q.property
    exact ⟨⟨r, Finset.mem_filter.mpr ⟨hr, hr3⟩⟩, s, hs, j, hrq, h⟩
  choose r s hs j hne he using data
  have supplier (q : A) : (r q : ℕ) ∣ 1 + s q := by
    rw [he q]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply Finset.card_le_card_of_injective (f := r)
  intro x y hxy
  have hr : (r x : ℕ) = (r y : ℕ) := congrArg Subtype.val hxy
  have hsxy : s x = s y := unique (r x) (Finset.mem_filter.mp (r x).property).1
    (s x) (hs x) (s y) (hs y) (supplier x) (hr ▸ supplier y)
  have hdiv : (x : ℕ) ∣ 2 ^ j y * (r y : ℕ) * (y : ℕ) := by
    rw [← he y, ← hsxy, he x]
    exact dvd_mul_left _ _
  have px := prime x (hA x.property)
  have py := prime y (hA y.property)
  rcases px.dvd_mul.mp hdiv with hleft | hy
  · rcases px.dvd_mul.mp hleft with htwo | hr'
    · exact (away x (hA x.property) ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp
        (px.dvd_of_dvd_pow htwo))).elim
    · have eq := (Nat.prime_dvd_prime_iff_eq px
        (prime _ (Finset.mem_filter.mp (r y).property).1)).mp hr'
      exact (hne x (hr.trans eq.symm)).elim
  · exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq px py).mp hy)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro c hc _
  refine ⟨0, c.factorization 3 + 2, ?_⟩
  intro a S b u T _ _ subset support balance
  have up : 0 < u := Finset.prod_pos fun p _ => by omega
  have prime (p) (hp : p ∈ S) := (support p hp).1
  have away (p) (hp : p ∈ S) : p ≠ 2 := by
    have := (Finset.mem_Icc.mp (subset hp)).1
    omega
  have unique (r) (hr : r ∈ S) (s) (hs : s ∈ S) (t) (ht : t ∈ S)
      (h1 : r ∣ 1 + s) (h2 : r ∣ 1 + t) : s = t := by
    have hrc : ¬ r ∣ c := fun h => (support r hr).2 (dvd_mul_of_dvd_right h _)
    exact FiniteSupply.unique hc.pos up prime r (prime r hr) (away r hr) hrc balance hs ht h1 h2
  refine le_trans (card_le_companions (Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) prime away unique ?_) (FiniteSupply.badBound hc.pos up prime balance)
  intro q hq
  obtain ⟨s, hs, r, hr, j, _, _, hmod, hne, _, he⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨r, hr, hmod, hne, s, hs, j, he⟩
