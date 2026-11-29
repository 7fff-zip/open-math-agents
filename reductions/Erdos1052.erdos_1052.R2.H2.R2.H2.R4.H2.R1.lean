import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4

/-!
Follow support primes dividing successive shifts, starting at the smaller of
the two specified factors of the triple shift. If all children of a vertex
are at most Y, the odd part of its shift divides c times the product from
1 to Y. A bound on the two-adic valuation for this odd part then bounds the
vertex. Iterating this estimate through the maximum chain length bounds the
starting prime.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1

/-- Uniform length of descending shift-divisor chains from the smaller child. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r w : ℕ, p ∈ S → r ∈ S → w.Prime → w ≠ 2 →
      p ≠ r → w ≠ p → w ≠ r →
      (w ∣ c ∨ w ∈ S) → p * r * w ∣ 1 + q →
      ∀ n : ℕ, ∀ f : ℕ → ℕ, f 0 = min p r →
      (∀ i < n, f (i+1) ∈ S ∧ f (i+1) ∣ 1 + f i) → n ≤ L

/-- On the same branch, shifts with bounded odd part have bounded two-adic valuation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ D : ℕ, ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r w : ℕ, p ∈ S → r ∈ S → w.Prime → w ≠ 2 →
      p ≠ r → w ≠ p → w ≠ r →
      (w ∣ c ∨ w ∈ S) → p * r * w ∣ 1 + q →
      ∀ x : ℕ, Relation.ReflTransGen (fun s t : ℕ => t ∈ S ∧ t ∣ 1+s) (min p r) x →
      ordCompl[2] (1+x) ≤ D → (1+x).factorization 2 ≤ V

/-- Large support primes that do not divide the shift can be cancelled from
its odd-part divisibility certificate. -/
lemma odd_part_bound {S : Finset ℕ} {c x Y : ℕ} (hc : 0 < c)
    (hS : ∀ t ∈ S, t.Prime)
    (hd : ordCompl[2] (1 + x) ∣ c * ∏ t ∈ S, t)
    (small : ∀ t ∈ S, t ∣ 1 + x → t ≤ Y) :
    ordCompl[2] (1 + x) ≤ c * ∏ t ∈ Finset.Icc 1 Y, t := by
  classical
  let T := S.filter (fun t => t ≤ Y)
  let U := S.filter (fun t => ¬ t ≤ Y)
  have cop : Nat.Coprime (ordCompl[2] (1 + x)) (∏ t ∈ U, t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨htS, htY⟩ := Finset.mem_filter.mp ht
    exact ((hS t htS).coprime_iff_not_dvd.mpr fun htdiv =>
      htY (small t htS (htdiv.trans (Nat.ordCompl_dvd _ _)))).symm
  have split : (∏ t ∈ T, t) * (∏ t ∈ U, t) = ∏ t ∈ S, t :=
    Finset.prod_filter_mul_prod_filter_not S (fun t => t ≤ Y) id
  rw [← split, ← mul_assoc] at hd
  have sub : T ⊆ Finset.Icc 1 Y := by
    intro t ht
    obtain ⟨htS, htY⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Icc.mpr ⟨(hS t htS).pos, htY⟩
  apply Nat.le_of_dvd
  · exact Nat.mul_pos hc (Finset.prod_pos fun t ht => (Finset.mem_Icc.mp ht).1)
  · exact (cop.dvd_of_dvd_mul_right hd).trans
      (Nat.mul_dvd_mul_left c (Finset.prod_dvd_prod_of_subset T _ id sub))

/-- If each vertex beyond the next threshold has a child beyond the current
threshold, a large starting vertex supplies a path of any prescribed length. -/
lemma chain_of_thresholds (edge : ℕ → ℕ → Prop) (root : ℕ) (bound : ℕ → ℕ)
    (step : ∀ n x, Relation.ReflTransGen edge root x → bound (n+1) < x →
      ∃ y, edge x y ∧ bound n < y) :
    ∀ n x, Relation.ReflTransGen edge root x → bound n < x →
      ∃ f : ℕ → ℕ, f 0 = x ∧ ∀ i < n, edge (f i) (f (i+1)) := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    exact ⟨fun _ => x, rfl, by simp⟩
  | succ n ih =>
    intro x path hx
    obtain ⟨y, hxy, hy⟩ := step n x path hx
    obtain ⟨f, hf, chain⟩ := ih y (path.tail hxy) hy
    let g : ℕ → ℕ
      | 0 => x
      | i+1 => f i
    refine ⟨g, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change edge x (f 0)
      rwa [hf]
    | succ i => exact chain i (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4.H2 := by
  classical
  intro hLength hValuation c hc hpower
  obtain ⟨L, lengthBound⟩ := hLength c hc hpower
  choose V valuationBound using hValuation c hc hpower
  let D (Y : ℕ) := c * ∏ t ∈ Finset.Icc 1 Y, t
  let grow (Y : ℕ) := 2 ^ V (D Y) * D Y
  let bound (n : ℕ) := grow^[n] 0
  refine ⟨bound (L+1), ?_⟩
  intro a S b u ha hcard hsub hS heq q hq p r w hp hr hw hw2 hpr hwp hwr
    _ _ _ _ _ hwloc hdvd
  let edge (s t : ℕ) := t ∈ S ∧ t ∣ 1+s
  let root := min p r
  have hroot : root ∈ S := by
    rcases le_total p r with h | h
    · simpa [root, min_eq_left h] using hp
    · simpa [root, min_eq_right h] using hr
  have seed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (c := c) (a := a) (by omega) hc S heq
  have step (n x : ℕ) (path : Relation.ReflTransGen edge root x)
      (hx : bound (n+1) < x) : ∃ y, edge x y ∧ bound n < y := by
    by_contra! h
    have hxS : x ∈ S := by
      cases path with
      | refl => exact hroot
      | tail _ last => exact last.1
    have hd : ordCompl[2] (1+x) ∣ c * ∏ t ∈ S, t :=
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1+t)) hxS) _).trans seed
    have hodd : ordCompl[2] (1+x) ≤ D (bound n) :=
      odd_part_bound hc.pos (fun t ht => (hS t ht).1) hd (fun t ht htx => h t ⟨ht, htx⟩)
    have hv := valuationBound (D (bound n)) a S ha hcard hsub hS heq q hq p r w
      hp hr hw hw2 hpr hwp hwr hwloc hdvd x path hodd
    have hlim := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hv) hodd
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hlim
    have hb : bound (n+1) = grow (bound n) := Function.iterate_succ_apply' grow n 0
    change 1+x ≤ grow (bound n) at hlim
    omega
  by_contra! h
  obtain ⟨f, hf, chain⟩ := chain_of_thresholds edge root bound step (L+1) root .refl h
  have := lengthBound a S ha hcard hsub hS heq q hq p r w hp hr hw hw2 hpr hwp hwr
    hwloc hdvd (L+1) f hf chain
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R1
