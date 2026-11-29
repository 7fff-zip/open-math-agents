import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

/-!
A strict cofactor rise either increases the exponent of two or increases the
odd part while that exponent stays the same or falls. The two counts add up
along the descent, so separate uniform bounds give the required bound.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R2

open scoped BigOperators

private theorem prime_descent {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    let r := (p+1).primeFactors.sup id
    r.Prime ∧ r < p := by
  have hEven : 2 ∣ p+1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    omega
  have hmem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hEven, Nat.succ_ne_zero p⟩
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2, hmem⟩ id
  change (p+1).primeFactors.sup id = r at heq
  dsimp only
  rw [heq]
  obtain ⟨hrPrime, hrDvd, _⟩ := Nat.mem_primeFactors.mp hr
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hrDvd
  have hneSucc : r ≠ p+1 := by
    intro h
    rw [h] at hrPrime
    have := (Nat.dvd_prime hrPrime).mp hEven
    have := hp.two_le
    omega
  have hne : r ≠ p := by
    intro h
    rw [h] at hrDvd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp hrDvd))
  exact ⟨hrPrime, by omega⟩

private theorem descent_count_exists (inc : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, f 2 = 0 ∧ ∀ p, p.Prime → p ≠ 2 →
      f p = f ((p+1).primeFactors.sup id) + inc p := by
  let step (p : ℕ) (prior : ∀ q < p, ℕ) : ℕ :=
    if hp : p.Prime ∧ p ≠ 2 then
      prior ((p+1).primeFactors.sup id) (prime_descent hp.1 hp.2).2 + inc p
    else 0
  let count (p : ℕ) : ℕ := Nat.strongRec (motive := fun _ => ℕ) step p
  refine ⟨count, ?_, ?_⟩
  · change Nat.strongRec step 2 = 0
    rw [Nat.strongRec_eq]
    simp [step]
  · intro p hp h2
    change Nat.strongRec step p = count ((p+1).primeFactors.sup id) + inc p
    rw [Nat.strongRec_eq]
    simp [step, hp, h2, count]

private theorem odd_part_lt {a b : ℕ} (h : a < b)
    (hv : padicValNat 2 b ≤ padicValNat 2 a) :
    a / 2 ^ padicValNat 2 a < b / 2 ^ padicValNat 2 b := by
  have hdvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n :=
    (padicValNat_dvd_iff_of_ne_one (by decide : 2 ≠ 1) _ _).mpr (Or.inr le_rfl)
  by_contra! hquot
  have hpow : 2 ^ padicValNat 2 b ≤ 2 ^ padicValNat 2 a :=
    Nat.pow_le_pow_right (by decide) hv
  have hm := Nat.mul_le_mul hquot hpow
  rw [Nat.div_mul_cancel (hdvd b), Nat.div_mul_cancel (hdvd a)] at hm
  exact h.not_ge hm

/-- Bound cofactor rises that increase the exponent of two. -/
def H1 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  let v := padicValNat 2
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if d (L x) < d x ∧ v (d (L x)) < v (d x) then 1 else 0)) → f p ≤ K

/-- Bound cofactor rises with a nonincreasing exponent of two and a larger odd part. -/
def H2 : Prop :=
  let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  let v := padicValNat 2
  let u := fun x => x / 2 ^ v x
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if d (L x) < d x ∧
        v (d x) ≤ v (d (L x)) ∧ u (d (L x)) < u (d x) then 1 else 0)) → f p ≤ K

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 t
  obtain ⟨K1, hK1⟩ := h1 t
  obtain ⟨K2, hK2⟩ := h2 t
  let L (x : ℕ) := (x+1).primeFactors.sup id
  let d (x : ℕ) := (x+1) / L x
  let v (x : ℕ) := padicValNat 2 x
  let u (x : ℕ) := x / 2 ^ v x
  let inc1 (x : ℕ) := if d (L x) < d x ∧ v (d (L x)) < v (d x) then 1 else 0
  let inc2 (x : ℕ) :=
    if d (L x) < d x ∧ v (d x) ≤ v (d (L x)) ∧ u (d (L x)) < u (d x)
    then 1 else 0
  obtain ⟨g1, g1zero, hg1⟩ := descent_count_exists inc1
  obtain ⟨g2, g2zero, hg2⟩ := descent_count_exists inc2
  refine ⟨K1 + K2, ?_⟩
  intro p hs f hf0 hf
  have hSplit (x : ℕ) : (if d (L x) < d x then 1 else 0) = inc1 x + inc2 x := by
    by_cases hr : d (L x) < d x
    · by_cases hv : v (d (L x)) < v (d x)
      · simp [inc1, inc2, hr, hv, Nat.not_le.mpr hv]
      · have hv' := Nat.le_of_not_gt hv
        have hu : u (d (L x)) < u (d x) := odd_part_lt hr hv'
        simp [inc1, inc2, hr, hv, hv', hu]
    · simp [inc1, inc2, hr]
  have hSum (x : ℕ) (hx : x.Prime) : f x = g1 x + g2 x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases ht : x = 2
      · subst x
        simp [hf0, g1zero, g2zero]
      · obtain ⟨hp, hl⟩ := prime_descent hx ht
        have hfx : f x = f (L x) + (if d (L x) < d x then 1 else 0) := hf x hx ht
        rw [hfx, ih (L x) hl hp, hSplit x, hg1 x hx ht, hg2 x hx ht]
        change g1 (L x) + g2 (L x) + (inc1 x + inc2 x) =
          g1 (L x) + inc1 x + (g2 (L x) + inc2 x)
        ac_rfl
  have hPrime : p.Prime := by
    obtain ⟨n, S, hn, hns, spec, hgood, hw, h4, hn3, hn5, hn7, hn19, hsup,
      h16, h64, hn31, small, hn607, hn223, hn433, hn991, hn1213, hn1783, hn3967,
      ht, hcard, hp, hp2, hpS, source⟩ := hs.1
    exact Nat.prime_of_mem_primeFactors hp
  rw [hSum p hPrime]
  exact Nat.add_le_add (hK1 p hs g1 g1zero hg1) (hK2 p hs g2 g2zero hg2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R2
