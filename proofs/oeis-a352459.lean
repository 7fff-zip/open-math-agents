import OMAStatements.S_oeis_a352459

open OMA.S_oeis_a352459
open scoped BigOperators

private theorem sopfr_four_mul_prime {x : ℕ} (hx : x.Prime) :
    sopfr (4 * x) = x + 4 := by
  have factors := Nat.perm_primeFactorsList_mul (a := 4) (b := x) (by decide) hx.ne_zero
  have fourFactors : (4 : ℕ).primeFactorsList = [2, 2] := by
    change ((2 : ℕ) ^ 2).primeFactorsList = [2, 2]
    rw [Nat.prime_two.primeFactorsList_pow]
    rfl
  have hsum := factors.sum_eq
  rw [fourFactors, Nat.primeFactorsList_prime hx] at hsum
  change sopfr (4 * x) = _ at hsum
  simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil] at hsum
  omega

private theorem pattern_mem {x y z p s : ℕ} (hx : x.Prime)
    (hp : p + y = 2 * x) (hs : s + z = 2 * x + 32)
    (h : consecutiveFour p (2 * x + y) (2 * x + z) s) : p ∈ terms := by
  refine ⟨2 * x + y, 2 * x + z, s, h, ?_⟩
  rw [show p + (2 * x + y) = 4 * x by omega, sopfr_four_mul_prime hx]
  exact ⟨8, by omega⟩

-- The affine forms are x, 2*x-3, 2*x+3, 2*x+15 and 2*x+17 for x = 1365*t+1093.
private def familySlope : Fin 5 → ℕ := ![1365, 2730, 2730, 2730, 2730]

private def familyIntercept : Fin 5 → ℕ := ![1093, 2183, 2189, 2201, 2203]

private def familyValue (t : ℕ) (i : Fin 5) : ℕ := familySlope i * t + familyIntercept i

-- A fixed prime divisor of the product would divide both evaluations.
private theorem product_gcd :
    Nat.gcd (∏ i : Fin 5, familyValue 0 i) (∏ i : Fin 5, familyValue 1 i) = 1 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
  decide

private theorem family_admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ∀ i : Fin 5,
      ¬ (p : ℤ) ∣ (familySlope i : ℤ) * (t : ℤ) + (familyIntercept i : ℤ) := by
  have witness (t : ℕ) (ht : ¬ p ∣ ∏ i : Fin 5, familyValue t i) :
      ∀ i : Fin 5, ¬ (p : ℤ) ∣ (familySlope i : ℤ) * (t : ℤ) + (familyIntercept i : ℤ) := by
    intro i hi
    have hiNat : p ∣ familyValue t i := by
      unfold familyValue
      exact_mod_cast hi
    exact ht (hiNat.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  by_cases h0 : p ∣ ∏ i : Fin 5, familyValue 0 i
  · refine ⟨1, witness 1 ?_⟩
    intro h1
    have h := Nat.dvd_gcd h0 h1
    rw [product_gcd] at h
    exact hp.ne_one (Nat.dvd_one.mp h)
  · exact ⟨0, witness 0 h0⟩

private theorem no_extra_prime (t m : ℕ)
    (hlo : 2730 * t + 2183 < m) (hhi : m < 2730 * t + 2203)
    (hq : m ≠ 2730 * t + 2189) (hr : m ≠ 2730 * t + 2201) : ¬ m.Prime := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2730 * t + 2183 + k := ⟨m - (2730 * t + 2183), by omega⟩
  have hk : 1 < Nat.gcd 2730 (2183 + k) ∧ Nat.gcd 2730 (2183 + k) < 2183 + k := by
    obtain ⟨hk₁, hk₂⟩ : 1 ≤ k ∧ k < 20 := by omega
    interval_cases k <;> first | omega | decide
  refine Nat.not_prime_of_dvd_of_lt (m := Nat.gcd 2730 (2183 + k)) ?_ hk.1 (by omega)
  simpa only [Nat.add_assoc] using Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t)
    (Nat.gcd_dvd_right 2730 (2183 + k))

private theorem family_mem (t : ℕ) (ht : ∀ i : Fin 5, (familyValue t i).Prime) :
    2730 * t + 2183 ∈ terms := by
  have hx : (1365 * t + 1093).Prime := ht 0
  have hp : (2730 * t + 2183).Prime := ht 1
  have hq : (2730 * t + 2189).Prime := ht 2
  have hr : (2730 * t + 2201).Prime := ht 3
  have hs : (2730 * t + 2203).Prime := ht 4
  have h : consecutiveFour
      (2730 * t + 2183) (2730 * t + 2189) (2730 * t + 2201) (2730 * t + 2203) := by
    refine ⟨⟨hp, hq, by omega, ?_⟩, ⟨hq, hr, by omega, ?_⟩, ⟨hr, hs, by omega, ?_⟩⟩ <;>
      intro m hlo hhi <;>
      exact no_extra_prime t m (by omega) (by omega) (by omega) (by omega)
  apply pattern_mem (y := 3) (z := 15) hx (s := 2730 * t + 2203) (by omega) (by omega)
  convert h using 1 <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a352459.main := by
  constructor
  · intro x y z p s hx _ _ _ hp hs h
    exact pattern_mem hx hp hs h
  · intro dickson
    have hpos : ∀ i : Fin 5, 0 < (familySlope i : ℤ) := by decide
    have hsol := dickson 5 (fun i => (familySlope i : ℤ)) (fun i => (familyIntercept i : ℤ))
      hpos family_admissible
    have ht : Set.Infinite {t : ℕ | ∀ i : Fin 5, (familyValue t i).Prime} := by
      simpa only [familyValue, ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast] using hsol
    have hinj : Function.Injective (fun t : ℕ => 2730 * t + 2183) := fun u v h => by
      dsimp at h
      omega
    refine (ht.image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact family_mem t ht
