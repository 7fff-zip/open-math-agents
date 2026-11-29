import OMAStatements.S_oeis_a059861

/-!
Proof. Write P for the n-th primorial (n >= 2), so 2 and 3 divide P. If r is coprime to P
then r is odd, so r + 1 and r + 3 are even and not coprime to P; if r and r + 4 are coprime
to P then 3 divides r + 2. Hence both gap counts equal the number of residues r mod P with
r and r + d (d = 2 or 4) coprime to P. Via the Chinese remainder theorem this count is
multiplicative over the prime factors of P; it is 1 for the prime 2 and p - 2 for each odd
prime p (residues other than 0 and -d).
-/

namespace OMA.A059861Proof

open OMA.S_oeis_a059861

/-- Residues x mod m with x and x + d both units. -/
abbrev S (m d : ℕ) : Type := {x : ZMod m // IsUnit x ∧ IsUnit (x + (d : ZMod m))}

theorem card_mul (m₁ m₂ d : ℕ) [NeZero m₁] [NeZero m₂] (h : m₁.Coprime m₂) :
    Nat.card (S (m₁ * m₂) d) = Nat.card (S m₁ d) * Nat.card (S m₂ d) := by
  let e := ZMod.chineseRemainder h
  have key : ∀ x : ZMod (m₁ * m₂), (IsUnit x ∧ IsUnit (x + (d : ZMod (m₁ * m₂)))) ↔
      ((IsUnit (e x).1 ∧ IsUnit ((e x).1 + (d : ZMod m₁))) ∧
        (IsUnit (e x).2 ∧ IsUnit ((e x).2 + (d : ZMod m₂)))) := by
    intro x
    have h1 : IsUnit x ↔ IsUnit (e x) := (isUnit_map_iff e x).symm
    have h2 : IsUnit (x + (d : ZMod (m₁ * m₂))) ↔ IsUnit (e (x + (d : ZMod (m₁ * m₂)))) :=
      (isUnit_map_iff e _).symm
    rw [h1, h2, map_add, map_natCast, Prod.isUnit_iff, Prod.isUnit_iff]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_natCast, Prod.snd_natCast]
    tauto
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv key).trans Equiv.subtypeProdEquivProd)

theorem card_prime (p d : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d) :
    Nat.card (S p d) = p - 2 := by
  classical
  haveI := Fact.mk hp
  have hd' : (d : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter (fun x : ZMod p => IsUnit x ∧ IsUnit (x + (d : ZMod p)))) =
      Finset.univ \ {0, -(d : ZMod p)} := by
    ext x
    simp only [isUnit_iff_ne_zero, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by rw [h]; ring)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (eq_neg_of_add_eq_zero_left h)⟩
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_pair]
  intro h
  apply hd'
  have := congrArg Neg.neg h
  simpa using this.symm

theorem card_two (d : ℕ) (hd : 2 ∣ d) : Nat.card (S 2 d) = 1 := by
  classical
  have hd' : (d : ZMod 2) = 0 := by rwa [ZMod.natCast_eq_zero_iff]
  haveI := Fact.mk Nat.prime_two
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter (fun x : ZMod 2 => IsUnit x ∧ IsUnit (x + (d : ZMod 2)))) =
      Finset.univ \ {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton, hd', add_zero, and_self, isUnit_iff_ne_zero]
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_singleton]

theorem prime_pos (i : ℕ) : (prime i).Prime := Nat.prime_nth_prime _

theorem primorialN_pos (n : ℕ) : 0 < primorialN n :=
  Finset.prod_pos (fun i _ => (prime_pos i).pos)

theorem primorial_succ (n : ℕ) (hn : 1 ≤ n) :
    primorialN (n + 1) = primorialN n * prime (n + 1) := by
  unfold primorialN
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = a n * (prime (n + 1) - 2) := by
  unfold a
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem prime_ge_three (n : ℕ) (hn : 1 ≤ n) : 3 ≤ prime (n + 1) := by
  unfold prime
  simp only [Nat.add_sub_cancel]
  rw [← Nat.nth_prime_one_eq_three]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn

theorem coprime_new (n : ℕ) : (primorialN n).Coprime (prime (n + 1)) := by
  unfold primorialN
  apply Nat.Coprime.prod_left
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [Nat.coprime_primes (prime_pos i) (prime_pos (n + 1))]
  unfold prime
  intro h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem card_S (n d : ℕ) (hn : 1 ≤ n) (hd2 : 2 ∣ d) (hd : ∀ p, p.Prime → p ∣ d → p = 2) :
    Nat.card (S (primorialN n) d) = a n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : primorialN 1 = 2 := by simp [primorialN, prime, Nat.nth_prime_zero_eq_two]
    have h2 : a 1 = 1 := by simp [a]
    simp only [h1, h2]
    exact card_two d hd2
  | succ n hn ih =>
    haveI : NeZero (primorialN n) := ⟨(primorialN_pos n).ne'⟩
    haveI : NeZero (prime (n + 1)) := ⟨(prime_pos _).ne_zero⟩
    have hP := primorial_succ n hn
    have key : Nat.card (S (primorialN n * prime (n + 1)) d) = a (n + 1) := by
      rw [card_mul _ _ _ (coprime_new n), ih, a_succ n hn]
      congr 1
      apply card_prime _ _ (prime_pos _)
      intro h
      have := hd _ (prime_pos _) h
      have := prime_ge_three n hn
      omega
    rw [hP]; exact key

theorem two_dvd (n : ℕ) (hn : 1 ≤ n) : 2 ∣ primorialN n := by
  have : prime 1 = 2 := by simp [prime, Nat.nth_prime_zero_eq_two]
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (by simp; omega)

theorem three_dvd (n : ℕ) (hn : 2 ≤ n) : 3 ∣ primorialN n := by
  have : prime 2 = 3 := by simp [prime, Nat.nth_prime_one_eq_three]
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (by simp; omega)

theorem not_cop {q x m : ℕ} (hq : 1 < q) (hx : q ∣ x) (hm : q ∣ m) : ¬ Nat.Coprime x m :=
  Nat.not_coprime_of_dvd_of_dvd hq hx hm

theorem cop_not_dvd {q x m : ℕ} (hq : 1 < q) (hm : q ∣ m) (h : Nat.Coprime x m) : ¬ q ∣ x :=
  fun hx => not_cop hq hx hm h

/-- The count of r in [0, m) with r, r + d coprime to m equals the card of S m d. -/
theorem count_eq (m d : ℕ) [NeZero m] :
    ((Finset.range m).filter (fun r => Nat.Coprime r m ∧ Nat.Coprime (r + d) m)).card =
      Nat.card (S m d) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij' (fun (r : ℕ) _ => ((r : ℕ) : ZMod m)) (fun (x : ZMod m) _ => x.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← Nat.cast_add, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    exact hr.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, Nat.cast_add, ZMod.natCast_zmod_val]
    exact hx
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact ZMod.val_natCast_of_lt hr.1
  · intro x _
    exact ZMod.natCast_zmod_val x

end OMA.A059861Proof

open OMA.S_oeis_a059861 OMA.A059861Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a059861.main := by
  intro n hn
  haveI : NeZero (primorialN n) := ⟨(primorialN_pos n).ne'⟩
  have h2 := two_dvd n (by omega)
  have h3 := three_dvd n hn
  constructor
  · rw [← card_S n 2 (by omega) (dvd_refl 2) (fun p hp h => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h),
      ← count_eq]
    unfold gapCount
    congr 1
    apply Finset.filter_congr
    intro r _
    constructor
    · rintro ⟨h1, h2', _⟩; exact ⟨h1, h2'⟩
    · rintro ⟨h1, h2'⟩
      refine ⟨h1, h2', ?_⟩
      intro e he
      have : e = 1 := by simp at he; omega
      subst this
      have a2 : r % 2 ≠ 0 := fun h => cop_not_dvd (by norm_num) h2 h1 (Nat.dvd_of_mod_eq_zero h)
      exact not_cop (by norm_num : 1 < 2) (Nat.dvd_of_mod_eq_zero (by omega)) h2
  · have h4 : ∀ p, p.Prime → p ∣ 4 → p = 2 := by
      intro p hp h
      have : p ∣ 2 ^ 2 := by norm_num; exact h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this)
    rw [← card_S n 4 (by omega) (by norm_num) h4, ← count_eq]
    unfold gapCount
    congr 1
    apply Finset.filter_congr
    intro r _
    constructor
    · rintro ⟨h1, h2', _⟩; exact ⟨h1, h2'⟩
    · rintro ⟨h1, h2'⟩
      refine ⟨h1, h2', ?_⟩
      intro e he
      have a2 : r % 2 ≠ 0 := fun h => cop_not_dvd (by norm_num) h2 h1 (Nat.dvd_of_mod_eq_zero h)
      have a3 : r % 3 ≠ 0 := fun h => cop_not_dvd (by norm_num) h3 h1 (Nat.dvd_of_mod_eq_zero h)
      have b3 : (r + 4) % 3 ≠ 0 := fun h => cop_not_dvd (by norm_num) h3 h2' (Nat.dvd_of_mod_eq_zero h)
      simp only [Finset.mem_Ioo] at he
      rcases (by omega : e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl
      · exact not_cop (by norm_num : 1 < 2) (Nat.dvd_of_mod_eq_zero (by omega)) h2
      · exact not_cop (by norm_num : 1 < 3) (Nat.dvd_of_mod_eq_zero (by omega)) h3
      · exact not_cop (by norm_num : 1 < 2) (Nat.dvd_of_mod_eq_zero (by omega)) h2

-- The statement statements/oeis-a059861.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
