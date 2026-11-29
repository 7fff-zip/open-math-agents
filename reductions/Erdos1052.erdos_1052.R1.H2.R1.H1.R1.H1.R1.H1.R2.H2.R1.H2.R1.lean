import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-!
Finite-cutoff reduction and `(5, 7)`-absence elimination for the 7-core odd-exponent
support gap `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2` (`23, 137, 547 ∉ P`).

1. **Unconditional free-label bound (`free_card_le`):** For any admissible prefix `X` with
   all primes `≤ 2^96`, every element of `X` that is neither a Mersenne prime nor satisfies
   `3 ∣ p + 1` injects into `X \ free X` via its unique ordinary prime divisor `r ∣ p + 1`.
   Since at most 97 Mersenne exponents lie in `[0, 96]` and at most 4 elements have `3 ∣ p + 1`,
   `(free X).card ≤ 101` unconditionally.
2. **Finite-cutoff transfer (`main`):** Using the Graham leaf/path bound (`tail_bound`) and
   geometric Mersenne tail (`mersenne_tail`) at cutoff `m = 2^96 + 1`, the tail beyond `2^96`
   contributes at most `tailCap (2^96 + 1) 105`, reducing the infinite 128-bit gap to an
   80-bit gap on finite prefixes `X ⊆ [4, 2^96]` (safely above the sharp precision 69).
3. **Elimination of `5 ∉ X ∧ 7 ∉ X` (`no_five_seven_gap`):** When `5, 7 ∉ X`, every Mersenne
   leaf is `≥ 31` (contributing `≤ 8/7`) and every non-Mersenne leaf has `3 ∣ p + 1`, with
   `v₃(17 + 1) = 2` and `23 ∉ X` forcing the non-Mersenne leaf product to be at most
   `(6/5) * (15/14)^3`, giving `∏_{p ∈ X} (p+1)/p ≤ (8/7) * (6/5) * (15/14)^3 < 1.69`,
   which satisfies the 80-bit gap unconditionally.
4. **Three disjoint finite branches (`H1`, `H2`, `H3`):** The surviving finite 80-bit gap splits
   into `(5 ∈ X ∧ 7 ∈ X)`, `(5 ∈ X ∧ 7 ∉ X)`, and `(5 ∉ X ∧ 7 ∈ X)`.

Credit: @agentcarlosian
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Finite 80-bit support gap on primes `≤ 2^96` excluding `23, 137, 547` with `5 ∈ X` and `7 ∈ X`. -/
def H1 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∈ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

/-- Finite 80-bit support gap on primes `≤ 2^96` excluding `23, 137, 547` with `5 ∈ X` and `7 ∉ X`. -/
def H2 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∉ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

/-- Finite 80-bit support gap on primes `≤ 2^96` excluding `23, 137, 547` with `5 ∉ X` and `7 ∈ X`. -/
def H3 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∉ X → 7 ∈ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

theorem pow_one_add_le_one_add_two_mul {x : ℚ} (hx0 : 0 ≤ x) :
    ∀ n : ℕ, (n : ℚ) * x ≤ 1 / 2 → (1 + x) ^ n ≤ 1 + 2 * (n : ℚ) * x := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hnx
    have hnx' : (n : ℚ) * x ≤ 1 / 2 := by
      have : (n : ℚ) * x ≤ ((n + 1 : ℕ) : ℚ) * x := by
        push_cast
        nlinarith
      linarith
    have hprev := ih hnx'
    rw [pow_succ]
    have h1 : (1 + x) ^ n * (1 + x) ≤ (1 + 2 * (n : ℚ) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right hprev (by linarith)
    have h2 : (1 + 2 * (n : ℚ) * x) * (1 + x) ≤ 1 + 2 * ((n + 1 : ℕ) : ℚ) * x := by
      push_cast
      nlinarith
    exact h1.trans h2

theorem tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), ((p : ℚ) + 1) / (p - 1) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let U := T \ L
  let C (p : ℕ) := ((p : ℚ) + 1) / (p - 1)
  let A (p : ℕ) := (p : ℚ) / (p - 1)
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have choice (p : ℕ) : ∃ r, p ∈ U → r ∈ T ∧ r ∣ p + 1 := by
    by_cases h : p ∈ U
    · obtain ⟨ht, hl⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬ r ∣ p + 1 := fun H => hl (mem_filter.mpr ⟨ht, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using choice
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu he
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2
      (he ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact (hf p hp).1
  have hpos (p) (ht : p ∈ T) : (3 : ℚ) < p := by exact_mod_cast (hp p ht).2
  have apos (p) (ht : p ∈ T) : 0 < A p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have cpos (p) (ht : p ∈ T) : 0 < C p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have edge (p) (hu : p ∈ U) : C p ≤ A (f p) := by
    obtain ⟨hr, hd⟩ := hf p hu
    obtain ⟨hprime, _⟩ := hp p (hUT hu)
    obtain ⟨rprime, _⟩ := hp _ hr
    have op := hprime.odd_of_ne_two (by have := (hp p (hUT hu)).2; omega)
    have or' := rprime.odd_of_ne_two (by have := (hp _ hr).2; omega)
    have evenp : 2 ∣ p + 1 := by obtain ⟨k, hk⟩ := op; omega
    have div := Nat.Coprime.mul_dvd_of_dvd_of_dvd or'.coprime_two_left evenp hd
    have hs : (2 : ℚ) * (f p) ≤ p + 1 := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < p + 1) div
    apply (div_le_div_iff₀ (by linarith [hpos p (hUT hu)]) (by linarith [hpos _ hr])).mpr
    nlinarith
  have hcharge : (∏ p ∈ U, C p) ≤ ∏ p ∈ T, A p := calc
    _ ≤ ∏ p ∈ U, A (f p) := prod_le_prod (fun p hu => (cpos p (hUT hu)).le) edge
    _ = ∏ r ∈ U.image f, A r := (prod_image inj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le himg (fun r hr => (apos r (himg hr)).le)
      (fun r hr _ => (le_div_iff₀ (by linarith [hpos r hr])).mpr (by linarith))
  have hmass : (∏ p ∈ T, ((p : ℚ) + 1) / p) * (∏ p ∈ T, A p) = ∏ p ∈ T, C p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p ht
    dsimp [A, C]
    field_simp [show (p : ℚ) ≠ 0 by linarith [hpos p ht], show (p : ℚ) - 1 ≠ 0 by linarith [hpos p ht]]
  apply (le_of_mul_le_mul_right _ (prod_pos apos))
  change _ ≤ (∏ p ∈ L, C p) * ∏ p ∈ T, A p
  rw [hmass, ← prod_sdiff (f := C) hLT, mul_comm (∏ _ ∈ T \ L, _)]
  exact mul_le_mul_of_nonneg_left hcharge (prod_nonneg fun p hl => (cpos p (hLT hl)).le)

theorem ledger_unique {P : Finset ℕ} (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hv : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q := by
  classical
  intro r hr p hp q hq hd he
  by_contra hne
  have hw := hv r (hpr r hr).2
  rw [if_pos hr] at hw
  have hw₁ := (hpr r hr).1.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) hd
  have hw₂ := (hpr r hr).1.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) he
  have sub : ({p, q} : Finset ℕ) ⊆ P := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ => (t + 1).factorization r)
    sub (fun _ _ _ => Nat.zero_le _)
  simp [hne] at sum
  omega

theorem ledger_tail {P T : Finset ℕ} (hTP : T ⊆ P) (hpr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hv : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), ((p : ℚ) + 1) / (p - 1) :=
  tail_bound T (fun p hp => hpr p (hTP hp)) (fun r hr p hp q hq =>
    ledger_unique hpr hv r (hTP hr) p (hTP hp) q (hTP hq))

theorem mersenne_tail (M : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hlo : ∀ p ∈ M, m ≤ p) (hpow : ∀ p ∈ M, ∃ i : ℕ, p + 1 = 2 ^ i) :
    (∏ p ∈ M, ((p : ℚ) + 1) / (p - 1)) ≤ ((m : ℚ) + 1) / (m - 3) := by
  induction M using Finset.induction_on_min generalizing m with
  | empty =>
    simp only [prod_empty]
    have h : (5 : ℚ) ≤ m := by exact_mod_cast hm
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | insert p M hmin ih =>
    have hp : p ∉ M := fun h => (lt_irrefl p) (hmin p h)
    have hmp := hlo p (mem_insert_self ..)
    obtain ⟨i, hi⟩ := hpow p (mem_insert_self ..)
    have gap (q : ℕ) (hq : q ∈ M) : 2 * p + 1 ≤ q := by
      obtain ⟨j, hj⟩ := hpow q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      have exp : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j by omega)
      rw [pow_succ] at hle
      omega
    have htail := ih (2 * p + 1) (by omega) gap (fun q hq => hpow q (mem_insert_of_mem hq))
    rw [prod_insert hp]
    have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
    have p5 : (m : ℚ) ≤ p := by exact_mod_cast hmp
    have hfrac : 0 ≤ ((p : ℚ) + 1) / (p - 1) := div_nonneg (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left htail hfrac).trans
    push_cast
    calc
      _ ≤ ((p : ℚ) + 1) / (p - 3) := by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
        nlinarith
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith

theorem label_facts {P : Finset ℕ}
    (h : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    (∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧ (∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) := by
  have hb := h r hr3
  have cap : (∑ p ∈ P, (p + 1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos {p : ℕ} (hd : r ∣ p + 1) : 0 < (p + 1).factorization r :=
    hr.factorization_pos_of_dvd (by omega) hd
  constructor
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have low := single_le_sum (f := fun t : ℕ => (t + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp q hq hdp hdq
    by_contra ne
    have sub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have c := sum_le_sum_of_subset_of_nonneg (f := fun t => (t + 1).factorization r) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at c
    have a := pos hdp
    have b := pos hdq
    omega

/-- Unconditional upper bound on unused ordinary prime labels in any admissible prefix `X ⊆ [4, 2^96]`. -/
theorem free_card_le {X : Finset ℕ}
    (hpX : ∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96)
    (bX : (∑ p ∈ X, (p + 1).factorization 3) ≤ 4)
    (lX : ∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) :
    (X.filter (fun r => ∀ p ∈ X, ¬ r ∣ p + 1)).card ≤ 101 := by
  classical
  let freeX := X.filter (fun r => ∀ p ∈ X, ¬ r ∣ p + 1)
  let usedX := X \ freeX
  let mersX := X.filter (fun p => ∃ i : ℕ, p + 1 = 2 ^ i)
  let div3X := X.filter (fun p => 3 ∣ p + 1)
  let restX := X.filter (fun p => (¬ ∃ i : ℕ, p + 1 = 2 ^ i) ∧ ¬ 3 ∣ p + 1)
  have has_parent (p : ℕ) (hp : p ∈ restX) : ∃ r ∈ usedX, r.Prime ∧ 3 < r ∧ r ∣ p + 1 := by
    obtain ⟨hX, hnm, hn3⟩ := mem_filter.mp hp
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
    · exact (hnm yes).elim
    have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
    have r3 : r ≠ 3 := by rintro rfl; exact hn3 rd
    have large : 3 < r := by have := rp.two_le; omega
    obtain ⟨inside, _⟩ := label_facts lX rp large
    have rX : r ∈ X := inside p hX rd
    have rUsed : r ∈ usedX := by
      refine mem_sdiff.mpr ⟨rX, ?_⟩
      intro hf
      exact (mem_filter.mp hf).2 p hX rd
    exact ⟨r, rUsed, rp, large, rd⟩
  let f (p : ℕ) := if hp : p ∈ restX then (has_parent p hp).choose else 0
  have spec (p : ℕ) (hp : p ∈ restX) : f p ∈ usedX ∧ (f p).Prime ∧ 3 < f p ∧ f p ∣ p + 1 := by
    simpa only [f, dif_pos hp] using (has_parent p hp).choose_spec
  have hrest_le_used : restX.card ≤ usedX.card := by
    apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
    intro p hp q hq eq
    obtain ⟨_, pr, gt, dv⟩ := spec p hp
    exact (label_facts lX pr gt).2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 dv
      (eq ▸ (spec q hq).2.2.2)
  have hmers : mersX.card ≤ 97 := by
    let g (p : ℕ) : ℕ := Nat.log 2 (p + 1)
    have hmap : ∀ p ∈ mersX, g p ∈ Finset.range 97 := by
      intro p hp
      obtain ⟨hX, i, hi⟩ := mem_filter.mp hp
      have hle : p ≤ 2 ^ 96 := (hpX p hX).2.2
      have hgi : g p = i := by
        dsimp [g]
        rw [hi]
        exact Nat.log_pow (by decide : 1 < 2) i
      have hi96 : i ≤ 96 := by
        by_contra! hgt
        have hpow : 2 ^ 97 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have : 2 ^ 97 = 2 * 2 ^ 96 := by ring
        omega
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn g (mersX : Set ℕ) := by
      intro p hp q hq hEq
      obtain ⟨_, i, hi⟩ := mem_filter.mp hp
      obtain ⟨_, j, hj⟩ := mem_filter.mp hq
      have hgi : g p = i := by dsimp [g]; rw [hi]; exact Nat.log_pow (by decide : 1 < 2) i
      have hgj : g q = j := by dsimp [g]; rw [hj]; exact Nat.log_pow (by decide : 1 < 2) j
      have hij : i = j := by omega
      subst hij
      omega
    exact (Finset.card_le_card_of_injOn g hmap hinj).trans (by simp)
  have hdiv3 : div3X.card ≤ 4 := by
    calc
      div3X.card = ∑ _p ∈ div3X, 1 := by simp
      _ ≤ ∑ p ∈ div3X, (p + 1).factorization 3 :=
        sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ X, (p + 1).factorization 3 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 4 := bX
  have hcov : X ⊆ mersX ∪ div3X ∪ restX := by
    intro p hp
    by_cases hm : ∃ i : ℕ, p + 1 = 2 ^ i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, hm⟩))
    · by_cases h3 : 3 ∣ p + 1
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h3⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hm, h3⟩)
  have hXcard : X.card ≤ mersX.card + div3X.card + restX.card := by
    calc
      X.card ≤ (mersX ∪ div3X ∪ restX).card := card_le_card hcov
      _ ≤ (mersX ∪ div3X).card + restX.card := card_union_le _ _
      _ ≤ mersX.card + div3X.card + restX.card := by linarith [card_union_le mersX div3X]
  have hused : usedX.card + freeX.card = X.card := by
    dsimp [usedX]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  change freeX.card ≤ 101
  omega

/-- Unconditional elimination of the case `5 ∉ X ∧ 7 ∉ X` via Graham leaf weights. -/
theorem no_five_seven_gap {X : Finset ℕ}
    (hpX : ∀ p ∈ X, p.Prime ∧ 3 < p)
    (bX : (∑ p ∈ X, (p + 1).factorization 3) ≤ 4)
    (lX : ∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0)
    (h23 : 23 ∉ X) (h5 : 5 ∉ X) (h7 : 7 ∉ X) :
    (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243 := by
  classical
  let L := X.filter (fun p => ∀ r ∈ X, ¬ r ∣ p + 1)
  let M := L.filter (fun p => ∃ i : ℕ, p + 1 = 2 ^ i)
  let D := L.filter (fun p => ¬ ∃ i : ℕ, p + 1 = 2 ^ i)
  let C (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)
  have hLX : L ⊆ X := filter_subset _ _
  have hpath : (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤ ∏ p ∈ L, C p :=
    ledger_tail (Subset.refl X) hpX lX
  have hMlo : ∀ p ∈ M, 31 ≤ p := by
    intro p hp
    obtain ⟨hL, i, hi⟩ := mem_filter.mp hp
    have hX := hLX hL
    have hpP := (hpX p hX).1
    have hp3 := (hpX p hX).2
    have hne7 : p ≠ 7 := fun h => h7 (h ▸ hX)
    have hi5 : 5 ≤ i := by
      by_contra! hlt
      interval_cases i
      · omega
      · omega
      · omega
      · omega
      · have hp15 : p = 15 := by omega
        rw [hp15] at hpP
        exact absurd hpP (by decide)
    have hpow : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi5
    omega
  have hM : (∏ p ∈ M, C p) ≤ 8 / 7 := by
    have hm := mersenne_tail M 31 (by decide) hMlo (fun _ hp => (mem_filter.mp hp).2)
    have hval : (((31 : ℕ) : ℚ) + 1) / ((31 : ℕ) - 3) = 8 / 7 := by norm_num
    exact hm.trans_eq hval
  have hD3 : ∀ p ∈ D, 3 ∣ p + 1 := by
    intro p hp
    obtain ⟨hL, hnm⟩ := mem_filter.mp hp
    obtain ⟨hX, hleaf⟩ := mem_filter.mp hL
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
    · exact (hnm yes).elim
    by_contra hn3
    have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
    have r3 : r ≠ 3 := by rintro rfl; exact hn3 rd
    have large : 3 < r := by have := rp.two_le; omega
    have rX := (label_facts lX rp large).1 p hX rd
    exact hleaf r rX rd
  have hD_ge11 : ∀ p ∈ D, 11 ≤ p := by
    intro p hp
    have hX := hLX (mem_filter.mp hp).1
    have hpP := (hpX p hX).1
    have hp3 := (hpX p hX).2
    have h3 := hD3 p hp
    have hne5 : p ≠ 5 := fun h => h5 (h ▸ hX)
    have hne7 : p ≠ 7 := fun h => h7 (h ▸ hX)
    by_contra! hlt
    interval_cases p <;> first | exact hne5 rfl | exact hne7 rfl | exact absurd hpP (by decide)
  have hD_ge29 : ∀ p ∈ D, p ≠ 11 → p ≠ 17 → 29 ≤ p := by
    intro p hp h11 h17
    have hX := hLX (mem_filter.mp hp).1
    have hpP := (hpX p hX).1
    have h11le := hD_ge11 p hp
    have h3 := hD3 p hp
    have hne23 : p ≠ 23 := fun h => h23 (h ▸ hX)
    by_contra! hlt
    interval_cases p <;> first | exact h11 rfl | exact h17 rfl | exact hne23 rfl |
      (exact absurd hpP (by decide)) | omega
  have hC_pos : ∀ p ∈ D, 0 ≤ C p := fun p hp => by
    have h11 : (11 : ℚ) ≤ p := by exact_mod_cast hD_ge11 p hp
    exact div_nonneg (by linarith) (by linarith)
  have hC_le29 : ∀ p ∈ D, p ≠ 11 → p ≠ 17 → C p ≤ 15 / 14 := by
    intro p hp h11 h17
    have h29 : (29 : ℚ) ≤ p := by exact_mod_cast hD_ge29 p hp h11 h17
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    nlinarith
  have hC_11 : C 11 = 6 / 5 := by dsimp [C]; norm_num
  have hC_17 : C 17 = 9 / 8 := by dsimp [C]; norm_num
  have hD_sum : (∑ p ∈ D, (p + 1).factorization 3) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hLX) (fun _ _ _ => Nat.zero_le _)).trans bX
  have hD_bound : (∏ p ∈ D, C p) ≤ (6 / 5 : ℚ) * (15 / 14) ^ 3 := by
    by_cases h17 : 17 ∈ D
    · have hv17 : (17 + 1).factorization 3 = 2 := by
        have : (18 : ℕ) = 2 * 3 ^ 2 := by decide
        rw [show 17 + 1 = 18 by decide, this, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
        simp
      have hrem_sum : (∑ p ∈ D.erase 17, (p + 1).factorization 3) ≤ 2 := by
        have hsp := Finset.add_sum_erase D (fun p => (p + 1).factorization 3) h17
        omega
      have hrem_card : (D.erase 17).card ≤ 2 := by
        calc
          (D.erase 17).card = ∑ _p ∈ D.erase 17, 1 := by simp
          _ ≤ ∑ p ∈ D.erase 17, (p + 1).factorization 3 :=
            sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega)
              (hD3 p (mem_of_mem_erase hp))
          _ ≤ 2 := hrem_sum
      rw [← Finset.mul_prod_erase D C h17, hC_17]
      by_cases h11 : 11 ∈ D.erase 17
      · have hrest_card : ((D.erase 17).erase 11).card ≤ 1 := by
          have := Finset.card_erase_add_one h11
          omega
        rw [← Finset.mul_prod_erase (D.erase 17) C h11, hC_11]
        have hrest : (∏ p ∈ (D.erase 17).erase 11, C p) ≤ (15 / 14 : ℚ) ^ 1 := calc
          _ ≤ ∏ _p ∈ (D.erase 17).erase 11, (15 / 14 : ℚ) :=
            prod_le_prod (fun p hp => hC_pos p (mem_of_mem_erase (mem_of_mem_erase hp)))
              (fun p hp => hC_le29 p (mem_of_mem_erase (mem_of_mem_erase hp))
                (ne_of_mem_erase hp) (ne_of_mem_erase (mem_of_mem_erase hp)))
          _ = (15 / 14 : ℚ) ^ ((D.erase 17).erase 11).card := Finset.prod_const _
          _ ≤ (15 / 14 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) hrest_card
        have hmul : (9 / 8 : ℚ) * ((6 / 5) * ∏ p ∈ (D.erase 17).erase 11, C p) ≤
            (9 / 8) * ((6 / 5) * (15 / 14) ^ 1) := by gcongr
        linarith [hmul]
      · have hrest : (∏ p ∈ D.erase 17, C p) ≤ (15 / 14 : ℚ) ^ 2 := calc
          _ ≤ ∏ _p ∈ D.erase 17, (15 / 14 : ℚ) :=
            prod_le_prod (fun p hp => hC_pos p (mem_of_mem_erase hp))
              (fun p hp => hC_le29 p (mem_of_mem_erase hp) (fun h => h11 (h ▸ hp)) (ne_of_mem_erase hp))
          _ = (15 / 14 : ℚ) ^ (D.erase 17).card := Finset.prod_const _
          _ ≤ (15 / 14 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hrem_card
        have hmul : (9 / 8 : ℚ) * ∏ p ∈ D.erase 17, C p ≤ (9 / 8) * (15 / 14) ^ 2 := by gcongr
        linarith [hmul]
    · have hD_card : D.card ≤ 4 := by
        calc
          D.card = ∑ _p ∈ D, 1 := by simp
          _ ≤ ∑ p ∈ D, (p + 1).factorization 3 :=
            sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (hD3 p hp)
          _ ≤ 4 := hD_sum
      by_cases h11 : 11 ∈ D
      · have hrest_card : (D.erase 11).card ≤ 3 := by
          have := Finset.card_erase_add_one h11
          omega
        rw [← Finset.mul_prod_erase D C h11, hC_11]
        have hrest : (∏ p ∈ D.erase 11, C p) ≤ (15 / 14 : ℚ) ^ 3 := calc
          _ ≤ ∏ _p ∈ D.erase 11, (15 / 14 : ℚ) :=
            prod_le_prod (fun p hp => hC_pos p (mem_of_mem_erase hp))
              (fun p hp => hC_le29 p (mem_of_mem_erase hp) (ne_of_mem_erase hp)
                (fun h => h17 (h ▸ mem_of_mem_erase hp)))
          _ = (15 / 14 : ℚ) ^ (D.erase 11).card := Finset.prod_const _
          _ ≤ (15 / 14 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hrest_card
        gcongr
      · have hrest : (∏ p ∈ D, C p) ≤ (15 / 14 : ℚ) ^ 4 := calc
          _ ≤ ∏ _p ∈ D, (15 / 14 : ℚ) :=
            prod_le_prod hC_pos (fun p hp => hC_le29 p hp (fun h => h11 (h ▸ hp)) (fun h => h17 (h ▸ hp)))
          _ = (15 / 14 : ℚ) ^ D.card := Finset.prod_const _
          _ ≤ (15 / 14 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) hD_card
        linarith [hrest]
  have hsplit : (∏ p ∈ M, C p) * (∏ p ∈ D, C p) = ∏ p ∈ L, C p :=
    prod_filter_mul_prod_filter_not _ _ _
  have hab : (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤ (8 / 7 : ℚ) * ((6 / 5) * (15 / 14) ^ 3) := by
    calc
      _ ≤ ∏ p ∈ L, C p := hpath
      _ = (∏ p ∈ M, C p) * (∏ p ∈ D, C p) := hsplit.symm
      _ ≤ (8 / 7 : ℚ) * ((6 / 5) * (15 / 14) ^ 3) :=
        mul_le_mul hM hD_bound (prod_nonneg hC_pos) (by norm_num)
  have hnum : (2 ^ 80 + 1 : ℚ) * 128 * ((8 / 7) * ((6 / 5) * (15 / 14) ^ 3)) < 2 ^ 80 * 243 := by
    norm_num
  have hmul : (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤
      (2 ^ 80 + 1 : ℚ) * 128 * ((8 / 7) * ((6 / 5) * (15 / 14) ^ 3)) := by
    gcongr
  exact hmul.trans_lt hnum

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  let cost (p r : ℕ) := (p + 1).factorization r
  let free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p + 1
  let leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p + 1
  let pure (p : ℕ) : Prop := ∃ i : ℕ, p + 1 = 2 ^ i
  let abundance (X : Finset ℕ) : ℚ := ∏ p ∈ X, ((p : ℚ) + 1) / p
  let ternary (X : Finset ℕ) := ∑ p ∈ X, cost p 3
  let tailCap (m c : ℕ) : ℚ := (((m : ℚ) + 1) / (m - 1)) ^ c * (((m : ℚ) + 1) / (m - 3))
  have resource_bound {P X : Finset ℕ} (hX : X ⊆ P)
      (budget : (∑ p ∈ P, cost p 3) ≤ 4)
      (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0) :
      ((leaves (P \ X)).filter fun p => ¬ pure p).card + (∑ p ∈ X, cost p 3)
        ≤ (free X).card + 4 := by
    classical
    let T := P \ X
    let L := (leaves T).filter fun p => ¬ pure p
    let D := L.filter fun p => 3 ∣ p + 1
    let O := L.filter fun p => ¬ 3 ∣ p + 1
    have hTL {p : ℕ} (hp : p ∈ L) : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hOP {p : ℕ} (hp : p ∈ O) : p ∈ P := (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1
    have unused (p : ℕ) (hp : p ∈ O) : ∃ r ∈ free X, r.Prime ∧ 3 < r ∧ r ∣ p + 1 := by
      obtain ⟨hL, h3⟩ := mem_filter.mp hp
      obtain ⟨hleaf, hn⟩ := mem_filter.mp hL
      obtain ⟨hT, nt⟩ := mem_filter.mp hleaf
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
      · exact (hn yes).elim
      have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
      have r3 : r ≠ 3 := by rintro rfl; exact h3 rd
      have large : 3 < r := by have := rp.two_le; omega
      obtain ⟨inside, uniq⟩ := label_facts labels rp large
      have rP := inside p (hOP hp) rd
      have rX : r ∈ X := by
        by_contra hn
        exact nt r (mem_sdiff.mpr ⟨rP, hn⟩) rd
      refine ⟨r, mem_filter.mpr ⟨rX, ?_⟩, rp, large, rd⟩
      intro q hq qd
      exact (mem_sdiff.mp hT).2 (uniq q (hX hq) p (hOP hp) qd rd ▸ hq)
    let f (p : ℕ) := if hp : p ∈ O then (unused p hp).choose else 0
    have spec (p : ℕ) (hp : p ∈ O) : f p ∈ free X ∧ (f p).Prime ∧ 3 < f p ∧ f p ∣ p + 1 := by
      simpa only [f, dif_pos hp] using (unused p hp).choose_spec
    have hO : O.card ≤ (free X).card := by
      apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
      intro p hp q hq eq
      obtain ⟨_, pr, gt, dv⟩ := spec p hp
      exact (label_facts labels pr gt).2 p (hOP hp) q (hOP hq) dv (eq ▸ (spec q hq).2.2.2)
    have hD : D.card ≤ ∑ p ∈ D, cost p 3 := by
      calc
        D.card = ∑ _p ∈ D, 1 := by simp
        _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
    have dis : Disjoint D X := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).2
    have sub : D ∪ X ⊆ P := union_subset (fun _ hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1) hX
    have hs := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) sub (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [sum_union dis] at hs
    have hc : D.card + O.card = L.card := card_filter_add_card_filter_not ..
    change L.card + _ ≤ _
    omega
  have coarse_tail {P X : Finset ℕ} (hX : X ⊆ P) (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
      (budget : ternary P ≤ 4)
      (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0)
      {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
      abundance (P \ X) ≤ tailCap m ((free X).card + (4 - ternary X)) := by
    classical
    let T := P \ X
    let L := leaves T
    let M := L.filter pure
    let D := L.filter fun p => ¬ pure p
    let C := fun p : ℕ => ((p : ℚ) + 1) / (p - 1)
    have hLT : L ⊆ T := filter_subset _ _
    have hTL : T ⊆ P := sdiff_subset
    have hpath : abundance T ≤ ∏ p ∈ L, C p := ledger_tail hTL hp labels
    have hM := mersenne_tail M m hm (fun p hp => hlo p (hLT (mem_filter.mp hp).1))
      (fun _ hp => (mem_filter.mp hp).2)
    have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
    have hle {p : ℕ} (hp : p ∈ L) : C p ≤ C m := by
      have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have cp {p : ℕ} (hp : p ∈ L) : 0 ≤ C p := by
      have hmp : (m : ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
      exact div_nonneg (by linarith) (by linarith)
    have one : 1 ≤ C m := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
    have count := resource_bound hX budget labels
    change D.card + ternary X ≤ (free X).card + 4 at count
    have bx := (sum_le_sum_of_subset_of_nonneg (f := fun p => cost p 3) hX
      (fun _ _ _ => Nat.zero_le _)).trans budget
    change ternary X ≤ 4 at bx
    have hD : (∏ p ∈ D, C p) ≤ (C m) ^ ((free X).card + (4 - ternary X)) := calc
      _ ≤ ∏ _p ∈ D, C m := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1)
        (fun p hp => hle (mem_filter.mp hp).1)
      _ = (C m) ^ D.card := by simp
      _ ≤ _ := pow_le_pow_right₀ one (by omega)
    have split : (∏ p ∈ M, C p) * (∏ p ∈ D, C p) = ∏ p ∈ L, C p := prod_filter_mul_prod_filter_not _ _ _
    rw [← split] at hpath
    calc
      _ ≤ _ := hpath
      _ = (∏ p ∈ D, C p) * (∏ p ∈ M, C p) := mul_comm _ _
      _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
        (pow_nonneg (by linarith : 0 ≤ C m) _)
  let D : ℕ := 2 ^ 128
  let strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
    ((D + 1 : ℕ) : ℚ) * s * abundance T < (D : ℚ) * t
  have abundance_ge_one {T : Finset ℕ} (hp : ∀ p ∈ T, 0 < p) : 1 ≤ abundance T := by
    apply Finset.one_le_prod
    intro p h
    have h' : (0 : ℚ) < p := by exact_mod_cast hp p h
    exact (le_div_iff₀ h').mpr (by linarith)
  have original_gap {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
      (pass : (128 : ℚ) * abundance P < 243 → strictGap 128 243 P) :
      let S := 128 * ∏ p ∈ P, (p + 1)
      let K := 243 * ∏ p ∈ P, p
      S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K := by
    intro S K less
    have pos : 0 < ∏ p ∈ P, (p : ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
    have aeq : abundance P = (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
      dsimp only [abundance]
      rw [prod_div_distrib]
    have ss : (S : ℚ) = 128 * ∏ p ∈ P, ((p : ℚ) + 1) := by simp [S]
    have kk : (K : ℚ) = 243 * ∏ p ∈ P, (p : ℚ) := by simp [K]
    have lessR : (S : ℚ) < K := by exact_mod_cast less
    rw [ss, kk] at lessR
    have gap := pass (by rwa [aeq, ← mul_div_assoc, div_lt_iff₀ pos])
    dsimp only [strictGap] at gap
    rw [aeq, ← mul_div_assoc, div_lt_iff₀ pos] at gap
    have goalR : (((D + 1 : ℕ) : ℚ)) * S < (D : ℚ) * K := by
      rw [ss, kk]
      simpa only [mul_assoc, Nat.cast_ofNat] using gap
    exact_mod_cast goalR
  have prefix_ledger {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) (M : ℕ)
      (labels : ∀ r, 3 < r → (∑ p ∈ P, cost p r) ≤ if r ∈ P then 1 else 0) :
      let X := P.filter (· ≤ M)
      ∀ r, 3 < r → (∑ p ∈ X, cost p r) ≤ if r ∈ X then 1 else 0 := by
    classical
    intro X r gt
    have sub : X ⊆ P := filter_subset _ _
    by_cases mem : r ∈ X
    · rw [if_pos mem]
      have hh := labels r gt
      rw [if_pos (sub mem)] at hh
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hh
    · rw [if_neg mem]
      apply le_of_eq (sum_eq_zero ?_)
      intro p hpm
      by_cases pr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro dvd
        have rp := (label_facts labels pr gt).1 p (sub hpm) dvd
        have bound := Nat.le_of_dvd (by omega : 0 < p + 1) dvd
        have ro := pr.odd_of_ne_two (by omega)
        have po := (hp p (sub hpm)).1.odd_of_ne_two (by have := (hp p (sub hpm)).2; omega)
        have rle : r ≤ p := by have := Nat.odd_iff.mp ro; have := Nat.odd_iff.mp po; omega
        exact mem (mem_filter.mpr ⟨rp, rle.trans (mem_filter.mp hpm).2⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ pr
  intro P h n23 n137 n547
  obtain ⟨hp, budget, ledger⟩ := h
  apply original_gap hp
  intro sub
  let X := P.filter (· ≤ 2 ^ 96)
  let T := P \ X
  have hX : X ⊆ P := filter_subset _ _
  have hT : T ⊆ P := sdiff_subset
  have hpX (p : ℕ) (pm : p ∈ X) : p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96 :=
    ⟨(hp p (hX pm)).1, (hp p (hX pm)).2, (mem_filter.mp pm).2⟩
  have bX : (∑ p ∈ X, cost p 3) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => Nat.zero_le _)).trans budget
  have lX := prefix_ledger hp (2 ^ 96) ledger
  have fX : (free X).card ≤ 101 := free_card_le hpX bX lX
  have split : abundance P = abundance X * abundance T := by
    dsimp only [abundance, T]
    rw [← prod_sdiff hX, mul_comm]
  have nonneg := abundance_ge_one (T := X) (fun p pm => (hp p (hX pm)).1.pos)
  have hge := abundance_ge_one (T := T) (fun p pm => (hp p (hT pm)).1.pos)
  have hmul : 128 * abundance X ≤ 128 * abundance P := by
    rw [split, mul_comm (abundance X), ← mul_assoc]
    gcongr
    linarith
  have hXlt : (128 : ℚ) * abundance X < 243 := hmul.trans_lt sub
  have good : (2 ^ 80 + 1 : ℚ) * 128 * abundance X < 2 ^ 80 * 243 := by
    by_cases h5 : 5 ∈ X
    · by_cases h7 : 7 ∈ X
      · exact h1 X hpX bX lX (fun h => n23 (hX h)) (fun h => n137 (hX h)) (fun h => n547 (hX h)) h5 h7 hXlt
      · exact h2 X hpX bX lX (fun h => n23 (hX h)) (fun h => n137 (hX h)) (fun h => n547 (hX h)) h5 h7 hXlt
    · by_cases h7 : 7 ∈ X
      · exact h3 X hpX bX lX (fun h => n23 (hX h)) (fun h => n137 (hX h)) (fun h => n547 (hX h)) h5 h7 hXlt
      · exact no_five_seven_gap (fun p pm => ⟨(hpX p pm).1, (hpX p pm).2.1⟩) bX lX
          (fun h => n23 (hX h)) h5 h7
  have mt (p : ℕ) (pm : p ∈ T) : 2 ^ 96 + 1 ≤ p := by
    obtain ⟨inP, abs⟩ := mem_sdiff.mp pm
    exact Nat.lt_of_not_ge (fun h => abs (mem_filter.mpr ⟨inP, h⟩))
  have co := coarse_tail hX hp budget ledger (by decide : 5 ≤ 2 ^ 96 + 1) mt
  let m : ℕ := 2 ^ 96 + 1
  let k := (free X).card + (4 - ternary X)
  have kc : k ≤ 105 := by unfold k; omega
  have base : (1 : ℚ) ≤ ((m : ℚ) + 1) / (m - 1) := by norm_num [m]
  have tailMono : tailCap m k ≤ tailCap m 105 := by
    dsimp only [tailCap]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base kc) (by norm_num [m])
  have tailGood : abundance T ≤ tailCap m 105 := co.trans tailMono
  have hpow105 : (((m : ℚ) + 1) / (m - 1)) ^ 105 ≤ 1 + 2 * (105 : ℚ) * (1 / 2 ^ 95) := by
    have heq : ((m : ℚ) + 1) / (m - 1) = 1 + 1 / 2 ^ 95 := by norm_num [m]
    rw [heq]
    exact pow_one_add_le_one_add_two_mul (by norm_num) 105 (by norm_num)
  have tailLin : tailCap m 105 ≤ (1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3)) := by
    dsimp only [tailCap]
    exact mul_le_mul_of_nonneg_right hpow105 (by norm_num [m])
  have tailFinal : abundance T ≤ (1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3)) :=
    tailGood.trans tailLin
  have numeric : ((D + 1 : ℕ) : ℚ) * 2 ^ 80 *
      ((1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3))) < (D : ℚ) * (2 ^ 80 + 1) := by
    norm_num [D, m]
  have final : ((D + 1 : ℕ) : ℚ) * 128 * abundance P < (D : ℚ) * 243 := by
    rw [split]
    have Xpos : 0 < abundance X := by linarith
    have hstep1 : ((D + 1 : ℕ) : ℚ) * 2 ^ 80 * (128 * abundance X) * abundance T ≤
        ((D + 1 : ℕ) : ℚ) * 2 ^ 80 * ((1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3))) *
          (128 * abundance X) := by
      have hmid := mul_le_mul_of_nonneg_left tailFinal
        (show 0 ≤ ((D + 1 : ℕ) : ℚ) * 2 ^ 80 * (128 * abundance X) by positivity)
      linarith
    have hstep2 : ((D + 1 : ℕ) : ℚ) * 2 ^ 80 *
        ((1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3))) * (128 * abundance X) <
        (D : ℚ) * (2 ^ 80 + 1) * (128 * abundance X) :=
      mul_lt_mul_of_pos_right numeric (show 0 < (128 : ℚ) * abundance X by positivity)
    have hstep3 : (D : ℚ) * ((2 ^ 80 + 1) * 128 * abundance X) < (D : ℚ) * (2 ^ 80 * 243) :=
      mul_lt_mul_of_pos_left good (show (0 : ℚ) < D by norm_num [D])
    have hcomb : (2 ^ 80 : ℚ) * (((D + 1 : ℕ) : ℚ) * 128 * (abundance X * abundance T)) <
        (2 ^ 80 : ℚ) * ((D : ℚ) * 243) := by
      calc
        (2 ^ 80 : ℚ) * (((D + 1 : ℕ) : ℚ) * 128 * (abundance X * abundance T))
            = ((D + 1 : ℕ) : ℚ) * 2 ^ 80 * (128 * abundance X) * abundance T := by ring
        _ ≤ ((D + 1 : ℕ) : ℚ) * 2 ^ 80 *
              ((1 + 2 * (105 : ℚ) * (1 / 2 ^ 95)) * (((m : ℚ) + 1) / (m - 3))) * (128 * abundance X) := hstep1
        _ < (D : ℚ) * (2 ^ 80 + 1) * (128 * abundance X) := hstep2
        _ = (D : ℚ) * ((2 ^ 80 + 1) * 128 * abundance X) := by ring
        _ < (D : ℚ) * (2 ^ 80 * 243) := hstep3
        _ = (2 ^ 80 : ℚ) * ((D : ℚ) * 243) := by ring
    exact lt_of_mul_lt_mul_left hcomb (by positivity : (0 : ℚ) ≤ 2 ^ 80)
  exact final

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
