import OMAStatements.S_oeis_a092265

namespace OEISA092265Proof

open Polynomial

/-! ### Part 1: Polynomial congruence and q-binomial telescoping -/

def ModEq (N : ℕ) (f g : Polynomial ℤ) : Prop :=
  ∀ k ≤ N, f.coeff k = g.coeff k

lemma ModEq.refl (N : ℕ) (f : Polynomial ℤ) : ModEq N f f :=
  fun _ _ => rfl

lemma ModEq.symm {N : ℕ} {f g : Polynomial ℤ} (h : ModEq N f g) : ModEq N g f :=
  fun k hk => (h k hk).symm

lemma ModEq.trans {N : ℕ} {f g h : Polynomial ℤ} (h1 : ModEq N f g) (h2 : ModEq N g h) :
    ModEq N f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

lemma ModEq.add {N : ℕ} {f₁ g₁ f₂ g₂ : Polynomial ℤ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ + f₂) (g₁ + g₂) := by
  intro k hk
  simp [coeff_add, h1 k hk, h2 k hk]

lemma ModEq.sub {N : ℕ} {f₁ g₁ f₂ g₂ : Polynomial ℤ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ - f₂) (g₁ - g₂) := by
  intro k hk
  simp [coeff_sub, h1 k hk, h2 k hk]

lemma ModEq.mul {N : ℕ} {f₁ g₁ f₂ g₂ : Polynomial ℤ}
    (h1 : ModEq N f₁ g₁) (h2 : ModEq N f₂ g₂) : ModEq N (f₁ * f₂) (g₁ * g₂) := by
  intro k hk
  rw [coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f₁.coeff i * f₂.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g₁.coeff i * g₂.coeff j)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k + 1 := Finset.mem_range.mp hj
  rw [h1 j (by omega), h2 (k - j) (by omega)]

lemma ModEq.sum {ι : Type*} {N : ℕ} (s : Finset ι) {f g : ι → Polynomial ℤ}
    (h : ∀ i ∈ s, ModEq N (f i) (g i)) :
    ModEq N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i hi => h i hi k hk)

lemma modEq_X_pow_zero {N d : ℕ} (hd : N < d) : ModEq N (X ^ d) 0 := by
  intro k hk
  rw [coeff_X_pow, coeff_zero, if_neg (by omega)]

lemma modEq_one_sub_X_pow {N d : ℕ} (hd : N < d) : ModEq N (1 - X ^ d) 1 := by
  simpa using (ModEq.refl N 1).sub (modEq_X_pow_zero hd)

lemma modEq_cancel_left {N : ℕ} {d f g : Polynomial ℤ}
    (hd : d.coeff 0 = 1) (h : ModEq N (d * f) (d * g)) : ModEq N f g := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hmul : (d * (f - g)).coeff k = 0 := by
      rw [mul_sub, coeff_sub, h k hk, sub_self]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => d.coeff i * (f - g).coeff j)] at hmul
    rw [Finset.sum_range_succ'] at hmul
    have hrest : ∑ j ∈ Finset.range k, d.coeff (j + 1) * (f - g).coeff (k - (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have hsub : (f - g).coeff (k - (j + 1)) = 0 := by
        rw [coeff_sub, ih (k - (j + 1)) (by omega) (by omega), sub_self]
      rw [hsub, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, hd, one_mul, coeff_sub, sub_eq_zero] at hmul
    exact hmul

noncomputable def subsetPoly (M r : ℕ) : Polynomial ℤ :=
  ∑ T ∈ (Finset.range M).powersetCard r, X ^ (∑ x ∈ T, x)

noncomputable def poch (m r : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range r, (1 - X ^ (m + i + 1))

lemma subsetPoly_zero_right (M : ℕ) : subsetPoly M 0 = 1 := by
  simp [subsetPoly]

lemma subsetPoly_diag (r : ℕ) : subsetPoly r r = X ^ (r.choose 2) := by
  unfold subsetPoly
  have hcard : (Finset.range r).card = r := Finset.card_range r
  rw [show (Finset.range r).powersetCard r = {Finset.range r} by
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · intro ⟨hsub, hc⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hc])
    · rintro rfl
      exact ⟨Finset.Subset.refl _, hcard⟩]
  rw [Finset.sum_singleton, Finset.sum_range_id, Nat.choose_two_right]

lemma subsetPoly_succ_succ (M r : ℕ) :
    subsetPoly (M + 1) (r + 1) = subsetPoly M (r + 1) + X ^ M * subsetPoly M r := by
  unfold subsetPoly
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (M + 1)).powersetCard (r + 1))
    (fun T => M ∉ T)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨fun x hx => ?_, hcard⟩
      have hxlt := hsub hx
      have hxne : x ≠ M := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨fun x hx => Nat.lt_succ_of_lt (hsub hx), hcard⟩, fun hM => ?_⟩
      exact Nat.lt_irrefl M (hsub hM)
  · rw [Finset.mul_sum]
    apply Finset.sum_bij (fun T _ => T.erase M)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hT
      rcases hT with ⟨⟨hsub, hcard⟩, hM⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hxlt := Finset.mem_range.mp (hsub hx'.2)
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_erase_of_mem hM, hcard]
        simp
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_filter, not_not] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      refine ⟨insert M U, ?_, ?_⟩
      · have hnot : M ∉ U := fun hM => Nat.lt_irrefl M (Finset.mem_range.mp (hU.1 hM))
        simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self M U⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact Finset.mem_range.mpr (Nat.lt_succ_self x)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hU.1 hxU)))
        · rw [Finset.card_insert_of_notMem hnot, hU.2]
      · have hnot : M ∉ U := fun hM => Nat.lt_irrefl M (Finset.mem_range.mp (hU.1 hM))
        exact Finset.erase_insert hnot
    · intro T hT
      simp only [Finset.mem_filter, not_not] at hT
      rw [← pow_add, ← Finset.add_sum_erase T (fun x => x) hT.2]

lemma poch_zero (m : ℕ) : poch m 0 = 1 := by
  simp [poch]

lemma poch_succ_top (m r : ℕ) : poch m (r + 1) = (1 - X ^ (m + r + 1)) * poch m r := by
  unfold poch
  rw [Finset.prod_range_succ, mul_comm]

lemma poch_succ_bot (m r : ℕ) : poch m (r + 1) = (1 - X ^ (m + 1)) * poch (m + 1) r := by
  unfold poch
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  omega

lemma poch_coeff_zero (m r : ℕ) : (poch m r).coeff 0 = 1 := by
  induction r with
  | zero => simp [poch_zero]
  | succ r ih =>
    rw [poch_succ_top, mul_coeff_zero, coeff_sub, coeff_one_zero, coeff_X_pow]
    simp [ih]

lemma poch_mul_subsetPoly_aux :
    ∀ M m r : ℕ, m + r = M → poch 0 r * subsetPoly (m + r) r = X ^ (r.choose 2) * poch m r := by
  intro M
  induction M with
  | zero =>
    intro m r hmr
    have hm : m = 0 := by omega
    have hr : r = 0 := by omega
    subst hm; subst hr
    simp [poch_zero, subsetPoly_zero_right]
  | succ M ih =>
    intro m r hmr
    cases r with
    | zero =>
      simp [poch_zero, subsetPoly_zero_right]
    | succ r =>
      cases m with
      | zero =>
        simp [subsetPoly_diag, mul_comm]
      | succ m =>
        have hstep : m + 1 + (r + 1) = (m + r + 1) + 1 := by omega
        rw [hstep, subsetPoly_succ_succ, mul_add]
        have h1 : poch 0 (r + 1) * subsetPoly (m + r + 1) (r + 1) =
            X ^ ((r + 1).choose 2) * poch m (r + 1) := by
          have := ih m (r + 1) (by omega)
          simpa [Nat.add_assoc] using this
        have h2 : poch 0 r * subsetPoly (m + r + 1) r =
            X ^ (r.choose 2) * poch (m + 1) r := by
          have := ih (m + 1) r (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        rw [h1]
        have hpoch0 : poch 0 (r + 1) = (1 - X ^ (r + 1)) * poch 0 r := by
          simpa using poch_succ_top 0 r
        have hterm2 : poch 0 (r + 1) * (X ^ (m + r + 1) * subsetPoly (m + r + 1) r) =
            (1 - X ^ (r + 1)) * X ^ (m + r + 1) * (X ^ (r.choose 2) * poch (m + 1) r) := by
          rw [hpoch0]
          calc
            (1 - X ^ (r + 1)) * poch 0 r * (X ^ (m + r + 1) * subsetPoly (m + r + 1) r)
                = (1 - X ^ (r + 1)) * X ^ (m + r + 1) * (poch 0 r * subsetPoly (m + r + 1) r) := by ring
            _ = (1 - X ^ (r + 1)) * X ^ (m + r + 1) * (X ^ (r.choose 2) * poch (m + 1) r) := by rw [h2]
        rw [hterm2, poch_succ_bot m r, poch_succ_top (m + 1) r]
        have hchoose : (r + 1).choose 2 = r.choose 2 + r := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
        have hpow1 : X ^ (m + r + 1) * X ^ (r.choose 2) =
            (X ^ ((r + 1).choose 2) : Polynomial ℤ) * X ^ (m + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hpow2 : (X ^ (m + 1 + r + 1) : Polynomial ℤ) = X ^ (r + 1) * X ^ (m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          X ^ ((r + 1).choose 2) * ((1 - X ^ (m + 1)) * poch (m + 1) r) +
              (1 - X ^ (r + 1)) * X ^ (m + r + 1) * (X ^ (r.choose 2) * poch (m + 1) r)
              = X ^ ((r + 1).choose 2) * ((1 - X ^ (m + 1)) * poch (m + 1) r) +
                (1 - X ^ (r + 1)) * (X ^ (m + r + 1) * X ^ (r.choose 2)) * poch (m + 1) r := by ring
          _ = X ^ ((r + 1).choose 2) * ((1 - X ^ (m + 1)) * poch (m + 1) r) +
              (1 - X ^ (r + 1)) * (X ^ ((r + 1).choose 2) * X ^ (m + 1)) * poch (m + 1) r := by
              rw [hpow1]
          _ = X ^ ((r + 1).choose 2) * ((1 - X ^ (r + 1) * X ^ (m + 1)) * poch (m + 1) r) := by ring
          _ = X ^ ((r + 1).choose 2) * ((1 - X ^ (m + 1 + r + 1)) * poch (m + 1) r) := by rw [← hpow2]

lemma poch_mul_subsetPoly (m r : ℕ) :
    poch 0 r * subsetPoly (m + r) r = X ^ (r.choose 2) * poch m r :=
  poch_mul_subsetPoly_aux (m + r) m r rfl

lemma sum_telescope (N r' : ℕ) :
    ∑ m ∈ Finset.range (N + 1), X ^ m * (1 - X ^ (r' + 1)) * poch m r' = poch N (r' + 1) := by
  let Q : ℕ → Polynomial ℤ := fun m => ∏ i ∈ Finset.range (r' + 1), (1 - X ^ (m + i))
  have hQ0 : Q 0 = 0 := by
    dsimp [Q]
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ r'))
    simp
  have hQsucc : ∀ m, Q (m + 1) = poch m (r' + 1) := by
    intro m
    dsimp [Q, poch]
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    omega
  have hQbot : ∀ m, Q m = (1 - X ^ m) * poch m r' := by
    intro m
    dsimp [Q, poch]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero, mul_comm]
    congr 1
  have hdiff : ∀ m, X ^ m * (1 - X ^ (r' + 1)) * poch m r' = Q (m + 1) - Q m := by
    intro m
    rw [hQsucc, poch_succ_top, hQbot]
    have hpow : (X ^ (m + r' + 1) : Polynomial ℤ) = X ^ m * X ^ (r' + 1) := by
      rw [← pow_add]
      congr 1
    rw [hpow]
    ring
  calc
    ∑ m ∈ Finset.range (N + 1), X ^ m * (1 - X ^ (r' + 1)) * poch m r'
        = ∑ m ∈ Finset.range (N + 1), (Q (m + 1) - Q m) :=
          Finset.sum_congr rfl (fun m _ => hdiff m)
    _ = Q (N + 1) - Q 0 := Finset.sum_range_sub Q (N + 1)
    _ = poch N (r' + 1) := by rw [hQsucc, hQ0, sub_zero]

lemma modEq_poch_one (N r : ℕ) : ModEq N (poch N r) 1 := by
  induction r with
  | zero =>
    rw [poch_zero]
    exact ModEq.refl N 1
  | succ r ih =>
    rw [poch_succ_top]
    have h1 : ModEq N (1 - X ^ (N + r + 1)) 1 := modEq_one_sub_X_pow (by omega)
    simpa using h1.mul ih

lemma modEq_geom (N a : ℕ) (ha : 1 ≤ a) :
    ModEq N ((1 - X ^ a) * ∑ j ∈ Finset.range (N + 1), X ^ (a * (j + 1))) (X ^ a) := by
  have htel : (1 - X ^ a) * ∑ j ∈ Finset.range (N + 1), (X ^ (a * (j + 1)) : Polynomial ℤ) =
      X ^ a - X ^ (a * (N + 2)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j, (1 - X ^ a) * (X ^ (a * (j + 1)) : Polynomial ℤ) =
        X ^ (a * (j + 1)) - X ^ (a * (j + 2)) := by
      intro j
      have hpow : (X ^ a : Polynomial ℤ) * X ^ (a * (j + 1)) = X ^ (a * (j + 2)) := by
        rw [← pow_add]
        congr 1
        ring
      rw [sub_mul, one_mul, hpow]
    calc
      ∑ j ∈ Finset.range (N + 1), (1 - X ^ a) * (X ^ (a * (j + 1)) : Polynomial ℤ)
          = ∑ j ∈ Finset.range (N + 1), (X ^ (a * (j + 1)) - X ^ (a * (j + 2))) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
      _ = X ^ (a * (0 + 1)) - X ^ (a * (N + 1 + 1)) :=
            Finset.sum_range_sub' (fun j => (X ^ (a * (j + 1)) : Polynomial ℤ)) (N + 1)
      _ = X ^ a - X ^ (a * (N + 2)) := by simp
  rw [htel]
  have hgt : N < a * (N + 2) := by
    calc
      N < N + 2 := by omega
      _ = 1 * (N + 2) := (one_mul _).symm
      _ ≤ a * (N + 2) := Nat.mul_le_mul_right _ ha
  simpa using (ModEq.refl N (X ^ a)).sub (modEq_X_pow_zero hgt)

noncomputable def lhsPoly (N r : ℕ) : Polynomial ℤ :=
  (∑ j ∈ Finset.range (N + 1), X ^ (r * (j + 1))) * subsetPoly (N + r) r

noncomputable def rhsPoly (N r : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (N + 1),
    (∑ j ∈ Finset.range (N + 1), X ^ ((m + r) * (j + 1))) * subsetPoly (m + r) r

lemma modEq_lhsPoly_rhsPoly (N r' : ℕ) :
    ModEq N (lhsPoly N (r' + 1)) (rhsPoly N (r' + 1)) := by
  let D : Polynomial ℤ := (1 - X ^ (r' + 1)) * poch 0 (r' + 1)
  have hD0 : D.coeff 0 = 1 := by
    dsimp [D]
    rw [mul_coeff_zero, coeff_sub, coeff_one_zero, coeff_X_pow, poch_coeff_zero]
    simp
  apply modEq_cancel_left hD0
  have hL : ModEq N (D * lhsPoly N (r' + 1)) (X ^ ((r' + 1).choose 2 + (r' + 1))) := by
    have hrew : D * lhsPoly N (r' + 1) =
        ((1 - X ^ (r' + 1)) * ∑ j ∈ Finset.range (N + 1), X ^ ((r' + 1) * (j + 1))) *
        (poch 0 (r' + 1) * subsetPoly (N + (r' + 1)) (r' + 1)) := by
      dsimp [D, lhsPoly]
      ring
    rw [hrew, poch_mul_subsetPoly]
    have h1 := modEq_geom N (r' + 1) (Nat.succ_pos r')
    have h2 : ModEq N (X ^ ((r' + 1).choose 2) * poch N (r' + 1)) (X ^ ((r' + 1).choose 2)) := by
      simpa using (ModEq.refl N (X ^ ((r' + 1).choose 2))).mul (modEq_poch_one N (r' + 1))
    have h3 := h1.mul h2
    have hpow : (X ^ (r' + 1) : Polynomial ℤ) * X ^ ((r' + 1).choose 2) =
        X ^ ((r' + 1).choose 2 + (r' + 1)) := by
      rw [← pow_add, Nat.add_comm]
    simpa [hpow] using h3
  have hR : ModEq N (D * rhsPoly N (r' + 1)) (X ^ ((r' + 1).choose 2 + (r' + 1))) := by
    have hrew : D * rhsPoly N (r' + 1) =
        ∑ m ∈ Finset.range (N + 1),
          (1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r' *
          ((1 - X ^ (m + r' + 1)) * ∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))) := by
      dsimp [D, rhsPoly]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      calc
        (1 - X ^ (r' + 1)) * poch 0 (r' + 1) *
            ((∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))) *
              subsetPoly (m + (r' + 1)) (r' + 1))
            = (1 - X ^ (r' + 1)) *
              (∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))) *
              (poch 0 (r' + 1) * subsetPoly (m + (r' + 1)) (r' + 1)) := by ring
        _ = (1 - X ^ (r' + 1)) *
            (∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))) *
            (X ^ ((r' + 1).choose 2) * ((1 - X ^ (m + r' + 1)) * poch m r')) := by
            rw [poch_mul_subsetPoly, poch_succ_top]
        _ = (1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r' *
            ((1 - X ^ (m + r' + 1)) * ∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))) := by
            ring
    rw [hrew]
    have hsum : ModEq N
        (∑ m ∈ Finset.range (N + 1),
          (1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r' *
          ((1 - X ^ (m + r' + 1)) * ∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1))))
        (∑ m ∈ Finset.range (N + 1),
          X ^ ((r' + 1).choose 2 + (r' + 1)) * (X ^ m * (1 - X ^ (r' + 1)) * poch m r')) := by
      apply ModEq.sum
      intro m _
      have hg : ModEq N
          ((1 - X ^ (m + r' + 1)) * ∑ j ∈ Finset.range (N + 1), X ^ ((m + (r' + 1)) * (j + 1)))
          (X ^ (m + r' + 1)) := by
        simpa [Nat.add_assoc] using modEq_geom N (m + r' + 1) (by omega)
      have hm := (ModEq.refl N ((1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r')).mul hg
      have hpow : (X ^ ((r' + 1).choose 2) : Polynomial ℤ) * X ^ (m + r' + 1) =
          X ^ ((r' + 1).choose 2 + (r' + 1)) * X ^ m := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have heq : (1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r' * X ^ (m + r' + 1) =
          X ^ ((r' + 1).choose 2 + (r' + 1)) * (X ^ m * (1 - X ^ (r' + 1)) * poch m r') := by
        calc
          (1 - X ^ (r' + 1)) * X ^ ((r' + 1).choose 2) * poch m r' * X ^ (m + r' + 1)
              = (1 - X ^ (r' + 1)) * poch m r' * (X ^ ((r' + 1).choose 2) * X ^ (m + r' + 1)) := by ring
          _ = (1 - X ^ (r' + 1)) * poch m r' * (X ^ ((r' + 1).choose 2 + (r' + 1)) * X ^ m) := by
              rw [hpow]
          _ = X ^ ((r' + 1).choose 2 + (r' + 1)) * (X ^ m * (1 - X ^ (r' + 1)) * poch m r') := by ring
      simpa [heq] using hm
    refine hsum.trans ?_
    rw [← Finset.mul_sum, sum_telescope]
    simpa using (ModEq.refl N (X ^ ((r' + 1).choose 2 + (r' + 1)))).mul (modEq_poch_one N (r' + 1))
  exact hL.trans hR.symm

/-! ### Part 2: Extracting the degree-n coefficients as combinatorial counts -/

def lhsCount (r n : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 n,
    (((Finset.Icc t n).powersetCard r).filter (fun S => ∑ x ∈ S, x = n)).card

def rhsCount (r n : ℕ) : ℕ :=
  ∑ M ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
    (((Finset.range M).powersetCard r).filter (fun T => l * M + ∑ x ∈ T, x = n)).card

lemma coeff_mul_subsetPoly (n a M r : ℕ) :
    ((∑ j ∈ Finset.range (n + 1), (X ^ (a * (j + 1)) : Polynomial ℤ)) * subsetPoly M r).coeff n =
      ∑ j ∈ Finset.range (n + 1),
        ((((Finset.range M).powersetCard r).filter (fun T => a * (j + 1) + ∑ x ∈ T, x = n)).card : ℤ) := by
  unfold subsetPoly
  rw [Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, finsetSum_coeff]
  have hcast :
      ((((Finset.range M).powersetCard r).filter (fun T => a * (j + 1) + ∑ x ∈ T, x = n)).card : ℤ) =
      ∑ T ∈ (Finset.range M).powersetCard r,
        if a * (j + 1) + ∑ x ∈ T, x = n then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [hcast]
  apply Finset.sum_congr rfl
  intro T _
  rw [← pow_add, coeff_X_pow]
  by_cases h : a * (j + 1) + ∑ x ∈ T, x = n
  · simp [h]
  · simp [h, Ne.symm h]

lemma lhsPoly_coeff (n r' : ℕ) :
    (lhsPoly n (r' + 1)).coeff n = (lhsCount (r' + 1) n : ℤ) := by
  unfold lhsPoly lhsCount
  rw [coeff_mul_subsetPoly]
  rw [Finset.sum_range_succ]
  have hlast : ((((Finset.range (n + (r' + 1))).powersetCard (r' + 1)).filter
      (fun T => (r' + 1) * (n + 1) + ∑ x ∈ T, x = n)).card : ℤ) = 0 := by
    have hempty : (((Finset.range (n + (r' + 1))).powersetCard (r' + 1)).filter
        (fun T => (r' + 1) * (n + 1) + ∑ x ∈ T, x = n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ h
      have hge : n + 1 ≤ (r' + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r')
      omega
    simp [hempty]
  rw [hlast, add_zero, Nat.cast_sum]
  symm
  apply Finset.sum_bij (fun t _ => t - 1)
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_Icc] at ht₁ ht₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1]
    congr 1
    apply Finset.card_bij (fun S _ => S.image (· - t))
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      rcases hS with ⟨⟨hsub, hcard⟩, hsum⟩
      have hinj : Set.InjOn (· - t) (S : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := Finset.mem_Icc.mp (hsub hx)
        have hy' := Finset.mem_Icc.mp (hsub hy)
        omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_Icc.mp (hsub hx)
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_image_of_injOn hinj, hcard]
      · rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        have hadd : ∑ x ∈ S, (x - t + t) = ∑ x ∈ S, x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' := Finset.mem_Icc.mp (hsub hx)
          omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hadd
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS₁ hS₂
      ext x
      constructor
      · intro hx
        have hmem : x - t ∈ S₂.image (· - t) := heq ▸ Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        have hx' := Finset.mem_Icc.mp (hS₁.1.1 hx)
        have hy' := Finset.mem_Icc.mp (hS₂.1.1 hy)
        have : x = y := by omega
        exact this ▸ hy
      · intro hx
        have hmem : x - t ∈ S₁.image (· - t) := heq.symm ▸ Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        have hx' := Finset.mem_Icc.mp (hS₂.1.1 hx)
        have hy' := Finset.mem_Icc.mp (hS₁.1.1 hy)
        have : x = y := by omega
        exact this ▸ hy
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hsub, hcard⟩, hsum⟩
      refine ⟨T.image (· + t), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        have hinj : Function.Injective (· + t) := fun x y h => by dsimp only at h; omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxle : x ≤ ∑ z ∈ T, z := Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hx
          have htle : t ≤ (r' + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos r')
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.card_image_of_injective _ hinj, hcard]
        · rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, hcard]
          omega
      · ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨x + t, ⟨x, hx, rfl⟩, by omega⟩

lemma rhsPoly_coeff (n r' : ℕ) :
    (rhsPoly n (r' + 1)).coeff n = (rhsCount (r' + 1) n : ℤ) := by
  unfold rhsPoly rhsCount
  rw [finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (((∑ j ∈ Finset.range (n + 1), (X ^ ((m + (r' + 1)) * (j + 1)) : Polynomial ℤ)) *
        subsetPoly (m + (r' + 1)) (r' + 1)).coeff n) =
      ∑ l ∈ Finset.Icc 1 n,
        ((((Finset.range (m + (r' + 1))).powersetCard (r' + 1)).filter
          (fun T => l * (m + (r' + 1)) + ∑ x ∈ T, x = n)).card : ℤ) := by
    intro m _
    rw [coeff_mul_subsetPoly, Finset.sum_range_succ]
    have hlast : ((((Finset.range (m + (r' + 1))).powersetCard (r' + 1)).filter
        (fun T => (m + (r' + 1)) * (n + 1) + ∑ x ∈ T, x = n)).card : ℤ) = 0 := by
      have hempty : (((Finset.range (m + (r' + 1))).powersetCard (r' + 1)).filter
          (fun T => (m + (r' + 1)) * (n + 1) + ∑ x ∈ T, x = n)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _ h
        have hge : n + 1 ≤ (m + (r' + 1)) * (n + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      simp [hempty]
    rw [hlast, add_zero]
    symm
    apply Finset.sum_bij (fun l _ => l - 1)
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_range]
      omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_Icc] at hl₁ hl₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hl1 : l - 1 + 1 = l := by omega
      rw [hl1]
      congr 2
      ext T
      simp [Nat.mul_comm]
  rw [Finset.sum_congr rfl hterm]
  rw [Nat.cast_sum]
  have hcast : ∀ M ∈ Finset.Icc 1 n,
      ((∑ l ∈ Finset.Icc 1 n,
        (((Finset.range M).powersetCard (r' + 1)).filter
          (fun T => l * M + ∑ x ∈ T, x = n)).card : ℕ) : ℤ) =
      ∑ l ∈ Finset.Icc 1 n,
        ((((Finset.range M).powersetCard (r' + 1)).filter
          (fun T => l * M + ∑ x ∈ T, x = n)).card : ℤ) := by
    intro M _
    rw [Nat.cast_sum]
  rw [Finset.sum_congr rfl hcast]
  let f : ℕ → ℤ := fun M =>
    ∑ l ∈ Finset.Icc 1 n,
      ((((Finset.range M).powersetCard (r' + 1)).filter
        (fun T => l * M + ∑ x ∈ T, x = n)).card : ℤ)
  change ∑ m ∈ Finset.range (n + 1), f (m + (r' + 1)) = ∑ M ∈ Finset.Icc 1 n, f M
  have hzero_gt : ∀ M, n < M → f M = 0 := by
    intro M hM
    dsimp [f]
    apply Finset.sum_eq_zero
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hempty : (((Finset.range M).powersetCard (r' + 1)).filter
        (fun T => l * M + ∑ x ∈ T, x = n)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ h
      have hge : M ≤ l * M := Nat.le_mul_of_pos_left M (by omega)
      omega
    simp [hempty]
  have hzero_lt : ∀ M, M < r' + 1 → f M = 0 := by
    intro M hM
    dsimp [f]
    apply Finset.sum_eq_zero
    intro l _
    have hempty : (Finset.range M).powersetCard (r' + 1) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      rw [Finset.card_range]
      exact hM
    simp [hempty]
  rw [← Finset.sum_subset (Finset.filter_subset (fun m => m + (r' + 1) ≤ n) (Finset.range (n + 1)))]
  · symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun M => r' + 1 ≤ M) (Finset.Icc 1 n))]
    · apply Finset.sum_bij (fun M _ => M - (r' + 1))
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hM ⊢
        omega
      · intro M₁ hM₁ M₂ hM₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hM₁ hM₂
        omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨m + (r' + 1), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_Icc] at hM
        congr 1
        omega
    · intro M hM hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      exact hzero_lt M (hnot hM)
  · intro m hm hnot
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    exact hzero_gt (m + (r' + 1)) (hnot hm)

lemma lhsCount_eq_rhsCount (n r' : ℕ) :
    lhsCount (r' + 1) n = rhsCount (r' + 1) n := by
  have h : (lhsCount (r' + 1) n : ℤ) = (rhsCount (r' + 1) n : ℤ) := by
    rw [← lhsPoly_coeff, ← rhsPoly_coeff]
    exact modEq_lhsPoly_rhsPoly n r' n (le_refl n)
  exact Int.ofNat.inj h

/-! ### Part 3: LHS combinatorial reduction -/

lemma a_eq_sum_lhsCount (n : ℕ) :
    OMA.S_oeis_a092265.a n = ∑ r ∈ Finset.Icc 1 n, lhsCount r n := by
  unfold OMA.S_oeis_a092265.a
  let D : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter (fun S => S.Nonempty ∧ ∑ x ∈ S, x = n)
  have h1 :
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => p.parts.Nodup ∧ p.parts ≠ 0), OMA.S_oeis_a092265.smallestPart p =
      ∑ S ∈ D, (if h : S.Nonempty then S.min' h else 0) := by
    apply Finset.sum_bij (fun p _ => p.parts.toFinset)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hnodup, hne⟩
      simp only [D, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hxm : x ∈ p.parts := Multiset.mem_toFinset.mp hx
        have hpos : 0 < x := p.parts_pos hxm
        have hle : x ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem hxm
        exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
      · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
      · rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnodup, p.parts_sum]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      apply Nat.Partition.ext
      have h1' : p₁.parts = p₁.parts.toFinset.val := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₁.1]
      have h2' : p₂.parts = p₂.parts.toFinset.val := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp₂.1]
      rw [h1', h2', heq]
    · intro S hS
      simp only [D, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hsub, hne, hsum⟩
      let p : Nat.Partition n :=
        { parts := S.val
          parts_pos := fun hx => (Finset.mem_Icc.mp (hsub hx)).1
          parts_sum := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id'] at hsum
            exact hsum }
      refine ⟨p, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨S.nodup, ?_⟩
        obtain ⟨x, hx⟩ := hne
        intro h0
        have hx' : x ∈ p.parts := hx
        rw [h0] at hx'
        exact Multiset.notMem_zero x hx'
      · ext x
        simp [p]
    · intro p _
      rfl
  rw [h1]
  have h2 :
      ∑ S ∈ D, (if h : S.Nonempty then S.min' h else 0) =
      ∑ S ∈ D, ∑ t ∈ Finset.Icc 1 n, (if S ⊆ Finset.Icc t n then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro S hS
    simp only [D, Finset.mem_filter, Finset.mem_powerset] at hS
    rcases hS with ⟨hsub, hne, _⟩
    rw [dif_pos hne, Finset.sum_boole, Nat.cast_id]
    have hmin_mem : S.min' hne ∈ Finset.Icc 1 n := hsub (Finset.min'_mem S hne)
    have hmin_le : S.min' hne ≤ n := (Finset.mem_Icc.mp hmin_mem).2
    have hflt : (Finset.Icc 1 n).filter (fun t => S ⊆ Finset.Icc t n) =
        Finset.Icc 1 (S.min' hne) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ht1, _⟩, htS⟩
        exact ⟨ht1, (Finset.mem_Icc.mp (htS (Finset.min'_mem S hne))).1⟩
      · rintro ⟨ht1, htm⟩
        refine ⟨⟨ht1, le_trans htm hmin_le⟩, fun x hx => ?_⟩
        exact Finset.mem_Icc.mpr ⟨le_trans htm (Finset.min'_le S x hx), (Finset.mem_Icc.mp (hsub hx)).2⟩
    rw [hflt, Nat.card_Icc]
    have hmin1 : 1 ≤ S.min' hne := (Finset.mem_Icc.mp hmin_mem).1
    omega
  rw [h2, Finset.sum_comm]
  have h3 :
      ∑ t ∈ Finset.Icc 1 n, ∑ S ∈ D, (if S ⊆ Finset.Icc t n then 1 else 0) =
      ∑ t ∈ Finset.Icc 1 n,
        ∑ r ∈ Finset.Icc 1 n,
          (((Finset.Icc t n).powersetCard r).filter (fun S => ∑ x ∈ S, x = n)).card := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.sum_boole, Nat.cast_id]
    have hDt : D.filter (fun S => S ⊆ Finset.Icc t n) =
        (Finset.Icc t n).powerset.filter (fun S => S.Nonempty ∧ ∑ x ∈ S, x = n) := by
      ext S
      simp only [D, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hne, hsum⟩, hsub⟩
        exact ⟨hsub, hne, hsum⟩
      · rintro ⟨hsub, hne, hsum⟩
        refine ⟨⟨fun x hx => ?_, hne, hsum⟩, hsub⟩
        have hx' := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
    rw [hDt]
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 1 n)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _, hsum⟩, hcard⟩
        exact ⟨⟨hsub, hcard⟩, hsum⟩
      · rintro ⟨⟨hsub, hcard⟩, hsum⟩
        exact ⟨⟨hsub, Finset.card_pos.mp (by omega), hsum⟩, hcard⟩
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hsub, hne, hsum⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Finset.card_pos.mpr hne, ?_⟩
      calc
        S.card = ∑ _ ∈ S, 1 := by simp
        _ ≤ ∑ x ∈ S, x := Finset.sum_le_sum (fun x hx => by
            have := (Finset.mem_Icc.mp (hsub hx)).1; omega)
        _ = n := hsum
  rw [h3, Finset.sum_comm]
  rfl

/-! ### Part 4: Ferrers conjugation bijection and RHS reduction -/

def minPart {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.min' h else 0

def maxPart {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.max' h else 0

def tailCount {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun x => j ≤ x)).card

def toTriple {n : ℕ} (p : Nat.Partition n) : ℕ × ℕ × Finset ℕ :=
  (p.parts.card, minPart p, (Finset.Icc (minPart p + 1) (maxPart p)).image (tailCount p))

def partsOfTriple (M l : ℕ) (S : Finset ℕ) : Multiset ℕ :=
  (Finset.Icc 1 M).val.map (fun c => l + (S.filter (fun s => c ≤ s)).card)

lemma minPart_eq {n l r : ℕ} {p : Nat.Partition n}
    (hp : p.parts.toFinset = Finset.Icc l (l + r)) : minPart p = l := by
  unfold minPart
  have hne : p.parts.toFinset.Nonempty := ⟨l, hp ▸ Finset.mem_Icc.mpr ⟨le_refl l, Nat.le_add_right l r⟩⟩
  rw [dif_pos hne]
  apply le_antisymm
  · exact Finset.min'_le _ _ (hp ▸ Finset.mem_Icc.mpr ⟨le_refl l, Nat.le_add_right l r⟩)
  · have hmem : p.parts.toFinset.min' hne ∈ Finset.Icc l (l + r) := by
      rw [← hp]
      exact Finset.min'_mem _ hne
    exact (Finset.mem_Icc.mp hmem).1

lemma maxPart_eq {n l r : ℕ} {p : Nat.Partition n}
    (hp : p.parts.toFinset = Finset.Icc l (l + r)) : maxPart p = l + r := by
  unfold maxPart
  have hne : p.parts.toFinset.Nonempty := ⟨l, hp ▸ Finset.mem_Icc.mpr ⟨le_refl l, Nat.le_add_right l r⟩⟩
  rw [dif_pos hne]
  apply le_antisymm
  · have hmem : p.parts.toFinset.max' hne ∈ Finset.Icc l (l + r) := by
      rw [← hp]
      exact Finset.max'_mem _ hne
    exact (Finset.mem_Icc.mp hmem).2
  · exact Finset.le_max' _ _ (hp ▸ Finset.mem_Icc.mpr ⟨Nat.le_add_right l r, le_refl _⟩)

lemma tailCount_succ {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    tailCount p j = tailCount p (j + 1) + p.parts.count j := by
  unfold tailCount
  have hfilt : p.parts.filter (fun x => j ≤ x) =
      p.parts.filter (fun x => j + 1 ≤ x) + p.parts.filter (fun x => x = j) := by
    rw [Multiset.ext]
    intro x
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases h1 : x = j
    · subst h1
      simp
    · by_cases h2 : j + 1 ≤ x
      · have h3 : j ≤ x := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ j ≤ x := by omega
        simp [h1, h2, h3]
  rw [hfilt, Multiset.card_add]
  congr 1
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  rw [Multiset.ext]
  intro x
  simp only [Multiset.count_filter, eq_comm]

lemma tailCount_strictAntiOn {n l r : ℕ} {p : Nat.Partition n}
    (hp : p.parts.toFinset = Finset.Icc l (l + r)) :
    StrictAntiOn (tailCount p) (Finset.Icc l (l + r + 1) : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hstep : ∀ k, l ≤ k → k ≤ l + r → tailCount p (k + 1) < tailCount p k := by
    intro k hk1 hk2
    rw [tailCount_succ p k]
    have hmem : k ∈ p.parts := Multiset.mem_toFinset.mp (hp ▸ Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    have hpos : 0 < p.parts.count k := Multiset.count_pos.mpr hmem
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha.1 (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (a + d + 1) (by omega) (by omega)
    exact lt_trans h2 h1

lemma sum_tailCount_multiset (m : Multiset ℕ) (K : ℕ) (hK : ∀ x ∈ m, x ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, (m.filter (fun x => j ≤ x)).card = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ≤ K := hK a (Multiset.mem_cons_self a m)
    have hm : ∀ x ∈ m, x ≤ K := fun x hx => hK x (Multiset.mem_cons_of_mem hx)
    have hstep : ∑ j ∈ Finset.Icc 1 K, ((a ::ₘ m).filter (fun x => j ≤ x)).card =
        ∑ j ∈ Finset.Icc 1 K, ((if j ≤ a then 1 else 0) + (m.filter (fun x => j ≤ x)).card) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hja : j ≤ a
      · rw [Multiset.filter_cons_of_pos m hja, Multiset.card_cons, if_pos hja, Nat.add_comm]
      · rw [Multiset.filter_cons_of_neg m hja, if_neg hja, zero_add]
    rw [hstep, Finset.sum_add_distrib, ih hm, Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.Icc 1 K).filter (fun j => j ≤ a) = Finset.Icc 1 a := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hflt, Nat.card_Icc, Multiset.sum_cons]
    omega

lemma tailCount_eq_card_of_le {n l r : ℕ} {p : Nat.Partition n}
    (hp : p.parts.toFinset = Finset.Icc l (l + r)) {j : ℕ} (hj : j ≤ l) :
    tailCount p j = p.parts.card := by
  unfold tailCount
  rw [Multiset.filter_eq_self.mpr]
  intro x hx
  have hx' := Finset.mem_Icc.mp (hp ▸ Multiset.mem_toFinset.mpr hx)
  omega

lemma tailCount_eq_zero_of_gt {n l r : ℕ} {p : Nat.Partition n}
    (hp : p.parts.toFinset = Finset.Icc l (l + r)) {j : ℕ} (hj : l + r < j) :
    tailCount p j = 0 := by
  unfold tailCount
  rw [Multiset.filter_eq_nil.mpr]
  · simp
  · intro x hx
    have hx' := Finset.mem_Icc.mp (hp ▸ Multiset.mem_toFinset.mpr hx)
    omega

lemma exists_eq_of_step_le_one {f : ℕ → ℕ} (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ c, a ≤ c → c < b → f (c + 1) ≤ f c ∧ f c ≤ f (c + 1) + 1) :
    ∀ y, f b ≤ y → y ≤ f a → ∃ c ∈ Finset.Icc a b, f c = y := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    intro y hy1 hy2
    exact ⟨0, Finset.mem_Icc.mpr ⟨le_refl 0, le_refl 0⟩, by omega⟩
  | succ b ih =>
    intro y hy1 hy2
    by_cases heq : a = b + 1
    · subst heq
      exact ⟨b + 1, Finset.mem_Icc.mpr ⟨le_refl _, le_refl _⟩, by omega⟩
    · have hab' : a ≤ b := by omega
      by_cases hy : y = f (b + 1)
      · exact ⟨b + 1, Finset.mem_Icc.mpr ⟨hab, le_refl _⟩, hy.symm⟩
      · have hbstep := hstep b hab' (Nat.lt_succ_self b)
        obtain ⟨c, hc, hfc⟩ := ih hab' (fun c hc1 hc2 => hstep c hc1 (Nat.lt_succ_of_lt hc2))
          y (by omega) hy2
        have hc' := Finset.mem_Icc.mp hc
        exact ⟨c, Finset.mem_Icc.mpr ⟨hc'.1, Nat.le_succ_of_le hc'.2⟩, hfc⟩

lemma partsOfTriple_sum {M l : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (M - 1)) :
    (partsOfTriple M l S).sum = l * M + ∑ x ∈ S, x := by
  unfold partsOfTriple
  change ∑ c ∈ Finset.Icc 1 M, (l + (S.filter (fun s => c ≤ s)).card) = l * M + ∑ x ∈ S, x
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hM : M + 1 - 1 = M := by omega
  rw [hM, Nat.mul_comm]
  congr 1
  have hcard : ∀ c ∈ Finset.Icc 1 M,
      (S.filter (fun s => c ≤ s)).card = ∑ s ∈ S, (if c ≤ s then 1 else 0) := by
    intro c _
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_boole, Nat.cast_id]
  have hs' := Finset.mem_Icc.mp (hS hs)
  have hflt : (Finset.Icc 1 M).filter (fun c => c ≤ s) = Finset.Icc 1 s := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hflt, Nat.card_Icc]
  omega

lemma partsOfTriple_toFinset {M l : ℕ} {S : Finset ℕ}
    (hM : 1 ≤ M) (hS : S ⊆ Finset.Icc 1 (M - 1)) :
    (partsOfTriple M l S).toFinset = Finset.Icc l (l + S.card) := by
  let h : ℕ → ℕ := fun c => l + (S.filter (fun s => c ≤ s)).card
  have h1 : h 1 = l + S.card := by
    dsimp [h]
    congr 1
    rw [Finset.filter_eq_self.mpr]
    intro s hs
    exact (Finset.mem_Icc.mp (hS hs)).1
  have hMval : h M = l := by
    dsimp [h]
    have hempty : S.filter (fun s => M ≤ s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs
      have hs' := Finset.mem_Icc.mp (hS hs)
      omega
    simp [hempty]
  have hstep : ∀ c, 1 ≤ c → c < M → h (c + 1) ≤ h c ∧ h c ≤ h (c + 1) + 1 := by
    intro c _ _
    dsimp [h]
    have hsplit : S.filter (fun s => c ≤ s) =
        S.filter (fun s => c + 1 ≤ s) ∪ S.filter (fun s => s = c) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hs : s ∈ S
      · simp [hs]
        omega
      · simp [hs]
    have hdisj : Disjoint (S.filter (fun s => c + 1 ≤ s)) (S.filter (fun s => s = c)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter] at hs1 hs2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hle1 : (S.filter (fun s => s = c)).card ≤ 1 := by
      have hsub : S.filter (fun s => s = c) ⊆ {c} := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_singleton] at hs ⊢
        exact hs.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  ext y
  simp only [partsOfTriple, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
  constructor
  · rintro ⟨c, _, rfl⟩
    have hle : (S.filter (fun s => c ≤ s)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · rintro ⟨hy1, hy2⟩
    obtain ⟨c, hc, hfc⟩ := exists_eq_of_step_le_one 1 M hM hstep y (hMval ▸ hy1) (h1 ▸ hy2)
    exact ⟨c, Finset.mem_Icc.mp hc, hfc⟩

lemma strictAntiOn_eq_of_image_eq {a b : ℕ} {f g : ℕ → ℕ}
    (hf : StrictAntiOn f (Finset.Icc a b : Set ℕ))
    (hg : StrictAntiOn g (Finset.Icc a b : Set ℕ))
    (him : (Finset.Icc a b).image f = (Finset.Icc a b).image g) :
    ∀ j ∈ Finset.Icc a b, f j = g j := by
  intro j hj
  let S := (Finset.Icc a b).image f
  have hcard_gt : ∀ (φ : ℕ → ℕ), StrictAntiOn φ (Finset.Icc a b : Set ℕ) →
      (Finset.Icc a b).image φ = S →
      (S.filter (fun x => φ j < x)).card = j - a := by
    intro φ hφ hφS
    have hfilt : S.filter (fun x => φ j < x) = (Finset.Ico a j).image φ := by
      ext x
      simp only [Finset.mem_filter, ← hφS, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hlt⟩
        have hkj : k < j := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hjk
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hφ hj (Finset.mem_Icc.mpr hk) hjk)
        exact ⟨k, ⟨hk.1, hkj⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        have hk' : k ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hk.1, by omega⟩
        exact ⟨⟨k, Finset.mem_Icc.mp hk', rfl⟩, hφ hk' hj hk.2⟩
    rw [hfilt, Finset.card_image_of_injOn (hφ.injOn.mono (by
      intro k hk
      simp only [Finset.coe_Ico, Finset.coe_Icc, Set.mem_Ico, Set.mem_Icc] at hk ⊢
      have hj' := Finset.mem_Icc.mp hj
      omega))]
    rw [Nat.card_Ico]
  have hcf := hcard_gt f hf rfl
  have hcg := hcard_gt g hg him.symm
  have hfj : f j ∈ S := Finset.mem_image_of_mem f hj
  have hgj : g j ∈ S := by
    change g j ∈ (Finset.Icc a b).image f
    rw [him]
    exact Finset.mem_image_of_mem g hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hss : S.filter (fun x => g j < x) ⊂ S.filter (fun x => f j < x) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨g j, Finset.mem_filter.mpr ⟨hgj, hlt⟩, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hlt hx.2⟩
    have := Finset.card_lt_card hss
    omega
  · have hss : S.filter (fun x => f j < x) ⊂ S.filter (fun x => g j < x) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨f j, Finset.mem_filter.mpr ⟨hfj, hgt⟩, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hgt hx.2⟩
    have := Finset.card_lt_card hss
    omega

def tripleSet (n : ℕ) : Finset (ℕ × ℕ × Finset ℕ) :=
  ((Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n).powerset)).filter
    (fun t => t.2.2 ⊆ Finset.Icc 1 (t.1 - 1) ∧ t.2.1 * t.1 + ∑ x ∈ t.2.2, x = n)

lemma toTriple_mem_tripleSet {n : ℕ} {p : Nat.Partition n}
    (hp : OMA.S_oeis_a092265.GapFree p) : toTriple p ∈ tripleSet n := by
  rcases hp with ⟨l, r, hlr⟩
  have hmin : minPart p = l := minPart_eq hlr
  have hmax : maxPart p = l + r := maxPart_eq hlr
  have hl_mem : l ∈ p.parts := Multiset.mem_toFinset.mp
    (hlr ▸ Finset.mem_Icc.mpr ⟨le_refl l, Nat.le_add_right l r⟩)
  have hl1 : 1 ≤ l := p.parts_pos hl_mem
  have hM1 : 1 ≤ p.parts.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at hl_mem; exact Multiset.notMem_zero l hl_mem)
  have hanti : StrictAntiOn (tailCount p) (Finset.Icc (l + 1) (l + r) : Set ℕ) :=
    (tailCount_strictAntiOn hlr).mono (by
      intro x hx
      simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢
      omega)
  have hSsub : (Finset.Icc (l + 1) (l + r)).image (tailCount p) ⊆ Finset.Icc 1 (p.parts.card - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_Icc.mp hj
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · have htop : l + r ∈ p.parts := Multiset.mem_toFinset.mp
        (hlr ▸ Finset.mem_Icc.mpr ⟨Nat.le_add_right l r, le_refl _⟩)
      have hmemf : l + r ∈ p.parts.filter (fun x => j ≤ x) := Multiset.mem_filter.mpr ⟨htop, hj'.2⟩
      exact Multiset.card_pos.mpr (fun h0 => by rw [h0] at hmemf; exact Multiset.notMem_zero _ hmemf)
    · have hlt : tailCount p j < tailCount p l :=
        tailCount_strictAntiOn hlr (Finset.mem_Icc.mpr ⟨le_refl l, by omega⟩)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [tailCount_eq_card_of_le hlr (le_refl l)] at hlt
      omega
  have hsum : l * p.parts.card + ∑ x ∈ (Finset.Icc (l + 1) (l + r)).image (tailCount p), x = n := by
    rw [Finset.sum_image (fun x hx y hy h => hanti.injOn hx hy h)]
    have hleft : l * p.parts.card = ∑ j ∈ Finset.Icc 1 l, tailCount p j := by
      have hconst : ∀ j ∈ Finset.Icc 1 l, tailCount p j = p.parts.card :=
        fun j hj => tailCount_eq_card_of_le hlr (Finset.mem_Icc.mp hj).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : l + 1 - 1 = l := by omega
      rw [this]
    rw [hleft]
    have hunion : Finset.Icc 1 l ∪ Finset.Icc (l + 1) (l + r) = Finset.Icc 1 (l + r) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (l + r)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [← Finset.sum_union hdisj, hunion]
    have hleK : ∀ x ∈ p.parts, x ≤ l + r := fun x hx =>
      (Finset.mem_Icc.mp (hlr ▸ Multiset.mem_toFinset.mpr hx)).2
    unfold tailCount
    rw [sum_tailCount_multiset p.parts (l + r) hleK, p.parts_sum]
  have hlM : l * p.parts.card ≤ n := by omega
  have hMn : p.parts.card ≤ n := le_trans (Nat.le_mul_of_pos_left _ hl1) hlM
  have hln : l ≤ n := le_trans (Nat.le_mul_of_pos_right _ hM1) hlM
  simp only [tripleSet, toTriple, hmin, hmax, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_powerset]
  refine ⟨⟨⟨hM1, hMn⟩, ⟨hl1, hln⟩, ?_⟩, hSsub, hsum⟩
  intro y hy
  have hy' := Finset.mem_Icc.mp (hSsub hy)
  exact Finset.mem_Icc.mpr ⟨hy'.1, by omega⟩

lemma toTriple_injOn {n : ℕ} {p₁ p₂ : Nat.Partition n}
    (hp₁ : OMA.S_oeis_a092265.GapFree p₁) (hp₂ : OMA.S_oeis_a092265.GapFree p₂)
    (heq : toTriple p₁ = toTriple p₂) : p₁ = p₂ := by
  rcases hp₁ with ⟨l₁, r₁, hlr₁⟩
  rcases hp₂ with ⟨l₂, r₂, hlr₂⟩
  have hmin₁ := minPart_eq hlr₁
  have hmax₁ := maxPart_eq hlr₁
  have hmin₂ := minPart_eq hlr₂
  have hmax₂ := maxPart_eq hlr₂
  simp only [toTriple, hmin₁, hmax₁, hmin₂, hmax₂, Prod.mk.injEq] at heq
  rcases heq with ⟨hcard, hl, him⟩
  subst hl
  have hanti₁ : StrictAntiOn (tailCount p₁) (Finset.Icc (l₁ + 1) (l₁ + r₁) : Set ℕ) :=
    (tailCount_strictAntiOn hlr₁).mono (by
      intro x hx; simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢; omega)
  have hanti₂ : StrictAntiOn (tailCount p₂) (Finset.Icc (l₁ + 1) (l₁ + r₂) : Set ℕ) :=
    (tailCount_strictAntiOn hlr₂).mono (by
      intro x hx; simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢; omega)
  have hcardS : ((Finset.Icc (l₁ + 1) (l₁ + r₁)).image (tailCount p₁)).card =
      ((Finset.Icc (l₁ + 1) (l₁ + r₂)).image (tailCount p₂)).card := by rw [him]
  rw [Finset.card_image_of_injOn hanti₁.injOn, Finset.card_image_of_injOn hanti₂.injOn,
    Nat.card_Icc, Nat.card_Icc] at hcardS
  have hr : r₁ = r₂ := by omega
  subst hr
  have hmid := strictAntiOn_eq_of_image_eq hanti₁ hanti₂ him
  have hall : ∀ j : ℕ, tailCount p₁ j = tailCount p₂ j := by
    intro j
    by_cases h1 : j ≤ l₁
    · rw [tailCount_eq_card_of_le hlr₁ h1, tailCount_eq_card_of_le hlr₂ h1, hcard]
    · by_cases h2 : j ≤ l₁ + r₁
      · exact hmid j (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
      · rw [tailCount_eq_zero_of_gt hlr₁ (by omega), tailCount_eq_zero_of_gt hlr₂ (by omega)]
  apply Nat.Partition.ext
  rw [Multiset.ext]
  intro x
  have h1 := tailCount_succ p₁ x
  have h2 := tailCount_succ p₂ x
  have hx0 := hall x
  have hx1 := hall (x + 1)
  omega

lemma toTriple_surj {n : ℕ} {t : ℕ × ℕ × Finset ℕ} (ht : t ∈ tripleSet n) :
    ∃ p : Nat.Partition n, OMA.S_oeis_a092265.GapFree p ∧ toTriple p = t := by
  rcases t with ⟨M, l, S⟩
  simp only [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_powerset] at ht
  rcases ht with ⟨⟨⟨hM1, _⟩, ⟨hl1, _⟩, _⟩, hSsub, hsum⟩
  let p : Nat.Partition n :=
    { parts := partsOfTriple M l S
      parts_pos := by
        intro x hx
        simp only [partsOfTriple, Multiset.mem_map, Finset.mem_val] at hx
        rcases hx with ⟨_, _, rfl⟩
        omega
      parts_sum := by rw [partsOfTriple_sum hSsub, hsum] }
  have htoFin : p.parts.toFinset = Finset.Icc l (l + S.card) :=
    partsOfTriple_toFinset hM1 hSsub
  refine ⟨p, ⟨l, S.card, htoFin⟩, ?_⟩
  have hmin : minPart p = l := minPart_eq htoFin
  have hmax : maxPart p = l + S.card := maxPart_eq htoFin
  have hcardp : p.parts.card = M := by
    change ((Finset.Icc 1 M).val.map _).card = M
    rw [Multiset.card_map]
    change (Finset.Icc 1 M).card = M
    rw [Nat.card_Icc]
    omega
  simp only [toTriple, hmin, hmax, hcardp, Prod.mk.injEq, true_and]
  have hanti : StrictAntiOn (tailCount p) (Finset.Icc (l + 1) (l + S.card) : Set ℕ) :=
    (tailCount_strictAntiOn htoFin).mono (by
      intro x hx; simp only [Finset.coe_Icc, Set.mem_Icc] at hx ⊢; omega)
  have hcard_im : ((Finset.Icc (l + 1) (l + S.card)).image (tailCount p)).card = S.card := by
    rw [Finset.card_image_of_injOn hanti.injOn, Nat.card_Icc]
    omega
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hcard_im])
  intro s hs
  rw [Finset.mem_image]
  let j := l + (S.filter (fun x => s ≤ x)).card
  have hpos : 1 ≤ (S.filter (fun x => s ≤ x)).card :=
    Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, le_refl s⟩⟩
  have hle : (S.filter (fun x => s ≤ x)).card ≤ S.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  change (((Finset.Icc 1 M).val.map (fun c => l + (S.filter (fun x => c ≤ x)).card)).filter
    (fun y => j ≤ y)).card = s
  rw [Multiset.filter_map, Multiset.card_map]
  change ((Finset.Icc 1 M).filter (fun c => j ≤ l + (S.filter (fun x => c ≤ x)).card)).card = s
  have hflt : (Finset.Icc 1 M).filter (fun c => j ≤ l + (S.filter (fun x => c ≤ x)).card) =
      Finset.Icc 1 s := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc, j]
    have hs' := Finset.mem_Icc.mp (hSsub hs)
    constructor
    · rintro ⟨⟨hc1, _⟩, hcle⟩
      refine ⟨hc1, ?_⟩
      by_contra hgt
      push Not at hgt
      have hss : S.filter (fun x => c ≤ x) ⊂ S.filter (fun x => s ≤ x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨s, Finset.mem_filter.mpr ⟨hs, le_refl s⟩, by simp; omega⟩
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, by omega⟩
      have := Finset.card_lt_card hss
      omega
    · rintro ⟨hc1, hcs⟩
      refine ⟨⟨hc1, by omega⟩, ?_⟩
      have hsub' : S.filter (fun x => s ≤ x) ⊆ S.filter (fun x => c ≤ x) := by
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, le_trans hcs hx.2⟩
      have := Finset.card_le_card hsub'
      omega
  rw [hflt, Nat.card_Icc]
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (hSsub hs)).1
  omega

lemma consec_iff_nonempty {n : ℕ} {p : Nat.Partition n}
    (hp : OMA.S_oeis_a092265.GapFree p) :
    OMA.S_oeis_a092265.ConsecutiveDistinctParts p ↔ (toTriple p).2.2.Nonempty := by
  rcases hp with ⟨l, r, hlr⟩
  have hmin := minPart_eq hlr
  have hmax := maxPart_eq hlr
  simp only [toTriple, hmin, hmax, Finset.image_nonempty]
  constructor
  · rintro ⟨l', r', hr', hlr'⟩
    have hmin' := minPart_eq hlr'
    have hmax' := maxPart_eq hlr'
    have hr : 1 ≤ r := by omega
    exact ⟨l + 1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  · rintro ⟨j, hj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact ⟨l, r, by omega, hlr⟩

open Classical in
lemma a034296_eq_card_tripleSet (n : ℕ) :
    OMA.S_oeis_a092265.a034296 n = (tripleSet n).card := by
  unfold OMA.S_oeis_a092265.a034296
  apply Finset.card_bij (fun p _ => toTriple p)
  · intro p hp
    exact toTriple_mem_tripleSet (Finset.mem_filter.mp hp).2
  · intro p₁ hp₁ p₂ hp₂ heq
    exact toTriple_injOn (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
  · intro t ht
    obtain ⟨p, hp, htp⟩ := toTriple_surj ht
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, htp⟩

open Classical in
lemma a237665_eq_card_tripleSet_nonempty (n : ℕ) :
    OMA.S_oeis_a092265.a237665 n = ((tripleSet n).filter (fun t => t.2.2.Nonempty)).card := by
  unfold OMA.S_oeis_a092265.a237665
  apply Finset.card_bij (fun p _ => toTriple p)
  · intro p hp
    have hcp := (Finset.mem_filter.mp hp).2
    have hgf : OMA.S_oeis_a092265.GapFree p := by
      rcases hcp with ⟨l, r, _, h⟩; exact ⟨l, r, h⟩
    exact Finset.mem_filter.mpr ⟨toTriple_mem_tripleSet hgf, (consec_iff_nonempty hgf).mp hcp⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hgf₁ : OMA.S_oeis_a092265.GapFree p₁ := by
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨l, r, _, h⟩; exact ⟨l, r, h⟩
    have hgf₂ : OMA.S_oeis_a092265.GapFree p₂ := by
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨l, r, _, h⟩; exact ⟨l, r, h⟩
    exact toTriple_injOn hgf₁ hgf₂ heq
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht', hne⟩
    obtain ⟨p, hgf, htp⟩ := toTriple_surj ht'
    have hcp : OMA.S_oeis_a092265.ConsecutiveDistinctParts p :=
      (consec_iff_nonempty hgf).mpr (htp ▸ hne)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩, htp⟩

lemma card_tripleSet_eq (n : ℕ) :
    (tripleSet n).card =
      ∑ M ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => l * M + ∑ x ∈ S, x = n)).card := by
  unfold tripleSet
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_congr rfl (fun M _ => Finset.sum_product _ _ _)]
  apply Finset.sum_congr rfl
  intro M hM
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hsub, hsum⟩
    exact ⟨hsub, hsum⟩
  · rintro ⟨hsub, hsum⟩
    have hMn : M ≤ n := (Finset.mem_Icc.mp hM).2
    refine ⟨fun x hx => ?_, hsub, hsum⟩
    have hx' := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩

lemma card_tripleSet_nonempty_eq (n : ℕ) :
    ((tripleSet n).filter (fun t => t.2.2.Nonempty)).card =
      ∑ M ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => S.Nonempty ∧ l * M + ∑ x ∈ S, x = n)).card := by
  unfold tripleSet
  rw [Finset.filter_filter, Finset.card_filter, Finset.sum_product,
    Finset.sum_congr rfl (fun M _ => Finset.sum_product _ _ _)]
  apply Finset.sum_congr rfl
  intro M hM
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.card_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, ⟨hsub, hsum⟩, hne⟩
    exact ⟨hsub, hne, hsum⟩
  · rintro ⟨hsub, hne, hsum⟩
    have hMn : M ≤ n := (Finset.mem_Icc.mp hM).2
    refine ⟨fun x hx => ?_, ⟨hsub, hsum⟩, hne⟩
    have hx' := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, by omega⟩

lemma combine_pair (M l n : ℕ) (hM : 1 ≤ M) :
    ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => l * M + ∑ x ∈ S, x = n)).card +
    ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => S.Nonempty ∧ l * M + ∑ x ∈ S, x = n)).card =
    ((Finset.range M).powerset.filter (fun T => T.Nonempty ∧ l * M + ∑ x ∈ T, x = n)).card := by
  let U := (Finset.range M).powerset.filter (fun T => T.Nonempty ∧ l * M + ∑ x ∈ T, x = n)
  have hsplitU : (U.filter (fun T => 0 ∈ T)).card + (U.filter (fun T => 0 ∉ T)).card = U.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext T
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro T h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  rw [← hsplitU]
  congr 1
  · apply Finset.card_bij (fun S _ => insert 0 S)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hsub, hsum⟩
      have h0 : 0 ∉ S := fun h => by have := (Finset.mem_Icc.mp (hsub h)).1; omega
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, Finset.insert_nonempty 0 S, ?_⟩, Finset.mem_insert_self 0 S⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_range.mpr (by omega)
        · have hx' := Finset.mem_Icc.mp (hsub hxS)
          exact Finset.mem_range.mpr (by omega)
      · rw [Finset.sum_insert h0, zero_add, hsum]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      have h0₁ : 0 ∉ S₁ := fun h => by have := (Finset.mem_Icc.mp (hS₁.1 h)).1; omega
      have h0₂ : 0 ∉ S₂ := fun h => by have := (Finset.mem_Icc.mp (hS₂.1 h)).1; omega
      rw [← Finset.erase_insert h0₁, ← Finset.erase_insert h0₂, heq]
    · intro T hT
      simp only [U, Finset.mem_filter, Finset.mem_powerset] at hT
      rcases hT with ⟨⟨hsub, _, hsum⟩, h0T⟩
      refine ⟨T.erase 0, ?_, Finset.insert_erase h0T⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        have hxlt := Finset.mem_range.mp (hsub hx'.2)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.add_sum_erase T (fun x => x) h0T
        rw [zero_add] at this
        rw [this, hsum]
  · congr 1
    ext T
    simp only [U, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hne, hsum⟩
      refine ⟨⟨fun x hx => ?_, hne, hsum⟩, fun h0 => ?_⟩
      · have hx' := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_range.mpr (by omega)
      · have := (Finset.mem_Icc.mp (hsub h0)).1
        omega
    · rintro ⟨⟨hsub, hne, hsum⟩, h0⟩
      refine ⟨fun x hx => ?_, hne, hsum⟩
      have hxlt := Finset.mem_range.mp (hsub hx)
      have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma rhs_eq_sum_rhsCount (n : ℕ) :
    OMA.S_oeis_a092265.a034296 n + OMA.S_oeis_a092265.a237665 n =
      ∑ r ∈ Finset.Icc 1 n, rhsCount r n := by
  rw [a034296_eq_card_tripleSet, a237665_eq_card_tripleSet_nonempty,
    card_tripleSet_eq, card_tripleSet_nonempty_eq, ← Finset.sum_add_distrib]
  have h1 :
      ∑ M ∈ Finset.Icc 1 n,
        (∑ l ∈ Finset.Icc 1 n,
          ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => l * M + ∑ x ∈ S, x = n)).card +
         ∑ l ∈ Finset.Icc 1 n,
          ((Finset.Icc 1 (M - 1)).powerset.filter (fun S => S.Nonempty ∧ l * M + ∑ x ∈ S, x = n)).card) =
      ∑ M ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        ∑ r ∈ Finset.Icc 1 n,
          (((Finset.range M).powersetCard r).filter (fun T => l * M + ∑ x ∈ T, x = n)).card := by
    apply Finset.sum_congr rfl
    intro M hM
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    have hMn : M ≤ n := (Finset.mem_Icc.mp hM).2
    rw [combine_pair M l n hM1]
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Icc 1 n)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_Icc] at hr
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _, hsum⟩, hcard⟩
        exact ⟨⟨hsub, hcard⟩, hsum⟩
      · rintro ⟨⟨hsub, hcard⟩, hsum⟩
        exact ⟨⟨hsub, Finset.card_pos.mp (by omega), hsum⟩, hcard⟩
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
      rcases hT with ⟨hsub, hne, _⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Finset.card_pos.mpr hne, ?_⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range]; exact hMn)
  rw [h1]
  have hswap1 :
      ∑ M ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n,
        (((Finset.range M).powersetCard r).filter (fun T => l * M + ∑ x ∈ T, x = n)).card =
      ∑ M ∈ Finset.Icc 1 n, ∑ r ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        (((Finset.range M).powersetCard r).filter (fun T => l * M + ∑ x ∈ T, x = n)).card :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap1, Finset.sum_comm]
  rfl

theorem main_proof : ∀ n : ℕ,
    OMA.S_oeis_a092265.a n = OMA.S_oeis_a092265.a034296 n + OMA.S_oeis_a092265.a237665 n := by
  intro n
  rw [a_eq_sum_lhsCount, rhs_eq_sum_rhsCount]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
  exact lhsCount_eq_rhsCount n r'

end OEISA092265Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092265.main :=
  OEISA092265Proof.main_proof
