import OMAStatements.S_oeis_a329512

namespace OMA.A329512Aux
open OMA.S_oeis_a329512

def Rr (r : ℕ) (p : ℤ × ℤ) : Prop :=
  -(((r:ℤ)+1)/2) ≤ p.1 ∧ p.1 ≤ (r:ℤ)/2 ∧ -(((r:ℤ)+1)/2) ≤ p.2 ∧ p.2 ≤ (r:ℤ)/2 ∧
  -(((r:ℤ)+1)/2) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (r:ℤ)/2

theorem reached_iff : ∀ r p, reached r p = true ↔ Rr r p := by
  intro r
  induction r with
  | zero =>
    intro p
    simp only [reached, decide_eq_true_eq, Rr, Prod.ext_iff]
    push_cast; omega
  | succ r ih =>
    intro p
    simp only [reached]
    split_ifs with h
    · simp only [Bool.or_eq_true, ih, Rr]; push_cast; omega
    · simp only [Bool.or_eq_true, ih, Rr]; push_cast; omega

theorem card_image_mod (n : ℕ) (hn : 0 < n) (L U : ℤ) :
    ((Finset.Icc L U).image (fun b : ℤ => b % (n:ℤ))).card = min (U + 1 - L).toNat n := by
  rcases le_or_gt (U + 1 - L) n with h | h
  · rw [Finset.card_image_of_injOn, Int.card_Icc]
    · omega
    · intro x hx y hy hxy
      simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
      have hd : (n:ℤ) ∣ y - x := Int.ModEq.dvd hxy
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
  · have : (Finset.Icc L U).image (fun b : ℤ => b % (n:ℤ)) = Finset.Ico 0 (n:ℤ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨b, -, rfl⟩
        exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      · rintro ⟨h0, h1⟩
        refine ⟨L + (x - L) % n, ⟨?_, ?_⟩, ?_⟩
        · have := Int.emod_nonneg (x - L) (show (n:ℤ) ≠ 0 by omega); omega
        · have := Int.emod_lt_of_pos (x - L) (show (0:ℤ) < n by omega); omega
        · rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt h0 h1]
    rw [this, Int.card_Ico]; omega

def phi (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.2 % (n:ℤ))

theorem card_ball (n r : ℕ) (_hn : 0 < n) :
    (ball n n r).card = ((endpoints r).image (phi n)).card := by
  classical
  let ψ : Quotient (orbit n n) → ℤ × ℤ := Quotient.lift (phi n) (by
    rintro p q ⟨k, h1, h2⟩
    simp only [phi, h1, h2, Prod.mk.injEq]
    constructor
    · ring
    · rw [Int.add_mul_emod_self_right])
  have hinj : Function.Injective ψ := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rename_i p q
    intro h
    simp only [ψ, Quotient.lift_mk, phi, Prod.mk.injEq] at h
    apply Quotient.sound
    obtain ⟨k, hk⟩ := Int.ModEq.dvd h.2.symm
    refine ⟨k, ?_, ?_⟩ <;> push_cast <;> linarith [h.1]
  have : (endpoints r).image (phi n) = (ball n n r).image ψ := by
    unfold ball; rw [Finset.image_image]; rfl
  rw [this, Finset.card_image_of_injective _ hinj]

def lo (r : ℕ) : ℤ := ((r:ℤ)+1)/2
def hi (r : ℕ) : ℤ := (r:ℤ)/2
def Lf (r : ℕ) (d : ℤ) : ℤ := max (max (-lo r - d) (-lo r)) (-((lo r + d)/2))
def Uf (r : ℕ) (d : ℤ) : ℤ := min (min (hi r - d) (hi r)) ((hi r - d)/2)

theorem mem_endpoints (r : ℕ) (p : ℤ × ℤ) : p ∈ endpoints r ↔ Rr r p := by
  simp only [endpoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, reached_iff]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩; simp only [Rr] at h; omega

theorem fiber_eq (n r : ℕ) (d : ℤ) :
    ((endpoints r).image (phi n)).filter (fun x => x.1 = d) =
      (Finset.Icc (Lf r d) (Uf r d)).image (fun b => (d, b % (n:ℤ))) := by
  ext ⟨x, t⟩
  simp only [Finset.mem_filter, Finset.mem_image, mem_endpoints, phi, Prod.mk.injEq,
    Finset.mem_Icc, Prod.exists, Rr, Lf, Uf, lo, hi]
  constructor
  · rintro ⟨⟨a, b, hR, h1, h2⟩, rfl⟩
    exact ⟨b, by omega, rfl, h2⟩
  · rintro ⟨b, hb, rfl, h2⟩
    exact ⟨⟨b + d, b, by omega, by ring, h2⟩, rfl⟩

def hh (n r : ℕ) (d : ℤ) : ℕ := min (Uf r d + 1 - Lf r d).toNat n

theorem B_sum (n r : ℕ) (hn : 0 < n) :
    ((endpoints r).image (phi n)).card = ∑ d ∈ Finset.Icc (-(r:ℤ)) r, hh n r d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Icc (-(r:ℤ)) r)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have : (Finset.Icc (Lf r d) (Uf r d)).image (fun b => (d, b % (n:ℤ))) =
        ((Finset.Icc (Lf r d) (Uf r d)).image (fun b : ℤ => b % (n:ℤ))).image (Prod.mk d) := by
      rw [Finset.image_image]; rfl
    rw [fiber_eq, hh, ← card_image_mod n hn, this,
      Finset.card_image_of_injective _ (Prod.mk_right_injective d)]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_endpoints] at hp; simp only [Rr] at hp
    exact Finset.mem_Icc.mpr ⟨by simp only [phi]; omega, by simp only [phi]; omega⟩

theorem sum_symm (f : ℤ → ℕ) (hf : ∀ d, f (-d) = f d) (K : ℕ) :
    ∑ d ∈ Finset.Icc (-(K:ℤ)) K, f d = f 0 + 2 * ∑ i ∈ Finset.range K, f ((i:ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hs : Finset.Icc (-((K+1:ℕ):ℤ)) ((K+1:ℕ):ℤ) =
        insert ((K:ℤ)+1) (insert (-((K:ℤ)+1)) (Finset.Icc (-(K:ℤ)) K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ, hf]
    ring

theorem hh_symm (n r : ℕ) (d : ℤ) : hh n r (-d) = hh n r d := by
  simp only [hh, Uf, Lf, lo, hi]; congr 1; omega

def T (n K : ℕ) : ℕ := ∑ k ∈ Finset.range K, min (k + 1) n

theorem par0 (A B : ℕ) : ∀ m : ℕ, ∑ i ∈ Finset.range m, (if (i+1) % 2 = 0 then A else B) =
    (m/2) * A + (m - m/2) * B := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [if_neg (by omega), show (2*k+1)/2 = k by omega, show (2*k)/2 = k by omega,
        show 2*k+1-k = (2*k-k) + 1 by omega]; ring
    · rw [if_pos (by omega), show (2*k+1+1)/2 = k+1 by omega, show (2*k+1)/2 = k by omega,
        show 2*k+1+1-(k+1) = 2*k+1-k by omega]; ring

theorem par1 (A B : ℕ) : ∀ m : ℕ, ∑ i ∈ Finset.range m, (if (i+1) % 2 = 1 then A else B) =
    ((m+1)/2) * A + (m - (m+1)/2) * B := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [if_pos (by omega), show (2*k+1+1)/2 = k+1 by omega, show (2*k+1)/2 = k by omega,
        show 2*k+1-(k+1) = 2*k-k by omega]; ring
    · rw [if_neg (by omega), show (2*k+1+1+1)/2 = k+1 by omega, show (2*k+1+1)/2 = k+1 by omega,
        show 2*k+1+1-(k+1) = (2*k+1-(k+1)) + 1 by omega]; ring

theorem B_odd (n m : ℕ) (hn : 0 < n) :
    (ball n n (2*m+1)).card = (2*m+1) * min (m+1) n + 2 * T n (m+1) := by
  rw [card_ball n _ hn, B_sum n _ hn, sum_symm _ (hh_symm n _), show 2*m+1 = m + (m+1) by ring,
    Finset.sum_range_add]
  have h0 : hh n (m + (m+1)) 0 = min (m+1) n := by
    simp only [hh, Uf, Lf, lo, hi]; congr 1; push_cast; omega
  have h1 : ∑ x ∈ Finset.range m, hh n (m + (m+1)) ((x:ℤ)+1) = m * min (m+1) n := by
    rw [Finset.sum_congr rfl (g := fun _ => min (m+1) n), Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    intro x hx; simp only [Finset.mem_range] at hx
    simp only [hh, Uf, Lf, lo, hi]; congr 1; push_cast; omega
  have h2 : ∑ x ∈ Finset.range (m+1), hh n (m + (m+1)) (((m + x : ℕ) : ℤ) + 1) = T n (m+1) := by
    rw [T, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_range] at hx
    simp only [hh, Uf, Lf, lo, hi]; congr 1; push_cast; omega
  rw [h0, h1, h2]; ring

theorem B_even (n m : ℕ) (hn : 0 < n) :
    (ball n n (2*m)).card = (m+1) * min (m+1) n + m * min m n + 2 * T n m := by
  rw [card_ball n _ hn, B_sum n _ hn, sum_symm _ (hh_symm n _), show 2*m = m + m by ring,
    Finset.sum_range_add]
  have h0 : hh n (m + m) 0 = if m % 2 = 0 then min (m+1) n else min m n := by
    simp only [hh, Uf, Lf, lo, hi]; split_ifs <;> (congr 1; push_cast; omega)
  have h1 : ∑ x ∈ Finset.range m, hh n (m + m) ((x:ℤ)+1) =
      ∑ x ∈ Finset.range m, (if (x+1) % 2 = m % 2 then min (m+1) n else min m n) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_range] at hx
    simp only [hh, Uf, Lf, lo, hi]; split_ifs <;> (congr 1; push_cast; omega)
  have h2 : ∑ x ∈ Finset.range m, hh n (m + m) (((m + x : ℕ) : ℤ) + 1) = T n m := by
    rw [T, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_range] at hx
    simp only [hh, Uf, Lf, lo, hi]; congr 1; push_cast; omega
  rw [h0, h1, h2]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos (by omega), show (2*k) % 2 = 0 by omega, par0, show (2*k)/2 = k by omega,
      show 2*k - k = k by omega]; ring
  · rw [if_neg (by omega), show (2*k+1) % 2 = 1 by omega, par1, show (2*k+1+1)/2 = k+1 by omega,
      show 2*k+1 - (k+1) = k by omega]; ring
theorem ball_mono (n r : ℕ) (hr : 2 ≤ r) : ball n n (r-2) ⊆ ball n n r := by
  classical
  unfold ball
  apply Finset.image_subset_image
  intro p hp
  rw [mem_endpoints] at hp ⊢
  simp only [Rr] at hp ⊢
  push_cast [Nat.cast_sub hr] at hp
  omega

theorem T_succ (n K : ℕ) : T n (K+1) = T n K + min (K+1) n := by
  simp only [T, Finset.sum_range_succ]

def G (n r : ℕ) : ℕ :=
  if r = 0 then 1 else if r < 2*n then 3*r else if r = 2*n then 5*n-1 else 4*n

theorem sphere_eq (n r : ℕ) (hn : 0 < n) : sphere n n r = G n r := by
  unfold sphere
  split_ifs with hr
  · interval_cases r
    · have := B_even n 0 hn
      simp only [mul_zero] at this
      rw [this, G]; simp [T]; omega
    · have := B_odd n 0 hn
      simp only [mul_zero, zero_add] at this
      have hT : T n 1 = 1 := by simp only [T, Finset.sum_range_one]; omega
      rw [this, hT, G, if_neg (by omega), if_pos (by omega)]; omega
  · classical
    have hr : 2 ≤ r := by omega
    rw [Finset.card_sdiff_of_subset (ball_mono n r hr)]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2*(k+1)-2 = 2*k by omega, B_even n _ hn, B_even n _ hn, T_succ]
      rcases Nat.lt_or_ge (k+1) n with h | h
      · rw [min_eq_left (by omega : k+1+1 ≤ n), min_eq_left (by omega : k+1 ≤ n),
          min_eq_left (by omega : k ≤ n), G, if_neg (by omega), if_pos (by omega)]
        have : (k + 1 + 1) * (k + 1 + 1) + (k + 1) * (k + 1) + 2 * (T n k + (k + 1)) =
            (k + 1) * (k + 1) + k * k + 2 * T n k + 3 * (2 * (k+1)) := by ring
        omega
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'
          rw [min_eq_right (by omega : k+1 ≤ k+1+1), min_eq_left (le_refl (k+1)),
            min_eq_left (by omega : k ≤ k+1), G, if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
          have : (k + 1 + 1) * (k + 1) + (k + 1) * (k + 1) + 2 * (T (k+1) k + (k + 1)) =
              (k + 1) * (k + 1) + k * k + 2 * T (k+1) k + (5 * (k+1) - 1) := by
            rw [show 5 * (k+1) - 1 = 5 * k + 4 by omega]; ring
          omega
        · rw [min_eq_right (by omega : n ≤ k+1+1), min_eq_right (by omega : n ≤ k+1),
            min_eq_right (by omega : n ≤ k), G, if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          have : (k + 1 + 1) * n + (k + 1) * n + 2 * (T n k + n) =
              (k + 1) * n + k * n + 2 * T n k + 4 * n := by ring
          omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2*(k+1)+1-2 = 2*k+1 by omega, B_odd n _ hn, B_odd n _ hn, T_succ]
      rcases Nat.lt_or_ge (k+1) n with h | h
      · rw [min_eq_left (by omega : k+1+1 ≤ n), min_eq_left (by omega : k+1 ≤ n),
          G, if_neg (by omega), if_pos (by omega)]
        have : (2 * (k + 1) + 1) * (k + 1 + 1) + 2 * (T n (k + 1) + (k + 1 + 1)) =
            (2 * k + 1) * (k + 1) + 2 * T n (k + 1) + 3 * (2 * (k + 1) + 1) := by ring
        omega
      · rw [min_eq_right (by omega : n ≤ k+1+1), min_eq_right (by omega : n ≤ k+1),
          G, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have : (2 * (k + 1) + 1) * n + 2 * (T n (k + 1) + n) =
            (2 * k + 1) * n + 2 * T n (k + 1) + 4 * n := by ring
        omega

end OMA.A329512Aux

open OMA.S_oeis_a329512 in
theorem OMA.solution : type_of% @OMA.S_oeis_a329512.main := by
  intro n hn
  ext k
  have hnum : PowerSeries.coeff k (numerator (2*n)) =
      (if k = 0 then 1 else 0) + (if k = 1 then 2 else 0) +
      (if 2 ≤ k ∧ k < 2*n then 3 else 0) +
      (if k = 2*n then (2 - (n : ℤ)) else 0) +
      (if k = 2*n+1 then (1 - (n : ℤ)) else 0) := by
    simp only [numerator, map_add, PowerSeries.coeff_one, PowerSeries.coeff_monomial, map_sum,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_Ico]
    rw [show 2*n/2 = n by omega, show (2*n+1)/2 = n by omega]
  rw [hnum, sub_mul, one_mul, map_sub]
  have hg : ∀ j, PowerSeries.coeff j (growth n n) = (OMA.A329512Aux.G n j : ℤ) := by
    intro j; simp only [growth, PowerSeries.coeff_mk, OMA.A329512Aux.sphere_eq n j hn]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, hg]
    simp only [OMA.A329512Aux.G]
    split_ifs <;> (try contradiction) <;> omega
  · rw [PowerSeries.coeff_succ_X_mul, hg, hg]
    simp only [OMA.A329512Aux.G]
    split_ifs <;> (try contradiction) <;> push_cast [Nat.cast_sub (by omega : 1 ≤ 5*n)] <;> omega

-- The statement statements/oeis-a329512.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
