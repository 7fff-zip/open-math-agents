import OMAStatements.S_oeis_a399704

namespace MinTupleProof

open OMA.S_oeis_a399704 Finset

private def base (n : ℕ) : ℕ := (n - 1) * n / 2

private def admissible (n a : ℕ) : Prop := n ≤ a ∧ base n + a ∣ (n - 1).factorial * a

private theorem twice_base (n : ℕ) : 2 * base n = n * (n - 1) := by
  have hprod : ((n - 1) * n) % 2 = 0 := by
    by_cases he : n % 2 = 0
    · simp [Nat.mul_mod, he]
    · have hprev : (n - 1) % 2 = 0 := by omega
      simp [Nat.mul_mod, hprev]
  unfold base
  have hm := Nat.mod_add_div ((n - 1) * n) 2
  rw [hprod, zero_add] at hm
  exact hm.trans (Nat.mul_comm _ _)

private theorem base_succ (n : ℕ) : base (n + 1) = base n + n := by
  have h₁ := twice_base n
  have h₂ := twice_base (n + 1)
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel] at h₁ h₂
    nlinarith

private theorem baseline_sum (n : ℕ) :
    ∑ i : Fin n, (i.val + 1) = base n + n := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1), Finset.sum_add_distrib, sum_range_id]
  simp [base, mul_comm]

private theorem baseline_product (n : ℕ) :
    ∏ i : Fin n, (i.val + 1) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 1), prod_range_add_one_eq_factorial]

private theorem candidate_values {n : ℕ} (hn : 0 < n) (a : ℕ) :
    total (candidate (n := n) a) = base n + a ∧
      product (candidate (n := n) a) = (n - 1).factorial * a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc (i : Fin m) : candidate (n := m + 1) a i.castSucc = i.val + 1 := by
    unfold candidate
    have hi := i.isLt
    simp [show i.val ≠ m by omega]
  have hl : candidate (n := m + 1) a (Fin.last m) = a := by simp [candidate]
  simp only [total, product, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hc, hl,
    baseline_sum, baseline_product, base_succ, Nat.add_sub_cancel]
  exact ⟨trivial, trivial⟩

private theorem least_by_index {n : ℕ} {x : Fin n → ℕ}
    (hm : StrictMono x) (hx : ∀ i, 0 < x i) :
    ∀ i : Fin n, i.val + 1 ≤ x i := by
  have step (k : ℕ) (hk : k < n) : k + 1 ≤ x ⟨k, hk⟩ := by
    induction k with
    | zero => exact hx ⟨0, hk⟩
    | succ k ih =>
      have hi : k < n := by omega
      have hlt : x ⟨k, hi⟩ < x ⟨k + 1, hk⟩ := hm (by simp [Fin.lt_def])
      have := ih hi
      omega
  intro i
  exact step i.val i.isLt

private theorem sort_entries {n : ℕ} (v : Fin n → ℕ) (hv : Function.Injective v) :
    ∃ x : Fin n → ℕ, StrictMono x ∧
      (∀ i, ∃ j, x i = v j) ∧ (∀ j, ∃ i, x i = v j) ∧ total x = total v ∧ product x = product v := by
  classical
  let S := (Finset.univ : Finset (Fin n)).image v
  have hcard : S.card = n := by
    simp [S, Finset.card_image_of_injective _ hv]
  let e := S.orderIsoOfFin hcard
  let x : Fin n → ℕ := fun i => (e i).val
  let v' : Fin n → S := fun j => ⟨v j, by simp [S]⟩
  have hv' : Function.Bijective v' := by
    constructor
    · intro i j hij
      exact hv (congrArg Subtype.val hij)
    · intro y
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp y.prop
      exact ⟨j, Subtype.ext h⟩
  let swap := e.toEquiv.trans (Equiv.ofBijective v' hv').symm
  have hx (i : Fin n) : x i = v (swap i) := by
    have h := (Equiv.ofBijective v' hv').apply_symm_apply (e i)
    exact (congrArg Subtype.val h).symm
  refine ⟨x, ?_, fun i => ⟨swap i, hx i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.strictMono hij
  · intro j
    obtain ⟨i, rfl⟩ := swap.surjective j
    exact ⟨i, hx i⟩
  · unfold total
    simp_rw [hx]
    exact Equiv.sum_comp swap v
  · unfold product
    simp_rw [hx]
    exact Equiv.prod_comp swap v

-- Expand around the consecutive baseline. Concentrating the excess in the last entry
-- gives a lower bound on the product.
private theorem product_from_excess {ι : Type} (s : Finset ι) (n : ℕ)
    (w d : ι → ℕ) (hw : ∀ i, w i ≤ n) :
    (n + ∑ i ∈ s, d i) * (∏ i ∈ s, w i) ≤ n * (∏ i ∈ s, (w i + d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    calc
      _ ≤ ((n + ∑ j ∈ s, d j) * (∏ j ∈ s, w j)) * (w i + d i) := by
        have haux := Nat.mul_le_mul_left (d i * (∏ j ∈ s, w j))
          (show w i ≤ n + ∑ j ∈ s, d j from (hw i).trans (Nat.le_add_right _ _))
        nlinarith only [haux]
      _ ≤ (n * (∏ j ∈ s, (w j + d j))) * (w i + d i) :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem tuple_bounds {n : ℕ} (hn : 0 < n) {v : Fin n → ℕ}
    (hv : Function.Injective v) (hp : ∀ i, 0 < v i) :
    ∃ e : ℕ, total v = base n + n + e ∧
      (∀ i, v i ≤ n + e) ∧ (n - 1).factorial * (n + e) ≤ product v := by
  obtain ⟨x, hx, hmem, hmem', hsum, hprod⟩ := sort_entries v hv
  have hpos (i : Fin n) : 0 < x i := by
    obtain ⟨j, hj⟩ := hmem i
    rw [hj]
    exact hp j
  have hle := least_by_index hx hpos
  let d (i : Fin n) := x i - (i.val + 1)
  let e := ∑ i : Fin n, d i
  have hxd (i : Fin n) : i.val + 1 + d i = x i := by dsimp [d]; have := hle i; omega
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← hsum, total, ← baseline_sum n, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hxd i).symm)
  · intro i
    have hs (j : Fin n) : x j ≤ n + e := by
      have hd := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ j)
      have hj := j.isLt
      have hh := hxd j
      dsimp [e] at *
      omega
    obtain ⟨j, hj⟩ := hmem' i
    rw [← hj]
    exact hs j
  · have hm := product_from_excess (Finset.univ : Finset (Fin n)) n
      (fun i => i.val + 1) d (fun i => by have := i.isLt; omega)
    simp_rw [hxd] at hm
    rw [baseline_product, ← product, hprod] at hm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.factorial_succ, ← Nat.mul_assoc, Nat.mul_comm (m + 1 + _), Nat.mul_assoc] at hm
    simpa [Nat.add_sub_cancel, mul_comm] using
      (Nat.le_of_mul_le_mul_left hm (by omega : 0 < m + 1))

private theorem prod_dvd_factorial {n N : ℕ} {v : Fin n → ℕ}
    (hv : Function.Injective v) (hp : ∀ i, 0 < v i) (hb : ∀ i, v i ≤ N) :
    product v ∣ N.factorial := by
  have hs : Finset.univ.image v ⊆ Ico 1 (N + 1) := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := mem_image.mp hk
    rw [mem_Ico]
    exact ⟨hp i, Nat.lt_succ_of_le (hb i)⟩
  rw [← prod_Ico_id_eq_factorial N, product]
  have hh := prod_dvd_prod_of_subset (univ.image v) (Ico 1 (N + 1)) id hs
  rw [prod_image (fun _ _ _ _ h => hv h)] at hh
  exact hh

private theorem power_dvd_factorial_of_multiple {a p N : ℕ}
    (hp : 0 < p) (ha : a * p ≤ N) : p ^ a ∣ N.factorial := by
  let v : Fin a → ℕ := fun i => (i.val + 1) * p
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    dsimp [v] at h
    have hm := (Nat.mul_left_inj hp.ne').mp h
    omega
  have hprod := prod_dvd_factorial hi
    (fun i => Nat.mul_pos (by omega) hp)
    (fun i => (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)).trans ha)
  change (∏ i : Fin a, ((i.val + 1) * p)) ∣ N.factorial at hprod
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin] at hprod
  exact (dvd_mul_left _ _).trans hprod

private theorem pair_dvd_factorial {x y N : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxN : x ≤ N) (hyN : y ≤ N) (hxy : x ≠ y) : x * y ∣ N.factorial := by
  let v : Fin 2 → ℕ := fun i => if i.val = 0 then x else y
  have hi : Function.Injective v := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₁ : i.val = 0 <;> by_cases h₂ : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [v, if_pos h₁, if_neg h₂] at h
      exact (hxy h).elim
    · simp only [v, if_neg h₁, if_pos h₂] at h
      exact (hxy h.symm).elim
    · exact Fin.ext (by omega)
  have hd := prod_dvd_factorial hi (fun i => by dsimp [v]; split <;> assumption)
    (fun i => by dsimp [v]; split <;> assumption)
  simpa [product, v, Fin.prod_univ_two] using hd

-- These gaps give an admissible candidate for each small n. The certificate also
-- excludes every smaller sum by testing divisibility into the largest possible factorial.
private def smallGap (n : ℕ) : ℕ :=
  ([0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 1, 0, 2, 0, 0, 0,
    4, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 7, 0, 0, 0, 2, 0,
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 3, 0, 0, 0] : List ℕ).getD n 0

set_option maxRecDepth 8192 in
private theorem small_cert :
    ∀ i : Fin 64, 3 ≤ i.val →
      admissible i.val (i.val + smallGap i.val) ∧ smallGap i.val < 8 ∧
      ∀ e : Fin 8, e.val < smallGap i.val →
        ¬ base i.val + i.val + e.val ∣ (i.val + e.val).factorial := by
  unfold admissible
  decide +kernel

private theorem odd_admissible {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) :
    admissible n n := by
  let b := (n + 1) / 2
  have hb : 2 * b = n + 1 := by dsimp [b]; omega
  have hbpos : 0 < b := by omega
  have hbn : b ≤ n - 1 := by omega
  have eq : base n + n = b * n := by
    have hm := twice_base n
    have hsub : n - 1 + 1 = n := by omega
    nlinarith only [hm, congrArg (fun a => n * a) hsub, congrArg (fun a => a * n) hb]
  refine ⟨le_rfl, ?_⟩
  rw [eq]
  exact Nat.mul_dvd_mul_right (Nat.dvd_factorial hbpos hbn) n

-- Choose two distinct factors below n whose product is just above the baseline.
-- The resulting excess bounds the range of any competing sum.
private theorem even_candidate {n : ℕ} (hn : 64 ≤ n) (he : n % 2 = 0) :
    ∃ t d : ℕ, 3 ≤ t ∧ n = 4 * t * (t + 1) + 2 * d ∧
      d < 4 * (t + 1) ∧ admissible n (n + d) := by
  let t := Nat.findGreatest (fun j => 4 * j * (j + 1) ≤ n) n
  have ht : 3 ≤ t := Nat.le_findGreatest (show 3 ≤ n by omega) (by omega)
  have hlow : 4 * t * (t + 1) ≤ n :=
    Nat.findGreatest_spec (P := fun j => 4 * j * (j + 1) ≤ n)
      (Nat.zero_le n) (by omega)
  have htlt : t + 1 ≤ n := by nlinarith
  have hhi : n < 4 * (t + 1) * (t + 2) := by
    by_contra! h
    have hcontra : t + 1 ≤ t := Nat.le_findGreatest htlt h
    omega
  let d := n / 2 - 2 * t * (t + 1)
  have heq : n = 4 * t * (t + 1) + 2 * d := by
    have hscale : 4 * t * (t + 1) = 2 * (2 * t * (t + 1)) := by ring
    rw [hscale] at hlow ⊢
    dsimp [d]
    omega
  have hd : d < 4 * (t + 1) := by nlinarith only [heq, hhi]
  let x := n - 2 * t
  let y := n / 2 + t + 1
  have hx : x + 2 * t = n := by
    have ht₂ : 2 * t ≤ n := by nlinarith
    dsimp [x]
    omega
  have hy : 2 * y = n + 2 * t + 2 := by dsimp [y]; omega
  have nlarge : 6 * t + 2 < n := by nlinarith
  have hxy : base n + (n + d) = x * y := by
    have hsub : (n - 1) + 1 = n := by omega
    have hbase := twice_base n
    have h₁ := congrArg (fun a => (2 * y) * a) hx
    have h₂ := congrArg (fun a => n * a) hy
    have h₃ := congrArg (fun a => t * a) hy
    have h₄ := congrArg (fun a => n * a) hsub
    nlinarith only [heq, hbase, h₁, h₂, h₃, h₄]
  refine ⟨t, d, ht, heq, hd, by omega, ?_⟩
  rw [hxy]
  exact (pair_dvd_factorial (by omega : 0 < x) (by omega : 0 < y)
    (by omega : x ≤ n - 1) (by omega : y ≤ n - 1) (by omega : x ≠ y)).trans
    (dvd_mul_right _ _)

private theorem excess_caps {n t d e : ℕ} (ht : 3 ≤ t)
    (heq : n = 4 * t * (t + 1) + 2 * d) (hd : d < 4 * (t + 1)) (he : e < d) :
    4 * e ≤ n ∧ e * (e + 1) < 4 * n := by
  have ht' : 4 * t + 3 ≤ 2 * t * (t + 1) + 2 := by nlinarith
  have hd' : d ≤ 4 * t + 3 := by omega
  have hcap : e ≤ 4 * t + 2 := by omega
  constructor
  · have hscale : 4 * t * (t + 1) = 2 * (2 * t * (t + 1)) := by ring
    omega
  · have hcap' : e + 1 ≤ 4 * t + 3 := by omega
    have hmul := Nat.mul_le_mul_left e hcap'
    have htr : 5 ≤ 4 * t := by omega
    have hlin := Nat.mul_le_mul_left (4 * t - 5) hcap
    have hsub : 4 * t - 5 + 5 = 4 * t := by omega
    have hs₁ := congrArg (fun a => a * e) hsub
    have hs₂ := congrArg (fun a => a * (4 * t + 2)) hsub
    nlinarith only [heq, he, hmul, hlin, hs₁, hs₂]

-- A prime at least n in a smaller competing sum must lie close to n.
-- Its divisibility forces a nearby product of two smaller factors and a still smaller sum.
private theorem large_prime_replacement {n e p : ℕ}
    (hn : 64 ≤ n) (hne : n % 2 = 0) (hpn : n ≤ p) (hpp : p.Prime)
    (hpb : p ≤ n + e) (he : 4 * e ≤ n) (hc : e * (e + 1) < 4 * n)
    (hd : p ∣ base n + n + e) : ∃ a, admissible n a ∧ a < n + e := by
  let g := p - n
  have hg : n + g = p := by dsimp [g]; omega
  have hpmod : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · omega
    · omega
  have hgmod : g % 2 = 1 := by omega
  have hgb : g ≤ e := by omega
  have hgn : g ≤ n := by omega
  have hpos : 0 < e := by omega
  have hsub : n - g + g = n := by omega
  have hgsub : g - 1 + 1 = g := by omega
  have hval : 2 * (base n + n + e) = p * (n - g + 1) + (g * (g - 1) + 2 * e) := by
    have hb := twice_base n
    have hsub' : n - 1 + 1 = n := by omega
    have h₁ := congrArg (fun a => p * a) hsub
    have h₂ := congrArg (fun a => a * (n + 1)) hg
    have h₃ := congrArg (fun a => a * g) hg
    have h₄ := congrArg (fun a => g * a) hgsub
    have h₅ := congrArg (fun a => n * a) hsub'
    nlinarith only [hb,h₁,h₂,h₃,h₄,h₅]
  have hmul := dvd_mul_of_dvd_right hd 2
  rw [hval] at hmul
  have hr : p ∣ g * (g - 1) + 2 * e := by
    have hh := Nat.dvd_sub hmul (dvd_mul_right p (n - g + 1))
    simpa only [Nat.add_sub_cancel_left] using hh
  have hlt : g * (g - 1) + 2 * e < 4 * p := by
    have h₁ := Nat.mul_le_mul hgb (show g - 1 ≤ e - 1 by omega)
    have heq : e - 1 + 1 = e := by omega
    have h₂ := congrArg (fun a => e * a) heq
    nlinarith only [h₁, h₂, hc, hpn]
  obtain ⟨q, hq⟩ := hr
  have hqlt : q < 4 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    omega
  have hmod : (g * (g - 1) + 2 * e) % 2 = 0 := by
    have hprev : (g - 1) % 2 = 0 := by omega
    simp [Nat.add_mod, Nat.mul_mod, hprev]
  rw [hq, Nat.mul_mod, hpmod, one_mul, Nat.mod_mod] at hmod
  have hqpos : 0 < q := by
    by_contra! h
    have eq : q = 0 := by omega
    simp [eq] at hq
    omega
  have hq2 : q = 2 := by omega
  rw [hq2] at hq
  have hg8 : 8 ≤ g := by
    by_contra! h
    have hh := Nat.mul_le_mul (show g ≤ 7 by omega) (show g - 1 ≤ 6 by omega)
    omega
  let r := e - g
  have hrg : r + g = e := by dsimp [r]; omega
  have hnRel : g * (g - 1) + 2 * r = 2 * n := by omega
  let x := n - g + 2
  let y := (n + g + 1) / 2
  have hx : x + g = n + 2 := by dsimp [x]; omega
  have hy : 2 * y = n + g + 1 := by dsimp [y]; omega
  have hnbig : 3 * g + 1 < n := by
    have hlarge := Nat.mul_le_mul_right g (show 7 ≤ g - 1 by omega)
    omega
  have hfact : base n + (n + r + 1) = x * y := by
    have hb := twice_base n
    have hsub' : n - 1 + 1 = n := by omega
    have h₁ := congrArg (fun a => (2 * y) * a) hx
    have h₂ := congrArg (fun a => (n + 2) * a) hy
    have h₃ := congrArg (fun a => g * a) hy
    have h₄ := congrArg (fun a => g * a) hgsub
    have h₅ := congrArg (fun a => n * a) hsub'
    nlinarith only [hb, hnRel, h₁, h₂, h₃, h₄, h₅]
  refine ⟨n + r + 1, ⟨by omega, ?_⟩, by omega⟩
  rw [hfact]
  exact (pair_dvd_factorial (by omega : 0 < x) (by omega : 0 < y)
    (by omega : x ≤ n - 1) (by omega : y ≤ n - 1) (by omega : x ≠ y)).trans
    (dvd_mul_right _ _)

private theorem power_dominates_square {p a b : ℕ} (hp : 2 ≤ p) (hab : a ≤ b)
    (ha : 2 ≤ a) (hbase : (a + 3) ^ 2 ≤ p ^ a) : (b + 3) ^ 2 ≤ p ^ b := by
  induction b, hab using Nat.le_induction with
  | base => exact hbase
  | succ b hb ih =>
    have hba : 2 ≤ b := ha.trans hb
    calc
      (b + 1 + 3) ^ 2 ≤ (b + 3) ^ 2 * 2 := by nlinarith
      _ ≤ p ^ b * p := Nat.mul_le_mul ih hp
      _ = p ^ (b + 1) := (pow_succ _ _).symm

private theorem many_multiples {n p a : ℕ} (hn : 64 ≤ n) (hp : 2 ≤ p)
    (ha : 3 ≤ a) (hpow : p ^ a ≤ n ^ 2) : a * p ≤ n - 1 := by
  by_cases h3 : a = 3
  · subst a
    by_contra! hb
    have hd : n ≤ 3 * p := by omega
    have h₁ := Nat.pow_le_pow_left hd 3
    have h₂ : 27 * n ^ 2 < n * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega : 0 < n))
    nlinarith only [h₁, h₂, hpow]
  have ha4 : 4 ≤ a := by omega
  have enough (hx : (a + 1) ^ 2 ≤ p ^ (a - 2)) : a * p ≤ n - 1 := by
    have h : ((a + 1) * p) ^ 2 ≤ n ^ 2 := by
      rw [mul_pow]
      refine (Nat.mul_le_mul_right (p ^ 2) hx).trans ?_
      rw [← pow_add, show a - 2 + 2 = a by omega]
      exact hpow
    have hh := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
    simp only [add_mul, one_mul] at hh
    omega
  by_cases hl : 5 ≤ p
  · apply enough
    have hbase : (2 + 3) ^ 2 ≤ p ^ 2 := by
      exact (show (2 + 3 : ℕ) ^ 2 = 5 ^ 2 by decide) ▸ Nat.pow_le_pow_left hl 2
    simpa only [show a - 2 + 3 = a + 1 by omega] using
      (power_dominates_square hp (show 2 ≤ a - 2 by omega) (by omega) hbase)
  by_cases hm : 3 ≤ p
  · by_cases hs : a < 6
    · have hh := Nat.mul_le_mul (show a ≤ 5 by omega) (show p ≤ 4 by omega)
      omega
    apply enough
    have hbase : (4 + 3) ^ 2 ≤ p ^ 4 :=
      (show (4 + 3 : ℕ) ^ 2 ≤ 3 ^ 4 by decide).trans (Nat.pow_le_pow_left hm 4)
    simpa only [show a - 2 + 3 = a + 1 by omega] using
      (power_dominates_square hp (show 4 ≤ a - 2 by omega) (by omega) hbase)
  have heq : p = 2 := by omega
  subst p
  by_cases hs : a < 9
  · omega
  apply enough
  have hbase : (7 + 3 : ℕ) ^ 2 ≤ 2 ^ 7 := by decide
  simpa only [show a - 2 + 3 = a + 1 by omega] using
    (power_dominates_square hp (show 7 ≤ a - 2 by omega) (by omega) hbase)

private theorem no_square_of_large_prime {n p : ℕ} {v : Fin n → ℕ}
    (hp : p.Prime) (hi : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hb : ∀ i, v i < 2 * p) : ¬ p ^ 2 ∣ product v := by
  classical
  have hvalue {i : Fin n} (hd : p ∣ v i) : v i = p := by
    obtain ⟨k, h⟩ := hd
    have hm := hb i
    have hpos := hv i
    have hk1 : 1 ≤ k := by
      by_contra! hbad
      have : k = 0 := by omega
      simp [this] at h
      omega
    have hk2 : k < 2 := by
      by_contra! hbad
      have := Nat.mul_le_mul_left p hbad
      omega
    have hk : k = 1 := by omega
    simpa [hk] using h
  intro hs
  have hd : p ∣ ∏ i, v i :=
    (show p ∣ p ^ 2 by rw [pow_two]; exact dvd_mul_right _ _).trans hs
  have hpp : Prime p := Nat.prime_iff.mp hp
  obtain ⟨i, hmem, hdi⟩ := (hpp.dvd_finsetProd_iff v).mp hd
  have hi' := hvalue hdi
  have he : p ∣ ∏ j ∈ univ.erase i, v j := by
    rw [product, ← Finset.mul_prod_erase univ v hmem, hi', pow_two] at hs
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hs
  obtain ⟨j, hj, hdj⟩ := (hpp.dvd_finsetProd_iff v).mp he
  exact (Finset.ne_of_mem_erase hj) (hi ((hvalue hdj).trans hi'.symm))

-- Count multiples in the factorial. Only a square of a prime near or above n/2
-- can require checking the competing tuple itself.
private theorem small_prime_power {n e p a : ℕ} {v : Fin n → ℕ}
    (hn : 64 ≤ n) (hne : n % 2 = 0) (he : 4 * e ≤ n) (hpn : p < n)
    (hp : p.Prime) (hi : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hb : ∀ i, v i ≤ n + e)
    (hs : p ^ a ∣ base n + n + e) (hprod : p ^ a ∣ product v) :
    p ^ a ∣ (n - 1).factorial := by
  have hsub : n - 1 + 1 = n := by omega
  have ht : 2 * (base n + n + e) = n^2 + n + 2*e := by
    nlinarith only [twice_base n, congrArg (fun t => n*t) hsub]
  have hpos : 0 < base n + n + e := by omega
  have hsize : base n + n + e ≤ n ^ 2 := by nlinarith only [ht, hn, he, sq_nonneg (n - 1)]
  by_cases ha : 3 ≤ a
  · exact power_dvd_factorial_of_multiple hp.pos
      (many_multiples hn hp.two_le ha ((Nat.le_of_dvd hpos hs).trans hsize))
  by_cases ham : a * p ≤ n - 1
  · exact power_dvd_factorial_of_multiple hp.pos ham
  have ha2 : a = 2 := by
    interval_cases a <;> simp_all
    omega
  subst a
  have hp2 : n ≤ 2*p := by omega
  obtain ⟨q, hq⟩ := hs
  have hpp : 4*p^2 ≥ n^2 := by
    have hh := Nat.pow_le_pow_left hp2 2
    nlinarith only [hh]
  have h3 : base n + n + e < 3 * p^2 := by
    have hh : 3 * n < n * n :=
      Nat.mul_lt_mul_of_pos_right (by omega) (show 0 < n by omega)
    nlinarith only [ht, hpp, he, hh]
  have hqsmall : q < 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (p^2) h
    nlinarith only [hq, h3, hh]
  interval_cases q
  · simp at hq
    omega
  · simp only [mul_one] at hq
    have hb' : n + e < 2 * p := by
      by_contra! h
      have hh : 8 * p ≤ 5 * n := by omega
      have hsq := Nat.pow_le_pow_left hh 2
      have h₁ : 32 * n ^ 2 ≤ 64 * p ^ 2 := by
        nlinarith only [hq, ht, hn, Nat.zero_le e]
      have h₂ : 0 < n ^ 2 := Nat.pow_pos (by omega)
      nlinarith only [hsq, h₁, h₂]
    exact (no_square_of_large_prime hp hi hv (fun i => (hb i).trans_lt hb') hprod).elim
  · by_cases eq : 2*p = n
    · have hsq := congrArg (fun a : ℕ => a^2) eq
      exfalso
      nlinarith only [hq, ht, hsq, hn]
    · have hh : n + 2 ≤ 2*p := by omega
      have hsq := Nat.pow_le_pow_left hh 2
      exfalso
      nlinarith only [hq, ht, hsq, he, hn]

private theorem feasible_index {n : ℕ} (hn : 3 ≤ n) : ∃ a, admissible n a := by
  by_cases hsmall : n < 64
  · exact ⟨n + smallGap n, (small_cert ⟨n, hsmall⟩ hn).1⟩
  by_cases he : n % 2 = 0
  · obtain ⟨t, d, _, _, _, had⟩ := even_candidate (by omega : 64 ≤ n) he
    exact ⟨n + d, had⟩
  · exact ⟨n, odd_admissible hn (by omega)⟩

-- Every smaller competing sum would supply its own admissible last entry or
-- force a smaller admissible last entry through the large-prime argument.
private theorem minimum_sum {n a e : ℕ} {v : Fin n → ℕ}
    (hn : 3 ≤ n) (hmin : ∀ k, admissible n k → a ≤ k)
    (hi : Function.Injective v) (hv : ∀ i, 0 < v i)
    (hb : ∀ i, v i ≤ n + e) (hs : base n + n + e ∣ product v) : a ≤ n + e := by
  by_contra! hlt
  by_cases hsmall : n < 64
  · obtain ⟨had, h8, hcert⟩ := small_cert ⟨n, hsmall⟩ hn
    change admissible n (n + smallGap n) at had
    change smallGap n < 8 at h8
    have hle := hmin _ had
    have hel : e < smallGap n := by omega
    exact hcert ⟨e, by omega⟩ hel (hs.trans (prod_dvd_factorial hi hv hb))
  by_cases he : n % 2 = 0
  · have hn₆ : 64 ≤ n := by omega
    obtain ⟨t, d, ht, hrel, hd, had⟩ := even_candidate hn₆ he
    have hle := hmin _ had
    obtain ⟨hecap, hpowcap⟩ := excess_caps ht hrel hd (show e < d by omega)
    let s := base n + n + e
    have hs0 : s ≠ 0 := by dsimp [s]; omega
    have hf0 := Nat.factorial_ne_zero (n - 1)
    have hsf : s ∣ (n - 1).factorial := by
      apply (Nat.factorization_le_iff_dvd hs0 hf0).mp
      intro p
      by_cases hp0 : s.factorization p = 0
      · rw [hp0]
        exact Nat.zero_le _
      have hprime : p.Prime := by
        by_contra h
        exact hp0 (Nat.factorization_eq_zero_of_not_prime _ h)
      have hps : p ∣ s := by
        by_contra h
        exact hp0 (Nat.factorization_eq_zero_of_not_dvd h)
      have hpows : p ^ (s.factorization p) ∣ s :=
        (hprime.pow_dvd_iff_le_factorization hs0).mpr le_rfl
      by_cases hpn : p < n
      · exact (hprime.pow_dvd_iff_le_factorization hf0).mp
          (small_prime_power hn₆ he hecap hpn hprime hi hv hb hpows (hpows.trans hs))
      have hpd : p ∣ ∏ i, v i := hps.trans hs
      obtain ⟨i, _, hpi⟩ := (hprime.prime.dvd_finsetProd_iff v).mp hpd
      have hpbound := (Nat.le_of_dvd (hv i) hpi).trans (hb i)
      obtain ⟨a', ha', halt⟩ := large_prime_replacement hn₆ he (by omega) hprime
        hpbound hecap hpowcap hps
      have := hmin _ ha'
      omega
    have haq : admissible n (n + e) := by
      refine ⟨by omega, ?_⟩
      rw [← Nat.add_assoc]
      exact hsf.trans (dvd_mul_right _ _)
    exact (not_le_of_gt hlt) (hmin _ haq)
  · have hfree := hmin n (odd_admissible hn (by omega))
    omega

private theorem quotient_comparison {n a e s p : ℕ}
    (hp : (n - 1).factorial * (n + e) ≤ p)
    (hs : s = base n + n + e)
    (ha : admissible n a) (hle : a ≤ n + e) (hn : 0 < n) :
    (n - 1).factorial * a / (base n + a) ≤ p / s := by
  let F := (n - 1).factorial
  let b := base n
  have hp₁ : F * a * s ≤ p * (b + a) := by
    calc
      F * a * s ≤ (F * (n + e)) * (b + a) := by
        have haux := Nat.mul_le_mul_left (F * b) hle
        change s = b + n + e at hs
        rw [hs]
        nlinarith only [haux]
      _ ≤ p * (b + a) := Nat.mul_le_mul_right _ hp
  have hapos : 0 < b + a := by have := ha.1; omega
  have hspos : 0 < s := by omega
  have hdiv : b + a ∣ F * a := ha.2
  apply (Nat.le_div_iff_mul_le hspos).2
  apply Nat.le_of_mul_le_mul_left _ hapos
  calc
    (b + a) * (F * a / (b + a) * s) = (F * a / (b + a) * (b + a)) * s := by ring
    _ = F * a * s := by rw [Nat.div_mul_cancel hdiv]
    _ ≤ p * (b + a) := hp₁
    _ = (b + a) * p := by ring

theorem solutionBody : ∀ n : ℕ, 3 ≤ n →
    ∃ a : ℕ, IsLeast {k : ℕ | n ≤ k ∧ (n - 1) * n / 2 + k ∣ (n - 1).factorial * k} a ∧
      ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) → total v ∣ product v →
        total (candidate (n := n) a) ≤ total v ∧
        product (candidate (n := n) a) ≤ product v ∧
        product (candidate (n := n) a) / total (candidate (n := n) a) ≤ product v / total v := by
  intro n hn
  classical
  let H := feasible_index hn
  let a := Nat.find H
  have ha : admissible n a := Nat.find_spec H
  have hmin (k : ℕ) (hk : admissible n k) : a ≤ k := Nat.find_min' H hk
  refine ⟨a, ⟨ha, fun k hk => hmin k hk⟩, ?_⟩
  intro v hi hv hd
  have hn0 : 0 < n := by omega
  obtain ⟨e, hs, hb, hp⟩ := tuple_bounds hn0 hi hv
  have hdiv : base n + n + e ∣ product v := hs ▸ hd
  have hle := minimum_sum hn hmin hi hv hb hdiv
  obtain ⟨hsc, hpc⟩ := candidate_values hn0 a
  rw [hsc, hpc]
  exact ⟨by omega, (Nat.mul_le_mul_left _ hle).trans hp,
    quotient_comparison hp hs ha hle hn0⟩

end MinTupleProof

theorem OMA.solution : type_of% @OMA.S_oeis_a399704.main :=
  MinTupleProof.solutionBody
