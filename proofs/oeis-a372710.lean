import OMAStatements.S_oeis_a372710

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a372710_Proof

open Finset Filter Topology OMA.S_oeis_a372710

private lemma self_le_mass {m : ℕ} (hm : 0 < m) : m ≤ mass m := by
  unfold mass
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private lemma divisors_mul_subset (a b : ℕ) :
    (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
  intro d hd
  rcases Nat.mem_divisors.mp hd with ⟨hdvd, hab⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  set d₁ := Nat.gcd d a
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
  have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
  have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
  set d₂ := d / d₁
  have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
  have hcop : Nat.Coprime d₂ (a / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
  have hdvd' : d₁ * d₂ ∣ d₁ * ((a / d₁) * b) := by
    rw [hmul, ← mul_assoc, Nat.mul_div_cancel' hd₁_dvd_a]
    exact hdvd
  have hd₂_dvd_ab : d₂ ∣ (a / d₁) * b := (Nat.mul_dvd_mul_iff_left hd₁_pos).mp hdvd'
  have hd₂_dvd_b : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd₂_dvd_ab
  refine mem_image.mpr ⟨(d₁, d₂), mem_product.mpr ⟨?_, ?_⟩, hmul⟩
  · exact Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha⟩
  · exact Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb⟩

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card :=
        card_le_card (divisors_mul_subset a b)
    _ ≤ (a.divisors ×ˢ b.divisors).card := card_image_le
    _ = a.divisors.card * b.divisors.card := card_product _ _

private lemma mass_mul_le (a b : ℕ) : mass (a * b) ≤ mass a * mass b := by
  unfold mass
  calc ∑ d ∈ (a * b).divisors, d
      ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), d :=
        sum_le_sum_of_subset (divisors_mul_subset a b)
    _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (∑ d₁ ∈ a.divisors, d₁) * (∑ d₂ ∈ b.divisors, d₂) := by
        rw [sum_product, sum_mul]
        refine sum_congr rfl fun d₁ _ => ?_
        rw [mul_sum]

private lemma card_filter_div_le {m t : ℕ} (hm : 0 < m) :
    (m.divisors.filter (fun d => m / d ≤ t)).card ≤ t := by
  have hinj : Set.InjOn (fun d => m / d) (m.divisors.filter (fun d => m / d ≤ t) : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h₁ : d₁ ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
    have h₂ : d₂ ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
    have hq₁ : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm h₁) (Nat.pos_of_dvd_of_pos h₁ hm)
    dsimp only at heq
    have hmul : d₁ * (m / d₁) = d₂ * (m / d₁) := by
      rw [Nat.mul_div_cancel' h₁, heq, Nat.mul_div_cancel' h₂]
    exact Nat.eq_of_mul_eq_mul_right hq₁ hmul
  have hmaps : Set.MapsTo (fun d => m / d)
      (m.divisors.filter (fun d => m / d ≤ t) : Set ℕ) (Icc 1 t : Set ℕ) := by
    intro d hd
    have hmem := mem_filter.mp hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hmem.1).1
    have hpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd) (Nat.pos_of_dvd_of_pos hdvd hm)
    exact mem_coe.mpr (mem_Icc.mpr ⟨hpos, hmem.2⟩)
  calc (m.divisors.filter (fun d => m / d ≤ t)).card
      ≤ (Icc 1 t).card := card_le_card_of_injOn (fun d => m / d) hmaps hinj
    _ = t := by simp

private lemma card_divisors_le_two_sqrt {m : ℕ} (hm : 0 < m) :
    m.divisors.card ≤ 2 * Nat.sqrt m := by
  set s := Nat.sqrt m
  have hsplit : m.divisors.card =
      (m.divisors.filter (· ≤ s)).card + (m.divisors.filter (fun d => ¬ d ≤ s)).card :=
    (card_filter_add_card_filter_not _).symm
  have hA : (m.divisors.filter (· ≤ s)).card ≤ s := by
    have hsub : m.divisors.filter (· ≤ s) ⊆ Icc 1 s := by
      intro d hd
      have hmem := mem_filter.mp hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hmem.1).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hm, hmem.2⟩
    exact (card_le_card hsub).trans (by simp)
  have hB : (m.divisors.filter (fun d => ¬ d ≤ s)).card ≤ s := by
    have hsub : m.divisors.filter (fun d => ¬ d ≤ s) ⊆ m.divisors.filter (fun d => m / d ≤ s) := by
      intro d hd
      have hmem := mem_filter.mp hd
      refine mem_filter.mpr ⟨hmem.1, ?_⟩
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hmem.1).1
      have hgt : s + 1 ≤ d := Nat.lt_of_not_ge hmem.2
      by_contra hlt
      have hq : s + 1 ≤ m / d := Nat.lt_of_not_ge hlt
      have hsq : (s + 1) * (s + 1) ≤ m := by
        calc (s + 1) * (s + 1) ≤ d * (m / d) := Nat.mul_le_mul hgt hq
          _ = m := Nat.mul_div_cancel' hdvd
      exact absurd hsq (not_le.mpr (Nat.lt_succ_sqrt m))
    exact (card_le_card hsub).trans (card_filter_div_le hm)
  omega

private lemma mass_le_sqrt_succ_mul {m : ℕ} (hm : 0 < m) :
    mass m ≤ (Nat.sqrt m + 1) * m := by
  set s := Nat.sqrt m
  unfold mass
  rw [← sum_filter_add_sum_filter_not m.divisors (· ≤ s)]
  have hA : ∑ d ∈ m.divisors.filter (· ≤ s), d ≤ m := by
    have hcard : (m.divisors.filter (· ≤ s)).card ≤ s := by
      have hsub : m.divisors.filter (· ≤ s) ⊆ Icc 1 s := by
        intro d hd
        have hmem := mem_filter.mp hd
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hmem.1).1
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hm, hmem.2⟩
      exact (card_le_card hsub).trans (by simp)
    calc ∑ d ∈ m.divisors.filter (· ≤ s), d
        ≤ ∑ _d ∈ m.divisors.filter (· ≤ s), s :=
          sum_le_sum fun d hd => (mem_filter.mp hd).2
      _ = (m.divisors.filter (· ≤ s)).card * s := by simp
      _ ≤ s * s := Nat.mul_le_mul_right s hcard
      _ ≤ m := Nat.sqrt_le m
  have hB : ∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ s), d ≤ s * m := by
    have hsub : m.divisors.filter (fun d => ¬ d ≤ s) ⊆ m.divisors.filter (fun d => m / d ≤ s) := by
      intro d hd
      have hmem := mem_filter.mp hd
      refine mem_filter.mpr ⟨hmem.1, ?_⟩
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hmem.1).1
      have hgt : s + 1 ≤ d := Nat.lt_of_not_ge hmem.2
      by_contra hlt
      have hq : s + 1 ≤ m / d := Nat.lt_of_not_ge hlt
      have hsq : (s + 1) * (s + 1) ≤ m := by
        calc (s + 1) * (s + 1) ≤ d * (m / d) := Nat.mul_le_mul hgt hq
          _ = m := Nat.mul_div_cancel' hdvd
      exact absurd hsq (not_le.mpr (Nat.lt_succ_sqrt m))
    have hcard : (m.divisors.filter (fun d => ¬ d ≤ s)).card ≤ s :=
      (card_le_card hsub).trans (card_filter_div_le hm)
    calc ∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ s), d
        ≤ ∑ _d ∈ m.divisors.filter (fun d => ¬ d ≤ s), m :=
          sum_le_sum fun d hd => Nat.le_of_dvd hm (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      _ = (m.divisors.filter (fun d => ¬ d ≤ s)).card * m := by simp
      _ ≤ s * m := Nat.mul_le_mul_right m hcard
  calc (∑ d ∈ m.divisors.filter (· ≤ s), d) + (∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ s), d)
      ≤ m + s * m := Nat.add_le_add hA hB
    _ = (s + 1) * m := by ring

private lemma sqrt_succ_mul_mass_sq_le {j : ℕ} (hj : 0 < j) :
    (Nat.sqrt j + 1) * mass (j * j) ≤ 6 * j ^ 3 := by
  set t := Nat.sqrt j
  have ht_pos : 0 < t := Nat.sqrt_pos.mpr hj
  have hjj : 0 < j * j := Nat.mul_pos hj hj
  unfold mass
  rw [← sum_filter_add_sum_filter_not (j * j).divisors (fun d => j * j / d ≤ t), mul_add]
  have hP : (t + 1) * ∑ d ∈ (j * j).divisors.filter (fun d => j * j / d ≤ t), d ≤ 2 * j ^ 3 := by
    have hsum : ∑ d ∈ (j * j).divisors.filter (fun d => j * j / d ≤ t), d ≤ t * (j * j) := by
      calc ∑ d ∈ (j * j).divisors.filter (fun d => j * j / d ≤ t), d
          ≤ ∑ _d ∈ (j * j).divisors.filter (fun d => j * j / d ≤ t), (j * j) :=
            sum_le_sum fun d hd => Nat.le_of_dvd hjj (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        _ = ((j * j).divisors.filter (fun d => j * j / d ≤ t)).card * (j * j) := by simp
        _ ≤ t * (j * j) := Nat.mul_le_mul_right _ (card_filter_div_le hjj)
    have ht2 : (t + 1) * t ≤ 2 * j := by
      calc (t + 1) * t ≤ (2 * t) * t := Nat.mul_le_mul_right t (by omega)
        _ = 2 * (t * t) := by ring
        _ ≤ 2 * j := Nat.mul_le_mul_left 2 (Nat.sqrt_le j)
    calc (t + 1) * ∑ d ∈ (j * j).divisors.filter (fun d => j * j / d ≤ t), d
        ≤ (t + 1) * (t * (j * j)) := Nat.mul_le_mul_left _ hsum
      _ = ((t + 1) * t) * (j * j) := by ring
      _ ≤ (2 * j) * (j * j) := Nat.mul_le_mul_right _ ht2
      _ = 2 * j ^ 3 := by ring
  have hQ : (t + 1) * ∑ d ∈ (j * j).divisors.filter (fun d => ¬ j * j / d ≤ t), d ≤ 4 * j ^ 3 := by
    have hcard : ((j * j).divisors.filter (fun d => ¬ j * j / d ≤ t)).card ≤ 4 * j := by
      calc ((j * j).divisors.filter (fun d => ¬ j * j / d ≤ t)).card
          ≤ (j * j).divisors.card := card_filter_le _ _
        _ ≤ j.divisors.card * j.divisors.card := card_divisors_mul_le j j
        _ ≤ (2 * t) * (2 * t) := Nat.mul_le_mul (card_divisors_le_two_sqrt hj) (card_divisors_le_two_sqrt hj)
        _ = 4 * (t * t) := by ring
        _ ≤ 4 * j := Nat.mul_le_mul_left 4 (Nat.sqrt_le j)
    calc (t + 1) * ∑ d ∈ (j * j).divisors.filter (fun d => ¬ j * j / d ≤ t), d
        = ∑ d ∈ (j * j).divisors.filter (fun d => ¬ j * j / d ≤ t), (t + 1) * d := mul_sum _ _ _
      _ ≤ ∑ _d ∈ (j * j).divisors.filter (fun d => ¬ j * j / d ≤ t), (j * j) := by
          refine sum_le_sum fun d hd => ?_
          have hmem := mem_filter.mp hd
          have hdvd : d ∣ j * j := (Nat.mem_divisors.mp hmem.1).1
          have hq : t + 1 ≤ j * j / d := Nat.lt_of_not_ge hmem.2
          calc (t + 1) * d ≤ (j * j / d) * d := Nat.mul_le_mul_right d hq
            _ = j * j := Nat.div_mul_cancel hdvd
      _ = ((j * j).divisors.filter (fun d => ¬ j * j / d ≤ t)).card * (j * j) := by simp
      _ ≤ (4 * j) * (j * j) := Nat.mul_le_mul_right _ hcard
      _ = 4 * j ^ 3 := by ring
  omega

private lemma sum_mass_le (n : ℕ) : ∑ k ∈ range n, mass (k + 1) ≤ n * n := by
  have h1 : ∀ k ∈ range n, mass (k + 1) = ∑ d ∈ Icc 1 n, if d ∣ k + 1 then d else 0 := by
    intro k hk
    have hk_le : k + 1 ≤ n := mem_range.mp hk
    unfold mass
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos k), (Nat.le_of_dvd (Nat.succ_pos k) hdvd).trans hk_le⟩, hdvd⟩
    · exact fun h => ⟨h.2, Nat.succ_ne_zero k⟩
  calc ∑ k ∈ range n, mass (k + 1)
      = ∑ k ∈ range n, ∑ d ∈ Icc 1 n, if d ∣ k + 1 then d else 0 := sum_congr rfl h1
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ range n, if d ∣ k + 1 then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ Icc 1 n, n := by
        refine sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := (mem_Icc.mp hd).1
        rw [← sum_filter, sum_const, smul_eq_mul]
        have hinj : Set.InjOn (fun k => (k + 1) / d)
            ((range n).filter (fun k => d ∣ k + 1) : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          have h₁ : d ∣ k₁ + 1 := (mem_filter.mp hk₁).2
          have h₂ : d ∣ k₂ + 1 := (mem_filter.mp hk₂).2
          dsimp only at heq
          have hmul : k₁ + 1 = k₂ + 1 := by
            rw [← Nat.div_mul_cancel h₁, heq, Nat.div_mul_cancel h₂]
          omega
        have hmaps : Set.MapsTo (fun k => (k + 1) / d)
            ((range n).filter (fun k => d ∣ k + 1) : Set ℕ) (Icc 1 (n / d) : Set ℕ) := by
          intro k hk
          have hmem := mem_filter.mp hk
          have hk_le : k + 1 ≤ n := mem_range.mp hmem.1
          have hq_pos : 0 < (k + 1) / d :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hmem.2) hd_pos
          exact mem_coe.mpr (mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hk_le⟩)
        have hcard : ((range n).filter (fun k => d ∣ k + 1)).card ≤ n / d :=
          (card_le_card_of_injOn (fun k => (k + 1) / d) hmaps hinj).trans (by simp)
        calc ((range n).filter (fun k => d ∣ k + 1)).card * d
            ≤ (n / d) * d := Nat.mul_le_mul_right d hcard
          _ ≤ n := Nat.div_mul_le_self n d
    _ = n * n := by simp

private lemma sqrt_mul_row_le {n : ℕ} (hn : 0 < n) :
    Nat.sqrt n * row mass n ≤ 2 * n ^ 4 := by
  have hs_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hrow : row mass n ≤ (Nat.sqrt n + 1) * n ^ 3 := by
    unfold row
    calc ∑ k ∈ range n, mass (n * (k + 1))
        ≤ ∑ k ∈ range n, mass n * mass (k + 1) :=
          sum_le_sum fun k _ => mass_mul_le n (k + 1)
      _ = mass n * ∑ k ∈ range n, mass (k + 1) := (mul_sum _ _ _).symm
      _ ≤ ((Nat.sqrt n + 1) * n) * (n * n) :=
          Nat.mul_le_mul (mass_le_sqrt_succ_mul hn) (sum_mass_le n)
      _ = (Nat.sqrt n + 1) * n ^ 3 := by ring
  have hs2 : Nat.sqrt n * (Nat.sqrt n + 1) ≤ 2 * n := by
    calc Nat.sqrt n * (Nat.sqrt n + 1)
        ≤ Nat.sqrt n * (2 * Nat.sqrt n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.sqrt_le n)
  calc Nat.sqrt n * row mass n
      ≤ Nat.sqrt n * ((Nat.sqrt n + 1) * n ^ 3) := Nat.mul_le_mul_left _ hrow
    _ = (Nat.sqrt n * (Nat.sqrt n + 1)) * n ^ 3 := by ring
    _ ≤ (2 * n) * n ^ 3 := Nat.mul_le_mul_right _ hs2
    _ = 2 * n ^ 4 := by ring

private lemma two_mul_sum_succ (n : ℕ) : 2 * ∑ j ∈ range n, (j + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private lemma pow_four_le_four_square (n : ℕ) : n ^ 4 ≤ 4 * square mass n := by
  set S := ∑ j ∈ range n, (j + 1)
  have hS : n * n ≤ 2 * S := by
    rw [two_mul_sum_succ]
    exact Nat.mul_le_mul_left n (Nat.le_succ n)
  have hsq : S * S ≤ square mass n := by
    unfold square
    calc S * S
        = ∑ j ∈ range n, ∑ k ∈ range n, (j + 1) * (k + 1) := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
      _ ≤ ∑ j ∈ range n, ∑ k ∈ range n, mass ((j + 1) * (k + 1)) := by
          refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
          exact self_le_mass (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos k))
  calc n ^ 4 = (n * n) * (n * n) := by ring
    _ ≤ (2 * S) * (2 * S) := Nat.mul_le_mul hS hS
    _ = 4 * (S * S) := by ring
    _ ≤ 4 * square mass n := Nat.mul_le_mul_left 4 hsq

private lemma two_mul_triangle_eq (f : ℕ → ℕ) (n : ℕ) :
    2 * triangle f n = square f n + ∑ j ∈ range n, f ((j + 1) * (j + 1)) := by
  induction n with
  | zero => simp [triangle, square]
  | succ n ih =>
    have htri : triangle f (n + 1) = triangle f n + row f (n + 1) := by
      unfold triangle
      rw [sum_range_succ]
    have hrow : row f (n + 1) =
        (∑ k ∈ range n, f ((n + 1) * (k + 1))) + f ((n + 1) * (n + 1)) := by
      unfold row
      rw [sum_range_succ]
    have hsq : square f (n + 1) =
        square f n + 2 * (∑ k ∈ range n, f ((n + 1) * (k + 1))) + f ((n + 1) * (n + 1)) := by
      unfold square
      rw [sum_range_succ]
      have hinner : ∑ j ∈ range n, ∑ k ∈ range (n + 1), f ((j + 1) * (k + 1)) =
          (∑ j ∈ range n, ∑ k ∈ range n, f ((j + 1) * (k + 1))) +
          ∑ j ∈ range n, f ((j + 1) * (n + 1)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => sum_range_succ _ _
      have hcomm : ∑ j ∈ range n, f ((j + 1) * (n + 1)) =
          ∑ k ∈ range n, f ((n + 1) * (k + 1)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.mul_comm]
      rw [hinner, hcomm, sum_range_succ]
      ring
    rw [htri, hrow, hsq, sum_range_succ]
    omega

private lemma sum_diag_bound {n : ℕ} (hn : 0 < n) :
    (Nat.sqrt (Nat.sqrt n) + 1) * ∑ j ∈ range n, mass ((j + 1) * (j + 1)) ≤ 10 * n ^ 4 := by
  set r := Nat.sqrt n
  set u := Nat.sqrt r + 1
  rw [← sum_filter_add_sum_filter_not (range n) (fun j => j + 1 ≤ r), mul_add]
  have hu_le : u ≤ 2 * n := by
    have h1 : Nat.sqrt r ≤ r := Nat.sqrt_le_self r
    have h2 : r ≤ n := Nat.sqrt_le_self n
    omega
  have h1 : u * ∑ j ∈ (range n).filter (fun j => j + 1 ≤ r), mass ((j + 1) * (j + 1)) ≤ 4 * n ^ 4 := by
    have hcard : ((range n).filter (fun j => j + 1 ≤ r)).card ≤ r := by
      have hsub : (range n).filter (fun j => j + 1 ≤ r) ⊆ range r := by
        intro j hj
        exact mem_range.mpr (mem_filter.mp hj).2
      exact (card_le_card hsub).trans (by simp)
    have hsum : ∑ j ∈ (range n).filter (fun j => j + 1 ≤ r), mass ((j + 1) * (j + 1)) ≤ 2 * n * n := by
      calc ∑ j ∈ (range n).filter (fun j => j + 1 ≤ r), mass ((j + 1) * (j + 1))
          ≤ ∑ _j ∈ (range n).filter (fun j => j + 1 ≤ r), (2 * r * r * r) := by
            refine sum_le_sum fun j hj => ?_
            have hm_le : j + 1 ≤ r := (mem_filter.mp hj).2
            have hm_pos : 0 < j + 1 := Nat.succ_pos j
            calc mass ((j + 1) * (j + 1))
                ≤ (Nat.sqrt ((j + 1) * (j + 1)) + 1) * ((j + 1) * (j + 1)) :=
                  mass_le_sqrt_succ_mul (Nat.mul_pos hm_pos hm_pos)
              _ = ((j + 1) + 1) * ((j + 1) * (j + 1)) := by rw [Nat.sqrt_eq]
              _ ≤ (2 * (j + 1)) * ((j + 1) * (j + 1)) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = 2 * (j + 1) * (j + 1) * (j + 1) := by ring
              _ ≤ 2 * r * r * r := by gcongr
        _ = ((range n).filter (fun j => j + 1 ≤ r)).card * (2 * r * r * r) := by simp
        _ ≤ r * (2 * r * r * r) := Nat.mul_le_mul_right _ hcard
        _ = 2 * (r * r) * (r * r) := by ring
        _ ≤ 2 * n * n := by
            have hr2 : r * r ≤ n := Nat.sqrt_le n
            gcongr
    have hn34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    calc u * ∑ j ∈ (range n).filter (fun j => j + 1 ≤ r), mass ((j + 1) * (j + 1))
        ≤ (2 * n) * (2 * n * n) := Nat.mul_le_mul hu_le hsum
      _ = 4 * n ^ 3 := by ring
      _ ≤ 4 * n ^ 4 := Nat.mul_le_mul_left 4 hn34
  have h2 : u * ∑ j ∈ (range n).filter (fun j => ¬ j + 1 ≤ r), mass ((j + 1) * (j + 1)) ≤ 6 * n ^ 4 := by
    calc u * ∑ j ∈ (range n).filter (fun j => ¬ j + 1 ≤ r), mass ((j + 1) * (j + 1))
        = ∑ j ∈ (range n).filter (fun j => ¬ j + 1 ≤ r), u * mass ((j + 1) * (j + 1)) := mul_sum _ _ _
      _ ≤ ∑ _j ∈ (range n).filter (fun j => ¬ j + 1 ≤ r), (6 * n ^ 3) := by
          refine sum_le_sum fun j hj => ?_
          have hmem := mem_filter.mp hj
          have hm_le : j + 1 ≤ n := mem_range.mp hmem.1
          have hr_le : r ≤ j + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hmem.2)
          have hu_le' : u ≤ Nat.sqrt (j + 1) + 1 := Nat.add_le_add_right (Nat.sqrt_le_sqrt hr_le) 1
          calc u * mass ((j + 1) * (j + 1))
              ≤ (Nat.sqrt (j + 1) + 1) * mass ((j + 1) * (j + 1)) := Nat.mul_le_mul_right _ hu_le'
            _ ≤ 6 * (j + 1) ^ 3 := sqrt_succ_mul_mass_sq_le (Nat.succ_pos j)
            _ ≤ 6 * n ^ 3 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hm_le 3)
      _ = ((range n).filter (fun j => ¬ j + 1 ≤ r)).card * (6 * n ^ 3) := by simp
      _ ≤ n * (6 * n ^ 3) := by
          have hcard : ((range n).filter (fun j => ¬ j + 1 ≤ r)).card ≤ n :=
            (card_filter_le _ _).trans (by simp)
          exact Nat.mul_le_mul_right _ hcard
      _ = 6 * n ^ 4 := by ring
  omega

private lemma tendsto_nat_sqrt : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun n hn => ?_⟩
  calc b = Nat.sqrt (b * b) := (Nat.sqrt_eq b).symm
    _ ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hn

private lemma tendsto_row_div_pow_four :
    Tendsto (fun n : ℕ => (row mass n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ => (2 : ℝ) / (Nat.sqrt n : ℝ))
    (Eventually.of_forall fun n => by positivity) ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
      exact_mod_cast Nat.sqrt_pos.mpr hn
    rw [div_le_div_iff₀ hn_pos hs_pos]
    have h := sqrt_mul_row_le hn
    have h' : ((row mass n * Nat.sqrt n : ℕ) : ℝ) ≤ ((2 * n ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact h : row mass n * Nat.sqrt n ≤ 2 * n ^ 4)
    push_cast at h'
    exact h'
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_nat_sqrt)

private lemma tendsto_row_div_square :
    Tendsto (fun n : ℕ => (row mass n : ℝ) / (square mass n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ => (4 : ℝ) * ((row mass n : ℝ) / (n : ℝ) ^ 4))
    (Eventually.of_forall fun n => by positivity) ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn4 : 0 < n ^ 4 := by positivity
    have hsq_pos_nat : 0 < square mass n := by
      have h := pow_four_le_four_square n
      omega
    have hsq_pos : (0 : ℝ) < (square mass n : ℝ) := by exact_mod_cast hsq_pos_nat
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have hmul : (row mass n : ℝ) / (square mass n : ℝ) ≤ (4 * (row mass n : ℝ)) / (n : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ hsq_pos hn4_pos]
      have h := Nat.mul_le_mul_left (row mass n) (pow_four_le_four_square n)
      have h' : ((row mass n * n ^ 4 : ℕ) : ℝ) ≤ ((row mass n * (4 * square mass n) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    simpa [mul_div_assoc] using hmul
  · simpa using tendsto_row_div_pow_four.const_mul (4 : ℝ)

private lemma tendsto_triangle_div_square :
    Tendsto (fun n : ℕ => (triangle mass n : ℝ) / (square mass n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  set diag : ℕ → ℕ := fun n => ∑ j ∈ range n, mass ((j + 1) * (j + 1))
  have hdiag : Tendsto (fun n : ℕ => (diag n : ℝ) / (2 * (square mass n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n : ℕ => (20 : ℝ) / ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ))
      (Eventually.of_forall fun n => by positivity) ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn4 : 0 < n ^ 4 := by positivity
      have hsq_pos_nat : 0 < square mass n := by
        have h := pow_four_le_four_square n
        omega
      have h2sq_pos : (0 : ℝ) < 2 * (square mass n : ℝ) := by positivity
      have hu_pos : (0 : ℝ) < ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ h2sq_pos hu_pos]
      have h1 := sum_diag_bound hn
      have h2 := pow_four_le_four_square n
      have hcomb : diag n * (Nat.sqrt (Nat.sqrt n) + 1) ≤ 20 * (2 * square mass n) := by
        calc diag n * (Nat.sqrt (Nat.sqrt n) + 1)
            = (Nat.sqrt (Nat.sqrt n) + 1) * diag n := Nat.mul_comm _ _
          _ ≤ 10 * n ^ 4 := h1
          _ ≤ 10 * (4 * square mass n) := Nat.mul_le_mul_left 10 h2
          _ = 20 * (2 * square mass n) := by ring
      have h' : ((diag n * (Nat.sqrt (Nat.sqrt n) + 1) : ℕ) : ℝ) ≤
          ((20 * (2 * square mass n) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      push_cast at h' ⊢
      linarith
    · have htop : Tendsto (fun n : ℕ => Nat.sqrt (Nat.sqrt n) + 1) atTop atTop :=
        (tendsto_add_atTop_nat 1).comp (tendsto_nat_sqrt.comp tendsto_nat_sqrt)
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp htop)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (diag n : ℝ) / (2 * (square mass n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hdiag
  refine hlim.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn4 : 0 < n ^ 4 := by positivity
  have hsq_pos_nat : 0 < square mass n := by
    have h := pow_four_le_four_square n
    omega
  have hsq_ne : (square mass n : ℝ) ≠ 0 := by positivity
  have hid : (2 : ℝ) * (triangle mass n : ℝ) = (square mass n : ℝ) + (diag n : ℝ) := by
    exact_mod_cast two_mul_triangle_eq mass n
  field_simp [hsq_ne]
  linarith

end OMA.S_oeis_a372710_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372710.main :=
  ⟨OMA.S_oeis_a372710_Proof.tendsto_row_div_square,
   OMA.S_oeis_a372710_Proof.tendsto_row_div_pow_four,
   OMA.S_oeis_a372710_Proof.tendsto_triangle_div_square⟩
