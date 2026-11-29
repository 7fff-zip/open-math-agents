import OMAStatements.S_oeis_a220420

/-!
The Euler logarithmic derivative gives a divisor-sum recurrence for the
partition product. Odd-indexed coefficients equal one. After extracting
those terms, normalization of the even-indexed recurrence isolates the
contributions of the first two terms. An exact finite certificate and a
uniform bound for the remaining proper divisors determine the signs.
-/

section

namespace A220420Ghost
open PowerSeries Finset OMA.S_oeis_a220420
open scoped PowerSeries

def Agree (n : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ k ≤ n, coeff k f = coeff k g

theorem agree_refl (n : ℕ) (f : PowerSeries ℚ) : Agree n f f :=
  fun _ _ => rfl

theorem Agree.symm {n : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g) : Agree n g f :=
  fun k hk => (h k hk).symm

theorem Agree.trans {n : ℕ} {f g h : PowerSeries ℚ}
    (hfg : Agree n f g) (hgh : Agree n g h) : Agree n f h :=
  fun k hk => (hfg k hk).trans (hgh k hk)

theorem Agree.mul {n : ℕ} {f g f' g' : PowerSeries ℚ}
    (hf : Agree n f g) (hf' : Agree n f' g') : Agree n (f * f') (g * g') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl ?_
  intro ij hij
  have hsum := mem_antidiagonal.mp hij
  rw [hf _ (by omega), hf' _ (by omega)]

theorem Agree.inv {n : ℕ} {f g : PowerSeries ℚ} (h : Agree n f g)
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) : Agree n f⁻¹ g⁻¹ := by
  have hh := (h.mul (agree_refl n f⁻¹)).mul (agree_refl n g⁻¹)
  rw [PowerSeries.mul_inv_cancel f hf, one_mul,
    mul_comm g f⁻¹, mul_assoc, PowerSeries.mul_inv_cancel g hg, mul_one] at hh
  exact hh.symm

theorem coeff_euler (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * (d⁄dX ℚ) f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ k =>
    have hx := coeff_X_pow_mul ((d⁄dX ℚ) f) 1 k
    rw [pow_one] at hx
    rw [hx, coeff_derivative, mul_comm]
    simp

noncomputable def logarithmicDerivative (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X * (d⁄dX ℚ) f * f⁻¹

theorem Agree.logarithmicDerivative {n : ℕ} {f g : PowerSeries ℚ}
    (h : Agree n f g) (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    Agree n (logarithmicDerivative f) (logarithmicDerivative g) := by
  refine Agree.mul ?_ (h.inv hf hg)
  intro k hk
  rw [coeff_euler, coeff_euler, h k hk]

theorem logarithmicDerivative_mul (f g : PowerSeries ℚ)
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    logarithmicDerivative (f * g) = logarithmicDerivative f + logarithmicDerivative g := by
  simp only [logarithmicDerivative, Derivation.leibniz, smul_eq_mul,
    PowerSeries.mul_inv_rev, mul_add, add_mul]
  calc
    X * (f * (d⁄dX ℚ) g) * (g⁻¹ * f⁻¹) + X * (g * (d⁄dX ℚ) f) * (g⁻¹ * f⁻¹)
        = (X * (d⁄dX ℚ) g * g⁻¹) * (f * f⁻¹)
            + (X * (d⁄dX ℚ) f * f⁻¹) * (g * g⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel f hf, PowerSeries.mul_inv_cancel g hg,
      mul_one, mul_one, add_comm]

theorem logarithmicDerivative_one : logarithmicDerivative 1 = 0 := by
  simp [logarithmicDerivative]

theorem logarithmicDerivative_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → PowerSeries ℚ) (hF : ∀ i, constantCoeff (F i) = 1) :
    logarithmicDerivative (∏ i ∈ s, F i) = ∑ i ∈ s, logarithmicDerivative (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [logarithmicDerivative_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, logarithmicDerivative_mul, ih]
    · simp [hF]
    · simp [map_prod, hF]

theorem logarithmicDerivative_inv (f : PowerSeries ℚ) (hf : constantCoeff f ≠ 0) :
    logarithmicDerivative f⁻¹ = -logarithmicDerivative f := by
  have hi : constantCoeff f⁻¹ ≠ 0 := by simpa using hf
  have he := logarithmicDerivative_mul f f⁻¹ hf hi
  rw [PowerSeries.mul_inv_cancel f hf, logarithmicDerivative_one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

noncomputable def factor (d : ℕ) (v : ℚ) : PowerSeries ℚ :=
  1 + C v * X ^ d

theorem constantCoeff_factor {d : ℕ} (hd : 0 < d) (v : ℚ) :
    constantCoeff (factor d v) = 1 := by
  simp [factor, hd.ne']

theorem constantCoeff_P : constantCoeff P = 1 := by
  simp [P]

noncomputable def expansion (n : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ range n, factor (i + 1) (a (i + 1))

theorem constantCoeff_expansion (n : ℕ) : constantCoeff (expansion n) = 1 := by
  simp [expansion, map_prod, constantCoeff_factor]

theorem a_succ_eq_coeff (n : ℕ) :
    a (n + 1) = coeff (n + 1) (P * (expansion n)⁻¹) := by
  rw [a.eq_def]
  change coeff (n + 1) (P * (∏ i : Fin n, factor ((i : ℕ) + 1) (a ((i : ℕ) + 1)))⁻¹) = _
  rw [Fin.prod_univ_eq_prod_range (fun i => factor (i + 1) (a (i + 1)))]
  rfl

theorem agree_expansion (n : ℕ) : Agree n P (expansion n) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_P, constantCoeff_expansion]
  | succ n ih =>
    have hc : constantCoeff (expansion n) ≠ 0 := by simp [constantCoeff_expansion]
    have hr := ih.mul (agree_refl n (expansion n)⁻¹)
    rw [PowerSeries.mul_inv_cancel _ hc] at hr
    have hh : Agree (n + 1) (P * (expansion n)⁻¹) (factor (n + 1) (a (n + 1))) := by
      intro k hk
      by_cases he : k = n + 1
      · subst k
        rw [← a_succ_eq_coeff]
        simp [factor, coeff_one]
      · rw [hr _ (by omega)]
        simp [factor, he]
    have hh' := (agree_refl (n + 1) (expansion n)).mul hh
    rw [mul_comm (expansion n), mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one] at hh'
    simpa [expansion, Finset.prod_range_succ] using hh'

end A220420Ghost

end

section

namespace A220420Ghost
open PowerSeries Finset OMA.S_oeis_a220420
open scoped PowerSeries

noncomputable def geometric (d : ℕ) (v : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if d ∣ k then v ^ (k / d) else 0

theorem coeff_geometric (d k : ℕ) (v : ℚ) :
    coeff k (geometric d v) = if d ∣ k then v ^ (k / d) else 0 := by
  simp [geometric]

theorem constantCoeff_geometric (d : ℕ) (v : ℚ) :
    constantCoeff (geometric d v) = 1 := by
  simp [geometric]

theorem geometric_eq_inv {d : ℕ} (hd : 0 < d) (v : ℚ) :
    geometric d v = (factor d (-v))⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [constantCoeff_factor hd])).2
  ext k
  rw [factor, mul_add, mul_one, map_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    coeff_geometric, coeff_geometric, coeff_one]
  by_cases hk : d ≤ k
  · rw [if_pos hk, if_neg (by omega : k ≠ 0)]
    have he : k - d + d = k := Nat.sub_add_cancel hk
    have hdvd : d ∣ k - d ↔ d ∣ k := by
      simpa only [he] using (Nat.dvd_add_iff_left (m := k - d) (dvd_refl d))
    have hq : k / d = (k - d) / d + 1 := by
      conv_lhs => rw [← he]
      exact Nat.add_div_right _ hd
    simp only [hdvd, hq]
    split_ifs <;> simp [pow_succ]
  · rw [if_neg hk, add_zero]
    by_cases hz : k = 0
    · simp [hz]
    · simp [hz, show ¬ d ∣ k from fun h => hk (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)]

theorem euler_factor {d : ℕ} (hd : 0 < d) (v : ℚ) :
    X * (d⁄dX ℚ) (factor d v) = C ((d : ℚ) * v) * X ^ d := by
  calc
    X * (d⁄dX ℚ) (factor d v) = (d : PowerSeries ℚ) * C v * (X ^ (d - 1) * X) := by
      simp [factor, Derivation.leibniz, smul_eq_mul]
      ring
    _ = _ := by
      rw [← pow_succ, Nat.sub_add_cancel hd, map_mul, map_natCast]

theorem coeff_logarithmicDerivative_factor {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (v : ℚ) :
    coeff k (logarithmicDerivative (factor d v)) =
      if d ∣ k then -(d : ℚ) * (-v) ^ (k / d) else 0 := by
  have hinv : (factor d v)⁻¹ = geometric d (-v) := by
    simpa only [neg_neg] using (geometric_eq_inv hd (-v)).symm
  rw [logarithmicDerivative, euler_factor hd, hinv,
    mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_geometric]
  by_cases hv : d ∣ k
  · have hle := Nat.le_of_dvd hk hv
    have he : k - d + d = k := Nat.sub_add_cancel hle
    have hdvd : d ∣ k - d :=
      (Nat.dvd_add_iff_left (dvd_refl d)).2 (he.symm ▸ hv)
    have hq : k / d = (k - d) / d + 1 := by
      conv_lhs => rw [← he]
      exact Nat.add_div_right _ hd
    rw [if_pos hv, if_pos hle, if_pos hdvd, hq, pow_succ]
    ring
  · rw [if_neg hv]
    split_ifs with hle hdvd <;> try simp
    exact (hv (Nat.sub_add_cancel hle ▸ dvd_add hdvd (dvd_refl d))).elim

theorem coeff_logarithmicDerivative_geometric {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    coeff k (logarithmicDerivative (geometric d 1)) = if d ∣ k then (d : ℚ) else 0 := by
  rw [geometric_eq_inv hd, logarithmicDerivative_inv _ (by simp [constantCoeff_factor hd]),
    map_neg, coeff_logarithmicDerivative_factor hd hk]
  split_ifs <;> simp

theorem sum_range_dvd {n : ℕ} (hn : 0 < n) (f : ℕ → ℚ) :
    (∑ i ∈ range n, if i + 1 ∣ n then f (i + 1) else 0) = ∑ d ∈ n.divisors, f d := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    exact Nat.mem_divisors.2 ⟨(Finset.mem_filter.mp hi).2, hn.ne'⟩
  · intro i _ j _ h
    omega
  · intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    have hle := Nat.divisor_le hd
    have he : d - 1 + 1 = d := by omega
    exact ⟨d - 1, Finset.mem_filter.2 ⟨mem_range.2 (by omega), he.symm ▸ Nat.dvd_of_mem_divisors hd⟩, he⟩
  · intro i hi
    rfl

end A220420Ghost

end

section

namespace A220420Ghost
open PowerSeries Finset OMA.S_oeis_a220420 Filter
open scoped PowerSeries

noncomputable def partitionExpansion (n : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ range n, geometric (i + 1) 1

theorem constantCoeff_partitionExpansion (n : ℕ) :
    constantCoeff (partitionExpansion n) = 1 := by
  simp [partitionExpansion, map_prod, constantCoeff_geometric]

theorem agree_partitionExpansion_mono {n j : ℕ} (hj : n ≤ j) :
    Agree n (partitionExpansion j) (partitionExpansion n) := by
  induction j, hj using Nat.le_induction with
  | base => exact agree_refl _ _
  | succ j hj ih =>
    have he : Agree n (geometric (j + 1) 1) 1 := by
      intro k hk
      rw [coeff_geometric, coeff_one]
      by_cases hz : k = 0
      · simp [hz]
      · have hd : ¬ (j + 1) ∣ k := fun h => by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h
          omega
        simp [hz, hd]
    simpa [partitionExpansion, Finset.prod_range_succ] using ih.mul he

section Product
open scoped PowerSeries.WithPiTopology
local instance : TopologicalSpace ℚ := ⊥
local instance : DiscreteTopology ℚ := ⟨rfl⟩

theorem P_eq_genFun : P = Nat.Partition.genFun (R := ℚ) (fun _ _ => 1) := by
  ext k
  simp [P, Finsupp.prod]

theorem geometric_eq_partitionFactor (i : ℕ) :
    geometric (i + 1) 1 =
      (1 : PowerSeries ℚ) + ∑' j : ℕ, (1 : ℚ) • X ^ ((i + 1) * (j + 1)) := by
  ext k
  rw [map_add, (Nat.Partition.summable_genFun_term (R := ℚ) (fun _ _ => 1) i).map_tsum _
    (WithPiTopology.continuous_coeff _ _), coeff_geometric, coeff_one]
  simp only [one_smul, coeff_X_pow, one_pow]
  by_cases h0 : k = 0
  · subst k
    simp
  · rw [if_neg h0, zero_add]
    by_cases hd : i + 1 ∣ k
    · obtain ⟨q, rfl⟩ := hd
      have hq : q ≠ 0 := by
        rintro rfl
        simp at h0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
      rw [if_pos (dvd_mul_right _ _), tsum_eq_single j]
      · simp
      · intro b hb
        have hneq : (i + 1) * (j + 1) ≠ (i + 1) * (b + 1) := by
          intro he
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < i + 1) he
          omega
        simp [hneq]
    · rw [if_neg hd]
      symm
      have hzero : (fun j : ℕ => if k = (i + 1) * (j + 1) then (1 : ℚ) else 0) =
          fun _ => 0 := funext fun j => if_neg (fun he => hd ⟨j + 1, he⟩)
      rw [hzero, tsum_zero]

theorem hasProd_P : HasProd (fun i : ℕ => geometric (i + 1) 1) P := by
  simpa only [P_eq_genFun, geometric_eq_partitionFactor] using
    (Nat.Partition.hasProd_genFun (R := ℚ) (fun _ _ => 1))

theorem agree_partitionExpansion (n : ℕ) : Agree n P (partitionExpansion n) := by
  intro k hk
  have ht : Tendsto partitionExpansion atTop (nhds P) :=
    hasProd_P.comp tendsto_finset_range
  have htk := (WithPiTopology.tendsto_iff_coeff_tendsto ℚ _ _ _).mp ht k
  have htc : Tendsto (fun j => coeff k (partitionExpansion j)) atTop
      (nhds (coeff k (partitionExpansion n))) :=
    tendsto_atTop_of_eventually_const (fun j (hj : n ≤ j) =>
      agree_partitionExpansion_mono hj k hk)
  exact tendsto_nhds_unique htk htc

end Product

theorem ghost (n : ℕ) (hn : 0 < n) :
    (n : ℚ) * a n = (∑ d ∈ n.divisors, (d : ℚ)) +
      ∑ d ∈ n.properDivisors, (-1 : ℚ) ^ (n / d) * (d : ℚ) * a d ^ (n / d) := by
  have h := ((agree_expansion n).symm.trans (agree_partitionExpansion n)).logarithmicDerivative
    (by simp [constantCoeff_expansion]) (by simp [constantCoeff_partitionExpansion]) n le_rfl
  have ha : coeff n (logarithmicDerivative (expansion n)) =
      ∑ d ∈ n.divisors, -(d : ℚ) * (-a d) ^ (n / d) := by
    rw [expansion, logarithmicDerivative_prod _ _ (fun _ => constantCoeff_factor (by omega) _),
      map_sum]
    refine (sum_congr rfl fun i _ => coeff_logarithmicDerivative_factor
      (Nat.succ_pos i) hn (a (i + 1))).trans
      (sum_range_dvd hn (fun d => -(d : ℚ) * (-a d) ^ (n / d)))
  have hp : coeff n (logarithmicDerivative (partitionExpansion n)) =
      ∑ d ∈ n.divisors, (d : ℚ) := by
    rw [partitionExpansion, logarithmicDerivative_prod _ _ (fun _ => constantCoeff_geometric _ _),
      map_sum]
    refine (sum_congr rfl fun i _ => coeff_logarithmicDerivative_geometric
      (Nat.succ_pos i) hn).trans (sum_range_dvd hn _)
  rw [ha, hp] at h
  conv at h =>
    lhs
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
      Nat.div_self hn, pow_one]
  have hs : (∑ d ∈ n.properDivisors, -(d : ℚ) * (-a d) ^ (n / d)) =
      -(∑ d ∈ n.properDivisors, (-1 : ℚ) ^ (n / d) * (d : ℚ) * a d ^ (n / d)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← neg_one_mul (a d), mul_pow]
    ring
  rw [hs] at h
  rw [neg_mul_neg, ← sub_eq_add_neg] at h
  exact eq_add_of_sub_eq h

theorem a_eq_one_of_odd (n : ℕ) (hn : Odd n) : a n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hnpos : 0 < n := by
      obtain ⟨j, hj⟩ := hn
      omega
    have h := ghost n hnpos
    have hs : (∑ d ∈ n.properDivisors, (-1 : ℚ) ^ (n / d) * (d : ℚ) * a d ^ (n / d)) =
        -(∑ d ∈ n.properDivisors, (d : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
      have ho : Odd (d * (n / d)) := (Nat.mul_div_cancel' hdvd).symm ▸ hn
      obtain ⟨hod, hoq⟩ := Nat.odd_mul.mp ho
      rw [ih d hlt hod, hoq.neg_one_pow]
      simp
    have hsum : (∑ d ∈ n.divisors, (d : ℚ)) =
        (n : ℚ) + ∑ d ∈ n.properDivisors, (d : ℚ) := by
      rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    rw [hs, hsum, add_neg_cancel_right] at h
    have hc : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
    exact mul_left_cancel₀ hc (h.trans (mul_one _).symm)

end A220420Ghost

end

section

namespace A220420Finite
open Finset

def oddDivisors (m : ℕ) : Finset ℕ := m.divisors.filter fun d => d % 2 = 1

def constantTerm (m : ℕ) : ℕ :=
  (∑ d ∈ (2 * m).divisors, d) + ∑ d ∈ oddDivisors m, d

end A220420Finite

end

section

namespace A220420Bridge

open Finset A220420Finite

def Ghost (a : ℕ → ℚ) : Prop := ∀ n : ℕ, 0 < n →
    (n : ℚ) * a n = (∑ d ∈ n.divisors, (d : ℚ)) +
      ∑ d ∈ n.properDivisors, (-1 : ℚ) ^ (n/d) * (d : ℚ) * (a d)^(n/d)

theorem odd_value (a : ℕ → ℚ) (ha : Ghost a) (n : ℕ) (hn : Odd n) : a n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : 0 < n := by obtain ⟨k,hk⟩ := hn; omega
    have hr := ha n hpos
    have hsum : ∑ d ∈ n.properDivisors, (-1 : ℚ) ^ (n/d) * (d : ℚ) * (a d)^(n/d) =
        -(∑ d ∈ n.properDivisors, (d : ℚ)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro d hd
      obtain ⟨hD, hlt⟩ := Nat.mem_properDivisors.mp hd
      have hm : d*(n/d)=n := Nat.mul_div_cancel' hD
      have hodd : Odd (d * (n/d)) := by rwa [hm]
      have hpair := Nat.odd_mul.mp hodd
      rw [ih d hlt hpair.1, hpair.2.neg_one_pow]
      simp
    rw [hsum, ← Nat.insert_self_properDivisors hpos.ne', sum_insert (Nat.self_notMem_properDivisors)] at hr
    rw [add_neg_cancel_right] at hr
    have hp : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact mul_left_cancel₀ hp (hr.trans (mul_one _).symm)

/-- The two types of proper divisors of twice a positive integer. -/
private theorem split_divisors (m : ℕ) (hm : 0 < m) : (2*m).properDivisors =
    oddDivisors m ∪ m.properDivisors.image (fun d => 2*d) := by
  ext d
  rw [mem_union, mem_image, Nat.mem_properDivisors, oddDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, hlt⟩
    by_cases h : d % 2 = 1
    · left
      have hdodd : Odd d := Nat.odd_iff.mpr h
      have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hdodd
      exact ⟨⟨hcop.dvd_of_dvd_mul_left hd, hm.ne'⟩, h⟩
    · right
      have he : d=2*(d/2) := by omega
      refine ⟨d/2, Nat.mem_properDivisors.mpr ⟨?_, by omega⟩, he.symm⟩
      rw [he] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  · rintro (⟨⟨hd,_⟩,_⟩ | ⟨e,he,rfl⟩)
    · have hle := Nat.le_of_dvd hm hd
      exact ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
    · obtain ⟨hD,hlt⟩ := Nat.mem_properDivisors.mp he
      exact ⟨Nat.mul_dvd_mul_left 2 hD, by omega⟩

theorem even_recurrence (a : ℕ → ℚ) (ha : Ghost a) (m : ℕ) (hm : 0 < m) :
    (m : ℚ)*a (2*m) = (constantTerm m : ℚ)/2 +
      ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (a (2*d))^(m/d) := by
  let f := fun d : ℕ => (-1 : ℚ)^((2*m)/d) * (d : ℚ) * (a d)^((2*m)/d)
  have hd : Disjoint (oddDivisors m) (m.properDivisors.image (fun d => 2*d)) := by
    apply disjoint_left.mpr
    intro d hd he
    have hmod := (mem_filter.mp hd).2
    obtain ⟨e,he,rfl⟩ := mem_image.mp he
    omega
  have ho : ∑ d ∈ oddDivisors m, f d = ∑ d ∈ oddDivisors m, (d : ℚ) := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hmem,hodd⟩ := mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hmem
    have hodd' : Odd d := Nat.odd_iff.mpr hodd
    have hpar : Even ((2*m)/d) := by
      rw [Nat.mul_div_assoc _ hdiv]
      exact ⟨m/d, by omega⟩
    simp [f, hpar.neg_one_pow, odd_value a ha d hodd']
  have he : ∑ d ∈ m.properDivisors.image (fun d => 2*d), f d =
      2 * ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (a (2*d))^(m/d) := by
    rw [sum_image (by
      intro i _ j _ hij
      change 2 * i = 2 * j at hij
      omega), mul_sum]
    apply sum_congr rfl
    intro d _
    unfold f
    rw [Nat.mul_div_mul_left m d (by decide)]
    push_cast
    ring
  have h := ha (2*m) (by omega)
  change ((2*m : ℕ) : ℚ)*a (2*m) = _ + ∑ d ∈ (2*m).properDivisors, f d at h
  rw [split_divisors m hm, sum_union hd, ho, he] at h
  push_cast at h
  unfold constantTerm
  push_cast
  linarith

private theorem sigma_bound (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, d ≤ n*n := by
  have hsub : n.divisors ⊆ Icc 1 n := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  calc
    (∑ d ∈ n.divisors, d) ≤ ∑ _ ∈ n.divisors, n := by
      apply sum_le_sum
      intro d hd
      exact (mem_Icc.mp (hsub hd)).2
    _ ≤ n*n := by
      simp only [sum_const, nsmul_eq_mul]
      have hj := card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hj
      exact Nat.mul_le_mul_right n hj

theorem constant_bound (m : ℕ) (hm : 32 ≤ m) : |(constantTerm m : ℚ)/2/2^m| ≤ 1/8 := by
  have hpow (n : ℕ) (hn : 32 ≤ n) : (24 : ℚ)*(n : ℚ)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hN : (32 : ℚ) ≤ n := by exact_mod_cast hn
      push_cast
      rw [pow_succ (2 : ℚ) n]
      have h := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℚ) ≤ 2)
      nlinarith [sq_nonneg ((n : ℚ) - 2)]
  have h0 := sigma_bound (2*m) (by omega)
  have h1 := sigma_bound m (by omega)
  have h2 : ∑ d ∈ oddDivisors m, d ≤ ∑ d ∈ m.divisors, d := sum_le_sum_of_subset (filter_subset _ _)
  have h3 : (constantTerm m : ℚ) ≤ 6*(m : ℚ)^2 := by
    exact_mod_cast (by unfold constantTerm; nlinarith : constantTerm m ≤ 6*m^2)
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2^m)).mpr
  linarith [hpow m hm]

end A220420Bridge

end

section

namespace A220420Sign

open Finset

/-- The terms remaining after the contributions of 1 and 2 have been evaluated. -/
def Proper (m : ℕ) : Finset ℕ := m.divisors.filter fun d => 3 ≤ d ∧ d < m

def lead (m : ℕ) : ℚ := if 4 ∣ m then 3 else -1

def budget (caps : ℕ → ℚ) (d : ℕ) : ℚ :=
  if d ≤ 128 then d * (caps d)^((256+d)/d)
  else 64 * (1 / ((d : ℚ)-1) - 1 / (d : ℚ))

def fee (m d : ℕ) : ℚ := if 2*d = m then 16/(d : ℚ) else 0

private theorem budget_nonneg (caps : ℕ → ℚ) (hc : ∀ d, 0 ≤ caps d) (d : ℕ) :
    0 ≤ budget caps d := by
  unfold budget
  split_ifs with h
  · exact mul_nonneg (by positivity) (pow_nonneg (hc d) _)
  · have hd : (1 : ℚ) < d := by exact_mod_cast (show 1 < d by omega)
    apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem budget_telescope (caps : ℕ → ℚ) (m : ℕ) (hm : 128 ≤ m) :
    ∑ d ∈ range (m+1), budget caps d = (∑ d ∈ range 129, budget caps d) + 1/2 - 64/(m : ℚ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_range_succ, ih]
    have h128 : ¬ m+1 ≤ 128 := by omega
    rw [show budget caps (m+1) = 64*(1/(m : ℚ)-1/((m : ℚ)+1)) by
      simp only [budget, if_neg h128, Nat.cast_add, Nat.cast_one]
      rw [show (m : ℚ)+1-1 = m by ring]]
    push_cast
    ring_nf

private theorem fee_sum (m : ℕ) (hm : 256 ≤ m) :
    ∑ d ∈ range (m+1), fee m d ≤ (1/8 : ℚ) := by
  by_cases he : 2*(m/2) = m
  · rw [sum_eq_single (m/2)]
    · unfold fee
      rw [if_pos he]
      have hd : (128 : ℚ) ≤ (m/2 : ℕ) := by exact_mod_cast (show 128 ≤ m/2 by omega)
      apply (div_le_iff₀ (by linarith : 0 < ((m/2 : ℕ) : ℚ))).mpr
      linarith
    · intro d hd hne
      unfold fee
      rw [if_neg (by omega : ¬2*d = m)]
    · intro h
      exfalso
      exact h (mem_range.mpr (by omega))
  · simp [fee, show ∀ d, ¬ 2*d = m from fun d => by omega]

private theorem ratio_large (caps : ℕ → ℚ) (d : ℕ) (hd : 129 ≤ d) :
    (d : ℚ) * (4/(d : ℚ))^3 ≤ budget caps d := by
  have hp : (1 : ℚ) < d := by exact_mod_cast (show 1 < d by omega)
  have h128 : ¬ d ≤ 128 := by omega
  rw [budget, if_neg h128]
  have hds : 0 < (d : ℚ)-1 := by linarith
  have hdp : 0 < (d : ℚ) := by linarith
  field_simp
  nlinarith

private theorem term_bound {c caps : ℕ → ℚ} {m d : ℕ} (hm : 256 < m) (hd : d ∈ Proper m)
    (hcaps : ∀ i, 0 ≤ caps i)
    (hsmall : ∀ i : ℕ, 3 ≤ i → i ≤ 128 → |c i| ≤ caps i ∧ caps i ≤ 1)
    (hlarge : ∀ i : ℕ, 129 ≤ i → i < m → |(i : ℚ) * c i| ≤ 4) :
    |(-1 : ℚ)^(m/d) * d * (c d)^(m/d)| ≤ budget caps d + fee m d := by
  obtain ⟨hdv,hd3,hdm⟩ := mem_filter.mp hd
  have hdmul : d*(m/d)=m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdv)
  have hdpos : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hf : 0 ≤ fee m d := by unfold fee; split_ifs <;> positivity
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  by_cases hd128 : d ≤ 128
  · have hdp : 0 < d := by omega
    have hlt : 256+d < (m/d+1)*d := by
      rw [Nat.add_mul, one_mul, mul_comm (m/d) d, hdmul]
      omega
    have he : (256+d)/d ≤ m/d := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hdp).mpr hlt)
    obtain ⟨hc0,hc1⟩ := hsmall d hd3 hd128
    have h := (pow_le_pow_left₀ (abs_nonneg _) hc0 _).trans
      (pow_le_pow_of_le_one (hcaps d) hc1 he)
    rw [budget, if_pos hd128]
    exact (mul_le_mul_of_nonneg_left h hdpos.le).trans (le_add_of_nonneg_right hf)
  have hd129 : 129 ≤ d := by omega
  have hco : |c d| ≤ 4/(d : ℚ) := by
    have h := hlarge d hd129 hdm
    rw [abs_mul, abs_of_pos hdpos] at h
    apply (le_div_iff₀ hdpos).mpr
    simpa [mul_comm] using h
  have htwo : 2 ≤ m/d := by
    by_contra! h
    interval_cases hq : m/d
    · simp [hq] at hdmul; omega
    · simp [hq] at hdmul; omega
  by_cases hq : m/d = 2
  · rw [hq]
    have heq : 2*d=m := by rw [hq] at hdmul; omega
    rw [fee, if_pos heq]
    have hi : (d : ℚ) * (4/(d : ℚ))^2 = 16/(d : ℚ) := by field_simp; ring
    rw [← hi]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hco _) hdpos.le).trans
      (le_add_of_nonneg_left (budget_nonneg caps hcaps _))
  have hh : (4 : ℚ)/(d : ℚ) ≤ 1 := (div_le_one hdpos).mpr (by exact_mod_cast (show 4 ≤ d by omega))
  have h := (pow_le_pow_left₀ (abs_nonneg _) hco _).trans
    (pow_le_pow_of_le_one (by positivity : (0 : ℚ) ≤ 4/(d : ℚ)) hh (show 3 ≤ m/d by omega))
  exact ((mul_le_mul_of_nonneg_left h hdpos.le).trans (ratio_large caps d hd129)).trans (le_add_of_nonneg_right hf)

theorem sign_of_normalized_recurrence (c R caps : ℕ → ℚ)
    (hcaps : ∀ d, 0 ≤ caps d)
    (hbudget : ∑ d ∈ range 129, budget caps d < (1/8 : ℚ))
    (hsmall : ∀ d : ℕ, 3 ≤ d → d ≤ 128 → |c d| ≤ caps d ∧ caps d ≤ 1)
    (hfinite : ∀ m : ℕ, 129 ≤ m → m ≤ 256 → |(m : ℚ)*c m| ≤ 4)
    (hfiniteSign : ∀ m : ℕ, 4 ≤ m → m ≤ 256 → if 4 ∣ m then 0 < c m else c m < 0)
    (hR : ∀ m : ℕ, 256 < m → |R m| ≤ 1/8)
    (hrec : ∀ m : ℕ, 256 < m → (m : ℚ)*c m = lead m + R m +
      ∑ d ∈ Proper m, (-1 : ℚ)^(m/d) * d * (c d)^(m/d)) :
    ∀ m : ℕ, 4 ≤ m → if 4 ∣ m then 0 < c m else c m < 0 := by
  have core (m : ℕ) : (129 ≤ m → |(m : ℚ)*c m| ≤ 4) ∧
      (4 ≤ m → if 4 ∣ m then 0 < c m else c m < 0) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m ≤ 256
      · exact ⟨fun h => hfinite m h hm, fun h => hfiniteSign m h hm⟩
      have hm' : 256 < m := by omega
      have hsum : |∑ d ∈ Proper m, (-1 : ℚ)^(m/d) * d * (c d)^(m/d)| ≤ 3/4 := by
        calc
          _ ≤ ∑ d ∈ Proper m, |(-1 : ℚ)^(m/d) * d * (c d)^(m/d)| := by
            exact abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Proper m, (budget caps d + fee m d) := by
            exact sum_le_sum fun d hd => term_bound hm' hd hcaps hsmall (fun i hi him => (ih i him).1 hi)
          _ ≤ ∑ d ∈ range (m+1), (budget caps d + fee m d) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd
              exact mem_range.mpr (lt_trans (mem_filter.mp hd).2.2 (Nat.lt_succ_self _))
            · intro d hd h'
              apply add_nonneg (budget_nonneg caps hcaps d)
              unfold fee; split_ifs <;> positivity
          _ ≤ _ := by
            rw [sum_add_distrib, budget_telescope caps m (by omega)]
            have hfee := fee_sum m hm'.le
            have hp : 0 ≤ 64 / (m : ℚ) := by positivity
            linarith
      have herror : |(m : ℚ)*c m - lead m| ≤ 7/8 := by
        rw [hrec m hm']
        rw [show lead m + R m + (∑ d ∈ Proper m, (-1 : ℚ)^(m/d) * d * (c d)^(m/d)) - lead m =
          R m + (∑ d ∈ Proper m, (-1 : ℚ)^(m/d) * d * (c d)^(m/d)) by ring]
        exact (abs_add_le _ _).trans (by linarith [hR m hm'])
      have hpos : 0 < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      rw [abs_le] at herror
      by_cases hdiv : 4 ∣ m
      · rw [lead, if_pos hdiv] at herror
        refine ⟨fun _ => abs_le.mpr (by constructor <;> linarith), fun _ => ?_⟩
        rw [if_pos hdiv]
        exact pos_of_mul_pos_left (by linarith) hpos.le
      · rw [lead, if_neg hdiv] at herror
        refine ⟨fun _ => abs_le.mpr (by constructor <;> linarith), fun _ => ?_⟩
        rw [if_neg hdiv]
        exact neg_of_mul_neg_right (by linarith) hpos.le
  exact fun m => (core m).2

end A220420Sign

end

section

namespace A220420Finite

/-- Exact values checked against the recurrence in Finite.lean. -/
def chart : Array ℤ := #[
  0, 2, 4, 0,
  14, -4, -8, -16,
  196, -54, -92, -184,
  144, -628, -1040, -2160,
  41102, -7708, -12932, -27592,
  54020, -98496, -173720, -364720,
  853624, -1341970, -2383916, -4918536,
  14259056, -18512788, -33191792, -69273664,
  1800761284, -258224544, -475583636, -981494752,
  3515743638, -3714566308, -6852969896, -14013745200,
  55014904804, -53634713548, -99486611648, -204560302840,
  846700818536, -778423841172, -1463244969008, -2994414645856,
  8984555113104, -11488736211694, -21616238128496, -44000285043600,
  201648485299604, -169947155749828, -320778925467344, -655026855109648,
  3168466819294192, -2521334533223520, -4798127584228556, -9770521225481752,
  47778700786610832, -37800705069076948, -71982612293288000, -146084013432289872,
  3607924449493645454, -567572589674071384, -1082890518831859616, -2202596307308603176,
  11341594861116945644, -8538839977053718080, -16383677197787556320, -33256101992039755024,
  179029669582068567580, -129379903640264252428, -248364051699824555036, -502904110604711262336,
  2691631438358481016664, -1962540893297167408192, -3772043515740809350448, -7651429238067273257632,
  35939500478802321304580, -29810356735212112800942, -57533649952025610904196, -116522970565265462622280,
  639042063404174776289088, -455119572693909733744264, -878743267475844060027608, -1776534560346144993966000,
  10163896230868406022238312, -6954719321827979072466988, -13439639072552064866036396, -27207467887288210803746656,
  152563419804412776984507344, -106378654656296243836226304, -206229938640576483459375200, -416987130525777130605222640,
  1775256409324553715890202232, -1633570361118852321516370108, -3167806833736280375483828300, -6396536267273748099149046936,
  36463915846506760604361563378, -25101992083727314881122835748, -48707884945044006492730079888, -98458299046852769048287627600,
  581178520094900310522282989716, -386014557685850017370852932224, -750932929433882056556793750716, -1516441839525358536369887946616,
  8724857600410744934216737858536, -5954468874466545445562495790388, -11586112940113888719121804698512, -23371640055818535895503754719600,
  129028771201185770218451731542896, -91899059443094294310274271313628, -178899938103413725680666125421152, -361201969016489585648920476167584,
  2100467570794341966408790846685684, -1419198015049691359624958334534084, -2768429465510094842783077122505976, -5584991347990997419008297148043296,
  33510101159540561220071530715985040, -21970710673386788738161274878563622, -42866799111580194849336570915382796, -86402423370479669617162122272610000,
  506206695661689669515146262537502656, -340281496470533469984422140420354504, -664164770198533182451685849281947728, -1339694357956450643556592942644756736,
  18575625759766167862347767349084798916, -5272842341512105797691945587564692640, -10309141952534930927101084828058052152, -20780602560057310745854937858428593064,
  122111764904495917091410188938900502624, -81872447444646212076213672100974141376, -160097206267993324761576571273800502280, -322480293211145237447029337775259877664,
  1958578449157307296130044126287574899436, -1271712203383361264914217510985878279308, -2487493197729998217608059554167584849472, -5013656744273971030021519395829217964472,
  29629506930045165516266346583290059478560, -19761214357751357892732693354369598363776, -38708891189673269686327622549581388143760, -77974633560729862411247370970543415627344,
  458408256306065272347173034851396115908118, -307596050597247392532139493880800492657944, -602609740774706273669082614325444449586116, -1213140514195154223852848615454376559624064,
  7194613855307918158195566316191021133361444, -4789421787603892218316395870635889719405188, -9385152501209066244802797004510835943553208, -18903942949747812994149483039066160746791344,
  115360540514482737375904415026843244430413656, -74598935108380180617939071334980804036189964, -146359690505673390125128430120837745400517696, -294657269112707281234369226249024818303705984,
  1748182019068042016317574956643179900637882064, -1163615953288935444429685376366467372337525908, -2283230406020878617607118063299043200124870816, -4594280958582336925658936239235321885664553200,
  26165198765632261671966275928803693874543380452, -18155299719983619034114033375620276339207761536, -35631126512863184172969074579575727323010512268, -71730141709492167764598028599572172743849449960,
  427023333421219156974112244448540691679468439164, -283348830180467576957107908281935515289135950528, -556681709443502577640654757707044303329768877608, -1120192871726680081018393165195713931233289613776,
  6842092202639362312541754238737254012983429089088, -4427744605404683871576630126484446351080954927938, -8699826319091483573031700020103455766810098283112, -17498489658829204889038828312026163694679725418984,
  104352206927976811484921670770343987860143810530344, -69205904121472582115171018205848499982782655445428, -136001472972871596716881504099039011705202758270128, -273659734724982831077542860605141303965767546308464,
  1651330788397557004537930908692890036238590047012968, -1081959954160619559457574332382289813032474358896160, -2128197317197926706469109633893195878738840434912356, -4280713801301365526140634154051142971002064587105032,
  25511866393515434763970575243358999627072755983424180, -16933652385258440423849138421550377719544078698161348, -33311097461443608816169917351885199952245301073261920, -66976336192851461027901452523516881761044044586510000,
  410274529415363961106384166366416130692640178708739024, -265080168331942730056546402085430696342679168933711864, -521527740245491172320588291240072047414429001128839936, -1048980904977201937677225183562750358758093370459717104,
  6265992080240701945405351710577044449401983565506977696, -4150483131190647189114150323798679065890967384872426368, -8172402232226715069609853043629831935814000963775548016, -16432203495776651214229815243999126743723443571895378304,
  92268179805098754795112581316138136039864749070832560784, -65047686377064049366173983660183071669454460564394140028, -128090501986846923866135781622587883047852467390133261236, -257461068695286719634700339739085612889792625836007150880,
  1539319505879873873358047935081103575194969908065930479326, -1019630738743014134227133307323072717336423219405325403108, -2008081005024360538910201013257805806038717472016003587960, -4037532774520076069200909779751664830457796466790936772112,
  24728335202220561476890891375374999946415119361882715476080, -15985871361912532141335577840380759452225463378653968802016, -31505500328575439183255800261616480928275043265598394467996, -63327607549062226076637116027598537092570631915953253783136,
  378248088150434254505764433338187528038030793675921190870384, -250839020579052319130998531151684884904748348569206789323304, -494395869211173933393247645339208606393745908703094196301008, -993454644918897745164668020940561249489192077095054922280304,
  6052006219208169219243102126450883228719729005486960313754772, -3936613773495066696366947470980363678580809975147813628716064, -7759764334485989773564912108995463398392393484849315163052672, -15597199595461668646018665237510431326850576925436775955910984,
  93319090172372565235973973595788992773238617452172128184355204, -61790728003322080647321788490429011372662523248733440190265024, -121878580191141822320500818133345119768464942278257341686596440, -244912234569046701046140305469407331005904142003989678571750288,
  1497381996138008856266649781597980108710412612031735606693239856, -970620198616552686832225793931637785226113726813569136994627072, -1914607777157507981377854892658274233569981509492331674066174956, -3846302449576395141096745230595956044377909185765116431872757200,
  23024504628594661302270930802878721479196634474234650947277173872, -15248838612641738488649462363311805381300953707329382624080155048, -30082076329387246373271147702235457251043916079627027442667736688, -60448310912893811198804966562824284021607947135741193903819753920,
  364270105085268831879295122537327526596477352968246726333579207664, -239601516291268300718583872551262327137718194520489745123794673690, -472944479085421200877548075768846396631066476821245739343216760916, -950130279018524750472846346679105926824216543525658942065325471336,
  5681546025090188917639896026661382585835253986261955652582495925664, -3767328791916246608861766300369555377975496163848464276835438986788, -7436663430242630393899828007532178808545295120457735386529231395744, -14936325276447131427945333852551629837691623221567568627670787521280,
  91401311878576241227234915774526822046297310305698706202109583962356, -59242457912365354398581595384352149806447287314767266567918662865228, -116953617327340043467030634145143174280125333888433192125853201683132, -234953018975517375537606613733370844920045999808509024321861151263040,
  1406870307642923854861434705880992361103855758695512547081161342946824, -931732047246525986162671530352009288010203130623703170077562109969280, -1840335725768907051817399251535176203723407323781618302680652252630560, -3696332771502896086994346235863846267421514428610081502346456488059872,
  22554549095477112082647283697420548701688737928288128929006125818536592, -14662631242974143813969273865086460712261277152494763137938640674627548, -28962727651597964124409641888610795936606516173166491518586473597269076, -58158974203845071927435682764027119797524277724122615892555822847728848,
  348361338335051567682864378595284850088281149608988359651674742133277364, -230771821366201639219260694727565417461800167309020198702485182358560292, -455871354586378036145827236626445010660282905771572399594816785089107408, -915613053812279725125984114085940621484180045343344594532176419236760752,
  5597804118330862041669850046298828928845914594190708326761282454371106752, -3632507560847587047992179883955747422903806008995786845529162107798731360, -7179108885000280376655721169570546219849815018712255071338130809733606472, -14416345771578211581619893551878474583325446298013018431207368526881614744,
  86262998342955969472474570432567744120465081832976285266386497493297562928, -57209530255589624742605210208360182939874191012908370000826371711485100224, -113071201282641830114777296415576573174564970019822618075811823291952267520, -227011855693008955290052784427977919472352315578398572351348422274707647840,
  1590849724504835579343787625642475411418805738247372462910363564024767477902
]

end A220420Finite

end

section

namespace A220420Finite

open Finset

def divisorList (m lim : ℕ) : List ℕ :=
  (List.range lim).filter fun d => decide (0 < d ∧ m % d = 0)

theorem divisorList_nodup (m lim : ℕ) : (divisorList m lim).Nodup :=
  (List.nodup_range).filter _

theorem divisorList_all {m : ℕ} (hm : 0 < m) : (divisorList m (m+1)).toFinset = m.divisors := by
  ext d
  simp only [divisorList, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨h.2.2, hm.ne'⟩,
    fun h => ⟨by have := Nat.le_of_dvd hm h.1; omega, Nat.pos_of_dvd_of_pos h.1 hm, h.1⟩⟩

theorem divisorList_proper {m : ℕ} (hm : 0 < m) : (divisorList m m).toFinset = m.properDivisors := by
  ext d
  simp only [divisorList, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.mem_properDivisors, ← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨h.2.2,h.1⟩, fun h => ⟨h.2,Nat.pos_of_dvd_of_pos h.1 hm,h.1⟩⟩

def constantExec (m : ℕ) : ℕ :=
  (divisorList (2*m) (2*m+1)).sum + ((divisorList m (m+1)).filter fun d => d%2 == 1).sum

theorem constantExec_correct {m : ℕ} (hm : 0 < m) : constantExec m = constantTerm m := by
  unfold constantExec constantTerm oddDivisors
  have h1 := List.sum_toFinset id (divisorList_nodup (2*m) (2*m+1))
  have h2 := List.sum_toFinset id ((divisorList_nodup m (m+1)).filter fun d => d%2 == 1)
  simp only [List.map_id_fun, id_eq] at h1 h2
  rw [List.toFinset_filter, divisorList_all hm] at h2
  rw [divisorList_all (show 0 < 2*m by omega)] at h1
  rw [← h1, ← h2]
  simp

/-- All arithmetic here is integral, including the recurrence check. -/
def rowCheck (m : ℕ) : Bool :=
  let b := chart[m]!
  let s : ℤ := 2^m
  let previous := ((divisorList m m).map fun d =>
    (-1 : ℤ)^(m/d) * (d : ℤ) * chart[d]!^(m/d)).sum
  decide ((m = 0 ∨ 2 * (m : ℤ) * b = (constantExec m : ℤ) + 2 * previous) ∧
    (3 ≤ m ∧ m ≤ 128 → |b| ≤ s) ∧
    (129 ≤ m → |(m : ℤ)*b| ≤ 4*s) ∧
    (4 ≤ m → if 4 ∣ m then 0 < b else b < 0))

def verifiedChunk (start count : ℕ) : Bool := (List.range' start count).all rowCheck

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified00 : verifiedChunk 0 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified01 : verifiedChunk 16 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified02 : verifiedChunk 32 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified03 : verifiedChunk 48 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified04 : verifiedChunk 64 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified05 : verifiedChunk 80 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified06 : verifiedChunk 96 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified07 : verifiedChunk 112 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified08 : verifiedChunk 128 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified09 : verifiedChunk 144 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified10 : verifiedChunk 160 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified11 : verifiedChunk 176 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified12 : verifiedChunk 192 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified13 : verifiedChunk 208 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified14 : verifiedChunk 224 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified15 : verifiedChunk 240 16 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem certified16 : verifiedChunk 256 1 = true := by decide +kernel

private theorem row_from_chunk {start count m : ℕ} (h : verifiedChunk start count = true)
    (h0 : start ≤ m) (h1 : m < start+count) : rowCheck m = true :=
  List.all_eq_true.mp h m (List.mem_range'_1.mpr ⟨h0,h1⟩)

private theorem row_true {m : ℕ} (hm : m ≤ 256) : rowCheck m = true := by
  by_cases h0 : m < 16
  · exact row_from_chunk certified00 (by omega) (by omega)
  by_cases h1 : m < 32
  · exact row_from_chunk certified01 (by omega) (by omega)
  by_cases h2 : m < 48
  · exact row_from_chunk certified02 (by omega) (by omega)
  by_cases h3 : m < 64
  · exact row_from_chunk certified03 (by omega) (by omega)
  by_cases h4 : m < 80
  · exact row_from_chunk certified04 (by omega) (by omega)
  by_cases h5 : m < 96
  · exact row_from_chunk certified05 (by omega) (by omega)
  by_cases h6 : m < 112
  · exact row_from_chunk certified06 (by omega) (by omega)
  by_cases h7 : m < 128
  · exact row_from_chunk certified07 (by omega) (by omega)
  by_cases h8 : m < 144
  · exact row_from_chunk certified08 (by omega) (by omega)
  by_cases h9 : m < 160
  · exact row_from_chunk certified09 (by omega) (by omega)
  by_cases h10 : m < 176
  · exact row_from_chunk certified10 (by omega) (by omega)
  by_cases h11 : m < 192
  · exact row_from_chunk certified11 (by omega) (by omega)
  by_cases h12 : m < 208
  · exact row_from_chunk certified12 (by omega) (by omega)
  by_cases h13 : m < 224
  · exact row_from_chunk certified13 (by omega) (by omega)
  by_cases h14 : m < 240
  · exact row_from_chunk certified14 (by omega) (by omega)
  by_cases h15 : m < 256
  · exact row_from_chunk certified15 (by omega) (by omega)
  exact row_from_chunk certified16 (by omega) (by omega)

def table (m : ℕ) : ℚ := (chart[m]! : ℤ)

theorem table_base : table 1 = 2 ∧ table 2 = 4 := by decide +kernel

private theorem chart_recurrence {m : ℕ} (hp : 0 < m) (hm : m ≤ 256) :
    (m : ℚ)*table m = (constantTerm m : ℚ)/2 +
      ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (table d)^(m/d) := by
  have h := row_true hm
  unfold rowCheck at h
  have he := (of_decide_eq_true h).1.resolve_left hp.ne'
  rw [← List.sum_toFinset _ (divisorList_nodup m m), divisorList_proper hp,
    constantExec_correct hp] at he
  have hq := congrArg (fun z : ℤ => (z : ℚ)) he
  push_cast at hq
  unfold table
  linarith

theorem table_correct (b : ℕ → ℚ)
    (hb : ∀ m : ℕ, 0 < m → (m : ℚ) * b m = (constantTerm m : ℚ)/2 +
      ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (b d)^(m/d))
    (m : ℕ) (hp : 0 < m) (hm : m ≤ 256) : table m = b m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have he := chart_recurrence hp hm
    have he' := hb m hp
    have hs : (∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (table d)^(m/d)) =
        ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (b d)^(m/d) := by
      refine sum_congr rfl fun d hd => ?_
      have hlt := (Nat.mem_properDivisors.mp hd).2
      rw [ih d hlt (Nat.pos_of_mem_properDivisors hd) (by omega)]
    rw [hs, ← he'] at he
    exact (mul_right_inj' (by exact_mod_cast hp.ne' : (m : ℚ) ≠ 0)).mp he

theorem finite_verified (b : ℕ → ℚ)
    (hb : ∀ m : ℕ, 0 < m → (m : ℚ) * b m = (constantTerm m : ℚ)/2 +
      ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (b d)^(m/d))
    (m : ℕ) (hp : 0 < m) (hm : m ≤ 256) :
    (3 ≤ m ∧ m ≤ 128 → |b m| ≤ (2:ℚ)^m) ∧
    (129 ≤ m → |(m : ℚ)*b m| ≤ 4*(2:ℚ)^m) ∧
    (4 ≤ m → if 4 ∣ m then 0 < b m else b m < 0) := by
  have h := row_true hm
  unfold rowCheck at h
  obtain ⟨_, h1, h2, h3⟩ := of_decide_eq_true h
  rw [← table_correct b hb m hp hm]
  unfold table
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    exact_mod_cast h1 ht
  · intro ht
    exact_mod_cast h2 ht
  · intro ht
    have he := h3 ht
    by_cases hd : 4 ∣ m
    · rw [if_pos hd] at he ⊢
      exact_mod_cast he
    · rw [if_neg hd] at he ⊢
      exact_mod_cast he

def caps (d : ℕ) : ℚ := if d < 3 then 0 else |table d| / 2^d

theorem caps_nonneg (d : ℕ) : 0 ≤ caps d := by
  unfold caps
  split_ifs <;> positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem budgetCheck : ((List.range 129).map (A220420Sign.budget caps)).sum < 1/8 := by
  decide +kernel

theorem caps_budget : ∑ d ∈ range 129, A220420Sign.budget caps d < (1/8 : ℚ) := by
  have h := List.sum_toFinset (A220420Sign.budget caps) (List.nodup_range (n := 129))
  rw [List.toFinset_range] at h
  rw [h]
  exact budgetCheck

end A220420Finite

end

section

namespace A220420Finish

open Finset A220420Finite A220420Sign A220420Bridge

def EvenRec (b : ℕ → ℚ) : Prop := ∀ m : ℕ, 0 < m → (m : ℚ) * b m = (constantTerm m : ℚ)/2 +
      ∑ d ∈ m.properDivisors, (-1 : ℚ)^(m/d) * (d : ℚ) * (b d)^(m/d)

def normalized (b : ℕ → ℚ) (d : ℕ) : ℚ := b d / 2^d

private theorem proper_split (m : ℕ) (hm : 2 < m) : m.properDivisors =
    insert 1 (if 2 ∣ m then insert 2 (Proper m) else Proper m) := by
  ext d
  have hh : d ∈ Proper m ↔ d ∣ m ∧ 3 ≤ d ∧ d < m := by
    simp [Proper, show m ≠ 0 by omega, and_assoc]
  by_cases h2 : 2 ∣ m
  · simp only [if_pos h2, mem_insert, Nat.mem_properDivisors, hh]
    constructor
    · rintro ⟨hd, hlt⟩
      have hp := Nat.pos_of_dvd_of_pos hd (show 0 < m by omega)
      by_cases h1 : d = 1
      · exact Or.inl h1
      by_cases h2' : d = 2
      · exact Or.inr (Or.inl h2')
      exact Or.inr (Or.inr ⟨hd,by omega,hlt⟩)
    · rintro (rfl | rfl | ⟨hd, _, hlt⟩)
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨h2,by omega⟩
      · exact ⟨hd,hlt⟩
  · simp only [if_neg h2, mem_insert, Nat.mem_properDivisors, hh]
    constructor
    · rintro ⟨hd,hlt⟩
      have hp := Nat.pos_of_dvd_of_pos hd (show 0 < m by omega)
      by_cases h1 : d = 1
      · exact Or.inl h1
      have h2' : d ≠ 2 := fun h => h2 (h ▸ hd)
      exact Or.inr ⟨hd,by omega,hlt⟩
    · rintro (rfl | ⟨hd,_,hlt⟩)
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨hd,hlt⟩

private theorem small_summands (m : ℕ) :
    (-1 : ℚ)^m + (if 2 ∣ m then (-1 : ℚ)^(m/2)*2 else 0) = lead m := by
  unfold lead
  by_cases h : 2 ∣ m
  · have he : Even m := even_iff_two_dvd.mpr h
    rw [if_pos h, he.neg_one_pow]
    by_cases hd : 4 ∣ m
    · have hm : Even (m/2) := even_iff_two_dvd.mpr (by omega)
      rw [if_pos hd, hm.neg_one_pow]; norm_num
    · have hm : Odd (m/2) := Nat.odd_iff.mpr (by omega)
      rw [if_neg hd, hm.neg_one_pow]; norm_num
  · have hm : Odd m := Nat.odd_iff.mpr (by omega)
    rw [if_neg h, if_neg (by omega : ¬4 ∣ m), hm.neg_one_pow]; norm_num

private theorem split_normalized (b : ℕ → ℚ) (hb : EvenRec b) (m : ℕ) (hm : 256 < m) :
    (m : ℚ)*normalized b m = lead m + (constantTerm m : ℚ)/2/2^m +
      ∑ d ∈ Proper m, (-1 : ℚ)^(m/d) * (d : ℚ) * (normalized b d)^(m/d) := by
  let f : ℕ → ℚ := fun d => (-1 : ℚ)^(m/d) * (d : ℚ) * (normalized b d)^(m/d)
  have hbase1 : b 1 = 2 := (table_correct b hb 1 (by decide) (by decide)).symm.trans table_base.1
  have hbase2 : b 2 = 4 := (table_correct b hb 2 (by decide) (by decide)).symm.trans table_base.2
  have heq : (m : ℚ)*normalized b m = (constantTerm m : ℚ)/2/2^m + ∑ d ∈ m.properDivisors, f d := by
    unfold normalized
    rw [← mul_div_assoc, hb m (by omega), add_div, sum_div]
    congr 1
    apply sum_congr rfl
    intro d hd
    have hdv := (Nat.mem_properDivisors.mp hd).1
    have hpow : (2 : ℚ)^m = ((2 : ℚ)^d)^(m/d) := by rw [← pow_mul, Nat.mul_div_cancel' hdv]
    unfold f normalized
    rw [hpow, div_pow, mul_div_assoc]
  have h1 : f 1 = (-1 : ℚ)^m := by simp [f, normalized, hbase1]
  have h2 : f 2 = (-1 : ℚ)^(m/2)*2 := by norm_num [f, normalized, hbase2]
  have hnot1 : 1 ∉ Proper m := by simp [Proper]
  have hnot2 : 2 ∉ Proper m := by simp [Proper]
  have hs : ∑ d ∈ m.properDivisors, f d = lead m + ∑ d ∈ Proper m, f d := by
    rw [proper_split m (by omega)]
    by_cases hd : 2 ∣ m
    · have hn : 1 ∉ insert 2 (Proper m) := by simp [hnot1]
      rw [if_pos hd, sum_insert hn, sum_insert hnot2, h1, h2]
      have hlead := small_summands m
      rw [if_pos hd] at hlead
      linarith
    · rw [if_neg hd, sum_insert hnot1, h1]
      have hlead := small_summands m
      rw [if_neg hd] at hlead
      linarith
  rw [heq, hs]
  ring

theorem sign_of_even (b : ℕ → ℚ) (hb : EvenRec b) : ∀ m : ℕ, 4 ≤ m →
    if 4 ∣ m then 0 < b m else b m < 0 := by
  have hpos (m : ℕ) : (0 : ℚ) < 2^m := by positivity
  have hsmall : ∀ d : ℕ, 3 ≤ d → d ≤ 128 → |normalized b d| ≤ caps d ∧ caps d ≤ 1 := by
    intro d h0 h1
    have h := (finite_verified b hb d (by omega) (by omega)).1 ⟨h0,h1⟩
    rw [normalized, caps, if_neg (by omega : ¬d < 3), table_correct b hb d (by omega) (by omega),
      abs_div, abs_of_pos (hpos d)]
    exact ⟨le_rfl, (div_le_one (hpos d)).mpr h⟩
  have hfin : ∀ d : ℕ, 129 ≤ d → d ≤ 256 → |(d : ℚ)*normalized b d| ≤ 4 := by
    intro d h0 h1
    have h := (finite_verified b hb d (by omega) h1).2.1 h0
    rwa [normalized, ← mul_div_assoc, abs_div, abs_of_pos (hpos d), div_le_iff₀ (hpos d)]
  have hfs : ∀ d : ℕ, 4 ≤ d → d ≤ 256 → if 4 ∣ d then 0 < normalized b d else normalized b d < 0 := by
    intro d h0 h1
    have h := (finite_verified b hb d (by omega) h1).2.2 h0
    by_cases hd : 4 ∣ d
    · rw [if_pos hd] at h ⊢
      exact div_pos h (hpos d)
    · rw [if_neg hd] at h ⊢
      exact div_neg_of_neg_of_pos h (hpos d)
  intro m hm
  have h := sign_of_normalized_recurrence (normalized b) (fun d => (constantTerm d : ℚ)/2/2^d)
    caps caps_nonneg caps_budget hsmall hfin hfs (fun d hd => constant_bound d (by omega))
    (split_normalized b hb) m hm
  by_cases hd : 4 ∣ m
  · rw [if_pos hd] at h ⊢
    exact (div_pos_iff_of_pos_right (hpos m)).mp h
  · rw [if_neg hd] at h ⊢
    exact by simpa using (div_lt_iff₀ (hpos m)).mp h

theorem sign_of_ghost (a : ℕ → ℚ) (ha : Ghost a) (k : ℕ) (hk : 1 ≤ k) :
    a (8*k+2) < 0 ∧ a (8*k+4) < 0 ∧ a (8*k+6) < 0 ∧ 0 < a (8*k) := by
  have hs := sign_of_even (fun m => a (2*m)) (even_recurrence a ha)
  have h1 := hs (4*k+1) (by omega)
  have h2 := hs (4*k+2) (by omega)
  have h3 := hs (4*k+3) (by omega)
  have h0 := hs (4*k) (by omega)
  rw [if_neg (by omega : ¬4 ∣ 4*k+1)] at h1
  rw [if_neg (by omega : ¬4 ∣ 4*k+2)] at h2
  rw [if_neg (by omega : ¬4 ∣ 4*k+3)] at h3
  rw [if_pos (by omega : 4 ∣ 4*k)] at h0
  simp only [show 8*k+2 = 2*(4*k+1) by omega,show 8*k+4 = 2*(4*k+2) by omega,
    show 8*k+6 = 2*(4*k+3) by omega,show 8*k = 2*(4*k) by omega]
  exact ⟨h1,h2,h3,h0⟩

end A220420Finish

end

section

theorem OMA.solution : type_of% @OMA.S_oeis_a220420.main := by
  exact A220420Finish.sign_of_ghost OMA.S_oeis_a220420.a A220420Ghost.ghost

end
