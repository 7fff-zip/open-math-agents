import OMAStatements.S_mo_223849

-- Problem: mo-223849
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_223849.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO223849

open OMA.S_mo_223849

def badSet : Set ℕ := {m | m = 0 ∨ ∃ i : ℕ, m = i ^ 2 + 1}

theorem cut_mem_iff {X m : ℕ} :
    m ∈ cut badSet X ↔ ∃ i : ℕ, m = i ^ 2 + 1 ∧ m ≤ X := by
  classical
  rw [cut, Finset.mem_filter, Finset.mem_Icc]
  change ((1 ≤ m ∧ m ≤ X) ∧ (m = 0 ∨ ∃ i : ℕ, m = i ^ 2 + 1)) ↔ _
  constructor
  · rintro ⟨⟨hm, hX⟩, hm0 | ⟨i, hi⟩⟩
    · omega
    · exact ⟨i, hi, hX⟩
  · rintro ⟨i, rfl, hX⟩
    exact ⟨⟨by omega, hX⟩, Or.inr ⟨i, rfl⟩⟩

theorem cut_card_eq {X : ℕ} (hX : 1 ≤ X) :
    (cut badSet X).card = (X - 1).sqrt + 1 := by
  classical
  have he : cut badSet X =
      (Finset.range ((X - 1).sqrt + 1)).image (fun i : ℕ => i ^ 2 + 1) := by
    ext m
    rw [cut_mem_iff, Finset.mem_image]
    simp only [Finset.mem_range]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact ⟨i, Nat.lt_succ_of_le (Nat.le_sqrt'.2 (by omega)), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hs := Nat.le_sqrt'.1 (Nat.le_of_lt_succ hi)
      exact ⟨i, rfl, by omega⟩
  have hinj : Function.Injective (fun i : ℕ => i ^ 2 + 1) := by
    intro i j hij
    have heq : i ^ 2 = j ^ 2 := Nat.add_right_cancel hij
    simpa using congrArg Nat.sqrt heq
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_range]

theorem cut_card_gt {X : ℕ} (hX : 4 ≤ X) :
    Real.sqrt X / 10 < ((cut badSet X).card : ℝ) := by
  rw [cut_card_eq (by omega)]
  have hs : X ≤ ((X - 1).sqrt + 1) ^ 2 := by
    have h := Nat.succ_le_succ_sqrt' (X - 1)
    omega
  have hr : Real.sqrt X ≤ (((X - 1).sqrt + 1 : ℕ) : ℝ) :=
    (Real.sqrt_le_left (by positivity)).2 (by exact_mod_cast hs)
  have hp : (0 : ℝ) < (((X - 1).sqrt + 1 : ℕ) : ℝ) := by positivity
  linarith

theorem prime_bound_pair {X p i j : ℕ} (hX : 4 ≤ X) (hp : p.Prime)
    (hi : i ^ 2 + 1 ≤ X) (hj : j ^ 2 + 1 ≤ X) (hne : i ≠ j)
    (hd : p ∣ Int.natAbs (((i ^ 2 + 1 : ℕ) : ℤ) - ((j ^ 2 + 1 : ℕ) : ℤ))) :
    (p : ℝ) < 10 * Real.sqrt X := by
  have hf : (((i ^ 2 + 1 : ℕ) : ℤ) - ((j ^ 2 + 1 : ℕ) : ℤ)) =
      ((i : ℤ) - j) * ((i + j : ℕ) : ℤ) := by push_cast; ring
  rw [hf, Int.natAbs_mul, Int.natAbs_natCast] at hd
  have hsum : p ≤ i + j := by
    rcases hp.dvd_mul.mp hd with hd | hd
    · by_cases hji : j ≤ i
      · rw [Int.natAbs_natCast_sub_natCast_of_ge hji] at hd
        have := Nat.le_of_dvd (by omega : 0 < i - j) hd
        omega
      · rw [Int.natAbs_natCast_sub_natCast_of_le (by omega : i ≤ j)] at hd
        have := Nat.le_of_dvd (by omega : 0 < j - i) hd
        omega
    · exact Nat.le_of_dvd (by omega) hd
  have hir : (i : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show i ^ 2 ≤ X by omega))
  have hjr : (j : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show j ^ 2 ≤ X by omega))
  have hpsum : (p : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast hsum
  have hpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < X by omega))
  linarith

theorem disc_prime_lt {X p : ℕ} (hX : 4 ≤ X) (hp : p.Prime) (hd : p ∣ disc badSet X) :
    (p : ℝ) < 10 * Real.sqrt X := by
  classical
  unfold disc at hd
  obtain ⟨⟨a, b⟩, hab, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
  obtain ⟨i, hi, hiX⟩ := cut_mem_iff.1 ha
  obtain ⟨j, hj, hjX⟩ := cut_mem_iff.1 hb
  simp only at hi hj hiX hjX hne hdiv
  subst a
  subst b
  exact prime_bound_pair hX hp hiX hjX (fun e => hne (by rw [e])) hdiv

theorem badHyp : ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
    (Real.sqrt X / 10 < ((cut badSet X).card : ℝ)) ∧
    (∀ p : ℕ, p.Prime → p ∣ disc badSet X → (p : ℝ) < 10 * Real.sqrt X) :=
  ⟨4, fun _ hX => ⟨cut_card_gt hX, fun _ hp hd => disc_prime_lt hX hp hd⟩⟩

private theorem translatedValue {a b c m : ℝ} {r₀ r : ℕ}
    (h₀ : 0 = a * (r₀ : ℝ) ^ 2 + b * r₀ + c)
    (hr : m = a * (r : ℝ) ^ 2 + b * r + c) :
    a * (((r : ℤ) - r₀ : ℤ) : ℝ) ^ 2 +
      (2 * a * r₀ + b) * (((r : ℤ) - r₀ : ℤ) : ℝ) = m := by
  push_cast
  linear_combination h₀ - hr

theorem integerModel {a b c : ℝ} (ha : 0 < a)
    (hzero : ∃ r : ℕ, 0 = a * (r : ℝ) ^ 2 + b * r + c)
    (hsq : ∀ k : ℕ, ∃ r : ℕ, (k : ℝ) ^ 2 + 1 = a * (r : ℝ) ^ 2 + b * r + c) :
    ∃ D U V : ℤ, D ≠ 0 ∧ U ≠ 0 ∧
      ∀ k : ℕ, ∃ t : ℤ, D * ((k : ℤ) ^ 2 + 1) = U * t ^ 2 + V * t := by
  obtain ⟨r₀, hr₀⟩ := hzero
  obtain ⟨r₁, hr₁⟩ := hsq 0
  obtain ⟨r₂, hr₂⟩ := hsq 1
  norm_num at hr₁ hr₂
  let u : ℤ := (r₁ : ℤ) - r₀
  let v : ℤ := (r₂ : ℤ) - r₀
  let B : ℝ := 2 * a * r₀ + b
  have h₁ : a * (u : ℝ) ^ 2 + B * u = 1 := translatedValue hr₀ hr₁
  have h₂ : a * (v : ℝ) ^ 2 + B * v = 2 := translatedValue hr₀ hr₂
  have hu : u ≠ 0 := by
    intro hh
    simp [hh] at h₁
  have hv : v ≠ 0 := by
    intro hh
    simp [hh] at h₂
  have huv : u - v ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh] at h₁
    linarith only [h₁, h₂]
  let D := u * v * (u - v)
  let U := v - 2 * u
  let V := 2 * u ^ 2 - v ^ 2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) huv
  have hA : (D : ℝ) * a = U := by
    dsimp [D, U]
    push_cast
    linear_combination (v : ℝ) * h₁ - (u : ℝ) * h₂
  have hB : (D : ℝ) * B = V := by
    dsimp [D, V]
    push_cast
    linear_combination (u : ℝ) ^ 2 * h₂ - (v : ℝ) ^ 2 * h₁
  have hU : U ≠ 0 := by
    intro hh
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    exact (mul_ne_zero hDr ha.ne') (by simpa [hh] using hA)
  refine ⟨D, U, V, hD, hU, ?_⟩
  intro k
  obtain ⟨r, hr⟩ := hsq k
  let t : ℤ := (r : ℤ) - r₀
  have ht : a * (t : ℝ) ^ 2 + B * t = (k : ℝ) ^ 2 + 1 := translatedValue hr₀ hr
  refine ⟨t, ?_⟩
  have he : (D : ℝ) * ((k : ℝ) ^ 2 + 1) = (U : ℝ) * (t : ℝ) ^ 2 + (V : ℝ) * t := by
    rw [← ht, ← hA, ← hB]
    ring
  exact_mod_cast he

private theorem primeFactorThree (n : ℕ) :
    n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul q n hq ih =>
    intro h
    have residues : ∀ x y : Fin 4, (x.val * y.val) % 4 = 3 →
        x.val = 3 ∨ y.val = 3 := by decide
    rw [Nat.mul_mod] at h
    rcases residues ⟨q % 4, Nat.mod_lt _ (by decide)⟩
        ⟨n % 4, Nat.mod_lt _ (by decide)⟩ h with hq3 | hn3
    · exact ⟨q, hq, hq3, dvd_mul_right _ _⟩
    · obtain ⟨p, hp, hp3, hpn⟩ := ih hn3
      exact ⟨p, hp, hp3, dvd_mul_of_dvd_right hpn _⟩

private theorem fieldObstruction {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (D U V : ZMod p) (hs : 4 * U * D ≠ 0)
    (h : ∀ z : ZMod p, ∃ t : ZMod p, D * (z ^ 2 + 1) = U * t ^ 2 + V * t) :
    False := by
  classical
  let S : Finset (ZMod p) := Finset.univ.image (fun z : ZMod p => z ^ 2)
  let f : ZMod p → ZMod p := fun s => 4 * U * D * (s + 1) + V ^ 2
  have hi : Function.Injective f := by
    intro x y hxy
    change 4 * U * D * (x + 1) + V ^ 2 = 4 * U * D * (y + 1) + V ^ 2 at hxy
    exact add_right_cancel (mul_left_cancel₀ hs (add_right_cancel hxy))
  have hsub : S.image f ⊆ S := by
    intro w hw
    obtain ⟨s, hss, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hss
    obtain ⟨t, ht⟩ := h z
    refine Finset.mem_image.mpr ⟨2 * U * t + V, Finset.mem_univ _, ?_⟩
    dsimp [f]
    linear_combination -4 * U * ht
  have heq := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_of_injective S hi).ge
  have hV : V ^ 2 ∈ S := Finset.mem_image.mpr ⟨V, Finset.mem_univ _, rfl⟩
  rw [← heq] at hV
  obtain ⟨s, hss, hv⟩ := Finset.mem_image.mp hV
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hss
  change 4 * U * D * (z ^ 2 + 1) + V ^ 2 = V ^ 2 at hv
  have hprod : 4 * U * D * (z ^ 2 + 1) = 0 := by linear_combination hv
  have hz := (mul_eq_zero.mp hprod).resolve_left hs
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz) hp

theorem noIntegerModel (D U V : ℤ) (hD : D ≠ 0) (hU : U ≠ 0)
    (h : ∀ k : ℕ, ∃ t : ℤ, D * ((k : ℤ) ^ 2 + 1) = U * t ^ 2 + V * t) :
    False := by
  let m := (U * D).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero hU hD)
  obtain ⟨p, hprime, hmod, hdiv⟩ := primeFactorThree (4 * m - 1) (by omega)
  let : Fact p.Prime := ⟨hprime⟩
  have hc : (4 : ZMod p) * U * D ≠ 0 := by
    intro hz
    have he : ((4 * (U * D) : ℤ) : ZMod p) = 0 := by
      push_cast
      simpa only [mul_assoc] using hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have hd' : p ∣ 4 * m := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl, m]
        using Int.natAbs_dvd_natAbs.mpr hd
    have hdiff := Nat.dvd_sub hd' hdiv
    rw [show 4 * m - (4 * m - 1) = 1 by omega] at hdiff
    exact hprime.not_dvd_one hdiff
  apply fieldObstruction hmod (D : ZMod p) (U : ZMod p) (V : ZMod p) hc
  intro z
  obtain ⟨t, ht⟩ := h z.val
  refine ⟨(t : ZMod p), ?_⟩
  have he := congrArg (fun x : ℤ => (x : ZMod p)) ht
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_one, ZMod.natCast_zmod_val] using he

end MO223849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223849.main) := by
  intro h
  obtain ⟨a, b, c, ha, hvals⟩ := h MO223849.badSet MO223849.badHyp
  have hzero := hvals 0 (Or.inl rfl)
  have hsq (k : ℕ) := hvals (k ^ 2 + 1) (Or.inr ⟨k, rfl⟩)
  simp only [Nat.cast_zero] at hzero
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hsq
  obtain ⟨D, U, V, hD, hU, hmodel⟩ := MO223849.integerModel ha hzero hsq
  exact MO223849.noIntegerModel D U V hD hU hmodel
