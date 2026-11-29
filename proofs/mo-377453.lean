import OMAStatements.S_mo_377453
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Int

/-!
# An irrational positive diagonal form with arbitrarily long gaps

For every K and B there is N >= B such that none of N+1,...,N+K
is a sum of two integer squares. An elementary explicit construction
is P=(4B+1) times the product of (4j-1)^2 for j=1,...,K and N=(P-1)/4.
The sum-of-two-squares criterion supplies an odd prime valuation
obstruction for each integer in the block.

Consequently every rational square parameter admits arbitrarily long
gaps in the values x^2+s*y^2. A fixed closed gap persists on an open
neighborhood of any positive parameter: only finitely many integer
pairs can contribute below its upper endpoint, uniformly nearby.
Rational squares are dense, so the sets of parameters admitting gaps
longer than n are open and dense. Baire, also excluding every rational
parameter, gives an irrational s in (1,2) admitting all such gaps.

A largest represented value below each empty interval converts these
gaps into the negation of the claimed uniform successor bound.
-/

section

namespace MO377453Proof

abbrev W := OMA.S_mo_377453.W

def value (s : ℝ) (x y : ℤ) : ℝ := (x : ℝ) ^ 2 + s * (y : ℝ) ^ 2

def HasGap (s H : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ H < b - a ∧
    ∀ x y : ℤ, value s x y ∉ Set.Icc a b

def gapSet (n : ℕ) : Set ℝ := {s | s < 0 ∨ (0 < s ∧ HasGap s n)}

theorem zero_mem_W (s : ℝ) : 0 ∈ W s := by
  exact ⟨0, 0, by simp⟩

theorem mem_W_iff (s w : ℝ) : w ∈ W s ↔ ∃ x y : ℤ, w = value s x y := Iff.rfl

theorem value_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : ℤ) : 0 ≤ value s x y := by
  exact add_nonneg (sq_nonneg _) (mul_nonneg hs (sq_nonneg _))

theorem continuous_value (x y : ℤ) : Continuous fun s : ℝ => value s x y := by
  unfold value
  fun_prop

end MO377453Proof

end

section

open Set Filter
open scoped Topology

namespace MO377453Proof

theorem value_sublevel_finite (s a : ℝ) (hs : 0 < s) :
    Set.Finite {p : ℤ × ℤ | value s p.1 p.2 ≤ a} := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max a (a / s) + 1)
  have hMx : a + 1 < (M : ℝ) :=
    lt_of_le_of_lt (add_le_add (le_max_left _ _) (le_refl 1)) hM
  have hMy : a / s + 1 < (M : ℝ) :=
    lt_of_le_of_lt (add_le_add (le_max_right _ _) (le_refl 1)) hM
  refine ((Set.finite_Icc (-(M : ℤ)) M).prod (Set.finite_Icc (-(M : ℤ)) M)).subset ?_
  intro p hp
  change value s p.1 p.2 ≤ a at hp
  have hx : (p.1 : ℝ) ^ 2 ≤ a := by
    dsimp [value] at hp
    nlinarith [mul_nonneg hs.le (sq_nonneg (p.2 : ℝ))]
  have hy : (p.2 : ℝ) ^ 2 ≤ a / s := by
    apply (le_div_iff₀ hs).2
    dsimp [value] at hp
    nlinarith [sq_nonneg (p.1 : ℝ)]
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hxlo : -(M : ℝ) ≤ p.1 := by nlinarith [sq_nonneg ((p.1 : ℝ) + 1)]
  have hxhi : (p.1 : ℝ) ≤ M := by nlinarith [sq_nonneg ((p.1 : ℝ) - 1)]
  have hylo : -(M : ℝ) ≤ p.2 := by nlinarith [sq_nonneg ((p.2 : ℝ) + 1)]
  have hyhi : (p.2 : ℝ) ≤ M := by nlinarith [sq_nonneg ((p.2 : ℝ) - 1)]
  exact ⟨⟨by exact_mod_cast hxlo, by exact_mod_cast hxhi⟩,
    ⟨by exact_mod_cast hylo, by exact_mod_cast hyhi⟩⟩

theorem gap_persists {s a b : ℝ} (hs : 0 < s)
    (hgap : ∀ x y : ℤ, value s x y ∉ Set.Icc a b) :
    ∀ᶠ t in 𝓝 s, 0 < t ∧ ∀ x y : ℤ, value t x y ∉ Set.Icc a b := by
  let S : Set (ℤ × ℤ) := {p | value (s / 2) p.1 p.2 ≤ b}
  have hS : S.Finite := value_sublevel_finite (s / 2) b (by positivity)
  have hall : ∀ᶠ t in 𝓝 s, ∀ p ∈ S, value t p.1 p.2 ∉ Set.Icc a b := by
    apply hS.eventually_all.mpr
    intro p hp
    exact ((isClosed_Icc.isOpen_compl).preimage (continuous_value p.1 p.2)).mem_nhds
      (hgap p.1 p.2)
  have hhalf : ∀ᶠ t in 𝓝 s, s / 2 < t :=
    isOpen_Ioi.mem_nhds (by change s / 2 < s; linarith)
  filter_upwards [hall, hhalf] with t ht hst
  refine ⟨by linarith, ?_⟩
  intro x y hxy
  have hp : (x, y) ∈ S := by
    change value (s / 2) x y ≤ b
    have hv : value (s / 2) x y ≤ value t x y := by
      dsimp [value]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hst.le (sq_nonneg (y : ℝ)))
    exact hv.trans hxy.2
  exact ht (x, y) hp hxy

theorem isOpen_gapSet (n : ℕ) : IsOpen (gapSet n) := by
  apply isOpen_iff_mem_nhds.2
  intro s hs
  rcases hs with hs | ⟨hs, a, b, ha, hab, hlen, hgap⟩
  · exact Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) fun t ht => Or.inl ht
  · filter_upwards [gap_persists hs hgap] with t ht
    exact Or.inr ⟨ht.1, a, b, ha, hab, hlen, ht.2⟩

end MO377453Proof

end

section

namespace MO377453Proof

theorem exists_rat_sq_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ q : ℚ, 0 < q ∧ a < (q : ℝ) ^ 2 ∧ (q : ℝ) ^ 2 < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt ha hab)
  have hq : 0 < (q : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg a) haq
  refine ⟨q, by exact_mod_cast hq, ?_, ?_⟩
  · have hs := (sq_lt_sq₀ (Real.sqrt_nonneg a) hq.le).2 haq
    simpa only [Real.sq_sqrt ha] using hs
  · have hb : 0 ≤ b := le_trans ha hab.le
    nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]

theorem rational_square_hasGap_of_blocks
    (hblocks : ∀ K B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∀ j : ℕ,
      1 ≤ j → j ≤ K → ∀ x y : ℤ, (N + j : ℤ) ≠ x ^ 2 + y ^ 2)
    (q : ℚ) (n : ℕ) : HasGap ((q : ℝ) ^ 2) n := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hd2 : 0 < (q.den : ℝ) ^ 2 := sq_pos_of_pos hd
  obtain ⟨K, hK⟩ := exists_nat_gt ((q.den : ℝ) ^ 2 * ((n : ℝ) + 1) + 2)
  have hK1 : 1 < (K : ℝ) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  obtain ⟨N, hN, hgap⟩ := hblocks K 1
  refine ⟨((N : ℝ) + 1) / (q.den : ℝ) ^ 2,
    ((N : ℝ) + K) / (q.den : ℝ) ^ 2, by positivity, ?_, ?_, ?_⟩
  · exact (div_lt_div_iff_of_pos_right hd2).2 (by linarith)
  · rw [← sub_div, lt_div_iff₀ hd2]
    nlinarith
  · intro x y hxy
    have hlo := (div_le_iff₀ hd2).mp hxy.1
    have hhi := (le_div_iff₀ hd2).mp hxy.2
    let z : ℤ := ((q.den : ℤ) * x) ^ 2 + (q.num * y) ^ 2
    have hz0 : 0 ≤ z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hzreal : (z : ℝ) =
        value ((q : ℝ) ^ 2) x y * (q.den : ℝ) ^ 2 := by
      dsimp [z, value]
      push_cast
      rw [Rat.cast_def]
      field_simp
    rw [← hzreal] at hlo hhi
    have hzN : (N : ℤ) + 1 ≤ z := by exact_mod_cast hlo
    have hzK : z ≤ (N : ℤ) + K := by exact_mod_cast hhi
    have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    have hNnat : N + 1 ≤ z.toNat := by omega
    have hKnat : z.toNat ≤ N + K := by omega
    have hj1 : 1 ≤ z.toNat - N := by omega
    have hjK : z.toNat - N ≤ K := by omega
    apply hgap (z.toNat - N) hj1 hjK ((q.den : ℤ) * x) (q.num * y)
    change (N : ℤ) + (z.toNat - N : ℕ) = z
    omega

theorem dense_gapSet_of_rational
    (hgap : ∀ (q : ℚ) (n : ℕ), HasGap ((q : ℝ) ^ 2) n)
    (n : ℕ) : Dense (gapSet n) := by
  apply dense_of_exists_between
  intro a b hab
  by_cases hb : b ≤ 0
  · refine ⟨(a + b) / 2, Or.inl ?_, ?_, ?_⟩ <;> linarith
  · have hb0 : 0 < b := lt_of_not_ge hb
    have hab' : max a 0 < b := max_lt hab hb0
    obtain ⟨q, hq, haq, hqb⟩ := exists_rat_sq_between (le_max_right a 0) hab'
    refine ⟨(q : ℝ) ^ 2, Or.inr ⟨?_, hgap q n⟩, ?_, hqb⟩
    · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
      positivity
    · exact lt_of_le_of_lt (le_max_left a 0) haq

end MO377453Proof

end

section

namespace MO377453Proof

open Finset

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]

private theorem not_two_squares_of_mod_four {m : ℕ} (hm : m % 4 = 3) :
    ¬ ∃ x y : ℕ, m = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, rfl⟩
  have hx := square_mod_four x
  have hy := square_mod_four y
  rw [Nat.add_mod] at hm
  omega

private theorem not_two_squares_mul_succ {m : ℕ} (hm : m % 4 = 3) (a : ℕ) :
    ¬ ∃ x y : ℕ, m * (m * a + 1) = x ^ 2 + y ^ 2 := by
  classical
  have hbad : ¬ ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m) :=
    fun h => not_two_squares_of_mod_four hm (Nat.eq_sq_add_sq_iff.mpr h)
  push Not at hbad
  obtain ⟨q, hqm, hq4, hodd⟩ := hbad
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  have hm0 : m ≠ 0 := by omega
  have hunit : ¬ q ∣ m * a + 1 := by
    intro h
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqd a)).mpr h
    exact hq.not_dvd_one h1
  let : Fact q.Prime := ⟨hq⟩
  intro hsum
  have hqm' : q ∈ (m * (m * a + 1)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_left hqd _, by positivity⟩
  have he := Nat.eq_sq_add_sq_iff.mp hsum q hqm' hq4
  rw [padicValNat.mul hm0 (by omega), padicValNat.eq_zero_of_not_dvd hunit, add_zero] at he
  exact hodd he

theorem exists_integer_square_gap (K B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ ∀ j : ℕ, 1 ≤ j → j ≤ K →
      ∀ x y : ℤ, (N + j : ℤ) ≠ x ^ 2 + y ^ 2 := by
  classical
  let P : ℕ := (4 * B + 1) * ∏ j ∈ Icc 1 K, (4 * j - 1) ^ 2
  have hprod : 0 < ∏ j ∈ Icc 1 K, (4 * j - 1) ^ 2 := by
    apply Finset.prod_pos
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have : 0 < 4 * j - 1 := by omega
    positivity
  have hPbound : 4 * B + 1 ≤ P := by
    dsimp [P]
    nlinarith
  have hm4 (j : ℕ) (hj : 1 ≤ j) : (4 * j - 1) % 4 = 3 := by omega
  have hprod4 : (∏ j ∈ Icc 1 K, (4 * j - 1) ^ 2) % 4 = 1 := by
    have h : ∀ j ∈ Icc 1 K, (4 * j - 1) ^ 2 % 4 = 1 := by
      intro j hj
      rw [Nat.pow_mod, hm4 j (Finset.mem_Icc.mp hj).1]
    have aux (s : Finset ℕ) (hs : ∀ j ∈ s, (4 * j - 1) ^ 2 % 4 = 1) :
        (∏ j ∈ s, (4 * j - 1) ^ 2) % 4 = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (by simp)]
        rw [ih (fun j hj => hs j (by simp [hj]))]
    exact aux _ h
  have hP4 : P % 4 = 1 := by
    dsimp [P]
    simp [Nat.mul_mod, hprod4]
  let N := (P - 1) / 4
  have hN : 4 * N + 1 = P := by dsimp [N]; omega
  refine ⟨N, by omega, ?_⟩
  intro j hj1 hjK x y hxy
  have hd : (4 * j - 1) ^ 2 ∣ P := by
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j : ℕ => (4 * j - 1) ^ 2)
        (Finset.mem_Icc.mpr ⟨hj1, hjK⟩)) _
  obtain ⟨a, ha⟩ := hd
  have hidentity : 4 * (N + j) = (4 * j - 1) * ((4 * j - 1) * a + 1) := by
    have hj : 4 * j - 1 + 1 = 4 * j := by omega
    nlinarith only [hN, hj, ha]
  apply not_two_squares_mul_succ (hm4 j hj1) a
  refine ⟨(2 * x).natAbs, (2 * y).natAbs, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs, sq_abs]
  have hi : ((4 * (N + j) : ℕ) : ℤ) =
      (((4 * j - 1) * ((4 * j - 1) * a + 1) : ℕ) : ℤ) := by exact_mod_cast hidentity
  push_cast at hi
  calc
    _ = 4 * ((N : ℤ) + j) := hi.symm
    _ = (2 * x) ^ 2 + (2 * y) ^ 2 := by rw [hxy]; ring

end MO377453Proof

end

section

namespace MO377453Proof

theorem rational_square_hasGap (q : ℚ) (n : ℕ) : HasGap ((q : ℝ) ^ 2) n :=
  rational_square_hasGap_of_blocks exists_integer_square_gap q n

theorem dense_gapSet (n : ℕ) : Dense (gapSet n) :=
  dense_gapSet_of_rational rational_square_hasGap n

end MO377453Proof

end

section

namespace MO377453Proof

theorem exists_irrational_dense_open (U : ℕ → Set ℝ)
    (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n)) :
    ∃ s : ℝ, 1 < s ∧ s < 2 ∧ Irrational s ∧ ∀ n, s ∈ U n := by
  let V : ℕ ⊕ ℚ → Set ℝ := Sum.elim U (fun q => ({(q : ℝ)} : Set ℝ)ᶜ)
  have hVo : ∀ i, IsOpen (V i) := by
    intro i
    cases i with
    | inl n => exact ho n
    | inr q => exact isOpen_compl_singleton
  have hVd : ∀ i, Dense (V i) := by
    intro i
    cases i with
    | inl n => exact hd n
    | inr q => exact dense_compl_singleton (q : ℝ)
  have hD : Dense (⋂ i, V i) := dense_iInter_of_isOpen hVo hVd
  obtain ⟨s, hs, hs12⟩ := hD.exists_mem_open
    (U := Set.Ioo (1 : ℝ) 2) isOpen_Ioo ⟨3 / 2, by norm_num⟩
  have hmem : ∀ i, s ∈ V i := Set.mem_iInter.mp hs
  refine ⟨s, hs12.1, hs12.2, ?_, fun n => hmem (.inl n)⟩
  rintro ⟨q, rfl⟩
  have hq := hmem (.inr q)
  simp [V] at hq

end MO377453Proof

end

section

namespace MO377453Proof

theorem not_bounded_of_finite_sublevels {s C : ℝ}
    (hfin : ∀ a : ℝ, Set.Finite {p : ℤ × ℤ | value s p.1 p.2 ≤ a})
    (hgap : HasGap s C) :
    ¬ (∀ w ∈ W s, ∃ w' ∈ W s, w < w' ∧ w' ≤ w + C) := by
  obtain ⟨a, b, ha, hab, hlength, hempty⟩ := hgap
  let S : Set (ℤ × ℤ) := {p | value s p.1 p.2 ≤ a}
  have hS : S.Nonempty := ⟨(0, 0), by simpa [S, value] using ha⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image S
    (fun p => value s p.1 p.2) (hfin a) hS
  intro hbound
  obtain ⟨w, hw, hpw, hwC⟩ := hbound (value s p.1 p.2)
    ((mem_W_iff _ _).mpr ⟨p.1, p.2, rfl⟩)
  obtain ⟨x, y, rfl⟩ := (mem_W_iff s w).mp hw
  have hwlo : a < value s x y := by
    by_contra h
    have hm := hmax (x, y) (show (x, y) ∈ S from not_lt.mp h)
    linarith
  have hp' : value s p.1 p.2 ≤ a := hp
  exact hempty x y ⟨hwlo.le, by linarith⟩

end MO377453Proof

end

section

namespace MO377453Proof

theorem disproof_of_open_dense
    (hfinite : ∀ s a : ℝ, 0 < s →
      Set.Finite {p : ℤ × ℤ | value s p.1 p.2 ≤ a})
    (hopen : ∀ n : ℕ, IsOpen (gapSet n))
    (hdense : ∀ n : ℕ, Dense (gapSet n)) :
    ¬ (∀ s : ℝ, 0 < s → Irrational s →
      ∃ C : ℝ, ∀ w ∈ W s, ∃ w' ∈ W s, w < w' ∧ w' ≤ w + C) := by
  obtain ⟨s, hs1, hs2, hirr, hsets⟩ :=
    exists_irrational_dense_open gapSet hopen hdense
  have hs : 0 < s := by linarith
  intro h
  obtain ⟨C, hC⟩ := h s hs hirr
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hgap : HasGap s n := ((hsets n).resolve_left (not_lt.mpr hs.le)).2
  apply not_bounded_of_finite_sublevels (fun a => hfinite s a hs) hgap
  intro w hw
  obtain ⟨w', hw', hww', hbound⟩ := hC w hw
  exact ⟨w', hw', hww', by linarith⟩

end MO377453Proof

end

section

namespace MO377453Proof

theorem disproof :
    ¬ (∀ s : ℝ, 0 < s → Irrational s →
      ∃ C : ℝ, ∀ w ∈ W s, ∃ w' ∈ W s, w < w' ∧ w' ≤ w + C) :=
  disproof_of_open_dense value_sublevel_finite isOpen_gapSet dense_gapSet

end MO377453Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377453.main) := by
  exact MO377453Proof.disproof
